/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameMaximalPoints

/-!
# SGA 1, Exposé XIII, 2.3 a) and 5.5 with fewer geometric points

XIII 2.3 a) and 5.5 ask a covering to be tame at *every* geometric point of `S` over a maximal point of `S`. Their proofs use only one geometric
point over each minimal prime of each strict localization of `S`. So it is enough to know tameness at some geometric point above each point of `S`
with values in a field, over a maximal point (`IsTameAboveMaximalPoints`).

* `relativeAbhyankar_of_isTameAboveMaximalPoints`: XIII 5.5 (existence) under this weaker hypothesis.
* `isTamelyRamifiedSheaf_of_isTameAboveMaximalPoints`: XIII 2.3 a) under this weaker hypothesis.

This is what a change of base `S' ⟶ S` gives: if a sheaf is tame over `S'`, its model over `S` is tame above the points of `S` which come from
`S'`. No change of algebraically closed field is needed.

The proofs are those of `SGA.SGA1.ExposeXIII.RelativeAbhyankarGeneral` and `SGA.SGA1.ExposeXIII.TameMaximalPoints`; only the choice of the geometric
point changes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Definition

variable {X S : Scheme.{u}} (p : X ⟶ S) (Y : Set X) (U : X.Opens)

/-- A sheaf `F` on `U = X - Y` is *tame above the maximal points of `S`* if, for every point `s : Spec k ⟶ S` with values in a field over a
maximal point of `S`, `F` is tame (XIII 2.1.1) at some geometric point `Spec K ⟶ Spec k ⟶ S`, with `K` algebraically closed. -/
def IsTameAboveMaximalPoints (F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)) : Prop :=
  ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ S), IsMaximalPointOf Set.univ (s (closedPoint k)) →
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (φ : k →+* K),
      IsTamelyRamifiedSheafAt p Y U F K (Spec.map (CommRingCat.ofHom φ) ≫ s)

variable {p Y U} in
/-- Tameness at every geometric point over the maximal points gives `IsTameAboveMaximalPoints`. -/
lemma IsTameAboveMaximalPoints.of_forall {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)}
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S), IsMaximalPointOf Set.univ (s (closedPoint Ω)) →
      IsTamelyRamifiedSheafAt p Y U F Ω s) :
    IsTameAboveMaximalPoints p Y U F := by
  intro k _ s hs
  let φ : k →+* AlgebraicClosure k := algebraMap k (AlgebraicClosure k)
  refine ⟨AlgebraicClosure k, inferInstance, inferInstance, φ, h _ _ ?_⟩
  have h₁ : (Spec.map (CommRingCat.ofHom φ) ≫ s) (closedPoint (AlgebraicClosure k)) = s (closedPoint k) := by
    change s ((Spec.map (CommRingCat.ofHom φ)) (closedPoint (AlgebraicClosure k))) = s (closedPoint k)
    congr 1
    exact Subsingleton.elim _ _
  rw [h₁]
  exact hs

end Definition

section Relative

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hξ in
/-- **XIII 5.5 (relative Abhyankar lemma, existence), with fewer geometric points.** Notation of XIII 5.5. Instead of tameness of `V₁` at every
geometric point over a maximal point of `S`, it is enough that `V₁` is tame above the maximal points of `S` (`IsTameAboveMaximalPoints`). The
conclusion is SGA's: after adjoining `nᵢ`-th roots of the `fᵢ`, with `nᵢ` prime to the residue characteristic, `V₁` extends to a finite étale
covering. -/
theorem relativeAbhyankar_of_isTameAboveMaximalPoints (V₁ : FEt (complementOpens ξ f : Scheme.{u}))
    (hV : haveI : Etale V₁.hom := V₁.prop.2
      IsTameAboveMaximalPoints (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i})
        (complementOpens ξ f) ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom))) :
    ∃ n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ,
      (∀ i, ¬ ringChar (X.residueField ξ.imagePoint) ∣ n i) ∧
      ∃ E : FEt (Spec (.of (relativeAbhyankarRing ξ f _ n))),
        Nonempty ((FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).obj E ≅
          (FEt.pullback (kummerRestrict ξ n)).obj V₁) := by
  classical
  let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  refine relativeAbhyankar_of_forall_minimalPrimes ξ hf hξ V₁ fun 𝔭 h𝔭 ↦ ?_
  have : 𝔭.IsPrime := h𝔭.1.1
  let O := (ξ ≫ p).strictLocalization
  -- the point `Spec Frac(O/𝔭) ⟶ S`, over a maximal point of `S`
  let k := FractionRing (O ⧸ 𝔭)
  let ψ : O →+* k := (algebraMap (O ⧸ 𝔭) k).comp (Ideal.Quotient.mk 𝔭)
  have hkerψ : RingHom.ker ψ = 𝔭 := by
    ext x
    rw [RingHom.mem_ker]
    change algebraMap (O ⧸ 𝔭) k (Ideal.Quotient.mk 𝔭 x) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (O ⧸ 𝔭) k), Ideal.Quotient.eq_zero_iff_mem]
  have hmax := isMaximalPointOf_fromSpecStrictLocalization (ξ ≫ p) 𝔭 h𝔭 k ψ hkerψ
  -- a geometric point above it where `V₁` is tame
  obtain ⟨K, _, _, φ, hK⟩ := hV k _ hmax
  let _ : Algebra O K := (φ.comp ψ).toAlgebra
  have hker : RingHom.ker (algebraMap O K) = 𝔭 := by
    change RingHom.ker (φ.comp ψ) = 𝔭
    rw [RingHom.ker_comp_of_injective ψ φ.injective, hkerψ]
  have hpt : Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ (ξ ≫ p).fromSpecStrictLocalization =
      Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom ψ) ≫ (ξ ≫ p).fromSpecStrictLocalization := by
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  -- rewrite the morphism `X₁ ⟶ S` and the complement of `U₁`
  have key (q : Spec ξ.strictLocalization ⟶ S) (hq : q = ξ.fromSpecStrictLocalization ≫ p)
      (Y : Set (Spec ξ.strictLocalization))
      (hY : Y = ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) :
      haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt q Y (complementOpens ξ f)
        ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) K
        (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ (ξ ≫ p).fromSpecStrictLocalization) := by
    subst hq hY
    rw [hpt]
    exact hK
  have hq : Spec.map (strictLocalizationHom p ξ) ≫ (ξ ≫ p).fromSpecStrictLocalization =
      ξ.fromSpecStrictLocalization ≫ p := by
    rw [specMap_strictLocalizationHom, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
  obtain ⟨n, hn0, hn, hsec⟩ := exists_hasSections_kummer_of_isTamelyRamifiedSheafAt ξ hf hξ V₁ 𝔭 K hker
    (key _ hq _ (fromSpecStrictLocalization_preimage_iUnion_zeroLocus ξ f).symm)
  refine ⟨n, hn0, hn, ?_⟩
  have key' (q : kummerOpen ξ n ⟶ Spec (ξ ≫ p).strictLocalization) (hq : q = kummerToBase ξ p n)
      (h : HasSections (pullback.snd V₁.hom
        (pullback.fst q (quotientSpec 𝔭) ≫ kummerRestrict ξ n))) :
      HasSections (pullback.snd V₁.hom (pullback.fst (kummerToBase ξ p n)
        (quotientSpec 𝔭) ≫ kummerRestrict ξ n)) := by
    subst hq
    exact h
  refine key' _ ?_ hsec
  rw [specMap_strictLocalizationHom]

end Relative

section Chart

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- XIII 5.5 at a point of a chart, with fewer geometric points: as `exists_kummer_hasSections_of_chart`, for a covering `V` which is tame above the
maximal points of `S`. -/
theorem exists_kummer_hasSections_of_chart_of_isTameAbove (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    (V : FEt (U : Scheme.{u}))
    (hV : haveI : Etale V.hom := V.prop.2
      IsTameAboveMaximalPoints p Y U ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V.hom)))
    {W : Scheme.{u}} (e : W ⟶ X) [Etale e] {ι : Type} [Finite ι] {f : ι → Γ(W, ⊤)}
    (hf : IsStrictNormalCrossings (e ≫ p) f) (hYe : e ⁻¹' Y = ⋃ i, W.zeroLocus {f i}) {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ W) (hξ : e ξ.imagePoint ∈ Y) :
    ∃ n : {i | ξ.imagePoint ∈ W.zeroLocus {f i}} → ℕ, (∀ i, 0 < n i) ∧
      (∀ i, IsUnit (n i : ξ.strictLocalization)) ∧
      ∃ c : (complementOpens ξ f : Scheme.{u}) ⟶ U,
        c ≫ U.ι = (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization ≫ e ∧
        HasSections (pullback.snd V.hom (kummerRestrict ξ n ≫ c)) := by
  have hξ' : ξ.imagePoint ∈ ⋃ i, W.zeroLocus {f i} := by
    rw [← hYe]
    exact hξ
  let e₁ : Spec ξ.strictLocalization ⟶ X := ξ.fromSpecStrictLocalization ≫ e
  -- the open subset `U₁` is the inverse image of `U`
  have hmem (z : Spec ξ.strictLocalization) : e₁ z ∈ Y ↔
      z ∈ ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, W.zeroLocus {f i} := by
    rw [← hYe]
    rfl
  have hrange : Set.range ((complementOpens ξ f).ι ≫ e₁) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [hU, Set.mem_compl_iff, Scheme.Hom.comp_apply, hmem,
      fromSpecStrictLocalization_preimage_iUnion_zeroLocus]
    exact not_not.mpr z.2
  let c : (complementOpens ξ f : Scheme.{u}) ⟶ U := IsOpenImmersion.lift U.ι _ hrange
  have hc : c ≫ U.ι = (complementOpens ξ f).ι ≫ e₁ := IsOpenImmersion.lift_fac _ _ _
  have hVet : Etale V.hom := V.prop.2
  let V₁ : FEt (complementOpens ξ f : Scheme.{u}) := (FEt.pullback c).obj V
  have hV₁et : Etale V₁.hom := V₁.prop.2
  -- the hypothesis of 5.5
  have ht : IsTameAboveMaximalPoints (ξ.fromSpecStrictLocalization ≫ e ≫ p)
      (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, W.zeroLocus {f i})
      (complementOpens ξ f) ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) := by
    intro k _ s hs
    obtain ⟨K, _, _, φ, hK⟩ := hV k s hs
    refine ⟨K, inferInstance, inferInstance, φ, ?_⟩
    have h₁ := IsTamelyRamifiedSheafAt.of_weaklyEtale p e₁
      (Y' := ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, W.zeroLocus {f i})
      (Set.ext fun z ↦ (hmem z).symm) c hc (Scheme.Etale.mk V.hom) (Scheme.Etale.mk V₁.hom)
      (v := pullback.fst V.hom c) (IsPullback.of_hasPullback V.hom c)
      (fun y hy ↦ normalCrossingsLocalRingStatement p Y hY K _ y hy.1 hy.2) hK
    have key (q : Spec ξ.strictLocalization ⟶ S) (hq : q = e₁ ≫ p) :
        IsTamelyRamifiedSheafAt q (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, W.zeroLocus {f i})
          (complementOpens ξ f) ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) K
          (Spec.map (CommRingCat.ofHom φ) ≫ s) := by
      subst hq
      exact h₁
    exact key _ (Category.assoc _ _ _).symm
  obtain ⟨n, hn, E, ⟨eE⟩⟩ := relativeAbhyankar_of_isTameAboveMaximalPoints ξ hf hξ' V₁ ht
  have hn0 (i) : 0 < n i := Nat.pos_of_ne_zero fun h ↦ hn i (h ▸ dvd_zero _)
  refine ⟨n, hn0, fun i ↦ ?_, c, hc, ?_⟩
  · by_contra hcon
    have h₁ : (n i : ξ.strictLocalization) ∈ maximalIdeal ξ.strictLocalization := hcon
    rw [← residue_eq_zero_iff, map_natCast, ringChar.spec] at h₁
    let φ : W.residueField ξ.imagePoint →+* ResidueField ξ.strictLocalization :=
      IsLocalRing.ResidueField.map (algebraMap (W.presheaf.stalk ξ.imagePoint) ξ.strictLocalization)
    rw [ringChar_eq_of_ringHom φ] at h₁
    exact hn i h₁
  · exact (hasSections_pullback_snd_iff V.hom c (kummerRestrict ξ n)).mp
      (hasSections_of_exists_fEt_kummer ξ n hn0 V₁ E eE)

/-- XIII 5.5 at a point of a chart, over fields, with fewer geometric points: as `exists_hasSections_of_chart`. -/
theorem exists_hasSections_of_chart_of_isTameAbove (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    (V : FEt (U : Scheme.{u}))
    (hV : haveI : Etale V.hom := V.prop.2
      IsTameAboveMaximalPoints p Y U ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V.hom)))
    {W : Scheme.{u}} (e : W ⟶ X) [Etale e] {ι : Type} [Finite ι] {f : ι → Γ(W, ⊤)}
    (hf : IsStrictNormalCrossings (e ≫ p) f) (hYe : e ⁻¹' Y = ⋃ i, W.zeroLocus {f i}) {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ W) (hξ : e ξ.imagePoint ∈ Y) :
    ∃ n : {i | ξ.imagePoint ∈ W.zeroLocus {f i}} → ℕ, (∀ i, 0 < n i) ∧
      (∀ i, IsUnit (n i : ξ.strictLocalization)) ∧
      ∃ c : (complementOpens ξ f : Scheme.{u}) ⟶ U,
        c ≫ U.ι = (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization ≫ e ∧
        ∀ (M : Type u) [Field M] (θ : ξ.strictLocalization →+* M)
          (α : {i | ξ.imagePoint ∈ W.zeroLocus {f i}} → M),
          (∀ i, α i ^ n i = θ (toStrictLocalizationTop ξ (f i))) →
          ∀ b : Spec (.of M) ⟶ (complementOpens ξ f : Scheme.{u}),
            b ≫ (complementOpens ξ f).ι = Spec.map (CommRingCat.ofHom θ) →
            HasSections (pullback.snd V.hom (b ≫ c)) := by
  obtain ⟨n, hn0, hn, c, hc, h⟩ := exists_kummer_hasSections_of_chart_of_isTameAbove hU hY V hV e hf hYe ξ hξ
  refine ⟨n, hn0, hn, c, hc, fun M _ θ α hα b hb ↦ ?_⟩
  obtain ⟨b', hb'⟩ := exists_comp_kummerRestrict_eq ξ n M θ α hα b hb
  exact h.pullback_snd_of_comp b' (by rw [← Category.assoc, hb'])

end Chart

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

set_option backward.isDefEq.respectTransparency false in
/-- XIII 2.3 a) at a maximal point of a geometric fibre of `Y`, with fewer geometric points: as `exists_isTameAlgebra_at_maximalPoint`, for a
covering `V` which is tame above the maximal points of `S`. -/
theorem exists_isTameAlgebra_at_maximalPoint_of_isTameAbove (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    (V : FEt (U : Scheme.{u}))
    (hV : haveI : Etale V.hom := V.prop.2
      IsTameAboveMaximalPoints p Y U ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V.hom)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
    (η : Spec (.of Ω') ⟶ pullback p s)
    (hη : IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) η.imagePoint) (K : Type u) [Field K]
    [Algebra ((pullback p s).presheaf.stalk η.imagePoint) K]
    [IsFractionRing ((pullback p s).presheaf.stalk η.imagePoint) K] (κ : Spec (.of K) ⟶ (U : Scheme.{u}))
    (hκ : κ ≫ U.ι =
      Spec.map (CommRingCat.ofHom (algebraMap ((pullback p s).presheaf.stalk η.imagePoint) K)) ≫
        (pullback p s).fromSpecStalk η.imagePoint ≫ pullback.fst p s) :
    ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L)
      (_ : Algebra ((pullback p s).presheaf.stalk η.imagePoint) L)
      (_ : IsScalarTower ((pullback p s).presheaf.stalk η.imagePoint) K L),
      IsTameAlgebra ((pullback p s).presheaf.stalk η.imagePoint) (K := K) L ∧
      ∃ g : Spec (.of L) ⟶ V.left,
        IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) V.hom κ := by
  classical
  obtain ⟨L, _, _, _, g, hg⟩ := exists_etale_isPullback_fEt V K κ
  let Z := pullback p s
  let D := Z.presheaf.stalk η.imagePoint
  let _ : Algebra D L := ((algebraMap K L).comp (algebraMap D K)).toAlgebra
  have hst : IsScalarTower D K L := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hst, ?_, g, hg⟩
  obtain ⟨hdom, hdvr⟩ := normalCrossingsLocalRingStatement p Y hY Ω s η.imagePoint hη.1 hη.2
  -- the strict localization `D'` of the fibre
  let D' := η.strictLocalization
  let _ := η.residueFieldAlgebra
  let _ := η.stalkAlgebra
  have := η.isScalarTower_stalkAlgebra
  have hDD' : Algebra.WeaklyEtale D D' :=
    inferInstanceAs (Algebra.WeaklyEtale (Z.presheaf.stalk η.imagePoint)
      (IsLocalRing.StrictHenselization (Z.presheaf.stalk η.imagePoint) Ω'))
  have hloc : IsLocalHom (algebraMap D D') :=
    ((local_hom_TFAE (algebraMap D D')).out 1 3).mpr (map_maximalIdeal_strictLocalization η).le
  obtain ⟨hdom', hdvr', -⟩ := Algebra.WeaklyEtale.exists_isDiscreteValuationRing (C := D) (D := D')
  -- fraction fields
  let K' := FractionRing D'
  have hff : Module.FaithfullyFlat D D' := .of_flat_of_isLocalHom
  have hinj : Function.Injective ((algebraMap D' K').comp (algebraMap D D')) :=
    (IsFractionRing.injective D' K').comp (FaithfulSMul.algebraMap_injective D D')
  let _ : Algebra K K' := (IsFractionRing.lift (K := K) hinj).toAlgebra
  have t₁ : IsScalarTower D D' K' := inferInstance
  have hKK' (x : D) : algebraMap K K' (algebraMap D K x) = algebraMap D' K' (algebraMap D D' x) :=
    IsFractionRing.lift_algebraMap hinj x
  have t₂ : IsScalarTower D K K' := .of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply D D' K' x).trans (hKK' x).symm
  let a' : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  let k' : Spec (.of K') ⟶ Spec D' := Spec.map (CommRingCat.ofHom (algebraMap D' K'))
  have hk' : k' ≫ η.fromSpecStrictLocalization =
      a' ≫ Spec.map (CommRingCat.ofHom (algebraMap D K)) ≫ Z.fromSpecStalk η.imagePoint := by
    have h₁ : k' ≫ Spec.map η.toStrictLocalization =
        a' ≫ Spec.map (CommRingCat.ofHom (algebraMap D K)) := by
      refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
        (Spec.map_comp _ _))
      exact RingHom.ext fun x ↦ (hKK' x).symm
    rw [Scheme.Hom.fromSpecStrictLocalization, ← Category.assoc, h₁, Category.assoc]
  -- the chart
  let ξ₀ : Spec (.of Ω') ⟶ X := η ≫ pullback.fst p s
  obtain ⟨W, e, _, ξ, hξ, ι, _, f, hf, hYe⟩ := hY.exists_chart ξ₀
  have hξY : e ξ.imagePoint ∈ Y := by
    rw [← Scheme.Hom.imagePoint_comp, hξ, Scheme.Hom.imagePoint_comp]
    exact hη.1
  obtain ⟨n, hn0, hn, c, hc, hsec⟩ := exists_hasSections_of_chart_of_isTameAbove hU hY V hV e hf hYe ξ hξY
  obtain ⟨j, hj⟩ := exists_iso_strictLocalization e ξ₀ ξ hξ
  let τ : Spec D' ⟶ Spec ξ.strictLocalization := (pullback.fst p s).strictLocalizationMap η ≫ j.hom
  have hτ : τ ≫ ξ.fromSpecStrictLocalization ≫ e =
      η.fromSpecStrictLocalization ≫ pullback.fst p s := by
    rw [Category.assoc, hj, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
  let θ₀ : ξ.strictLocalization ⟶ D' := Spec.preimage τ
  have hθ₀ : Spec.map θ₀ = τ := Spec.map_preimage _
  have hkU : (k' ≫ τ) ≫ ξ.fromSpecStrictLocalization ≫ e = (a' ≫ κ) ≫ U.ι := by
    calc (k' ≫ τ) ≫ ξ.fromSpecStrictLocalization ≫ e = (k' ≫ η.fromSpecStrictLocalization) ≫
          pullback.fst p s := by rw [Category.assoc, hτ, Category.assoc]
      _ = a' ≫ κ ≫ U.ι := by rw [hk', hκ, Category.assoc, Category.assoc]
      _ = (a' ≫ κ) ≫ U.ι := (Category.assoc _ _ _).symm
  -- `Spec K' ⟶ U₁`
  have hrange : Set.range (k' ≫ τ) ⊆ Set.range (complementOpens ξ f).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have h₁ : e (ξ.fromSpecStrictLocalization ((k' ≫ τ) z)) ∈ U := by
      have h₂ := congr($(hkU) z)
      change e (ξ.fromSpecStrictLocalization ((k' ≫ τ) z)) = U.ι ((a' ≫ κ) z) at h₂
      rw [h₂]
      exact ((a' ≫ κ) z).2
    by_contra hcon
    have h₃ : (k' ≫ τ) z ∈ (complementOpens ξ f : Set (Spec ξ.strictLocalization))ᶜ := hcon
    rw [← fromSpecStrictLocalization_preimage_iUnion_zeroLocus, ← hYe] at h₃
    have h₄ : e (ξ.fromSpecStrictLocalization ((k' ≫ τ) z)) ∈ (U : Set X) := h₁
    rw [hU] at h₄
    exact h₄ h₃
  let b₀ : Spec (.of K') ⟶ (complementOpens ξ f : Scheme.{u}) :=
    IsOpenImmersion.lift (complementOpens ξ f).ι _ hrange
  have hb₀ : b₀ ≫ (complementOpens ξ f).ι = k' ≫ τ := IsOpenImmersion.lift_fac _ _ _
  have hb₀c : b₀ ≫ c = a' ≫ κ := by
    rw [← cancel_mono U.ι, Category.assoc, hc, ← Category.assoc, hb₀, hkU]
  -- the equations are nonzero in `K'`
  let θ : ξ.strictLocalization →+* K' := (algebraMap D' K').comp θ₀.hom
  have hθ : Spec.map (CommRingCat.ofHom θ) = k' ≫ τ := by
    rw [← hθ₀]
    exact Spec.map_comp θ₀ (CommRingCat.ofHom (algebraMap D' K'))
  let _ : Fintype {i | ξ.imagePoint ∈ W.zeroLocus {f i}} := Fintype.ofFinite _
  have hne (i : {i | ξ.imagePoint ∈ W.zeroLocus {f i}}) : θ (toStrictLocalizationTop ξ (f i)) ≠ 0 := by
    let z : Spec (.of K') := closedPoint K'
    have h₁ : (k' ≫ τ) z ∈ complementOpens ξ f := by
      rw [← hb₀]
      exact (b₀ z).2
    have hopen : complementOpens ξ f = PrimeSpectrum.basicOpen
        (∏ i : {i | ξ.imagePoint ∈ W.zeroLocus {f i}}, toStrictLocalizationTop ξ (f i)) :=
      fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f
    rw [← hθ, hopen] at h₁
    intro h0
    refine h₁ ?_
    change θ (∏ i : {i | ξ.imagePoint ∈ W.zeroLocus {f i}}, toStrictLocalizationTop ξ (f i)) ∈
      maximalIdeal K'
    rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) h0]
    exact zero_mem _
  -- `K'` contains `Ω`
  let ω : CommRingCat.of Ω ⟶ CommRingCat.of K' :=
    Spec.preimage (k' ≫ η.fromSpecStrictLocalization ≫ pullback.snd p s)
  let _ : Algebra Ω K' := ω.hom.toAlgebra
  have hnD' (i : {i | ξ.imagePoint ∈ W.zeroLocus {f i}}) : IsUnit (n i : D') := by
    have h₁ := (hn i).map θ₀.hom
    rwa [map_natCast] at h₁
  refine isTameAlgebra_of_hasSections_kummer (D' := D') (K' := K') (Ω := Ω)
    (fun i : {i | ξ.imagePoint ∈ W.zeroLocus {f i}} ↦ θ (toStrictLocalizationTop ξ (f i))) hne n hnD' fun M _ _ _ _ α hα ↦ ?_
  let bM : Spec (.of M) ⟶ Spec (.of K') := Spec.map (CommRingCat.ofHom (algebraMap K' M))
  have h₁ := hsec M ((algebraMap K' M).comp θ) α hα (bM ≫ b₀) (by
    rw [Category.assoc, hb₀, ← hθ]
    exact (Spec.map_comp _ _).symm)
  refine hasSections_specMap_tensorProduct hg M ?_
  have h₂ : (bM ≫ b₀) ≫ c = Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ κ := by
    rw [Category.assoc, hb₀c, ← Category.assoc]
    congr 1
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
    exact (IsScalarTower.algebraMap_eq K K' M).symm
  rwa [h₂] at h₁

/-- **XIII 2.3 a), with fewer geometric points.** Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y` and
`F` a locally constant constructible sheaf on `U`. If `F` is tame above the maximal points of `S` (`IsTameAboveMaximalPoints`: at *some* geometric
point above each field-valued point over a maximal point), then `F` is tamely ramified along `Y` relative to `S`. `S` is arbitrary. This is
stronger than SGA's statement, which asks for tameness at every geometric point over the maximal points (`tameRamificationAtMaximalPointsStatement`). -/
theorem isTamelyRamifiedSheaf_of_isTameAboveMaximalPoints (hY : IsNormalCrossingsSupport p Y) (hU : (U : Set X) = Yᶜ)
    {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hF : IsLocallyConstantConstructible F)
    (hmax : IsTameAboveMaximalPoints p Y U F) : IsTamelyRamifiedSheaf p Y U F := by
  intro Ω _ _ s
  obtain ⟨V, hVfin, ⟨eV⟩⟩ := hF.exists_etaleYoneda_iso
  have hVet : Etale V.hom := V.prop
  let V' : FEt (U : Scheme.{u}) := MorphismProperty.Over.mk ⊤ V.hom ⟨hVfin, hVet⟩
  have hV : IsTameAboveMaximalPoints p Y U ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V'.hom)) := by
    intro k _ s' hs'
    obtain ⟨K, _, _, φ, hK⟩ := hmax k s' hs'
    exact ⟨K, inferInstance, inferInstance, φ, hK.of_iso eV.symm⟩
  refine IsTamelyRamifiedSheafAt.of_iso eV ?_
  intro y hy K _ _ _ κ hκ
  have hpt := imagePoint_geometricPointAt y
  let η := geometricPointAt (pullback p s) y
  have key (z : ↥(pullback p s)) (hz : η.imagePoint = z)
      (hy : IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) z) (K : Type u) [Field K]
      [Algebra ((pullback p s).presheaf.stalk z) K] [IsFractionRing ((pullback p s).presheaf.stalk z) K]
      (κ : Spec (.of K) ⟶ (U : Scheme.{u}))
      (hκ : κ ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap ((pullback p s).presheaf.stalk z) K)) ≫
        (pullback p s).fromSpecStalk z ≫ pullback.fst p s) :
      ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L)
        (_ : Algebra ((pullback p s).presheaf.stalk z) L)
        (_ : IsScalarTower ((pullback p s).presheaf.stalk z) K L),
        IsTameAlgebra ((pullback p s).presheaf.stalk z) (K := K) L ∧
        ∃ g : Spec (.of L) ⟶ V'.left,
          IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) V'.hom κ := by
    subst hz
    exact exists_isTameAlgebra_at_maximalPoint_of_isTameAbove hU hY V' hV s η hy K κ hκ
  obtain ⟨L, i₁, i₂, i₃, i₄, i₅, hL, hg⟩ := key y hpt hy K κ hκ
  exact ⟨L, i₁, i₂, i₃, i₄, i₅, hL, (nonempty_iso_yoneda_etaleSpec_iff V K L κ).mpr hg⟩

end Main

end SGA.SGA1.ExposeXIII
