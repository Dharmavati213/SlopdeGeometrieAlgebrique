/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameMaximalPoints

/-!
# SGA 1, Exposé XIII, 5.6: the tame coverings of a strictly local scheme minus a divisor

Let `D = Σ div fᵢ` have strictly normal crossings relative to `S`, `x̄` a geometric point of `X` over a
point `x` of `Supp D`, `X̄` the strict localization and `Ū = X̄ - Ȳ`. XIII 5.6 says that the limit `Ũ` of
the Kummer coverings `Ū[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` (`nᵢ` prime to the characteristic of `κ(x)`) is a tamely ramified
universal covering of `Ū`. The Kummer coverings are connected (`connectedSpace_kummer_complement`).

* `isTamelyRamifiedCovering_iff_exists_kummer`: an étale covering of `Ū` is tamely ramified relative to `S`
  if and only if it becomes trivial over some Kummer covering.

Not done: the computation of the group `π₁^tame(Ū)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

variable {X S : Scheme.{u}} {p : X ⟶ S}

/-- The local rings of a geometric fibre of `X' ⟶ X ⟶ S`, with `X' ⟶ X` weakly étale, at the maximal
points of the inverse image of `Y` are discrete valuation rings if this is so for `X`. -/
lemma exists_isDiscreteValuationRing_of_weaklyEtale {X' : Scheme.{u}} (e : X' ⟶ X) [WeaklyEtale e]
    {Y : Set X} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {s : Spec (.of Ω) ⟶ S}
    (hdvr : ∀ y : ↥(pullback p s), IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
      ∃ _ : IsDomain ((pullback p s).presheaf.stalk y),
        IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    (y' : ↥(pullback (e ≫ p) s)) (hy' : IsMaximalPointOf ((pullback.fst (e ≫ p) s) ⁻¹' (e ⁻¹' Y)) y') :
    ∃ _ : IsDomain ((pullback (e ≫ p) s).presheaf.stalk y'),
      IsDiscreteValuationRing ((pullback (e ≫ p) s).presheaf.stalk y') := by
  let Z := pullback p s
  let Z' := pullback (e ≫ p) s
  let π : Z ⟶ X := pullback.fst p s
  let π' : Z' ⟶ X' := pullback.fst (e ≫ p) s
  let m : Z' ⟶ Z := pullback.lift (π' ≫ e) (pullback.snd _ _) (by
    rw [Category.assoc]
    exact pullback.condition)
  have hm₁ : m ≫ π = π' ≫ e := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd p s = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hsq : IsPullback m π' π e := by
    refine IsPullback.of_right (h₁₂ := pullback.snd p s) (h₂₂ := p) (v₁₃ := s) ?_ hm₁
      (IsPullback.of_hasPullback p s).flip
    rw [hm₂]
    exact (IsPullback.of_hasPullback (e ≫ p) s).flip
  have hmw : WeaklyEtale m := MorphismProperty.of_isPullback (P := @WeaklyEtale) hsq.flip inferInstance
  have hmem (z' : Z') : m z' ∈ π ⁻¹' Y ↔ z' ∈ π' ⁻¹' (e ⁻¹' Y) := by
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, hm₁]
    rfl
  have hy : IsMaximalPointOf (π ⁻¹' Y) (m y') := by
    refine ⟨(hmem y').mpr hy'.1, fun z hz hzy ↦ ?_⟩
    obtain ⟨z', hz', rfl⟩ := Flat.generalizingMap m hzy
    rw [hy'.2 z' ((hmem z').mp hz) hz']
  obtain ⟨hdom, hD⟩ := hdvr (m y') hy
  let _ : Algebra (Z.presheaf.stalk (m y')) (Z'.presheaf.stalk y') := (m.stalkMap y').hom.toAlgebra
  have hloc : IsLocalHom (algebraMap (Z.presheaf.stalk (m y')) (Z'.presheaf.stalk y')) :=
    inferInstanceAs (IsLocalHom (m.stalkMap y').hom)
  have hwe : Algebra.WeaklyEtale (Z.presheaf.stalk (m y')) (Z'.presheaf.stalk y') :=
    (weaklyEtale_specMap_iff (m.stalkMap y')).mp (weaklyEtale_SpecMap_stalkMap m y')
  obtain ⟨hdom', hD', -⟩ := Algebra.WeaklyEtale.exists_isDiscreteValuationRing
    (C := Z.presheaf.stalk (m y')) (D := Z'.presheaf.stalk y')
  exact ⟨hdom', hD'⟩

set_option backward.isDefEq.respectTransparency false in
/-- **A criterion for tameness at a point.** Let `T = Spec A` over `S`, `U₁ ⊆ T` open, `V₁` an étale
covering of `U₁`, `aᵢ ∈ A` without zeros on `U₁` and `nᵢ` invertible in `A`, such that `V₁` becomes trivial
over every field over `U₁` in which the `aᵢ` have `nᵢ`-th roots. Then `V₁` is tamely ramified at every point
of a geometric fibre of `T ⟶ S` whose local ring is a discrete valuation ring. -/
theorem exists_isTameAlgebra_of_hasSections_kummer {A : CommRingCat.{u}} {q : Spec A ⟶ S}
    {U₁ : (Spec A).Opens} (V₁ : FEt (U₁ : Scheme.{u})) {I : Type} [Fintype I] (a : I → A)
    (hU : ∀ i, ∀ z ∈ U₁, a i ∉ z.asIdeal) (n : I → ℕ) (hn : ∀ i, IsUnit (n i : A))
    (h : ∀ (M : Type u) [Field M] (θ : A →+* M) (α : I → M), (∀ i, α i ^ n i = θ (a i)) →
      ∀ b : Spec (.of M) ⟶ (U₁ : Scheme.{u}), b ≫ U₁.ι = Spec.map (CommRingCat.ofHom θ) →
      HasSections (pullback.snd V₁.hom b))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
    (η : Spec (.of Ω') ⟶ pullback q s)
    (hdvr : ∃ _ : IsDomain ((pullback q s).presheaf.stalk η.imagePoint),
      IsDiscreteValuationRing ((pullback q s).presheaf.stalk η.imagePoint))
    (K : Type u) [Field K] [Algebra ((pullback q s).presheaf.stalk η.imagePoint) K]
    [IsFractionRing ((pullback q s).presheaf.stalk η.imagePoint) K] (κ : Spec (.of K) ⟶ (U₁ : Scheme.{u}))
    (hκ : κ ≫ U₁.ι =
      Spec.map (CommRingCat.ofHom (algebraMap ((pullback q s).presheaf.stalk η.imagePoint) K)) ≫
        (pullback q s).fromSpecStalk η.imagePoint ≫ pullback.fst q s) :
    ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L)
      (_ : Algebra ((pullback q s).presheaf.stalk η.imagePoint) L)
      (_ : IsScalarTower ((pullback q s).presheaf.stalk η.imagePoint) K L),
      IsTameAlgebra ((pullback q s).presheaf.stalk η.imagePoint) (K := K) L ∧
      ∃ g : Spec (.of L) ⟶ V₁.left,
        IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) V₁.hom κ := by
  classical
  obtain ⟨L, _, _, _, g, hg⟩ := exists_etale_isPullback_fEt V₁ K κ
  let Z := pullback q s
  let D := Z.presheaf.stalk η.imagePoint
  let _ : Algebra D L := ((algebraMap K L).comp (algebraMap D K)).toAlgebra
  have hst : IsScalarTower D K L := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hst, ?_, g, hg⟩
  obtain ⟨hdom, hdvr⟩ := hdvr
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
  -- `A → D'`
  let θ₀ : A ⟶ D' := Spec.preimage (η.fromSpecStrictLocalization ≫ pullback.fst q s)
  have hθ₀ : Spec.map θ₀ = η.fromSpecStrictLocalization ≫ pullback.fst q s := Spec.map_preimage _
  let θ : A →+* K' := (algebraMap D' K').comp θ₀.hom
  have hθ : Spec.map (CommRingCat.ofHom θ) = (a' ≫ κ) ≫ U₁.ι := by
    have h₁ : Spec.map (CommRingCat.ofHom θ) = k' ≫ Spec.map θ₀ :=
      Spec.map_comp θ₀ (CommRingCat.ofHom (algebraMap D' K'))
    calc Spec.map (CommRingCat.ofHom θ) = (k' ≫ η.fromSpecStrictLocalization) ≫ pullback.fst q s := by
          rw [h₁, hθ₀, Category.assoc]
      _ = a' ≫ κ ≫ U₁.ι := by rw [hk', hκ, Category.assoc, Category.assoc]
      _ = (a' ≫ κ) ≫ U₁.ι := (Category.assoc _ _ _).symm
  have hne (i : I) : θ (a i) ≠ 0 := by
    intro h0
    have h₁ := hU i ((a' ≫ κ) (closedPoint K')).1 ((a' ≫ κ) (closedPoint K')).2
    refine h₁ ?_
    have h₂ : Spec.map (CommRingCat.ofHom θ) (closedPoint K') = ((a' ≫ κ) (closedPoint K')).1 :=
      congr($hθ (closedPoint K'))
    rw [← h₂]
    change θ (a i) ∈ maximalIdeal K'
    rw [h0]
    exact zero_mem _
  let ω : CommRingCat.of Ω ⟶ CommRingCat.of K' :=
    Spec.preimage (k' ≫ η.fromSpecStrictLocalization ≫ pullback.snd q s)
  let _ : Algebra Ω K' := ω.hom.toAlgebra
  have hnD' (i : I) : IsUnit (n i : D') := by
    have h₁ := (hn i).map θ₀.hom
    rwa [map_natCast] at h₁
  refine isTameAlgebra_of_hasSections_kummer (D' := D') (K' := K') (Ω := Ω)
    (fun i ↦ θ (a i)) hne n hnD' fun M _ _ _ _ α hα ↦ ?_
  let bM : Spec (.of M) ⟶ Spec (.of K') := Spec.map (CommRingCat.ofHom (algebraMap K' M))
  have h₁ := h M ((algebraMap K' M).comp θ) α hα (bM ≫ a' ≫ κ) (by
    rw [Category.assoc, ← hθ]
    exact (Spec.map_comp _ _).symm)
  refine hasSections_specMap_tensorProduct hg M ?_
  have h₂ : bM ≫ a' ≫ κ = Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ κ := by
    rw [← Category.assoc]
    congr 1
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
    exact (IsScalarTower.algebraMap_eq K K' M).symm
  rwa [h₂] at h₁

section Main

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι]
  {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hξ in
/-- **XIII 5.6, the tame coverings of `Ū`.** An étale covering `V₁` of `Ū` is tamely ramified relative to
`S` (XIII 2.1.1) if and only if there are `nᵢ > 0`, invertible in `𝒪^{sh}_{X,x̄}`, such that `V₁` has a
section through every point over the Kummer covering `Ū[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`; as this covering is connected
(`connectedSpace_kummer_complement`), this means that `V₁` is trivial over it. SGA says that the limit `Ũ`
of these coverings is a tamely ramified universal covering, and computes its group; the group is not
computed here. -/
theorem isTamelyRamifiedCovering_iff_exists_kummer (V₁ : FEt (complementOpens ξ f : Scheme.{u})) :
    haveI : Etale V₁.hom := V₁.prop.2
    IsTamelyRamifiedCovering (ξ.fromSpecStrictLocalization ≫ p)
        (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens ξ f)
        (Scheme.Etale.mk V₁.hom) ↔
      ∃ n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ, (∀ i, 0 < n i) ∧
        (∀ i, IsUnit (n i : ξ.strictLocalization)) ∧
        HasSections (pullback.snd V₁.hom (kummerRestrict ξ n)) := by
  classical
  have hVet : Etale V₁.hom := V₁.prop.2
  let Y : Set X := ⋃ i, X.zeroLocus {f i}
  have hY : IsNormalCrossingsSupport p Y :=
    ⟨PUnit, fun _ ↦ X, fun _ ↦ 𝟙 X, fun _ ↦ inferInstance,
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨PUnit.unit, x, rfl⟩, fun _ ↦
      ⟨ι, inferInstance, f, by rwa [Category.id_comp], by simp [Y]⟩⟩
  constructor
  · intro h
    obtain ⟨n, hn, E, ⟨eE⟩⟩ := relativeAbhyankarOver S p f hf Ω ξ hξ V₁ fun Ω' _ _ s _ ↦ h Ω' s
    have hn0 (i) : 0 < n i := Nat.pos_of_ne_zero fun h ↦ hn i (h ▸ dvd_zero _)
    refine ⟨n, hn0, fun i ↦ ?_, hasSections_of_exists_fEt_kummer ξ n hn0 V₁ E eE⟩
    by_contra hcon
    have h₁ : (n i : ξ.strictLocalization) ∈ maximalIdeal ξ.strictLocalization := hcon
    rw [← residue_eq_zero_iff, map_natCast, ringChar.spec] at h₁
    let φ : X.residueField ξ.imagePoint →+* ResidueField ξ.strictLocalization :=
      IsLocalRing.ResidueField.map (algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization)
    rw [ringChar_eq_of_ringHom φ] at h₁
    exact hn i h₁
  · rintro ⟨n, hn0, hn, hsec⟩ Ω' _ _ s y hy K _ _ _ κ hκ
    let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
    have hdvr := exists_isDiscreteValuationRing_of_weaklyEtale (p := p) ξ.fromSpecStrictLocalization
      (fun y hy ↦ normalCrossingsLocalRingStatement p Y hY Ω' s y hy.1 hy.2) y hy
    have hU (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) (z : Spec ξ.strictLocalization)
        (hz : z ∈ complementOpens ξ f) : toStrictLocalizationTop ξ (f i) ∉ z.asIdeal := by
      intro hcon
      have hopen : complementOpens ξ f = PrimeSpectrum.basicOpen
          (∏ i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}, toStrictLocalizationTop ξ (f i)) :=
        fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f
      rw [hopen] at hz
      exact hz (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem
        (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
        (Finset.mem_univ i)) hcon)
    have key (z : ↥(pullback (ξ.fromSpecStrictLocalization ≫ p) s)) (η : Spec (.of (AlgebraicClosure
        ((pullback (ξ.fromSpecStrictLocalization ≫ p) s).residueField z))) ⟶
          pullback (ξ.fromSpecStrictLocalization ≫ p) s) (w) (hw : η.imagePoint = w)
        (hdvr : ∃ _ : IsDomain ((pullback (ξ.fromSpecStrictLocalization ≫ p) s).presheaf.stalk w),
          IsDiscreteValuationRing ((pullback (ξ.fromSpecStrictLocalization ≫ p) s).presheaf.stalk w))
        (K : Type u) [Field K]
        [Algebra ((pullback (ξ.fromSpecStrictLocalization ≫ p) s).presheaf.stalk w) K]
        [IsFractionRing ((pullback (ξ.fromSpecStrictLocalization ≫ p) s).presheaf.stalk w) K]
        (κ : Spec (.of K) ⟶ (complementOpens ξ f : Scheme.{u}))
        (hκ : κ ≫ (complementOpens ξ f).ι = Spec.map (CommRingCat.ofHom (algebraMap
          ((pullback (ξ.fromSpecStrictLocalization ≫ p) s).presheaf.stalk w) K)) ≫
          (pullback (ξ.fromSpecStrictLocalization ≫ p) s).fromSpecStalk w ≫
            pullback.fst (ξ.fromSpecStrictLocalization ≫ p) s) :
        ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L)
          (_ : Algebra ((pullback (ξ.fromSpecStrictLocalization ≫ p) s).presheaf.stalk w) L)
          (_ : IsScalarTower ((pullback (ξ.fromSpecStrictLocalization ≫ p) s).presheaf.stalk w) K L),
          IsTameAlgebra ((pullback (ξ.fromSpecStrictLocalization ≫ p) s).presheaf.stalk w) (K := K) L ∧
          ∃ g : Spec (.of L) ⟶ V₁.left,
            IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) V₁.hom κ := by
      subst hw
      refine exists_isTameAlgebra_of_hasSections_kummer (A := ξ.strictLocalization)
        (q := ξ.fromSpecStrictLocalization ≫ p) V₁
        (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i)) hU n hn
        (fun M _ θ α hα b hb ↦ ?_) s η hdvr K κ hκ
      obtain ⟨b', hb'⟩ := exists_comp_kummerRestrict_eq ξ n M θ α hα b hb
      exact hsec.pullback_snd_of_comp b' hb'
    obtain ⟨L, i₁, i₂, i₃, i₄, i₅, hL, hg⟩ := key y (geometricPointAt _ y) y
      (imagePoint_geometricPointAt y) hdvr K κ hκ
    exact ⟨L, i₁, i₂, i₃, i₄, i₅, hL,
      (nonempty_iso_yoneda_etaleSpec_iff (Scheme.Etale.mk V₁.hom) K L κ).mpr hg⟩

end Main

end SGA.SGA1.ExposeXIII
