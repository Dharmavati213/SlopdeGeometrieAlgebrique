/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.MultiplicativeGroupInertia
import SGA.SGA1.ExposeXIII.RelativeAbhyankarGeneral
import SGA.SGA1.ExposeXIII.TameKummerSplitting
import SGA.SGA1.ExposeXIII.TameWeaklyEtale

/-!
# SGA 1, Exposé XIII, 2.3 a): tameness can be checked over the maximal points of the base

`tameRamificationAtMaximalPointsStatement`: let `Y` be the support of a divisor of `X` with normal
crossings relative to `S`, `U = X - Y` and `F` a locally constant constructible sheaf on `U`. If `F` is
tamely ramified along `Y` at the geometric points of `S` over the maximal points, it is tamely ramified
along `Y` at every geometric point.

Proof (SGA's): `F` is represented by an étale covering `V` of `U`. Let `y` be a maximal point of `Y_s̄` and
`x` its image in `X`. By XIII 5.5 over the strict localization of `X` at `x`, `V` becomes trivial after
adjoining roots of the equations of `Y`, of order prime to the characteristic. So it is tamely ramified
at `y` (`isTameAlgebra_of_hasSections_kummer`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section FieldFibre

/-- The fibre of an étale covering at a field-valued point is the spectrum of an étale algebra. -/
lemma exists_etale_isPullback_fEt {U : Scheme.{u}} (V : FEt U) (K : Type u) [Field K]
    (κ : Spec (.of K) ⟶ U) :
    ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L) (g : Spec (.of L) ⟶ V.left),
      IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) V.hom κ := by
  have : IsFinite V.hom := V.prop.1
  have : Etale V.hom := V.prop.2
  let T := pullback V.hom κ
  let t : T ⟶ Spec (.of K) := pullback.snd V.hom κ
  have : IsAffine T := isAffine_of_isAffineHom t
  let ψ : CommRingCat.of K ⟶ Γ(T, ⊤) := (Scheme.ΓSpecIso (.of K)).inv ≫ t.appTop
  let _ : Algebra K Γ(T, ⊤) := ψ.hom.toAlgebra
  have ht : t = T.isoSpec.hom ≫ Spec.map ψ := eq_isoSpec_hom_comp_specMap (R := .of K) t
  have het : Algebra.Etale K Γ(T, ⊤) := by
    have h₁ : Spec.map ψ = T.isoSpec.inv ≫ t := by rw [ht, Iso.inv_hom_id_assoc]
    have h₂ : Etale (Spec.map ψ) := by
      rw [h₁]
      infer_instance
    exact RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h₂)
  exact ⟨Γ(T, ⊤), inferInstance, inferInstance, het, T.isoSpec.inv ≫ pullback.fst V.hom κ,
    (IsPullback.of_hasPullback V.hom κ).of_iso T.isoSpec (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by rw [Iso.refl_hom, Category.comp_id]; exact ht) (by simp) (by simp)⟩

/-- Sections through every point, for a fibre of a covering over a field extension. -/
lemma hasSections_specMap_tensorProduct {U V : Scheme.{u}} {π : V ⟶ U} {K L : Type u} [Field K]
    [CommRing L] [Algebra K L] {κ : Spec (.of K) ⟶ U} {g : Spec (.of L) ⟶ V}
    (hg : IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) π κ) (M : Type u) [Field M]
    [Algebra K M]
    (h : HasSections (pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ κ))) :
    HasSections (Spec.map (CommRingCat.ofHom (algebraMap M (M ⊗[K] L)))) := by
  have h₁ := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct K M L)).flip.paste_horiz hg
  exact h.of_iso h₁.isoPullback h₁.isoPullback_hom_snd

end FieldFibre

section Kummer

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}

/-- If the inverse image of `V₁` on the Kummer covering `U'₁` extends to `X'₁`, then `V₁` is trivial over
`U'₁`: the ring of `X'₁` is strictly henselian. -/
theorem hasSections_of_exists_fEt_kummer (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ)
    (hn0 : ∀ i, 0 < n i) (V₁ : FEt (complementOpens ξ f : Scheme.{u}))
    (E : FEt (Spec (.of (relativeAbhyankarRing ξ f _ n))))
    (eE : (FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).obj E ≅
      (FEt.pullback (kummerRestrict ξ n)).obj V₁) :
    HasSections (pullback.snd V₁.hom (kummerRestrict ξ n)) := by
  let A := ξ.strictLocalization
  let A' := relativeAbhyankarRing ξ f _ n
  let a (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) : A := toStrictLocalizationTop ξ (f i)
  have ha (i) : a i ∈ maximalIdeal A := toStrictLocalizationTop_mem_maximalIdeal ξ (f i) i.2
  have : IsLocalRing A' := KummerAlgebra.isLocalRing hn0 ha
  have : Algebra.IsIntegral A A' := KummerAlgebra.isIntegral _ hn0
  have : Algebra.FiniteType A A' := inferInstance
  have : Module.Finite A A' := Algebra.IsIntegral.finite
  have : IsStrictlyHenselian A' := IsStrictlyHenselian.of_finite (A := A) A'
  have : ConnectedSpace ↥(Spec (.of A')) := inferInstanceAs (ConnectedSpace (PrimeSpectrum A'))
  have hE : HasSections E.hom := hasSections_of_isCompletelyDecomposed E
    (ExposeX.FEt.exists_iso_sigma_terminal_of_henselianLocalRing A' E)
  have h₁ : HasSections ((FEt.pullback (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι).obj E).hom :=
    hE.of_isPullback (IsPullback.of_hasPullback E.hom _)
  exact h₁.of_iso ((MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso eE.symm)
    (Over.w ((MorphismProperty.Over.forget _ _ _).map eE.inv))

omit [IsSepClosed Ω] [Finite ι] in
/-- A field over `𝒪^{sh}_{X,x̄}` in which the `fᵢ` are nonzero and have `nᵢ`-th roots gives a point of the
Kummer covering `U'₁`. -/
lemma exists_comp_kummerRestrict_eq (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) (M : Type u)
    [Field M] (θ : ξ.strictLocalization →+* M) (α : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → M)
    (hα : ∀ i, α i ^ n i = θ (toStrictLocalizationTop ξ (f i)))
    (b : Spec (.of M) ⟶ (complementOpens ξ f : Scheme.{u}))
    (hb : b ≫ (complementOpens ξ f).ι = Spec.map (CommRingCat.ofHom θ)) :
    ∃ b' : Spec (.of M) ⟶ kummerOpen ξ n, b' ≫ kummerRestrict ξ n = b := by
  let _ : Algebra ξ.strictLocalization M := θ.toAlgebra
  let φ : relativeAbhyankarRing ξ f _ n →ₐ[ξ.strictLocalization] M := KummerAlgebra.lift α hα
  let μ : Spec (.of M) ⟶ Spec (.of (relativeAbhyankarRing ξ f _ n)) :=
    Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hμ : μ ≫ kummerMap ξ n = b ≫ (complementOpens ξ f).ι := by
    rw [hb]
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
    exact RingHom.ext fun x ↦ φ.commutes x
  have sq := isPullback_morphismRestrict (kummerMap ξ n) (complementOpens ξ f)
  exact ⟨sq.lift b μ hμ.symm, sq.lift_fst _ _ _⟩

end Kummer

section Chart

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- A chart of a divisor with normal crossings at a geometric point of its support. -/
lemma IsNormalCrossingsSupport.exists_chart (hY : IsNormalCrossingsSupport p Y) {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] (ξ₀ : Spec (.of Ω) ⟶ X) :
    ∃ (W : Scheme.{u}) (e : W ⟶ X) (_ : Etale e) (ξ : Spec (.of Ω) ⟶ W) (_ : ξ ≫ e = ξ₀) (ι : Type)
      (_ : Finite ι) (f : ι → Γ(W, ⊤)), IsStrictNormalCrossings (e ≫ p) f ∧
        e ⁻¹' Y = ⋃ i, W.zeroLocus {f i} := by
  obtain ⟨α, W, e, he, hcov, hloc⟩ := hY
  have hx : ξ₀ (closedPoint Ω) ∈ ⋃ a, Set.range (e a) := by rw [hcov]; trivial
  obtain ⟨a, w, hw⟩ := Set.mem_iUnion.mp hx
  have := he a
  obtain ⟨ξ, hξ, -⟩ := exists_geometricPoint_lift (e a) ξ₀ w hw
  obtain ⟨ι, hι, f, hf, hYa⟩ := hloc a
  exact ⟨W a, e a, he a, ξ, hξ, ι, hι, f, hf, hYa⟩

/-- **XIII 5.5 at a point of a chart.** Let `V` be an étale covering of `U = X - Y` which is tamely
ramified over the maximal points of `S`. At a geometric point `ξ` of a chart `e : W ⟶ X`, over a point of
`Y`, there are integers `nᵢ > 0` invertible in the strict localization such that `V` becomes trivial over
the Kummer covering `U'₁` of `U₁` obtained by adjoining `nᵢ`-th roots of the equations `fᵢ`. -/
theorem exists_kummer_hasSections_of_chart (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    (V : FEt (U : Scheme.{u}))
    (hV : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      IsMaximalPointOf Set.univ (s (closedPoint Ω)) →
      haveI : Etale V.hom := V.prop.2
      IsTamelyRamifiedSheafAt p Y U ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V.hom)) Ω s)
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
  have ht (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω'] (s : Spec (.of Ω') ⟶ S)
      (hs : IsMaximalPointOf Set.univ (s (closedPoint Ω'))) :
      IsTamelyRamifiedSheafAt (ξ.fromSpecStrictLocalization ≫ e ≫ p)
        (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, W.zeroLocus {f i})
        (complementOpens ξ f) ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) Ω' s := by
    have h₁ := IsTamelyRamifiedSheafAt.of_weaklyEtale p e₁
      (Y' := ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, W.zeroLocus {f i})
      (Set.ext fun z ↦ (hmem z).symm) c hc (Scheme.Etale.mk V.hom) (Scheme.Etale.mk V₁.hom)
      (v := pullback.fst V.hom c) (IsPullback.of_hasPullback V.hom c)
      (fun y hy ↦ normalCrossingsLocalRingStatement p Y hY Ω' s y hy.1 hy.2) (hV Ω' s hs)
    have key (q : Spec ξ.strictLocalization ⟶ S) (hq : q = e₁ ≫ p) :
        IsTamelyRamifiedSheafAt q (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, W.zeroLocus {f i})
          (complementOpens ξ f) ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) Ω' s := by
      subst hq
      exact h₁
    exact key _ (Category.assoc _ _ _).symm
  obtain ⟨n, hn, E, ⟨eE⟩⟩ := relativeAbhyankarOver S (e ≫ p) f hf Ω ξ hξ' V₁ ht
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

/-- **XIII 5.5 at a point of a chart, over fields**: `V` becomes trivial over every field in which the
equations `fᵢ` are nonzero and have `nᵢ`-th roots. -/
theorem exists_hasSections_of_chart (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    (V : FEt (U : Scheme.{u}))
    (hV : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      IsMaximalPointOf Set.univ (s (closedPoint Ω)) →
      haveI : Etale V.hom := V.prop.2
      IsTamelyRamifiedSheafAt p Y U ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V.hom)) Ω s)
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
  obtain ⟨n, hn0, hn, c, hc, h⟩ := exists_kummer_hasSections_of_chart hU hY V hV e hf hYe ξ hξ
  refine ⟨n, hn0, hn, c, hc, fun M _ θ α hα b hb ↦ ?_⟩
  obtain ⟨b', hb'⟩ := exists_comp_kummerRestrict_eq ξ n M θ α hα b hb
  exact h.pullback_snd_of_comp b' (by rw [← Category.assoc, hb'])

end Chart

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

set_option backward.isDefEq.respectTransparency false in
/-- XIII 2.3 a), at a maximal point of a geometric fibre of `Y`, given as the image of a geometric
point `η`. -/
theorem exists_isTameAlgebra_at_maximalPoint (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    (V : FEt (U : Scheme.{u}))
    (hV : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      IsMaximalPointOf Set.univ (s (closedPoint Ω)) →
      haveI : Etale V.hom := V.prop.2
      IsTamelyRamifiedSheafAt p Y U ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V.hom)) Ω s)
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
  obtain ⟨n, hn0, hn, c, hc, hsec⟩ := exists_hasSections_of_chart hU hY V hV e hf hYe ξ hξY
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

/-- **XIII 2.3 a)**: a locally constant constructible sheaf on the complement of a divisor with normal
crossings relative to `S` is tamely ramified as soon as it is tamely ramified at the geometric points
over the maximal points of `S`. `S` is arbitrary. -/
theorem tameRamificationAtMaximalPointsStatement : TameRamificationAtMaximalPointsStatement.{u} := by
  intro X S p Y U hY hU F hF hmax Ω _ _ s
  obtain ⟨V, hVfin, ⟨eV⟩⟩ := hF.exists_etaleYoneda_iso
  have hVet : Etale V.hom := V.prop
  let V' : FEt (U : Scheme.{u}) := MorphismProperty.Over.mk ⊤ V.hom ⟨hVfin, hVet⟩
  have hV (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω'] (s' : Spec (.of Ω') ⟶ S)
      (hs' : IsMaximalPointOf Set.univ (s' (closedPoint Ω'))) :
      IsTamelyRamifiedSheafAt p Y U ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V'.hom)) Ω' s' :=
    (hmax Ω' s' hs').of_iso eV.symm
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
    exact exists_isTameAlgebra_at_maximalPoint hU hY V' hV s η hy K κ hκ
  obtain ⟨L, i₁, i₂, i₃, i₄, i₅, hL, hg⟩ := key y hpt hy K κ hκ
  exact ⟨L, i₁, i₂, i₃, i₄, i₅, hL, (nonempty_iso_yoneda_etaleSpec_iff V K L κ).mpr hg⟩

end Main

end SGA.SGA1.ExposeXIII
