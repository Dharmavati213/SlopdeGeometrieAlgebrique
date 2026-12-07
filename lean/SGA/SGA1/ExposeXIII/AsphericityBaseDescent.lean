/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.AsphericityProperSurjective

/-!
# SGA 1, Exposé XIII, 3.3: local acyclicity after a finite extension of the base

The proof of XIII 3.3 replaces the base `S` by a finite extension, and the scheme `X` by its reduction. This file proves that this is allowed.

* `isUniversallyLocallyAcyclicFor_of_isIntegralHom_base`: let `S₁ ⟶ S` be integral and surjective. If `X ×_S S₁` is universally locally acyclic over `S₁`, then `X`
  is universally locally acyclic over `S`.
* `isUniversallyLocallyAcyclicFor_of_universallyInjective`: let `X₁ ⟶ X` be integral, surjective and universally injective, for instance `X₁` the reduction of `X`.
  If `X₁` is universally locally acyclic over `S`, so is `X`.

Both hold for "locally `0`-acyclic" and for "locally `1`-aspherical" (`isRadicialInvariant_connectedSpace`, `isRadicialInvariant_isOneAspherical`).
SGA says only that the étale sites do not change, and allows étale and radicial extensions.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite PreGaloisCategory
open scoped TensorProduct
open AlgebraicGeometry.Scheme (SectionMap locConstGroup locConstConstantGroup isSheaf_locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (FEt)

section Invariant

/-- A property of schemes which passes from `M₁` to `M`, if `M₁ ⟶ M` is integral, surjective and universally injective. -/
def IsRadicialInvariant (P : ObjectProperty Scheme.{u}) : Prop :=
  ∀ ⦃M₁ M : Scheme.{u}⦄ (c : M₁ ⟶ M) [IsIntegralHom c] [Surjective c] [UniversallyInjective c], P M₁ → P M

lemma isRadicialInvariant_connectedSpace : IsRadicialInvariant (fun Z : Scheme.{u} ↦ ConnectedSpace Z) :=
  fun _ _ c _ _ _ h ↦
    have : ConnectedSpace _ := h
    c.surjective.connectedSpace c.continuous

lemma isRadicialInvariant_isOneAspherical (L : Set ℕ) : IsRadicialInvariant (IsOneAspherical.{u} L) := by
  intro M₁ M c _ _ _ h
  have hconn₁ : ConnectedSpace M₁ := h.1
  have hconn : ConnectedSpace M := isRadicialInvariant_connectedSpace c h.1
  refine isOneAspherical_of_forall_section fun Q _ hQ ↦ ?_
  have hfin : Finite (Aut Q) := hQ.1
  have hQe : Etale Q.hom := Q.prop.2
  have hQf' : IsFinite (fEtObj Q).hom := Q.prop.1
  let MQ : TorsorModel (galoisTorsor Q) := torsorModelOfAction (isTorsorAction_aut Q)
  obtain ⟨P₁, Θ, hΘ⟩ := SectionMap.exists_torsor (isSheaf_locConstGroup M (Aut Q)) (isSheaf_locConstGroup M₁ (Aut Q)) (isInverseImage_lcMap (Aut Q) c)
    (isGroupMap_lcMap (Aut Q) c) (galoisTorsor Q)
  obtain ⟨N⟩ := nonempty_torsorModel P₁
  obtain ⟨d, hd⟩ := exists_isPullback_of_isEquivariant MQ N hΘ
  -- the covering of `M₁` has a section
  obtain ⟨σ⟩ := nonempty_section_of_isOneAspherical (isSheaf_locConstGroup M₁ (Aut Q)) (locConstConstantGroup M₁ (Aut Q)) hQ h P₁
  let s : Scheme.Etale.top M₁ ⟶ N.E := (N.ε _).symm σ
  have hs : s.left ≫ N.E.hom = 𝟙 M₁ := MorphismProperty.Over.w s
  have hd' : d ≫ Q.hom = N.E.hom ≫ c := hd.w
  -- it comes from `M`
  have hsub : ExposeIX.UniversallySubmersive c := inferInstance
  have hfst : pullback.fst (𝟙 M) c = pullback.snd (𝟙 M) c ≫ c := by rw [← pullback.condition, Category.comp_id]
  have hsd : s.left ≫ d ≫ Q.hom = c := by
    rw [hd', ← Category.assoc, hs]
    exact Category.id_comp c
  obtain ⟨t, ⟨ht, -⟩, -⟩ := ExposeIX.existsUnique_hom_of_universallyInjective c (𝟙 M) Q.hom (pullback.snd (𝟙 M) c ≫ s.left ≫ d) (by
    rw [Category.assoc, Category.assoc]
    exact (congrArg (pullback.snd (𝟙 M) c ≫ ·) hsd).trans (hfst.symm.trans (Category.comp_id _).symm))
  exact ⟨t, ht⟩

end Invariant

section StrictlyLocal

/-- The spectrum of a strictly henselian ring is its own strict localization. -/
lemma isIso_fromSpecStrictLocalization_closedPoint {B : CommRingCat.{u}} [IsStrictlyHenselian B] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (α : B ⟶ .of Ω)
    [IsLocalHom α.hom] : IsIso (Spec.map α).fromSpecStrictLocalization := by
  let y := Spec.map α
  obtain ⟨φ, hφ⟩ := Spec.map_surjective y.fromSpecStrictLocalization
  have hφα : φ ≫ y.strictLocalizationToField = α := Spec.map_injective (by
    rw [Spec.map_comp, hφ]
    exact y.toSpecStrictLocalization_fromSpecStrictLocalization)
  have hloc : IsLocalHom φ.hom := by
    have h₁ : IsLocalHom (y.strictLocalizationToField.hom.comp φ.hom) := by
      rw [← CommRingCat.hom_comp, hφα]
      infer_instance
    exact isLocalHom_of_comp φ.hom y.strictLocalizationToField.hom
  let : Algebra B y.strictLocalization := φ.hom.toAlgebra
  have h₂ : Algebra.WeaklyEtale B y.strictLocalization := (weaklyEtale_specMap_iff φ).1 (by rw [hφ]; infer_instance)
  have h₃ : IsLocalHom (algebraMap B y.strictLocalization) := hloc
  have hb : Function.Bijective φ.hom := bijective_algebraMap_of_weaklyEtale_of_isLocalHom B y.strictLocalization h₂
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).2 hb
  rw [← hφ]
  infer_instance

variable {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] [IsNormal S] [IsSepClosed S.functionField] {X : Scheme.{u}} {f : X ⟶ S} {P : ObjectProperty Scheme.{u}}
  [P.IsClosedUnderIsomorphisms] {Xη : Scheme.{u}} {j : Xη ⟶ X} {fη : Xη ⟶ Spec S.functionField}

/-- The generic fibre of the strict localization of `X` at a geometric point has the property `P`. -/
lemma prop_generic_strictLocalization (hf : f.IsLocallyAcyclicFor P) (hj : IsPullback j fη f (S.fromSpecStalk (genericPoint S))) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ X) : P (pullback y.fromSpecStrictLocalization j) := by
  obtain ⟨t, ht⟩ := exists_generic_lift (y ≫ f)
  have hm := mono_fromSpecStrictLocalization (y ≫ f)
  have hgm : Mono (t ≫ (y ≫ f).fromSpecStrictLocalization) := by
    rw [ht]
    infer_instance
  have htm : Mono t := mono_of_mono t (y ≫ f).fromSpecStrictLocalization
  have halg : t.IsAlgebraicPoint := isAlgebraicPoint_of_mono t
  have h₁ : P (pullback (f.strictLocalizationMap y) t) := hf Ω y _ t halg
  have h₂ : IsPullback t (𝟙 _) (y ≫ f).fromSpecStrictLocalization (S.fromSpecStalk (genericPoint S)) := by
    have e₁ : IsPullback t (𝟙 _) (𝟙 _) t := IsPullback.of_vert_isIso ⟨by simp⟩
    have e₂ := e₁.paste_horiz (IsKernelPair.id_of_mono (y ≫ f).fromSpecStrictLocalization)
    rwa [Category.comp_id, ht] at e₂
  have h₃ := (IsPullback.of_hasPullback (f.strictLocalizationMap y) t).paste_vert h₂
  rw [Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization] at h₃
  have h₄ := (IsPullback.of_hasPullback y.fromSpecStrictLocalization j).paste_vert hj
  exact P.prop_of_iso (h₃.isoIsPullback _ _ h₄) h₁

/-- Let `Z` be strictly local and weakly étale over `X`. Then the generic fibre of `Z` has the property `P`. -/
theorem prop_generic_of_weaklyEtale (hf : f.IsLocallyAcyclicFor P) {η : Spec S.functionField ⟶ S} (hη : η = S.fromSpecStalk (genericPoint S)) {Z : Scheme.{u}}
    {B : CommRingCat.{u}} [IsStrictlyHenselian B] (i : Z ≅ Spec B) (w : Z ⟶ X) [WeaklyEtale w] : P (pullback (w ≫ f) η) := by
  subst hη
  let η := S.fromSpecStalk (genericPoint S)
  let Ω := AlgebraicClosure (ResidueField B)
  let α : B ⟶ .of Ω := CommRingCat.ofHom ((algebraMap (ResidueField B) Ω).comp (residue B))
  have hα : IsLocalHom α.hom := inferInstanceAs (IsLocalHom ((algebraMap (ResidueField B) Ω).comp (residue B)))
  have hi := isIso_fromSpecStrictLocalization_closedPoint α
  let y := Spec.map α
  let w' : Spec B ⟶ X := i.inv ≫ w
  have hw' : WeaklyEtale w' := inferInstance
  have hc := w'.isIso_strictLocalizationMap_of_weaklyEtale y
  have hsq : w'.strictLocalizationMap y ≫ (y ≫ w').fromSpecStrictLocalization = y.fromSpecStrictLocalization ≫ w' :=
    Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization _ _
  let c : Z ⟶ Spec (y ≫ w').strictLocalization := i.hom ≫ inv y.fromSpecStrictLocalization ≫ w'.strictLocalizationMap y
  have hcw : c ≫ (y ≫ w').fromSpecStrictLocalization = w := by
    simp only [c, Category.assoc]
    rw [hsq, IsIso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  have hj : IsPullback (pullback.fst f η) (pullback.snd f η) f η := IsPullback.of_hasPullback f η
  have h₁ := prop_generic_strictLocalization hf hj (y ≫ w')
  -- the two fibre products agree
  have e₁ : IsPullback (pullback.fst w (pullback.fst f η)) (pullback.snd w (pullback.fst f η) ≫ pullback.snd f η) (w ≫ f) η :=
    (IsPullback.of_hasPullback w (pullback.fst f η)).paste_vert hj
  have e₂ : IsPullback (pullback.fst w (pullback.fst f η) ≫ c) (pullback.snd w (pullback.fst f η)) (y ≫ w').fromSpecStrictLocalization (pullback.fst f η) := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback w (pullback.fst f η)) (Iso.refl _) (asIso c) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp [hcw]
    · simp
  have h₂ : P (pullback w (pullback.fst f η)) := P.prop_of_iso ((IsPullback.of_hasPullback _ _).isoIsPullback _ _ e₂) h₁
  exact P.prop_of_iso (e₁.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)) h₂

end StrictlyLocal

section Milnor

variable {X S : Scheme.{u}} {f : X ⟶ S} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

/-- Let `O` be a local ring which is integral over the strict localization `O₀` of `S`. Then `X~ ×_{S~} Spec O` is strictly local. -/
theorem exists_iso_spec_of_isIntegral {O : CommRingCat.{u}} [IsLocalRing O] (φ : (x ≫ f).strictLocalization ⟶ O) (hφ : φ.hom.IsIntegral) :
    ∃ (B : CommRingCat.{u}) (_ : IsStrictlyHenselian B), Nonempty (pullback (f.strictLocalizationMap x) (Spec.map φ) ≅ Spec B) := by
  let O₀ := (x ≫ f).strictLocalization
  let C₀ := x.strictLocalization
  let _ : Algebra O₀ C₀ := (strictLocalizationHom f x).hom.toAlgebra
  let _ : Algebra O₀ O := φ.hom.toAlgebra
  have hint : Algebra.IsIntegral O₀ O := ⟨hφ⟩
  have hlocal : IsLocalHom (algebraMap O₀ C₀) := isLocalHom_strictLocalizationHom f x
  have hlocal' : IsLocalHom (algebraMap O₀ O) := by
    rw [isLocalHom_iff_comap_closedPoint]
    refine PrimeSpectrum.ext ?_
    have h₄ : ((maximalIdeal O).comap (algebraMap O₀ O)).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := O₀) (maximalIdeal O)
    exact eq_maximalIdeal h₄
  have hloc : IsLocalRing (C₀ ⊗[O₀] O) := isLocalRing_tensorProduct O₀ C₀ O
  have hsh : IsStrictlyHenselian (C₀ ⊗[O₀] O) := isStrictlyHenselian_of_isIntegral C₀ (C₀ ⊗[O₀] O)
  exact ⟨.of (C₀ ⊗[O₀] O), hsh, ⟨pullback.congrHom (specMap_strictLocalizationHom f x).symm rfl ≪≫ pullbackSpecIso O₀ C₀ O⟩⟩

/-- The map `X~ ×_{S~} S' ⟶ X ×_S S'` is weakly étale. -/
theorem exists_weaklyEtale_strictLocalization {S' : Scheme.{u}} (s' : S' ⟶ Spec (x ≫ f).strictLocalization) {X' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'}
    (h : IsPullback g' f' f (s' ≫ (x ≫ f).fromSpecStrictLocalization)) :
    ∃ w : pullback (f.strictLocalizationMap x) s' ⟶ X', WeaklyEtale w ∧ w ≫ f' = pullback.snd (f.strictLocalizationMap x) s' ∧
      w ≫ g' = pullback.fst (f.strictLocalizationMap x) s' ≫ x.fromSpecStrictLocalization := by
  let ρ := (x ≫ f).fromSpecStrictLocalization
  have hρ : WeaklyEtale ρ := inferInstanceAs (WeaklyEtale (x ≫ f).fromSpecStrictLocalization)
  let X₁ := pullback f ρ
  have hX₁ : IsPullback (pullback.fst f ρ) (pullback.snd f ρ) f ρ := IsPullback.of_hasPullback f ρ
  let l : Spec x.strictLocalization ⟶ X₁ := hX₁.lift x.fromSpecStrictLocalization (f.strictLocalizationMap x)
    (Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization _ _).symm
  have hl₁ : l ≫ pullback.fst f ρ = x.fromSpecStrictLocalization := hX₁.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd f ρ = f.strictLocalizationMap x := hX₁.lift_snd _ _ _
  have hfst : WeaklyEtale (pullback.fst f ρ) := MorphismProperty.pullback_fst f ρ hρ
  have hlw : WeaklyEtale l := by
    have h₁ : WeaklyEtale (l ≫ pullback.fst f ρ) := by
      rw [hl₁]
      infer_instance
    exact WeaklyEtale.of_comp l (pullback.fst f ρ)
  -- the base change to `S'`
  let m : X' ⟶ X₁ := hX₁.lift g' (f' ≫ s') (by rw [h.w, Category.assoc])
  have hm₁ : m ≫ pullback.fst f ρ = g' := hX₁.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd f ρ = f' ≫ s' := hX₁.lift_snd _ _ _
  have hm : IsPullback m f' (pullback.snd f ρ) s' := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f ρ) (h₂₂ := ρ) (v₁₃ := f) ?_ hm₂ hX₁
    rw [hm₁]
    exact h
  let w : pullback (f.strictLocalizationMap x) s' ⟶ X' := hm.lift (pullback.fst _ _ ≫ l) (pullback.snd _ _) (by rw [Category.assoc, hl₂, pullback.condition])
  have hw₁ : w ≫ m = pullback.fst _ _ ≫ l := hm.lift_fst _ _ _
  have hw₂ : w ≫ f' = pullback.snd _ _ := hm.lift_snd _ _ _
  have hw : IsPullback (pullback.fst (f.strictLocalizationMap x) s') w l m := by
    refine IsPullback.of_bot (h₃₁ := s') (v₂₁ := f') (v₂₂ := pullback.snd f ρ) ?_ hw₁.symm hm
    rw [hw₂, hl₂]
    exact IsPullback.of_hasPullback _ _
  refine ⟨w, MorphismProperty.of_isPullback hw hlw, hw₂, ?_⟩
  rw [← hm₁, reassoc_of% hw₁, hl₁]

/-- Let `K₁` be a separably closed field, and `t₁` an algebraic geometric point of the strict localization `S~` with values in `K₁`. There is a normal strictly
henselian domain `O` with fraction field `K₁`, integral over `S~`, such that the fibre of `X~` at `t₁` is the generic fibre of `X~ ×_{S~} Spec O`. -/
theorem exists_normal_model {K₁ : Type u} [Field K₁] [IsSepClosed K₁] (κ : (x ≫ f).strictLocalization ⟶ .of K₁) (ht : (Spec.map κ).IsAlgebraicPoint) :
    ∃ (O : CommRingCat.{u}) (_ : IsDomain O) (_ : IsIntegrallyClosed O) (_ : IsStrictlyHenselian O) (φ : (x ≫ f).strictLocalization ⟶ O) (ψ : O ⟶ .of K₁),
      φ.hom.IsIntegral ∧ (letI := ψ.hom.toAlgebra; IsFractionRing O K₁) ∧ IsNormal (Spec O) ∧ IsSepClosed (Spec O).functionField ∧ φ ≫ ψ = κ ∧
      Nonempty (pullback (f.strictLocalizationMap x) (Spec.map κ) ≅
        pullback (pullback.snd (f.strictLocalizationMap x) (Spec.map φ)) ((Spec O).fromSpecStalk (genericPoint (Spec O)))) := by
  let O₀ := (x ≫ f).strictLocalization
  let _ : Algebra O₀ K₁ := κ.hom.toAlgebra
  obtain ⟨O', _, _, _, _, _, _, htow, hint, hfr⟩ := exists_normal_isIntegral_isFractionRing (O₀ := O₀) (K := K₁)
    (fun z ↦ exists_polynomial_of_isAlgebraicPoint κ ht z)
  let O : CommRingCat.{u} := .of O'
  have hOsh : IsStrictlyHenselian O := ‹IsStrictlyHenselian O'›
  have hOic : IsIntegrallyClosed O := ‹IsIntegrallyClosed O'›
  have hOd : IsDomain O := ‹IsDomain O'›
  let φ : O₀ ⟶ O := CommRingCat.ofHom (algebraMap O₀ O')
  let ψ : O ⟶ .of K₁ := CommRingCat.ofHom (algebraMap O' K₁)
  have hφψ : φ ≫ ψ = κ := CommRingCat.hom_ext (IsScalarTower.algebraMap_eq O₀ O' K₁).symm
  have hψ : letI := ψ.hom.toAlgebra; IsFractionRing O K₁ := by
    have h₄ : ψ.hom.toAlgebra = (inferInstance : Algebra O' K₁) := Algebra.algebra_ext _ _ fun _ ↦ rfl
    rw [h₄]
    exact hfr
  have hnor : IsNormal (Spec O) := isNormal_spec_of_isIntegrallyClosed O'
  obtain ⟨i, hi, hiη⟩ := exists_iso_functionField ψ hψ
  have hfs : IsSepClosed (Spec O).functionField := by
    obtain ⟨θ, hθ⟩ := Spec.map_surjective i
    have hθi : IsIso θ := by
      have : IsIso (Spec.map θ) := by rw [hθ]; exact hi
      exact (ConcreteCategory.isIso_iff_bijective θ).2 (isIso_SpecMap_iff.1 this)
    exact IsSepClosed.of_ringEquiv' (asIso θ).commRingCatIsoToRingEquiv.symm
  refine ⟨O, hOd, hOic, hOsh, φ, ψ, hint.isIntegral, hψ, hnor, hfs, hφψ, ⟨?_⟩⟩
  let s' : Spec O ⟶ Spec O₀ := Spec.map φ
  let z : pullback (f.strictLocalizationMap x) s' ⟶ Spec O := pullback.snd (f.strictLocalizationMap x) s'
  let η := (Spec O).fromSpecStalk (genericPoint (Spec O))
  have hj : IsPullback (pullback.fst z η) (pullback.snd z η) z η := IsPullback.of_hasPullback z η
  have hts : i ≫ η ≫ s' = Spec.map κ := by rw [← Category.assoc, hiη, ← Spec.map_comp, hφψ]
  have hM : IsPullback (pullback.fst z η ≫ pullback.fst (f.strictLocalizationMap x) s') (pullback.snd z η ≫ inv i) (f.strictLocalizationMap x) (Spec.map κ) := by
    have h₄ := hj.paste_horiz (IsPullback.of_hasPullback (f.strictLocalizationMap x) s')
    exact IsPullback.of_iso h₄ (Iso.refl _) (Iso.refl _) (asIso i).symm (Iso.refl _) (by simp) (by simp) (by simp) (by simp [← hts])
  exact (IsPullback.of_hasPullback _ _).isoIsPullback _ _ hM

end Milnor

section Section

/-- Let `O` be a normal domain with algebraically closed fraction field. A surjective integral morphism to `Spec O` has a section. -/
theorem exists_section_of_isIntegralHom_of_isAlgClosed {O : CommRingCat.{u}} [IsDomain O] [IsIntegrallyClosed O] {K : Type u} [Field K] [IsAlgClosed K]
    (ψ : O ⟶ .of K) (hψ : letI := ψ.hom.toAlgebra; IsFractionRing O K) {T : Scheme.{u}} (τ : T ⟶ Spec O) [IsIntegralHom τ] [Surjective τ] :
    ∃ σ : Spec O ⟶ T, σ ≫ τ = 𝟙 _ := by
  let _ : Algebra O K := ψ.hom.toAlgebra
  have hfr : IsFractionRing O K := hψ
  have hinj : Function.Injective ψ.hom := IsFractionRing.injective O K
  -- a point of `T` with values in `K`
  obtain ⟨y, hy⟩ := τ.surjective (Spec.map ψ (closedPoint K))
  obtain ⟨k, hk⟩ : ∃ k : Spec (.of K) ⟶ T, k ≫ τ = Spec.map ψ := by
    obtain ⟨e, he⟩ := exists_comp_fromSpecResidueField_eq (Spec.map ψ) (x := τ y) (((Spec.map ψ).apply_eq_imagePoint (closedPoint K)).symm.trans hy.symm)
    let _ : Algebra ((Spec O).residueField (τ y)) (T.residueField y) := (τ.residueFieldMap y).hom.toAlgebra
    let _ : Algebra ((Spec O).residueField (τ y)) K := e.hom.toAlgebra
    have halg : Algebra.IsAlgebraic ((Spec O).residueField (τ y)) (T.residueField y) :=
      have := ExposeV.isIntegral_residueFieldMap τ y
      inferInstance
    let σ : T.residueField y →ₐ[(Spec O).residueField (τ y)] K := IsAlgClosed.lift
    have hσ : τ.residueFieldMap y ≫ CommRingCat.ofHom σ.toRingHom = e := CommRingCat.hom_ext (RingHom.ext fun c ↦ σ.commutes c)
    exact ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ T.fromSpecResidueField y, by
      rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc, ← Spec.map_comp, hσ, he]⟩
  -- the ring of `T`
  have hT : IsAffine T := isAffine_of_isAffineHom τ
  let B := Γ(T, ⊤)
  obtain ⟨θ, hθ⟩ := Spec.map_surjective (T.isoSpec.inv ≫ τ)
  obtain ⟨β, hβ⟩ := Spec.map_surjective (k ≫ T.isoSpec.hom)
  have hθβ : θ ≫ β = ψ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hθ, hβ, Category.assoc, Iso.hom_inv_id_assoc, hk]
  have hθi : θ.hom.IsIntegral := by
    have h₁ : IsIntegralHom (Spec.map θ) := by rw [hθ]; infer_instance
    exact IsIntegralHom.SpecMap_iff.1 h₁
  obtain ⟨γ, hγ⟩ := exists_ringHom_of_forall_mem_range β.hom ψ.hom hinj fun b ↦ by
    have h₁ : IsIntegral O (β.hom b) := by
      obtain ⟨p, hp, hpb⟩ := hθi b
      refine ⟨p, hp, ?_⟩
      have h₂ : (algebraMap O K) = β.hom.comp θ.hom := by
        rw [← CommRingCat.hom_comp, hθβ]
        rfl
      rw [h₂, ← Polynomial.hom_eval₂, hpb, map_zero]
    obtain ⟨o, ho⟩ := IsIntegrallyClosed.isIntegral_iff.1 h₁
    exact ⟨o, ho⟩
  refine ⟨Spec.map (CommRingCat.ofHom γ) ≫ T.isoSpec.inv, ?_⟩
  rw [Category.assoc, ← hθ, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun o ↦ hinj ?_)
  change ψ.hom (γ (θ.hom o)) = ψ.hom o
  rw [hγ]
  exact congr($hθβ o)

end Section

section Main

variable {P : ObjectProperty Scheme.{u}} [P.IsClosedUnderIsomorphisms] {X S : Scheme.{u}}

/-- Let `S₁ ⟶ S` be integral and surjective. If the base change of `f` to `S₁` is universally locally acyclic for `P`, so is `f`. -/
theorem isUniversallyLocallyAcyclicFor_of_isIntegralHom_base (hP : IsRadicialInvariant P) {f : X ⟶ S} {X₁ S₁ : Scheme.{u}} {f₁ : X₁ ⟶ S₁} {g : S₁ ⟶ S} {g' : X₁ ⟶ X}
    [IsIntegralHom g] [Surjective g] (hsq₁ : IsPullback g' f₁ f g) (h : f₁.IsUniversallyLocallyAcyclicFor P) : f.IsUniversallyLocallyAcyclicFor P := by
  intro T X' a a' f' hsq Ω _ _ x K _ _ t ht
  obtain ⟨κ, rfl⟩ := Spec.map_surjective t
  -- the geometric point with values in an algebraic closure
  let K₁ := AlgebraicClosure K
  let ι : CommRingCat.of K ⟶ .of K₁ := CommRingCat.ofHom (algebraMap K K₁)
  have ht₁ : (Spec.map (κ ≫ ι)).IsAlgebraicPoint := by
    have h₁ : IsIntegralHom (Spec.map ι) := IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
    rw [Spec.map_comp]
    refine isAlgebraicPoint_of_eq ((Spec.map κ).residueFieldEmbedding ≫ ι) ?_ ?_
    · exact RingHom.IsIntegral.trans _ _ ht (algebraMap_isIntegral_iff.2 (inferInstance : Algebra.IsIntegral K K₁))
    · rw [Spec.map_comp, Category.assoc, Scheme.Hom.fromSpecResidueField_eq]
  obtain ⟨O, _, _, _, φ, ψ, hφi, hψ, hnor, hfs, hφψ, ⟨e⟩⟩ := exists_normal_model (f := f') x (κ ≫ ι) ht₁
  -- the lift to `S₁`
  let s' : Spec O ⟶ T := Spec.map φ ≫ (x ≫ f').fromSpecStrictLocalization
  obtain ⟨σ, hσ⟩ := exists_section_of_isIntegralHom_of_isAlgClosed ψ hψ (pullback.snd g (s' ≫ a))
  let b : Spec O ⟶ S₁ := σ ≫ pullback.fst g (s' ≫ a)
  have hb : b ≫ g = s' ≫ a := by rw [Category.assoc, pullback.condition, reassoc_of% hσ]
  let X'' := pullback f' s'
  let f'' : X'' ⟶ Spec O := pullback.snd f' s'
  have hX'' : IsPullback (pullback.fst f' s') f'' f' s' := IsPullback.of_hasPullback f' s'
  have hbig : IsPullback (pullback.fst f' s' ≫ a') f'' f (b ≫ g) := by
    rw [hb]
    exact hX''.paste_horiz hsq
  let l : X'' ⟶ X₁ := hsq₁.lift (pullback.fst f' s' ≫ a') (f'' ≫ b) (hbig.w.trans (Category.assoc _ _ _).symm)
  have hl₁ : l ≫ g' = pullback.fst f' s' ≫ a' := hsq₁.lift_fst _ _ _
  have hl₂ : l ≫ f₁ = f'' ≫ b := hsq₁.lift_snd _ _ _
  have hl : IsPullback l f'' f₁ b := by
    refine IsPullback.of_right (h₁₂ := g') (h₂₂ := g) (v₁₃ := f) ?_ hl₂ hsq₁
    rw [hl₁]
    exact hbig
  have hf'' : f''.IsLocallyAcyclicFor P := h b l f'' hl
  -- the generic fibre
  obtain ⟨B, _, ⟨i⟩⟩ := exists_iso_spec_of_isIntegral (f := f') x φ hφi
  obtain ⟨w, hw, hw₁, -⟩ := exists_weaklyEtale_strictLocalization (f := f') x (Spec.map φ) hX''
  have h₁ : P (pullback (w ≫ f'') ((Spec O).fromSpecStalk (genericPoint (Spec O)))) := prop_generic_of_weaklyEtale hf'' rfl i w
  rw [hw₁] at h₁
  have h₂ : P (pullback (f'.strictLocalizationMap x) (Spec.map (κ ≫ ι))) := P.prop_of_iso e.symm h₁
  -- from the algebraic closure to the separably closed field
  let c : pullback (f'.strictLocalizationMap x) (Spec.map (κ ≫ ι)) ⟶ pullback (f'.strictLocalizationMap x) (Spec.map κ) :=
    pullback.map _ _ _ _ (𝟙 _) (Spec.map ι) (𝟙 _) (by simp) (by rw [Category.comp_id, Spec.map_comp])
  have hc : IsPullback c (pullback.snd _ _) (pullback.snd _ _) (Spec.map ι) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst (f'.strictLocalizationMap x) (Spec.map κ)) (h₂₂ := Spec.map κ) (v₁₃ := f'.strictLocalizationMap x) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    have h₃ : c ≫ pullback.fst _ _ = pullback.fst _ _ := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    rw [h₃, ← Spec.map_comp]
    exact IsPullback.of_hasPullback _ _
  have hι₁ : IsIntegralHom (Spec.map ι) := IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
  have hι₂ : Surjective (Spec.map ι) := ⟨fun p ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have hι₃ : UniversallyInjective (Spec.map ι) := by
    have hpi : IsPurelyInseparable K K₁ := inferInstance
    exact ExposeIX.universallyInjective_specMap_of_isPurelyInseparable K K₁
  have hc₁ : IsIntegralHom c := MorphismProperty.of_isPullback hc.flip hι₁
  have hc₂ : Surjective c := MorphismProperty.of_isPullback hc.flip hι₂
  have hc₃ : UniversallyInjective c := MorphismProperty.of_isPullback hc.flip hι₃
  exact hP c h₂

/-- Let `h : X₁ ⟶ X` be integral, surjective and universally injective, for instance the reduction of `X`. If `X₁` is universally locally acyclic for `P` over `S`, so is
`X`. -/
theorem isUniversallyLocallyAcyclicFor_of_universallyInjective (hP : IsRadicialInvariant P) {f : X ⟶ S} {X₁ : Scheme.{u}} (h : X₁ ⟶ X) [IsIntegralHom h] [Surjective h]
    [UniversallyInjective h] (hf : (h ≫ f).IsUniversallyLocallyAcyclicFor P) : f.IsUniversallyLocallyAcyclicFor P := by
  intro T X' a a' f' hsq Ω _ _ x K _ _ t ht
  obtain ⟨κ, rfl⟩ := Spec.map_surjective t
  obtain ⟨O, _, _, _, φ, ψ, hφi, hψ, hnor, hfs, hφψ, ⟨e⟩⟩ := exists_normal_model (f := f') x κ ht
  refine P.prop_of_iso e.symm ?_
  let s' : Spec O ⟶ T := Spec.map φ ≫ (x ≫ f').fromSpecStrictLocalization
  let X'' := pullback f' s'
  let f'' : X'' ⟶ Spec O := pullback.snd f' s'
  have hX'' : IsPullback (pullback.fst f' s') f'' f' s' := IsPullback.of_hasPullback f' s'
  -- the base change of `X₁`
  let l : X'' ⟶ X := pullback.fst f' s' ≫ a'
  let X₁'' := pullback h l
  let h'' : X₁'' ⟶ X'' := pullback.snd h l
  have h₁'' : IsPullback (pullback.fst h l) (h'' ≫ f'') (h ≫ f) (s' ≫ a) := (IsPullback.of_hasPullback h l).paste_vert (hX''.paste_horiz hsq)
  have hf'' : (h'' ≫ f'').IsLocallyAcyclicFor P := hf _ _ _ h₁''
  -- the strictly local schemes
  obtain ⟨B, _, ⟨i⟩⟩ := exists_iso_spec_of_isIntegral (f := f') x φ hφi
  obtain ⟨w, hw, hw₁, -⟩ := exists_weaklyEtale_strictLocalization (f := f') x (Spec.map φ) hX''
  let Z := pullback (f'.strictLocalizationMap x) (Spec.map φ)
  let Z₁ := pullback h'' w
  let w₁ : Z₁ ⟶ X₁'' := pullback.fst h'' w
  have hw₁' : WeaklyEtale w₁ := MorphismProperty.pullback_fst h'' w hw
  let r : Z₁ ⟶ Z := pullback.snd h'' w
  have hh'' : UniversallyInjective h'' := MorphismProperty.pullback_snd h l ‹_›
  have hr : UniversallyInjective r := MorphismProperty.pullback_snd h'' w hh''
  obtain ⟨B₁, _, ⟨i₁⟩⟩ : ∃ (B₁ : CommRingCat.{u}) (_ : IsStrictlyHenselian B₁), Nonempty (Z₁ ≅ Spec B₁) := by
    have haff : IsAffineHom (r ≫ i.hom) := inferInstance
    have hZ₁ : IsAffine Z₁ := isAffine_of_isAffineHom (r ≫ i.hom)
    obtain ⟨θ, hθ⟩ := Spec.map_surjective (Z₁.isoSpec.inv ≫ r ≫ i.hom)
    have hi₁ : IsIntegralHom (Spec.map θ) := by rw [hθ]; infer_instance
    have hs₁ : Surjective (Spec.map θ) := by rw [hθ]; infer_instance
    have hj₁ : UniversallyInjective (Spec.map θ) := by
      rw [hθ]
      exact MorphismProperty.comp_mem _ _ _ inferInstance (MorphismProperty.comp_mem _ _ _ hr inferInstance)
    have hθi : θ.hom.IsIntegral := IsIntegralHom.SpecMap_iff.1 hi₁
    let _ : Algebra B Γ(Z₁, ⊤) := θ.hom.toAlgebra
    have hint : Algebra.IsIntegral B Γ(Z₁, ⊤) := ⟨hθi⟩
    have hloc : IsLocalRing Γ(Z₁, ⊤) := by
      obtain ⟨p, hp⟩ := hs₁.surj (closedPoint B)
      have hmax (M : MaximalSpectrum Γ(Z₁, ⊤)) : (⟨M.asIdeal, M.isMaximal.isPrime⟩ : PrimeSpectrum Γ(Z₁, ⊤)) = p := by
        have hM := M.isMaximal
        have h₃ : (M.asIdeal.comap (algebraMap B Γ(Z₁, ⊤))).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := B) M.asIdeal
        refine (Spec.map θ).injective ?_
        rw [hp]
        exact PrimeSpectrum.ext (eq_maximalIdeal h₃)
      refine IsLocalRing.of_unique_max_ideal ?_
      have hnt : Nontrivial Γ(Z₁, ⊤) := p.nontrivial
      obtain ⟨M, hM⟩ := Ideal.exists_maximal Γ(Z₁, ⊤)
      refine ⟨M, hM, fun M' hM' ↦ ?_⟩
      exact congrArg PrimeSpectrum.asIdeal ((hmax ⟨M', hM'⟩).trans (hmax ⟨M, hM⟩).symm)
    exact ⟨Γ(Z₁, ⊤), isStrictlyHenselian_of_isIntegral B Γ(Z₁, ⊤), ⟨Z₁.isoSpec⟩⟩
  have h₁ : P (pullback (w₁ ≫ h'' ≫ f'') ((Spec O).fromSpecStalk (genericPoint (Spec O)))) := prop_generic_of_weaklyEtale hf'' rfl i₁ w₁
  -- the map between the generic fibres
  let η := (Spec O).fromSpecStalk (genericPoint (Spec O))
  have hz : w₁ ≫ h'' ≫ f'' = r ≫ pullback.snd (f'.strictLocalizationMap x) (Spec.map φ) := by
    rw [← hw₁, ← Category.assoc, pullback.condition, Category.assoc]
  rw [hz] at h₁
  let z := pullback.snd (f'.strictLocalizationMap x) (Spec.map φ)
  let c : pullback (r ≫ z) η ⟶ pullback z η := pullback.map _ _ _ _ r (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hc : IsPullback (pullback.fst (r ≫ z) η) c r (pullback.fst z η) := by
    refine IsPullback.of_bot (h₃₁ := η) (v₂₁ := pullback.snd z η) (v₂₂ := z) ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback z η)
    have h₃ : c ≫ pullback.snd z η = pullback.snd (r ≫ z) η := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    rw [h₃]
    exact IsPullback.of_hasPullback (r ≫ z) η
  have hc₁ : IsIntegralHom c := MorphismProperty.of_isPullback hc inferInstance
  have hc₂ : Surjective c := MorphismProperty.of_isPullback hc inferInstance
  have hc₃ : UniversallyInjective c := MorphismProperty.of_isPullback hc hr
  exact hP c h₁

end Main

end SGA.SGA1.ExposeXIII
