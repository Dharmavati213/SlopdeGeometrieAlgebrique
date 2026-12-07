/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import SGA.Foundations.Limits.GeometricFiberCard
import SGA.Foundations.NormalizationFinite
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite

/-!
# The normalization in an étale scheme is finite

Let `X` be an integral scheme, locally of finite type over a perfect field, and `V ⟶ X` an étale map from an integral scheme. The normalization of `X` in `V` is finite
over `X`: `isFinite_fromNormalization_of_etale`. Over an affine open part of `X`, the ring of the normalization is contained in the integral closure in the function
field of `V`. This field is finite over the function field of `X`, so E. Noether's theorem applies.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X V : Scheme.{u}} [IsIntegral X] [IsIntegral V] (τ : V ⟶ X) [Etale τ]

/-- An étale map of integral schemes sends the generic point to the generic point. -/
lemma Scheme.Hom.apply_genericPoint_of_etale : τ (genericPoint V) = genericPoint X := by
  have ho : IsOpen (Set.range τ) := τ.isOpenMap.isOpen_range
  obtain ⟨v, hv⟩ : genericPoint X ∈ Set.range τ :=
    ((genericPoint_spec X).mem_open_set_iff ho).2 (by
      rw [Set.univ_inter]
      exact ⟨_, genericPoint V, rfl⟩)
  have h₁ : τ (genericPoint V) ⤳ genericPoint X := hv ▸ ((genericPoint_spec V).specializes (Set.mem_univ v)).map τ.continuous
  exact (h₁.antisymm ((genericPoint_spec X).specializes (Set.mem_univ _))).eq

/-- The map of function fields. -/
noncomputable def Scheme.Hom.functionFieldMapOfEtale : X.functionField ⟶ V.functionField :=
  X.presheaf.stalkSpecializes (specializes_of_eq τ.apply_genericPoint_of_etale) ≫ τ.stalkMap (genericPoint V)

omit [IsIntegral X] in
lemma finite_stalkMap_genericPoint : (τ.stalkMap (genericPoint V)).hom.Finite := by
  have hq : LocallyQuasiFinite τ := (locallyQuasiFinite_of_etale τ).2
  have h₁ : (X.residue (τ (genericPoint V)) ≫ τ.residueFieldMap (genericPoint V)).hom.Finite := by
    rw [CommRingCat.hom_comp]
    exact (τ.finite_residueFieldMap (genericPoint V)).comp (RingHom.Finite.of_surjective _ (X.residue_surjective _))
  rw [Scheme.residue_residueFieldMap, CommRingCat.hom_comp] at h₁
  let r : V.functionField →+* V.residueField (genericPoint V) := (V.residue (genericPoint V)).hom
  let e : V.functionField ≃+* V.residueField (genericPoint V) := RingEquiv.ofBijective r ⟨r.injective, V.residue_surjective _⟩
  have h₂ : (τ.stalkMap (genericPoint V)).hom = (e.symm : V.residueField (genericPoint V) →+* V.functionField).comp (r.comp (τ.stalkMap (genericPoint V)).hom) :=
    RingHom.ext fun x ↦ (e.symm_apply_apply _).symm
  rw [h₂]
  exact (RingHom.Finite.of_surjective _ e.symm.surjective).comp h₁

lemma finite_functionFieldMapOfEtale : τ.functionFieldMapOfEtale.hom.Finite := by
  have hiso {x y : X} (h : x = y) : IsIso (X.presheaf.stalkSpecializes (specializes_of_eq h)) := by
    subst h
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    infer_instance
  have := hiso τ.apply_genericPoint_of_etale
  rw [Scheme.Hom.functionFieldMapOfEtale, CommRingCat.hom_comp]
  exact (finite_stalkMap_genericPoint τ).comp (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
    (X.presheaf.stalkSpecializes (specializes_of_eq τ.apply_genericPoint_of_etale))).2)

/-- E. Noether's theorem on an affine open part. -/
lemma finite_integralClosure_app {k : Type u} [Field k] [PerfectField k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] : letI := (τ.app U).hom.toAlgebra
    Module.Finite Γ(X, U) (integralClosure Γ(X, U) Γ(V, τ ⁻¹ᵁ U)) := by
  let _ := (τ.app U).hom.toAlgebra
  have hη : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 (by simpa using ‹Nonempty U›)
  have hξ : genericPoint V ∈ τ ⁻¹ᵁ U := by
    change τ (genericPoint V) ∈ U
    rwa [τ.apply_genericPoint_of_etale]
  -- the two function fields
  let _ : Algebra X.functionField V.functionField := τ.functionFieldMapOfEtale.hom.toAlgebra
  let _ : Algebra Γ(X, U) V.functionField := (X.presheaf.germ U _ hη ≫ τ.functionFieldMapOfEtale).hom.toAlgebra
  have : IsScalarTower Γ(X, U) X.functionField V.functionField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional X.functionField V.functionField := finite_functionFieldMapOfEtale τ
  have : IsFractionRing Γ(X, U) X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  let ψ : CommRingCat.of k ⟶ Γ(X, U) := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top
  have hft : ψ.hom.FiniteType :=
    (RingHom.finiteType_respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of k)).inv _).mpr (f.finiteType_appLE (isAffineOpen_top _) hU le_top)
  let _ := ψ.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := hft
  have : IsDomain Γ(X, U) := inferInstance
  have hfin : Module.Finite Γ(X, U) (integralClosure Γ(X, U) V.functionField) :=
    Algebra.FiniteType.finite_integralClosure k Γ(X, U) X.functionField V.functionField
  have : IsNoetherianRing Γ(X, U) := Algebra.FiniteType.isNoetherianRing k Γ(X, U)
  -- the sections over the part of `V` are contained in the function field
  have hc : τ.app U ≫ V.presheaf.germ (τ ⁻¹ᵁ U) _ hξ = X.presheaf.germ U _ hη ≫ τ.functionFieldMapOfEtale := by
    rw [Scheme.Hom.functionFieldMapOfEtale, TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  let φ : Γ(V, τ ⁻¹ᵁ U) →ₐ[Γ(X, U)] V.functionField :=
    { (V.presheaf.germ (τ ⁻¹ᵁ U) _ hξ).hom with
      commutes' := fun a ↦ congr($hc a) }
  have hφ : Function.Injective φ := germ_injective_of_isIntegral V (genericPoint V) hξ
  exact Module.Finite.of_injective φ.mapIntegralClosure.toLinearMap fun x y h ↦ Subtype.ext (hφ (congrArg Subtype.val h))

set_option backward.isDefEq.respectTransparency false in
/-- **E. Noether**: let `X` be an integral scheme, locally of finite type over a perfect field, and `τ : V ⟶ X` an étale map from an integral scheme. The normalization of
`X` in `V` is finite over `X`. -/
theorem isFinite_fromNormalization_of_etale {k : Type u} [Field k] [PerfectField k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact τ]
    [QuasiSeparated τ] : IsFinite τ.fromNormalization := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) _ (iSup_affineOpens_eq_top _)]
  intro U
  let e := IsOpenImmersion.isoOfRangeEq (τ.fromNormalization ⁻¹ᵁ U).ι (τ.normalizationOpenCover.f U) (by simpa using congr($(τ.fromNormalization_preimage U).1))
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite e.inv, ← MorphismProperty.cancel_right_of_respectsIso @IsFinite _ U.2.isoSpec.hom]
  have : (τ.normalizationDiagramMap.app (.op U)).hom.Finite := by
    let := (τ.app U).hom.toAlgebra
    change (algebraMap Γ(X, U) (integralClosure Γ(X, U) Γ(V, τ ⁻¹ᵁ U))).Finite
    rw [RingHom.finite_algebraMap]
    by_cases hU : (U : Set X).Nonempty
    · have : Nonempty U.1 := hU.to_subtype
      exact finite_integralClosure_app τ f U.2
    · have hU' : U.1 = ⊥ := TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.1 hU)
      have : Subsingleton Γ(V, τ ⁻¹ᵁ U.1) := by
        rw [hU', Scheme.Hom.preimage_bot]
        infer_instance
      infer_instance
  convert! (IsFinite.SpecMap_iff _).mpr this
  rw [← cancel_mono U.2.fromSpec]
  simp [IsAffineOpen.isoSpec_hom, e, Scheme.Hom.ι_fromNormalization]

end AlgebraicGeometry
