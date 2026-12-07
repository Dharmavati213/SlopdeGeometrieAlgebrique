/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopBaseChange
import SGA.SGA1.ExposeXI.UnirationalVarieties
import SGA.SGA1.ExposeXI.ProjectiveSpace
import SGA.Foundations.Dimension.FiniteType

/-!
# The affine piece of an étale covering over an affine open part of the base

For XIII.2.12 over `ℂ` (inertia groups and loops). Let `E` be an étale covering of `U` and
`κ : Spec R ⟶ U` a morphism. The algebra `C = LoopInertia.algebraOf E κ` of `E ×_U Spec R` has
a morphism `LoopInertia.chartι : Spec C ⟶ E`.

* `LoopInertia.isPullback_chartι`: it makes `Spec C` the fibre product `E ×_U Spec R`;
* `LoopInertia.chartι_autHomOf`: it is compatible with the actions of `Aut E`;
* `LoopInertia.isDomain_algebraOf`, `LoopInertia.isIntegrallyClosed_algebraOf`: if `U` is normal,
  `E` connected, `κ` an open immersion and `R` a normal domain, then `C` is a normal domain;
* `LoopAlgebra.isDedekindDomain_of_isDiscreteValuationRing`: a normal domain of finite type over a
  field, which has one maximal ideal `m` with `B_m` a discrete valuation ring, is a Dedekind domain.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct

namespace SGA.SGA1.ExposeXIII.LoopInertia

open ExposeV PreGaloisCategory

variable {U : Scheme.{u}} (E : FEt U) {R : CommRingCat.{u}} (κ : Spec R ⟶ U)

/-- The isomorphism of `Spec` of the algebra of `E ×_U Spec R` with `E ×_U Spec R`. -/
noncomputable def chartIso :
    (specFunctor R).obj (op (algebraOf E κ)) ≅ (FEt.pullback κ).obj E :=
  (specEquivalence R).counitIso.app ((FEt.pullback κ).obj E)

/-- The projection from `Spec` of the algebra of `E ×_U Spec R` to `E`. -/
noncomputable def chartι : Spec (.of (algebraOf E κ).obj) ⟶ E.left :=
  (chartIso E κ).hom.left ≫ FEt.proj κ E

lemma chartIso_hom_left_comp :
    (chartIso E κ).hom.left ≫ pullback.snd E.hom κ =
      Spec.map (CommRingCat.ofHom (algebraMap R (algebraOf E κ).obj)) := by
  have := MorphismProperty.Over.w (chartIso E κ).hom
  exact this

/-- `Spec` of the algebra of `E ×_U Spec R` is the fibre product. -/
lemma isPullback_chartι :
    IsPullback (chartι E κ) (Spec.map (CommRingCat.ofHom (algebraMap R (algebraOf E κ).obj)))
      E.hom κ := by
  let e : Spec (.of (algebraOf E κ).obj) ≅ pullback E.hom κ :=
    (MorphismProperty.Over.forget _ ⊤ _ ⋙ Over.forget _).mapIso (chartIso E κ)
  refine IsPullback.of_iso (IsPullback.of_hasPullback E.hom κ) e.symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id]
    exact (e.inv_hom_id_assoc (pullback.fst E.hom κ)).symm
  · rw [← chartIso_hom_left_comp, Iso.refl_hom, Category.comp_id]
    exact (e.inv_hom_id_assoc (pullback.snd E.hom κ)).symm
  · simp
  · simp

instance [IsOpenImmersion κ] : IsOpenImmersion (chartι E κ) :=
  MorphismProperty.of_isPullback (isPullback_chartι E κ).flip ‹_›

/-- The projection `chartι` is compatible with the actions of `Aut E`: on the algebra, `g` acts by
`(g⁻¹)^*`. -/
lemma chartι_autHomOf (g : Aut E) :
    Spec.map (CommRingCat.ofHom (autHomOf E κ g).toRingEquiv.toRingHom) ≫ chartι E κ =
      chartι E κ ≫ (g⁻¹).hom.left := by
  have h := (specEquivalence R).counitIso.hom.naturality ((FEt.pullback κ).map (g⁻¹).hom)
  have h' := congrArg (fun f ↦ f.left) h
  have hp : ((FEt.pullback κ).map (g⁻¹).hom).left ≫ FEt.proj κ E =
      FEt.proj κ E ≫ (g⁻¹).hom.left :=
    pullback.lift_fst _ _ _
  change ((specFunctor R).map ((algebraFunctor κ).map (g⁻¹).hom)).left ≫
    (chartIso E κ).hom.left ≫ FEt.proj κ E = _
  rw [← Category.assoc]
  have h'' : ((specFunctor R).map ((algebraFunctor κ).map (g⁻¹).hom)).left ≫
      (chartIso E κ).hom.left =
      (chartIso E κ).hom.left ≫ ((FEt.pullback κ).map (g⁻¹).hom).left := h'
  rw [h'', Category.assoc, hp]
  exact (Category.assoc _ _ _).symm

section Normal

variable [IsLocallyNoetherian U] (hU : ExposeX.IsNormalScheme U) [ConnectedSpace U]
  [ConnectedSpace E.left] [IsOpenImmersion κ] [IsDomain R]

include hU in
/-- The algebra of a connected étale covering of a normal scheme over an affine open part is a
domain. -/
lemma isDomain_algebraOf : IsDomain (algebraOf E κ).obj := by
  have : Etale E.hom := E.prop.2
  have : IsFinite E.hom := E.prop.1
  have : IsIntegral E.left :=
    ExposeXI.isIntegral_of_etale_of_isNormalScheme hU E.hom
  have hne : Nonempty (Spec (.of (algebraOf E κ).obj)) := by
    have hs := ExposeXI.ProjectiveSpace.surjective_of_isFinite_of_etale (X := U) (Y := E.left) E.hom
    obtain ⟨z⟩ : Nonempty (Spec R) := inferInstance
    obtain ⟨y, hy⟩ := hs (κ z)
    obtain ⟨w, -, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_chartι E κ) y z hy
    exact ⟨w⟩
  have : IsIntegral (Spec (.of (algebraOf E κ).obj)) :=
    isIntegral_of_isOpenImmersion (chartι E κ)
  exact (affine_isIntegral_iff (.of (algebraOf E κ).obj)).mp this

include hU in
/-- The algebra of a connected étale covering of a normal scheme over an affine open part is
integrally closed. -/
lemma isIntegrallyClosed_algebraOf [IsIntegrallyClosed R] :
    IsIntegrallyClosed (algebraOf E κ).obj := by
  have := isDomain_algebraOf E κ hU
  exact ExposeI.isIntegrallyClosed_of_etale (A := R) (B := (algebraOf E κ).obj)

end Normal

end SGA.SGA1.ExposeXIII.LoopInertia

namespace SGA.SGA1.ExposeXIII.LoopAlgebra

/-- A normal domain `B` of finite type over a field is a Dedekind domain as soon as one of its
localizations at a maximal ideal is a discrete valuation ring: all maximal ideals of a domain of
finite type over a field have the same height. -/
lemma isDedekindDomain_of_isDiscreteValuationRing (k : Type*) [Field k] {B : Type*} [CommRing B]
    [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] [IsIntegrallyClosed B] (m : Ideal B)
    [m.IsMaximal] (Bm : Type*) [CommRing Bm] [IsDomain Bm] [Algebra B Bm]
    [IsLocalization.AtPrime Bm m] [IsDiscreteValuationRing Bm] : IsDedekindDomain B := by
  have hdim : ringKrullDim B ≤ 1 := by
    rw [← Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal k m,
      ← IsLocalization.AtPrime.ringKrullDim_eq_height m Bm,
      IsDiscreteValuationRing.ringKrullDim_eq_one]
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : Ring.DimensionLEOne B := ⟨fun hne hp ↦
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mp (Ring.krullDimLE_iff.mpr hdim) _ hne hp⟩
  exact { }

end SGA.SGA1.ExposeXIII.LoopAlgebra
