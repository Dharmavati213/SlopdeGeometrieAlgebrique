/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthComplexes
import StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.DerivedRestrictCounit
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Refinement
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.ProjectionFormula
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleBaseChangeMap

/-!
# SGA 2, XIV.1.2: étale depth and sheaves of modules

Let `Λ` be a commutative ring and `K` a complex of étale sheaves of `Λ`-modules on `X`. The étale depth of
`K` along a closed set is defined with the complex of abelian sheaves under `K`. It can also be computed
with modules:

* `isGE_cone_of_hasEtaleDepthComplex`: if `K` has `Y`-depth `≥ n`, then the cone of `K → Rι_* ι^* K` in the
  derived category of modules is in degrees `≥ n - 1`;
* `hom_eq_zero_of_hasEtaleDepthComplex`: then every map from `P` to `K[m]` is zero, if `m < n` and `P` is a
  complex of modules in degrees `≤ 0` with `ι^* P = 0`.

Here `ι` is the inclusion of the complement `U` of `Y`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

section Abstract

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] {F : A ⥤ B} [F.Additive] {G : B ⥤ A} [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : G ⊣ F)
  (RF : DerivedCategory A ⥤ DerivedCategory B)
  (β : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor β (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
  (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (q : K ⟶ I), I.IsKInjective ∧ QuasiIso q)

omit [HasDerivedCategory A] [HasDerivedCategory B] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] in
/-- The counit of an adjunction on homotopy categories is an isomorphism if the counit of the given
adjunction is. -/
theorem isIso_mapHomotopyCategoryAdjunction_counit [IsIso adj.counit] :
    IsIso (Adjunction.mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).counit := by
  have h₁ : ∀ K : CochainComplex A ℤ,
      IsIso ((Adjunction.mapHomologicalComplexAdjunction adj (ComplexShape.up ℤ)).counit.app K) := by
    intro K
    have : ∀ i, IsIso (((Adjunction.mapHomologicalComplexAdjunction adj
        (ComplexShape.up ℤ)).counit.app K).f i) := fun i =>
      inferInstanceAs (IsIso (adj.counit.app (K.X i)))
    exact HomologicalComplex.Hom.isIso_of_components _
  have h₂ : ∀ K, IsIso ((Adjunction.mapHomotopyCategoryAdjunction adj
      (ComplexShape.up ℤ)).counit.app K) := by
    rintro ⟨K⟩
    exact inferInstanceAs (IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
      ((Adjunction.mapHomologicalComplexAdjunction adj (ComplexShape.up ℤ)).counit.app K)))
  exact NatIso.isIso_of_isIso_app _

include hA in
/-- The counit of a derived adjunction is an isomorphism if the counit of the given adjunction is. -/
theorem isIso_derivedAdjunction_counit_of_isIso [IsIso adj.counit] :
    IsIso (Stacks.DerivedFunctor.derivedAdjunction adj RF β hA).counit := by
  have := Stacks.DerivedFunctor.isLeftDerivedFunctor_mapDerivedCategory G
  have := Stacks.DerivedFunctor.isLeftDerivedFunctor_mapDerivedCategory_comp G RF
  have := Stacks.DerivedFunctor.isRightDerivedFunctor_comp_mapDerivedCategory F RF β G hA
  have := isIso_mapHomotopyCategoryAdjunction_counit adj
  have h : (Stacks.DerivedFunctor.derivedAdjunction adj RF β hA).counit =
      (Adjunction.mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).derivedε
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) G.mapDerivedCategoryFactorsh.hom β := by
    dsimp only [Stacks.DerivedFunctor.derivedAdjunction]
    rw [Adjunction.derived_counit]
  rw [h]
  exact Adjunction.isIso_derivedε _ _ _ _

end Abstract

variable (Λ : Type) [CommRing Λ]

section Adjunction

variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- `ι^* ι_* F = F`, for sheaves of modules and an open immersion `ι`. -/
theorem isIso_etaleModuleInverseImageAdj_counit :
    IsIso (etaleModuleInverseImageAdj.{u, 0} Λ j).counit := by
  have h : ∀ F, IsIso ((etaleModuleInverseImageAdj.{u, 0} Λ j).counit.app F) := fun F => by
    rw [← Adjunction.leftAdjointUniq_hom_app_counit (etaleModuleInverseImageAdj.{u, 0} Λ j)
      (etaleModuleRestrictionDirectImageAdj.{u, 0} Λ j) F]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- `ι^* Rι_* K = K`, for complexes of sheaves of modules and an open immersion `ι`. -/
theorem isIso_etaleModuleDerivedAdjunction_counit :
    IsIso (etaleModuleDerivedAdjunction.{u, 0} Λ j).counit := by
  have := isIso_etaleModuleInverseImageAdj_counit Λ j
  have := Stacks.DerivedAdjunction.homotopyUnitOfComplex_isRightDerivedFunctor
    (etaleModuleDirectImage.{u, 0} Λ j) (etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ j)
    (etaleModuleDerivedDirectImageUnboundedUnit.{u, 0} Λ j)
  exact isIso_derivedAdjunction_counit_of_isIso (etaleModuleInverseImageAdj.{u, 0} Λ j)
    (etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ j)
    (Stacks.DerivedAdjunction.homotopyUnitOfComplex (etaleModuleDirectImage.{u, 0} Λ j)
      (etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ j)
      (etaleModuleDerivedDirectImageUnboundedUnit.{u, 0} Λ j))
    Stacks.DerivedFunctor.exists_quasiIso_isKInjective

/-- The restriction to `U` of `K → Rι_* ι^* K` is an isomorphism, for complexes of modules. -/
theorem isIso_map_etaleModuleDerivedAdjunction_unit (K : DerivedCategory (EtaleModules.{u, 0} Λ X)) :
    IsIso ((etaleModuleInverseImage.{u, 0} Λ j).mapDerivedCategory.map
      ((etaleModuleDerivedAdjunction.{u, 0} Λ j).unit.app K)) := by
  have := isIso_etaleModuleDerivedAdjunction_counit Λ j
  have h := (etaleModuleDerivedAdjunction.{u, 0} Λ j).left_triangle_components K
  have h' : IsIso ((etaleModuleInverseImage.{u, 0} Λ j).mapDerivedCategory.map
      ((etaleModuleDerivedAdjunction.{u, 0} Λ j).unit.app K) ≫
        (etaleModuleDerivedAdjunction.{u, 0} Λ j).counit.app
          ((etaleModuleInverseImage.{u, 0} Λ j).mapDerivedCategory.obj K)) := by
    rw [h]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_right _ ((etaleModuleDerivedAdjunction.{u, 0} Λ j).counit.app
    ((etaleModuleInverseImage.{u, 0} Λ j).mapDerivedCategory.obj K))

end Adjunction

section Depth

variable {X : Scheme.{u}} {U : X.Opens} (K : DerivedCategory (EtaleModules.{u, 0} Λ X))

/-- The map `K → Rι_* ι^* K`, for complexes of modules. -/
def moduleOpenUnit (U : X.Opens) :
    K ⟶ (etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ U.ι).obj
      ((etaleModuleInverseImage.{u, 0} Λ U.ι).mapDerivedCategory.obj K) :=
  (etaleModuleDerivedAdjunction.{u, 0} Λ U.ι).unit.app K

/-- If the restriction of a map of complexes of modules to `U` is an isomorphism, so is the restriction of the
map of abelian complexes under it. -/
theorem isIso_inverseImage_map_forget {K K' : DerivedCategory (EtaleModules.{u, 0} Λ X)} (φ : K ⟶ K')
    (h : IsIso ((etaleModuleInverseImage.{u, 0} Λ U.ι).mapDerivedCategory.map φ)) :
    IsIso ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).map
      ((etaleModuleForgetDerived.{u, 0} Λ X).map φ)) := by
  have hn := (etaleModuleDerivedInverseImageForgetIso.{u, 0} Λ U.ι).hom.naturality φ
  have h₁ : IsIso ((etaleModuleDerivedInverseImageGeneral.{u, 0} Λ U.ι ⋙
      etaleModuleForgetDerived.{u, 0} Λ U).map φ) :=
    inferInstanceAs (IsIso ((etaleModuleForgetDerived.{u, 0} Λ U).map
      ((etaleModuleInverseImage.{u, 0} Λ U.ι).mapDerivedCategory.map φ)))
  have h₂ : IsIso ((etaleModuleDerivedInverseImageForgetIso.{u, 0} Λ U.ι).hom.app K ≫
      (etaleModuleForgetDerived.{u, 0} Λ X ⋙ etaleAbelianDerivedInverseImage.{u, 0} U.ι).map φ) := by
    rw [← hn]
    infer_instance
  exact @IsIso.of_isIso_comp_left _ _ _ _ _
    ((etaleModuleDerivedInverseImageForgetIso.{u, 0} Λ U.ι).hom.app K) _ inferInstance h₂

/-- The restriction to `U` of the map of abelian complexes under `K → Rι_* ι^* K` is an isomorphism. -/
theorem isIso_inverseImage_map_forget_unit :
    IsIso ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).map
      ((etaleModuleForgetDerived.{u, 0} Λ X).map (moduleOpenUnit Λ K U))) :=
  isIso_inverseImage_map_forget Λ _ (isIso_map_etaleModuleDerivedAdjunction_unit Λ U.ι K)

/-- The abelian complex under `Rι_* ι^* K` is `Rι_* ι^*` of the abelian complex under `K`. -/
def forgetOpenDerivedIso :
    (etaleModuleForgetDerived.{u, 0} Λ X).obj ((etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ U.ι).obj
        ((etaleModuleInverseImage.{u, 0} Λ U.ι).mapDerivedCategory.obj K)) ≅
      (openDerived U).obj ((etaleModuleForgetDerived.{u, 0} Λ X).obj K) :=
  (etaleModuleDerivedDirectImageForgetIsoUnconditional.{u, 0} Λ U.ι).app
      ((etaleModuleInverseImage.{u, 0} Λ U.ι).mapDerivedCategory.obj K) ≪≫
    (etaleAbelianDerivedDirectImage.{u, 0} U.ι).mapIso
      ((etaleModuleDerivedInverseImageForgetIso.{u, 0} Λ U.ι).app K)

/-- A complex of modules is in degrees `≥ n` if the abelian complex under it is. -/
theorem isGE_of_forget (C : DerivedCategory (EtaleModules.{u, 0} Λ X)) (n : ℤ)
    (h : ((etaleModuleForgetDerived.{u, 0} Λ X).obj C).IsGE n) : C.IsGE n := by
  rw [DerivedCategory.isGE_iff] at h ⊢
  intro i hi
  have h₁ := (h i hi).of_iso
    ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleModuleForgetAb.{u, 0} Λ X) i).app C).symm
  rw [IsZero.iff_id_eq_zero] at h₁ ⊢
  refine (etaleModuleForgetAb.{u, 0} Λ X).map_injective ?_
  exact ((etaleModuleForgetAb.{u, 0} Λ X).map_id _).trans (h₁.trans
    ((etaleModuleForgetAb.{u, 0} Λ X).map_zero _ _).symm)

/-- If `K` has `Y`-depth `≥ n`, where `Y` is the complement of `U`, then the cone of `K → Rι_* ι^* K` in the
derived category of sheaves of modules is in degrees `≥ n - 1`. -/
theorem isGE_cone_of_hasEtaleDepthComplex {n : ℤ}
    (h : HasEtaleDepthComplex U ((etaleModuleForgetDerived.{u, 0} Λ X).obj K) n) :
    IsCoconnected DerivedCategory.TStructure.t (moduleOpenUnit Λ K U) (n - 1) := by
  let η := moduleOpenUnit Λ K U
  let f := (etaleModuleForgetDerived.{u, 0} Λ X).map η
  have h₁ : IsIso ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).map f) :=
    isIso_inverseImage_map_forget_unit Λ K
  have h₂ : IsIso (openUnit U ((etaleModuleForgetDerived.{u, 0} Λ X).obj
      ((etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ U.ι).obj
        ((etaleModuleInverseImage.{u, 0} Λ U.ι).mapDerivedCategory.obj K)))) := by
    have h₃ := isIso_openUnit_openDerived (U := U) ((etaleModuleForgetDerived.{u, 0} Λ X).obj K)
    have hn : (forgetOpenDerivedIso (U := U) Λ K).hom ≫ openUnit U _ =
        openUnit U _ ≫ (openDerived U).map (forgetOpenDerivedIso (U := U) Λ K).hom :=
      (etaleAbelianDerivedAdjunction.{u, 0} U.ι).unit.naturality (forgetOpenDerivedIso (U := U) Λ K).hom
    have h₄ : IsIso (openUnit U _ ≫ (openDerived U).map (forgetOpenDerivedIso (U := U) Λ K).hom) := by
      rw [← hn]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((openDerived U).map (forgetOpenDerivedIso (U := U) Λ K).hom)
  obtain ⟨e, he⟩ := exists_iso_openUnit (U := U) f
  have hf : IsCoconnected DerivedCategory.TStructure.t f (n - 1) :=
    IsCoconnected.of_iso (Iso.refl _) e (by rw [he, Iso.refl_hom, Category.id_comp]) h
  intro C g k hT
  have hT' := (etaleModuleForgetDerived.{u, 0} Λ X).map_distinguished _ hT
  exact isGE_of_forget Λ C (n - 1) (hf _ _ hT')

/-- If `K` has `Y`-depth `≥ n`, where `Y` is the complement of `U`, then every map from `P` to `K[m]` is zero
if `m < n` and `P` is a complex of modules in degrees `≤ 0` whose restriction to `U` is zero. -/
theorem hom_eq_zero_of_hasEtaleDepthComplex {n : ℤ}
    (h : HasEtaleDepthComplex U ((etaleModuleForgetDerived.{u, 0} Λ X).obj K) n)
    (P : DerivedCategory (EtaleModules.{u, 0} Λ X)) [P.IsLE 0]
    (hP : IsZero ((etaleModuleInverseImage.{u, 0} Λ U.ι).mapDerivedCategory.obj P)) (m : ℤ) (hm : m < n)
    (φ : P ⟶ K⟦m⟧) : φ = 0 := by
  obtain ⟨C, g, k, hT⟩ := distinguished_cocone_triangle (moduleOpenUnit Λ K U)
  have hC : DerivedCategory.TStructure.t.IsGE C (n - 1) :=
    isGE_cone_of_hasEtaleDepthComplex Λ K h g k hT
  let B := (etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ U.ι).obj
    ((etaleModuleInverseImage.{u, 0} Λ U.ι).mapDerivedCategory.obj K)
  let L := (etaleModuleInverseImage.{u, 0} Λ U.ι).mapDerivedCategory
  -- maps from a shift of `P` to a shift of `Rι_* ι^* K` are zero
  have hB₀ : ∀ (a : ℤ) (ψ : P⟦a⟧ ⟶ B), ψ = 0 := by
    intro a ψ
    have hz : IsZero (L.obj (P⟦a⟧)) :=
      ((shiftFunctor _ a).map_isZero hP).of_iso ((L.commShiftIso a).app P)
    exact ((etaleModuleDerivedAdjunction.{u, 0} Λ U.ι).homEquiv _ _).symm.injective
      (hz.eq_of_src _ _)
  have hB : ∀ (a b : ℤ) (ψ : P⟦a⟧ ⟶ B⟦b⟧), ψ = 0 := by
    intro a b ψ
    refine (shiftFunctor _ (-b)).map_injective ?_
    rw [Functor.map_zero, ← cancel_mono ((shiftFunctorCompIsoId _ b (-b) (by lia)).hom.app B),
      zero_comp, ← cancel_epi ((shiftFunctorAdd _ a (-b)).hom.app P), comp_zero]
    exact hB₀ (a + -b) _
  -- maps from a shift of `P` to `K[1]` come from the cone
  have hK : ∀ χ : P⟦1 - m⟧ ⟶ K⟦(1 : ℤ)⟧, χ = 0 := by
    intro χ
    obtain ⟨γ, hγ⟩ := Triangle.coyoneda_exact₁ _ hT χ (hB _ _ _)
    have hP' : DerivedCategory.TStructure.t.IsLE (P⟦1 - m⟧) (m - 1) :=
      DerivedCategory.TStructure.t.isLE_shift P 0 (1 - m) (m - 1) (by lia)
    rw [hγ, DerivedCategory.TStructure.t.zero_of_isLE_of_isGE γ (m - 1) (n - 1) (by lia) hP' hC,
      zero_comp]
  refine (shiftFunctor _ (1 - m)).map_injective ?_
  rw [Functor.map_zero, ← cancel_mono ((shiftFunctorAdd' _ m (1 - m) 1 (by lia)).inv.app K), zero_comp]
  exact hK _

end Depth

end SGA.SGA2.ExposeXIV
