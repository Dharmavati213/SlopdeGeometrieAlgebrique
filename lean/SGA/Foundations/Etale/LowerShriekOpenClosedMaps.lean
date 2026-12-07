/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenClosedTriangle

/-!
# The open-closed triangle for `Rf_!`, with its maps

Let `f : X ⟶ Y` be quasi-compact with a compactification, `j_U : U ⟶ X` an open immersion and `i : Z ⟶ X`
a closed immersion with complementary images. Stacks (Tag 0GKP,
`Stacks.EtaleCohomology.exists_distTriang_derivedLowerShriek_openClosed`) gives a distinguished triangle
`Rg_!(K|_U) ⟶ Rf_! K ⟶ Rh_!(K|_Z) ⟶ Rg_!(K|_U)[1]` (`g = f ∘ j_U`, `h = f ∘ i`), but only says that some
three maps make it distinguished. This file names the first two maps, as in SGA 4 XVII 5.1.16:

* `etaleModuleOpenCounitPlus`: the counit `j_{U!}(K|_U) ⟶ K` on `D⁺(X_ét, Λ)`;
* `etaleModuleClosedUnitPlus`: the unit `K ⟶ i_*(K|_Z)` on `D⁺(X_ét, Λ)`;
* `exists_distTriang_derivedLowerShriek_openClosed_maps`: the triangle is distinguished with first map
  `Rf_!` of the counit, through `Rg_! = Rf_! ∘ j_{U!}`, and second map `Rf_!` of the unit, through
  `Rh_! = Rf_! ∘ i_*`.

On the derived category `D(X_ét, Λ)` the counit and the unit are those of Stacks' Tag 0GKL
(`Stacks.EtaleCohomology.exists_distTriang_etaleModuleExtensionByZero_directImage`):
`ι_etaleModuleOpenCounitPlus` and `ι_etaleModuleClosedUnitPlus`.

The proof is Stacks' proof, with the maps kept.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard
  CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits
  etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
  CategoryTheory.Functor.commShiftRightDerivedFunctorPlus
  CategoryTheory.Functor.isTriangulated_rightDerivedFunctorPlus

universe u r

namespace AlgebraicGeometry

variable (Λ : Type r) [Ring Λ] {X : Scheme.{u}} {U Z : Scheme.{u}} (jU : U ⟶ X) [IsOpenImmersion jU]
  (i : Z ⟶ X) [IsClosedImmersion i]

/-- `j_{U!}(K|_U)`, seen in the unbounded derived category, is `j_{U!} j_U^*` applied to `K`. -/
def etaleModuleOpenPlusIso (K : DerivedCategory.Plus (EtaleModules.{u, r} Λ X)) :
    DerivedCategory.Plus.ι.obj ((etaleModuleDerivedExtensionByZero.{u, r} Λ jU).obj
        ((etaleModuleRestriction.{u, r} Λ jU).mapDerivedCategoryPlus.obj K)) ≅
      (etaleModuleExtensionByZeroOfRestriction.{u, r} Λ jU).mapDerivedCategory.obj
        (DerivedCategory.Plus.ι.obj K) :=
  DerivedCategory.Plus.ι.mapIso
      ((exactMapDerivedCategoryPlusIso (etaleModuleExtensionByZero.{u, r} Λ jU)).symm.app
        ((etaleModuleRestriction.{u, r} Λ jU).mapDerivedCategoryPlus.obj K)) ≪≫
    (Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).symm.app (DerivedCategory.Plus.ι.obj K)

/-- `i_*(K|_Z)`, seen in the unbounded derived category, is `i_* i^*` applied to `K`. -/
def etaleModuleClosedPlusIso (K : DerivedCategory.Plus (EtaleModules.{u, r} Λ X)) :
    DerivedCategory.Plus.ι.obj ((etaleModuleDerivedDirectImage.{u, r} Λ i).obj
        ((etaleModuleInverseImage.{u, r} Λ i).mapDerivedCategoryPlus.obj K)) ≅
      (etaleModuleDirectImageOfInverseImage.{u, r} Λ i).mapDerivedCategory.obj
        (DerivedCategory.Plus.ι.obj K) :=
  DerivedCategory.Plus.ι.mapIso
      ((exactMapDerivedCategoryPlusIso (etaleModuleDirectImage.{u, r} Λ i)).symm.app
        ((etaleModuleInverseImage.{u, r} Λ i).mapDerivedCategoryPlus.obj K)) ≪≫
    (Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).symm.app (DerivedCategory.Plus.ι.obj K)

/-- The counit `j_{U!}(K|_U) ⟶ K` on `D⁺(X_ét, Λ)`. -/
def etaleModuleOpenCounitPlus (K : DerivedCategory.Plus (EtaleModules.{u, r} Λ X)) :
    (etaleModuleDerivedExtensionByZero.{u, r} Λ jU).obj
        ((etaleModuleRestriction.{u, r} Λ jU).mapDerivedCategoryPlus.obj K) ⟶ K :=
  DerivedCategory.Plus.ι.preimage ((etaleModuleOpenPlusIso Λ jU K).hom ≫
    (((etaleModuleExtensionByZeroOfRestriction.{u, r} Λ jU).mapDerivedCategoryTransToId
      (etaleModuleExtensionByZeroAdj.{u, r} Λ jU).counit).app (DerivedCategory.Plus.ι.obj K)))

/-- The unit `K ⟶ i_*(K|_Z)` on `D⁺(X_ét, Λ)`. -/
def etaleModuleClosedUnitPlus (K : DerivedCategory.Plus (EtaleModules.{u, r} Λ X)) :
    K ⟶ (etaleModuleDerivedDirectImage.{u, r} Λ i).obj
        ((etaleModuleInverseImage.{u, r} Λ i).mapDerivedCategoryPlus.obj K) :=
  DerivedCategory.Plus.ι.preimage
    ((((etaleModuleDirectImageOfInverseImage.{u, r} Λ i).mapDerivedCategoryTransFromId
      (etaleModuleInverseImageAdj.{u, r} Λ i).unit).app (DerivedCategory.Plus.ι.obj K)) ≫
      (etaleModuleClosedPlusIso Λ i K).inv)

/-- On `D(X_ét, Λ)`, the map `j_{U!}(K|_U) ⟶ K` is the counit of Tag 0GKL. -/
lemma ι_etaleModuleOpenCounitPlus (K : DerivedCategory.Plus (EtaleModules.{u, r} Λ X)) :
    DerivedCategory.Plus.ι.map (etaleModuleOpenCounitPlus Λ jU K) = (etaleModuleOpenPlusIso Λ jU K).hom ≫
      (((etaleModuleExtensionByZeroOfRestriction.{u, r} Λ jU).mapDerivedCategoryTransToId
        (etaleModuleExtensionByZeroAdj.{u, r} Λ jU).counit).app (DerivedCategory.Plus.ι.obj K)) :=
  Functor.map_preimage _ _

/-- On `D(X_ét, Λ)`, the map `K ⟶ i_*(K|_Z)` is the unit of Tag 0GKL. -/
lemma ι_etaleModuleClosedUnitPlus (K : DerivedCategory.Plus (EtaleModules.{u, r} Λ X)) :
    DerivedCategory.Plus.ι.map (etaleModuleClosedUnitPlus Λ i K) =
      (((etaleModuleDirectImageOfInverseImage.{u, r} Λ i).mapDerivedCategoryTransFromId
        (etaleModuleInverseImageAdj.{u, r} Λ i).unit).app (DerivedCategory.Plus.ι.obj K)) ≫
        (etaleModuleClosedPlusIso Λ i K).inv :=
  Functor.map_preimage _ _

variable {jU i} in
/-- The triangle `j_{U!}(K|_U) ⟶ K ⟶ i_*(K|_Z) ⟶` of Tag 0GKL on `D⁺(X_ét, Λ)`, with the counit and the unit
as its first two maps. -/
lemma exists_distTriang_etaleModuleOpenCounitPlus (hij : Set.range jU.base = (Set.range i.base)ᶜ)
    (K : DerivedCategory.Plus (EtaleModules.{u, r} Λ X)) :
    ∃ c, Triangle.mk (etaleModuleOpenCounitPlus Λ jU K) (etaleModuleClosedUnitPlus Λ i K) c ∈ distTriang _ := by
  obtain ⟨δ, hδ⟩ := exists_distTriang_etaleModuleExtensionByZero_directImage Λ i jU hij
    (DerivedCategory.Plus.ι.obj K)
  refine ⟨DerivedCategory.Plus.ι.preimage ((etaleModuleClosedPlusIso Λ i K).hom ≫ δ ≫
    (etaleModuleOpenPlusIso Λ jU K).inv⟦(1 : ℤ)⟧' ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app _), ?_⟩
  change DerivedCategory.Plus.ι.mapTriangle.obj _ ∈ distTriang _
  rw [Functor.mapTriangle_obj]
  dsimp only [Triangle.mk_mor₁, Triangle.mk_mor₂, Triangle.mk_mor₃, Triangle.mk_obj₁]
  simp only [etaleModuleOpenCounitPlus, etaleModuleClosedUnitPlus, Functor.map_preimage]
  refine isomorphic_distinguished _ hδ _ (Triangle.isoMk _ _ (etaleModuleOpenPlusIso Λ jU K) (Iso.refl _)
    (etaleModuleClosedPlusIso Λ i K) ?_ ?_ ?_)
  · simp
  · simp
  · simp

variable {Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] (j : CompactificationOf (Over.mk f))

variable {jU i} in
/-- **SGA 4 XVII 5.1.16** (Stacks Tag 0GKP, bounded below case), with its maps. Let `g = f ∘ j_U` and
`h = f ∘ i`. For `K` in `D⁺(X_ét, Λ)` there is a distinguished triangle
`Rg_!(K|_U) ⟶ Rf_! K ⟶ Rh_!(K|_Z) ⟶ Rg_!(K|_U)[1]` whose first map is `Rf_!` of the counit
`j_{U!}(K|_U) ⟶ K`, through `Rg_! = Rf_! ∘ j_{U!}`, and whose second map is `Rf_!` of the unit
`K ⟶ i_*(K|_Z)`, through `Rh_! = Rf_! ∘ i_*`.

How this differs from SGA: `Rf_!` is computed through the compactification `j` of `f`, and `Rg_!`, `Rh_!`
through the compactifications it induces (Stacks' `derivedLowerShriek`). SGA asks for a torsion sheaf of
rings, where `Rf_!` does not depend on the compactification; here `Λ` is any ring and `K` any bounded below
complex. SGA states it on `D(X)` for torsion coefficients; this is the bounded below case. -/
theorem exists_distTriang_derivedLowerShriek_openClosed_maps
    (hij : Set.range jU.base = (Set.range i.base)ᶜ) (K : DerivedCategory.Plus (EtaleModules.{u, r} Λ X)) :
    ∃ c, Triangle.mk
      ((derivedLowerShriekRestrictOpenIso.{u, r} Λ j jU).hom.app
          ((etaleModuleRestriction.{u, r} Λ jU).mapDerivedCategoryPlus.obj K) ≫
        (derivedLowerShriek.{u, r} f j Λ).map (etaleModuleOpenCounitPlus Λ jU K))
      ((derivedLowerShriek.{u, r} f j Λ).map (etaleModuleClosedUnitPlus Λ i K) ≫
        (derivedLowerShriekRestrictClosedIso.{u, r} Λ j i).inv.app
          ((etaleModuleInverseImage.{u, r} Λ i).mapDerivedCategoryPlus.obj K)) c ∈ distTriang _ := by
  obtain ⟨c₀, h₀⟩ := exists_distTriang_etaleModuleOpenCounitPlus Λ hij K
  have h₁ := (derivedLowerShriek.{u, r} f j Λ).map_distinguished _ h₀
  refine ⟨((derivedLowerShriekRestrictClosedIso.{u, r} Λ j i).app _).hom ≫
    ((derivedLowerShriek.{u, r} f j Λ).mapTriangle.obj
      (Triangle.mk (etaleModuleOpenCounitPlus Λ jU K) (etaleModuleClosedUnitPlus Λ i K) c₀)).mor₃ ≫
      ((derivedLowerShriekRestrictOpenIso.{u, r} Λ j jU).app _).inv⟦(1 : ℤ)⟧', ?_⟩
  refine isomorphic_distinguished _ h₁ _ (Triangle.isoMk _ _
    ((derivedLowerShriekRestrictOpenIso.{u, r} Λ j jU).app _) (Iso.refl _)
    ((derivedLowerShriekRestrictClosedIso.{u, r} Λ j i).app _) ?_ ?_ ?_)
  · exact Category.comp_id _
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun φ ↦ _ ≫ φ)
      ((derivedLowerShriekRestrictClosedIso.{u, r} Λ j i).inv_hom_id_app _)).trans ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (Category.assoc _ _ _).trans (congrArg (fun φ ↦ _ ≫ φ) ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun φ ↦ _ ≫ φ)
      (((derivedLowerShriekRestrictOpenIso.{u, r} Λ j jU).app _).map_inv_hom_id
        (shiftFunctor _ (1 : ℤ)))).trans ?_
    exact Category.comp_id _

end AlgebraicGeometry
