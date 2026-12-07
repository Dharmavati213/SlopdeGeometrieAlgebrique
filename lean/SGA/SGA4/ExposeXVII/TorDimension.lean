/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.Kunneth
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CohomologicalBound

/-!
# SGA 4, Exposé XVII, 4.1.9 and 5.2.10: Tor-dimension

A complex `K` of sheaves of `Λ`-modules has Tor-dimension at most `d` if, for every sheaf `L`, the
complex `L ⊗ K` lives in degrees `≥ -d`. If `K` has Tor-dimension at most `d`, so has `Rf_! K`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVII

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

variable (Λ : Type) [CommRing Λ]

/-- XVII.4.1.9: `K` has Tor-dimension at most `d`: for every sheaf of modules `L`, the derived tensor
product `L ⊗ K` lives in degrees `≥ -d`. Here `Λ` is constant and commutative, and `K` is any
complex (SGA: bounded above). -/
def HasTorDimensionAtMost {X : Scheme.{u}} (K : DerivedCategory (EtaleModules.{u, 0} Λ X)) (d : ℤ) :
    Prop :=
  ∀ L : EtaleModules.{u, 0} Λ X, (((etaleDerivedTensor.{u, 0} Λ X).obj
    ((DerivedCategory.singleFunctor _ 0).obj L)).obj K).IsGE (-d)

/-- XVII.5.2.10: if `K` has Tor-dimension at most `d`, so has `Rf_! K`. Here `f` is separated of finite
type between quasi-compact and quasi-separated schemes, and `n > 0` is zero in `Λ`. -/
theorem hasTorDimensionAtMost_lowerShriek (n : ℕ) (hn : 0 < n) (hΛ : (n : Λ) = 0)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) (K : DerivedCategory (EtaleModules.{u, 0} Λ X)) (d : ℤ)
    (hK : HasTorDimensionAtMost Λ K d) :
    HasTorDimensionAtMost Λ ((derivedLowerShriekUnbounded.{u, 0} f j Λ).obj K) d := by
  intro L
  obtain ⟨e⟩ := nonempty_tensor_lowerShriek_iso Λ n hn hΛ f j K
    ((DerivedCategory.singleFunctor _ 0).obj L)
  -- `f^* L` is again a sheaf
  let M := (etaleModuleDerivedInverseImage.{u, 0} Λ f).obj ((DerivedCategory.singleFunctor _ 0).obj L)
  have h₁ : M.IsGE 0 := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    exact (Functor.map_isZero _ (DerivedCategory.isZero_of_isGE
      ((DerivedCategory.singleFunctor _ 0).obj L) 0 i hi)).of_iso
      (((etaleModuleInverseImage.{u, 0} Λ f).mapDerivedCategoryHomologyIso i).app _)
  have h₂ : M.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    exact (Functor.map_isZero _ (DerivedCategory.isZero_of_isLE
      ((DerivedCategory.singleFunctor _ 0).obj L) 0 i hi)).of_iso
      (((etaleModuleInverseImage.{u, 0} Λ f).mapDerivedCategoryHomologyIso i).app _)
  obtain ⟨L', ⟨e'⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE M 0
  have h₃ : (((etaleDerivedTensor.{u, 0} Λ X).obj M).obj K).IsGE (-d) := by
    have := hK L'
    exact DerivedCategory.TStructure.t.isGE_of_iso
      (((etaleDerivedTensor.{u, 0} Λ X).mapIso e'.symm).app K) _
  have h₄ := isGE_derivedLowerShriekUnbounded_obj Λ j
    (((etaleDerivedTensor.{u, 0} Λ X).obj M).obj K) (-d)
  exact DerivedCategory.TStructure.t.isGE_of_iso e.symm _

end SGA.SGA4.ExposeXVII
