/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SheafExtRestriction
import SGA.SGA2.ExposeV.RingedModuleInjectiveFlasque
import SGA.SGA2.ExposeI.DerivedSupportedSheaves
import SGA.SGA2.ExposeI.FlasqueResolution
import StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.LerayDegreewise

/-!
# SGA 2, I and VI: `ℋⁿ_Z` of a module is `ℋⁿ_Z` of its abelian sheaf

For a module `F` on a scheme and a closed `Z`, the abelian sheaf under the module `ℋⁿ_Z(F)` (the
derived functors of `Γ_Z` on modules, `schemeLocalCohomology`) is the `ℋⁿ_Z` of Exposé I (the
derived functors of `Γ_Z` on abelian sheaves, `derivedUnderlineGammaZ`) of the abelian sheaf under
`F`: injective modules are flasque, and flasque sheaves have no higher `ℋ_Z`. -/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- The derived functors in positive degrees of an exact functor are zero. -/
theorem isZero_rightDerived_succ_of_preservesHomology {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive]
    [F.PreservesHomology] (n : ℕ) (A : C) : IsZero ((F.rightDerived (n + 1)).obj A) := by
  let I := injectiveResolution A
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj F (n + 1) ≪≫
    ExposeI.complexHomologyMapIso F (ComplexShape.up ℕ) I.cocomplex (n + 1))
  exact F.map_isZero ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
    (I.cocomplex_exactAt_succ n))

variable {X : Scheme.{u}}

/-- The abelian sheaf under a module, as a functor on the modules of a scheme. -/
def schemeForget (X : Scheme.{u}) : X.Modules ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  SheafOfModules.toSheaf X.ringCatSheaf

instance : (schemeForget X).Additive where
  map_add := rfl

instance : PreservesFiniteLimits (schemeForget X) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf))

instance : PreservesFiniteColimits (schemeForget X) :=
  inferInstanceAs (PreservesFiniteColimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf))

instance : (schemeForget X).PreservesHomology :=
  Functor.preservesHomologyOfExact _

/-- `Γ_Z` of a module has underlying abelian sheaf `Γ_Z` of Exposé I. -/
def schemeGammaZForgetIso (Z : Closeds X) :
    schemeGammaZFunctor Z ⋙ schemeForget X ≅ schemeForget X ⋙ ExposeI.underlineGammaZFunctor Z :=
  moduleGammaZSheafForgetIso X.ringCatSheaf Z

/-- The abelian sheaf under an injective module has no higher `ℋ_Z`. -/
theorem rightAcyclic_schemeForget_of_injective (Z : Closeds X) (I : X.Modules) (hI : Injective I) :
    (ExposeI.underlineGammaZFunctor Z).rightAcyclic ((schemeForget X).obj I) := by
  have : Injective (C := SheafOfModules.{u} X.ringCatSheaf) I := hI
  have : TopCat.Sheaf.IsFlasque ((schemeForget X).obj I) :=
    ExposeV.moduleIsFlasque_of_injective X.ringCatSheaf I
  rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
  intro p hp
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  exact ExposeI.derivedUnderlineGammaZ_isZero_of_isFlasque Z _ n

/-- **`ℋⁿ_Z` of a module and of its abelian sheaf agree**: the abelian sheaf under the module
`ℋⁿ_Z(F)` is `ℋⁿ_Z` of Exposé I of the abelian sheaf under `F`. -/
def schemeLocalCohomologyForgetIso (Z : Closeds X) (n : ℕ) (F : X.Modules) :
    (schemeForget X).obj ((schemeLocalCohomology Z n).obj F) ≅
      (ExposeI.derivedUnderlineGammaZ Z n).obj ((schemeForget X).obj F) :=
  ((ExposeI.rightDerivedPostcomposeIso (schemeGammaZFunctor Z) (schemeForget X) n).app F).symm ≪≫
    (ExposeI.rightDerivedFunctorIso (schemeGammaZForgetIso Z) n).app F ≪≫
      Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (schemeForget X)
        (ExposeI.underlineGammaZFunctor Z) (rightAcyclic_schemeForget_of_injective Z) F
        ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ F).mpr
          fun p hp => by
            obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
            exact isZero_rightDerived_succ_of_preservesHomology (schemeForget X) m F) n

/-- The module `ℋⁿ_Z(F)` is zero exactly when the abelian sheaf `ℋⁿ_Z(F)` of Exposé I is. -/
theorem isZero_schemeLocalCohomology_iff (Z : Closeds X) (n : ℕ) (F : X.Modules) :
    IsZero ((schemeLocalCohomology Z n).obj F) ↔
      IsZero ((ExposeI.derivedUnderlineGammaZ Z n).obj ((schemeForget X).obj F)) := by
  refine ⟨fun h => ((schemeForget X).map_isZero h).of_iso
    (schemeLocalCohomologyForgetIso Z n F).symm, fun h => ?_⟩
  have h' : IsZero ((schemeForget X).obj ((schemeLocalCohomology Z n).obj F)) :=
    h.of_iso (schemeLocalCohomologyForgetIso Z n F)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
  exact h'.eq_of_src _ _

/-- A module whose abelian sheaf is flasque has `ℋⁱ_Z = 0` for `i > 0`. -/
theorem isZero_schemeLocalCohomology_succ_of_isFlasque (Z : Closeds X) (n : ℕ) (F : X.Modules)
    (hF : TopCat.Sheaf.IsFlasque ((schemeForget X).obj F)) :
    IsZero ((schemeLocalCohomology Z (n + 1)).obj F) :=
  (isZero_schemeLocalCohomology_iff Z (n + 1) F).mpr
    (ExposeI.derivedUnderlineGammaZ_isZero_of_isFlasque Z _ n)

end SGA.SGA2.ExposeVI
