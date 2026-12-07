/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.Constructible
import SGA.SGA4.ExposeIX.ConstructibleSets
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ShrinkCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Restriction.CompactConstructibleModulesViaShriekPresentation

/-!
# SGA 4, Exposé IX, 2.7.3 and 2.10 for sheaves of modules

Let `Λ` be a commutative noetherian ring. Étale sheaves of `Λ`-modules have values in the next
universe, and so has `Λ`.

* 2.7.3, first part: if `X` is quasi-compact and quasi-separated and `F` is constructible, then
  `Hom(F, -)` commutes with filtered colimits
  (`isFinitelyPresentable_of_isConstructibleEtaleModule`).
* 2.10: if `X` is noetherian, constructible sheaves of `Λ`-modules are noetherian objects
  (`isNoetherianObject_of_isConstructibleEtaleModule`).

Missing: the statement on `Ext` in 2.7.3.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeIX

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (Λ : Type (u + 1)) [CommRing Λ] [IsNoetherianRing Λ] {X : Scheme.{u}}

/-- IX.2.7.3, first part, for sheaves of modules (Stacks 09Z4): if `X` is quasi-compact and
quasi-separated and `F` is constructible, then `Hom(F, -)` commutes with filtered colimits. -/
theorem isFinitelyPresentable_of_isConstructibleEtaleModule [CompactSpace X]
    [QuasiSeparatedSpace X] (F : EtaleModules.{u, u + 1} Λ X)
    (hF : IsConstructibleEtaleModule Λ F) : IsFinitelyPresentable.{u + 1} F := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  have : HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) := ModuleCat.hasLimitsOfSize.{u, u, u + 1}
  let e := SmallEtale.sheafEquiv B X hX (ModuleCat.{u + 1} Λ)
  have : CompactSpace (B.obj X hX).obj := ‹CompactSpace X›
  have : QuasiSeparatedSpace (B.obj X hX).obj := ‹QuasiSeparatedSpace X›
  rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, u + 1} Λ B hX] at hF
  have h3 : IsFinitelyPresentable.{u + 1} (e.inverse.obj F) :=
    IsConstructibleModuleSheaf.isFinitelyPresentable B (B.obj X hX) Λ _ hF
  have h4 : IsFinitelyPresentable.{u + 1} ((e.inverse ⋙ e.functor).obj F) :=
    e.toAdjunction.isCardinalPresentable_leftAdjoint_obj _ _
  exact isCardinalPresentable_of_iso (e.counitIso.app F) _

/-- IX.2.10 (Stacks 09YV): if `X` is noetherian, constructible sheaves of `Λ`-modules are noetherian
objects. -/
theorem isNoetherianObject_of_isConstructibleEtaleModule [IsNoetherian X]
    (F : EtaleModules.{u, u + 1} Λ X) (hF : IsConstructibleEtaleModule Λ F) :
    IsNoetherianObject F := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  have : HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) := ModuleCat.hasLimitsOfSize.{u, u, u + 1}
  let e := SmallEtale.sheafEquiv B X hX (ModuleCat.{u + 1} Λ)
  have : IsNoetherian (B.obj X hX).obj := ‹IsNoetherian X›
  rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, u + 1} Λ B hX] at hF
  have h2 : IsNoetherianObject (e.inverse.obj F) :=
    @isNoetherianObject_of_isConstructibleModuleSheaf' B Λ _ _ _ _ (B.obj X hX) _ _
      (SmallEtale.hasSheafify_moduleCat.{u, u + 1, u + 1} B (B.obj X hX) Λ) (e.inverse.obj F) hF
  exact e.symm.isNoetherianObject_of_obj h2

end SGA.SGA4.ExposeIX
