/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors

/-!
# Sheaves of modules on the small étale site: instances at concrete universes

Stacks' sheaves of `Λ`-modules on the small étale site, `Stacks.EtaleCohomology.EtaleModules.{u, r}
Λ X = Sheaf X.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)`, carry instances
(`HasSheafify`, `Abelian`, `EnoughInjectives`, `IsGrothendieckAbelian`) indexed by the universe
`max (u + 1) r`. For a ring `Λ : Type` (`r = 0`) or `Λ : Type (u + 1)` (`r = u + 1`), the two
universes in which the Stacks library states its results on étale `Λ`-modules, instance search
meeting those instances gets stuck on the universe constraint `max (u + 1) ?r = u + 1` instead of
backtracking (the trap described in `SGA.Foundations.Etale.AbelianSheaves`). This file registers
the same instances at the concrete universes with high priority, so that they are found first.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

section Zero

variable (X : Scheme.{u}) (Λ : Type) [Ring Λ]

/-- Sheafification of presheaves of `Λ`-modules on the small étale site, `Λ : Type`. -/
instance (priority := high) hasSheafify_smallEtaleTopology_moduleCat_zero :
    HasSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  Stacks.EtaleCohomology.etaleModules_hasSheafify.{u, 0} Λ X

/-- Sheaves of `Λ`-modules on the small étale site form an abelian category, `Λ : Type`. -/
noncomputable instance (priority := high) abelian_etaleModules_zero :
    Abelian (Stacks.EtaleCohomology.EtaleModules.{u, 0} Λ X) :=
  Stacks.EtaleCohomology.etaleModules_abelian.{u, 0} Λ X

/-- Sheaves of `Λ`-modules on the small étale site have enough injectives, `Λ : Type`. -/
instance (priority := high) enoughInjectives_etaleModules_zero :
    EnoughInjectives (Stacks.EtaleCohomology.EtaleModules.{u, 0} Λ X) :=
  Stacks.EtaleCohomology.etaleModules_enoughInjectives.{u, 0} Λ X

/-- Sheaves of `Λ`-modules on the small étale site form a Grothendieck abelian category,
`Λ : Type`. -/
instance (priority := high) isGrothendieckAbelian_etaleModules_zero :
    IsGrothendieckAbelian.{u + 1} (Stacks.EtaleCohomology.EtaleModules.{u, 0} Λ X) :=
  Stacks.EtaleCohomology.etaleModules_isGrothendieckAbelian.{u, 0} Λ X

end Zero

section Succ

variable (X : Scheme.{u}) (Λ : Type (u + 1)) [Ring Λ]

/-- Sheafification of presheaves of `Λ`-modules on the small étale site, `Λ : Type (u + 1)`. -/
instance (priority := high) hasSheafify_smallEtaleTopology_moduleCat_succ :
    HasSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  Stacks.EtaleCohomology.etaleModules_hasSheafify.{u, u + 1} Λ X

/-- Sheaves of `Λ`-modules on the small étale site form an abelian category,
`Λ : Type (u + 1)`. -/
noncomputable instance (priority := high) abelian_etaleModules_succ :
    Abelian (Stacks.EtaleCohomology.EtaleModules.{u, u + 1} Λ X) :=
  Stacks.EtaleCohomology.etaleModules_abelian.{u, u + 1} Λ X

/-- Sheaves of `Λ`-modules on the small étale site have enough injectives,
`Λ : Type (u + 1)`. -/
instance (priority := high) enoughInjectives_etaleModules_succ :
    EnoughInjectives (Stacks.EtaleCohomology.EtaleModules.{u, u + 1} Λ X) :=
  Stacks.EtaleCohomology.etaleModules_enoughInjectives.{u, u + 1} Λ X

end Succ

end AlgebraicGeometry.Scheme
