/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison

/-!
# SGA 4, Exposé V, 3.5: cohomology of modules and of abelian sheaves

Let `R` be a sheaf of rings on a small site. The cohomology of a sheaf of `R`-modules over an object
`U` is the cohomology of the abelian sheaf under it: `exists_moduleCohomologyIso`. (Stacks 03FD.)
-/

universe u

open CategoryTheory Opposite Limits

namespace SGA.SGA4.ExposeV

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- Taking sections of abelian sheaves over an object is additive. -/
theorem sheafSections_additive (U : C) : ((sheafSections J Ab.{u}).obj (op U)).Additive where
  map_add := rfl

attribute [local instance] sheafSections_additive

/-- V.3.5 (Stacks 03FD): for a sheaf of rings `R` on a small site, an object `U` and any `q`, the
derived functors `H^q(U, -)` on sheaves of `R`-modules agree with `H^q(U, -)` of the abelian sheaves
under them. The isomorphisms are natural in the module. (SGA: any object of a ringed topos. That
they extend the degree `0` isomorphism is part of Stacks' theorem.) -/
theorem exists_moduleCohomologyIso (R : Sheaf J RingCat.{u}) (U : C) (q : ℕ) :
    Nonempty ((SheafOfModules.toSheaf.{u} R ⋙
        (sheafSections J Ab.{u}).obj (op U)).rightDerived q ≅
      SheafOfModules.toSheaf.{u} R ⋙ ((sheafSections J Ab.{u}).obj (op U)).rightDerived q) := by
  obtain ⟨-, -, h⟩ := ModuleSheafCohomology.moduleSheafCohomologyIsoUnderlying J R
  obtain ⟨e, -⟩ := h U
  exact ⟨e q⟩

end SGA.SGA4.ExposeV
