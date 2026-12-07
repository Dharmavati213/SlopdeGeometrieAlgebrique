/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleProperBaseChangeUnbounded

/-!
# SGA 4, Exposé XVII, 4.3.1: proper base change for complexes of modules

Take a cartesian square with `f : X → S` proper, `g : S' → S`, and projections `g' : X' → X` and
`f' : X' → S'`. For every complex `K` of étale `Λ`-modules on `X`, the map
`g^* Rf_* K → Rf'_* g'^* K` is an isomorphism: `isIso_derivedBaseChange_of_isProper`.

SGA also tensors with a complex `L` of bimodules on `S'`. That part is missing.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVII

attribute [local instance] HasDerivedCategory.standard

/-- XVII.4.3.1 without the complex `L` (Stacks 0F0C): for a cartesian square with `f` proper, the
base change map `g^* Rf_* K → Rf'_* g'^* K` is an isomorphism, for every `K` in `D(X, Λ)`. Here `Λ`
is a commutative ring in which some `n > 0` is zero. (SGA: `Λ` is a sheaf of torsion rings on `S`,
`K` is bounded above, and the fibres of `f` have bounded dimension.) -/
theorem isIso_derivedBaseChange_of_isProper (Λ : Type) [CommRing Λ]
    (hΛ : ∃ n : ℕ, 0 < n ∧ (n : Λ) = 0) {X S X' S' : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    {g : S' ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ S'} (sq : IsPullback g' f' f g)
    (K : DerivedCategory (EtaleModules Λ X)) :
    IsIso ((etaleModuleDerivedBaseChangeUnbounded Λ f g g' f' sq.w).app K) :=
  isIso_etaleModuleDerivedBaseChangeUnbounded_app_of_isProper Λ hΛ f sq K

end SGA.SGA4.ExposeXVII
