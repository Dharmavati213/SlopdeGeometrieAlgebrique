/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RiemannHigherNormal
import SGA.SGA1.ExposeXII.Connected

/-!
# SGA 4, Exposé XI, 4.3: connectedness, full faithfulness, Grauert–Remmert

These are results of SGA 1 XII under the numbers of SGA 4.

* 4.3 (i): `connectedSpace_iff`.
* 4.3 (ii), in part: `bijective_map_schemePointsFunctor`. The target is finite étale. The statement for any étale `X`-scheme is
  false: let `X = 𝔸¹`, and let `X''` be `𝔸¹` with every positive integer doubled. A section of `X''(ℂ) → X(ℂ)` can choose
  either copy of each integer, but a section of `X'' → X` chooses the second copy only finitely many times, or all but
  finitely many times.
* 4.3 (iii): `isEquivalence_schemePointsFunctor`.
-/

open CategoryTheory AlgebraicGeometry
open SGA.SGA1.ExposeXII

namespace SGA.SGA4.ExposeXI

/-- XI 4.3 (i): `X` is connected and nonempty if and only if `X(ℂ)` is. (In mathlib, connected spaces are nonempty.) `X` is
in universe `0`. -/
theorem connectedSpace_iff (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] :
    ConnectedSpace (SchemePoints ℂ X) ↔ ConnectedSpace X :=
  SchemePoints.connectedSpace_iff' X

/-- XI 4.3 (iii), the Grauert–Remmert theorem (SGA 1 XII.5.1): for `X` locally of finite type over `ℂ`, taking complex
points is an equivalence from the finite étale coverings of `X` to the finite coverings of `X(ℂ)`. `X` is in
universe `0`. -/
theorem isEquivalence_schemePointsFunctor (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] : (schemePointsFunctor ℂ X).IsEquivalence :=
  schemeRiemannExistenceStatement X

/-- XI 4.3 (ii), in part: a map over `X(ℂ)` between the complex points of finite étale coverings of `X` comes from one
and only one map over `X`. SGA states this for any étale `X`-schemes, where it is false (see the module docstring). -/
theorem bijective_map_schemePointsFunctor (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] (Y Y' : FiniteEtaleCovering X) :
    Function.Bijective fun g : Y ⟶ Y' => (schemePointsFunctor ℂ X).map g := by
  have := isEquivalence_schemePointsFunctor X
  exact ⟨fun _ _ h => (schemePointsFunctor ℂ X).map_injective h, fun f =>
    (schemePointsFunctor ℂ X).map_surjective f⟩

end SGA.SGA4.ExposeXI
