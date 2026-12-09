/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Finite morphisms are quasi-separated

Two instances of mathlib, stated as lemmas. In files which import the Stacks Project library, instance search for them can time out,
because it tries many other instances first. Using these lemmas avoids the search.

* `AlgebraicGeometry.quasiSeparated_of_isFinite`: a finite morphism is quasi-separated.
* `AlgebraicGeometry.isFinite_pullback_fst_comp`: `X ×_Y X ⟶ X ⟶ Y` is finite if `X ⟶ Y` is.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A finite morphism is quasi-separated. -/
lemma quasiSeparated_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] : QuasiSeparated f := inferInstance

/-- If `f : X ⟶ Y` is finite, so is `X ×_Y X ⟶ X ⟶ Y`. -/
lemma isFinite_pullback_fst_comp {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] : IsFinite (pullback.fst f f ≫ f) := inferInstance

end AlgebraicGeometry
