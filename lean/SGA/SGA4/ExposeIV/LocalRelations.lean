/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import SGA.SGA4.ExposeI.SlicesOfPresheaves

/-!
# SGA 4, Exposé IV, 8.2: relations of local nature on a site

A relation `T(X)`, for objects `X` of a category, which is stable under base change is the same as a
sieve of the category (I.4.2.1), or a subpresheaf of the final presheaf. On a site, `T` is of local
nature if `T(X)` holds as soon as `T(X_i)` holds for a covering `X_i → X`. This is the case if and
only if the subpresheaf is a sheaf (`isOfLocalNature_iff`).
-/

universe w v u

open CategoryTheory Opposite

namespace SGA.SGA4.ExposeIV

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (T : ExposeI.CategorySieve C)

/-- IV.8.2: a relation, stable under base change, is of local nature if it holds for `X` as soon as
it holds for the sources of the arrows of a covering sieve of `X`. -/
def IsOfLocalNature : Prop :=
  ∀ ⦃X : C⦄ (S : Sieve X), S ∈ J X → (∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → Y ∈ T.1) → X ∈ T.1

/-- IV.8.2: a relation, stable under base change, is of local nature if and only if the subpresheaf
of the final presheaf that it defines is a sheaf. -/
theorem isOfLocalNature_iff : IsOfLocalNature J T ↔
    Presieve.IsSheaf J (ExposeI.categorySieveOrderIso.{w} C T).toFunctor := by
  constructor
  · intro h X S hS x _
    have hX : X ∈ T.1 := h S hS fun Y f hf => (x f hf).2
    refine ⟨⟨PUnit.unit, hX⟩, fun Y f hf => Subtype.ext rfl, fun t _ => Subtype.ext rfl⟩
  · intro h X S hS hT
    let x : Presieve.FamilyOfElements (ExposeI.categorySieveOrderIso.{w} C T).toFunctor S.arrows :=
      fun Y f hf => ⟨PUnit.unit, hT f hf⟩
    obtain ⟨t, -, -⟩ := h S hS x fun _ _ _ _ _ _ _ _ _ _ => Subtype.ext rfl
    exact t.2

end SGA.SGA4.ExposeIV
