/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# SGA 4 IV 7.3: filtered colimits of fibre functors

A fibre functor on a topos `E` (IV 6.1, 6.3) is a functor `E ⥤ Set` that commutes with finite limits
and with small colimits (`IsFibreFunctor`); these are the inverse images of the points of `E`. A
filtered colimit of fibre functors is a fibre functor (`isFibreFunctor_colimit`): colimits commute with
colimits, and filtered colimits commute with finite limits in `Set` (mathlib). So the category of
fibre functors has filtered colimits, and the category of points of `E` has filtered limits (7.3).
Here `E` is any category with small hom-sets.
-/

open CategoryTheory Limits Functor

universe w u

namespace SGA.SGA4.ExposeIV

variable {E : Type u} [Category.{w} E]

/-- **IV.6.1, 6.3**: a fibre functor is a functor to sets that commutes with finite limits and with
small colimits. -/
def IsFibreFunctor (φ : E ⥤ Type w) : Prop :=
  PreservesFiniteLimits φ ∧ PreservesColimitsOfSize.{w, w} φ

/-- A colimit of functors to sets that commute with small colimits commutes with small colimits. -/
theorem preservesColimits_colimit {I : Type w} [SmallCategory I] (φ : I ⥤ E ⥤ Type w)
    (h : ∀ i, PreservesColimitsOfSize.{w, w} (φ.obj i)) :
    PreservesColimitsOfSize.{w, w} (colimit φ) := by
  have : PreservesColimitsOfSize.{w, w} φ.flip := by
    have (i : I) : PreservesColimitsOfSize.{w, w} (φ.flip ⋙ (evaluation I (Type w)).obj i) := h i
    exact preservesColimits_of_evaluation _ this
  exact preservesColimits_of_natIso (colimitIsoFlipCompColim φ).symm

/-- A filtered colimit of left exact functors to sets is left exact. -/
theorem preservesFiniteLimits_colimit_of_isFiltered {I : Type w} [SmallCategory I] [IsFiltered I]
    (φ : I ⥤ E ⥤ Type w) (h : ∀ i, PreservesFiniteLimits (φ.obj i)) :
    PreservesFiniteLimits (colimit φ) := by
  have : PreservesFiniteLimits φ.flip := by
    constructor
    intro J _ _
    have (i : I) : PreservesLimitsOfShape J (φ.flip ⋙ (evaluation I (Type w)).obj i) :=
      (h i).preservesFiniteLimits J
    exact preservesLimitsOfShape_of_evaluation _ _ this
  have : PreservesFiniteLimits (φ.flip ⋙ colim) := comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (colimitIsoFlipCompColim φ).symm

/-- **IV.7.3**: a filtered colimit of fibre functors is a fibre functor. -/
theorem isFibreFunctor_colimit {I : Type w} [SmallCategory I] [IsFiltered I]
    (φ : I ⥤ E ⥤ Type w) (h : ∀ i, IsFibreFunctor (φ.obj i)) : IsFibreFunctor (colimit φ) :=
  ⟨preservesFiniteLimits_colimit_of_isFiltered φ fun i ↦ (h i).1,
    preservesColimits_colimit φ fun i ↦ (h i).2⟩

end SGA.SGA4.ExposeIV
