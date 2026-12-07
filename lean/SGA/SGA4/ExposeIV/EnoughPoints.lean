/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Point.Conservative
import StacksFrontier.CategoryTheory.Sites.Point.Conservative
import SGA.SGA4.ExposeIV.PointsSubtopoi

/-!
# SGA 4, Exposé IV, 6.5 a) and 6.5.1: points and covering sieves

* 6.5 a): a family of fibre functors of a small site is conservative if and only if a sieve covers
  as soon as it is surjective on all fibres.
* 6.7.3, converse, for sites (Stacks 06UL): enough points can be tested on a covering of the final
  object.
* 6.5.1: a topology with enough fibre functors is known when its fibre functors are known.
-/

universe w

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- A sieve is surjective on the fibres of a family of fibre functors. -/
def SurjectiveOnFibres (P : ObjectProperty (GrothendieckTopology.Point.{w} J)) {X : C}
    (S : Sieve X) : Prop :=
  ∀ (Φ : GrothendieckTopology.Point.{w} J), P Φ → ∀ x : Φ.fiber.obj X,
    ∃ (Y : C) (g : Y ⟶ X) (_ : S g) (y : Φ.fiber.obj Y), Φ.fiber.map g y = x

/-- A covering sieve is surjective on the fibres. -/
theorem surjectiveOnFibres_of_mem (P : ObjectProperty (GrothendieckTopology.Point.{w} J)) {X : C}
    {S : Sieve X} (hS : S ∈ J X) : SurjectiveOnFibres P S := fun Φ _ x => by
  obtain ⟨Y, g, hg, y, hy⟩ := Φ.jointly_surjective S hS x
  exact ⟨Y, g, hg, y, hy⟩

/-- IV.6.5 a): a family of fibre functors of a small site is conservative if and only if every sieve
that is surjective on all fibres is a covering sieve. -/
theorem isConservativeFamilyOfPoints_iff (P : ObjectProperty (GrothendieckTopology.Point.{w} J)) :
    P.IsConservativeFamilyOfPoints ↔
      ∀ ⦃X : C⦄ (S : Sieve X), SurjectiveOnFibres P S → S ∈ J X := by
  have : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  constructor
  · intro hP X S hS
    have h := (hP.jointly_reflect_ofArrows_mem
      (fun i : Σ Y, {g : Y ⟶ X // S g} => i.2.1)).2 fun Φ x => by
        obtain ⟨Y, g, hg, y, hy⟩ := hS Φ.obj Φ.property x
        exact ⟨⟨Y, g, hg⟩, y, hy⟩
    refine J.superset_covering ?_ h
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact i.2.2
  · intro h
    exact ObjectProperty.IsConservativeFamilyOfPoints.mk' fun X S hS =>
      h S fun Φ hΦ x => hS ⟨Φ, hΦ⟩ x

/-- In a site with enough points, the family of all points is conservative. -/
theorem isConservativeFamilyOfPoints_top [hJ : GrothendieckTopology.HasEnoughPoints.{w} J] :
    ObjectProperty.IsConservativeFamilyOfPoints
      (⊤ : ObjectProperty (GrothendieckTopology.Point.{w} J)) := by
  obtain ⟨P, _, hP⟩ := hJ.exists_objectProperty
  refine (isConservativeFamilyOfPoints_iff _).2 fun X S hS => ?_
  exact (isConservativeFamilyOfPoints_iff P).1 hP S fun Φ _ x => hS Φ trivial x

/-- IV.6.5.1: two topologies on a small category, both with enough fibre functors, are equal if they
have the same fibre functors. -/
theorem eq_of_fiber_iff {J J' : GrothendieckTopology C}
    [GrothendieckTopology.HasEnoughPoints.{w} J] [GrothendieckTopology.HasEnoughPoints.{w} J']
    (h : ∀ F : C ⥤ Type w, (∃ Φ : GrothendieckTopology.Point.{w} J, Φ.fiber = F) ↔
      ∃ Φ : GrothendieckTopology.Point.{w} J', Φ.fiber = F) : J = J' := by
  have key {J J' : GrothendieckTopology C} [GrothendieckTopology.HasEnoughPoints.{w} J']
      (h : ∀ F : C ⥤ Type w, (∃ Φ : GrothendieckTopology.Point.{w} J', Φ.fiber = F) →
        ∃ Φ : GrothendieckTopology.Point.{w} J, Φ.fiber = F) : J ≤ J' := fun X S hS =>
    (isConservativeFamilyOfPoints_iff _).1 isConservativeFamilyOfPoints_top S fun Φ _ x => by
      obtain ⟨Ψ, hΨ⟩ := h Φ.fiber ⟨Φ, rfl⟩
      have hs := surjectiveOnFibres_of_mem ⊤ hS Ψ trivial
      rw [hΨ] at hs
      exact hs x
  exact le_antisymm (key fun F => (h F).2) (key fun F => (h F).1)

/-- IV.6.7.3, converse, for a site (Stacks 06UL): if objects `U i` cover the final object, and the
sites `C/U i` have enough points, then `C` has enough points. -/
alias hasEnoughPoints_of_coversTop := GrothendieckTopology.hasEnoughPoints_of_coversTop

end SGA.SGA4.ExposeIV
