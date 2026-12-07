/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Point.Conservative

/-!
# SGA 4, Exposé IV, 6.5 b): a small conservative family of points

Let `(C, J)` be a small site. If a class of points of the site is conservative, then a small family of these points is conservative
already (`exists_small_conservativeFamily`). In particular, if the topos has enough points, it has a small conservative family of points
(`hasEnoughPoints_of_isConservativeFamilyOfPoints_top`).

The proof: for each object `X` and each sieve on `X` that does not cover, some point of the class sees that it does not cover. Choose one such point. There is
only a small set of sieves.
-/

universe w

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- IV.6.5 a), one direction, for one sieve: if a class of points is conservative, a sieve that does not cover is not surjective at some
point of the class. -/
theorem exists_point_of_not_mem {P : ObjectProperty (GrothendieckTopology.Point.{w} J)} (hP : P.IsConservativeFamilyOfPoints) {X : C} (R : Sieve X)
    (hR : R ∉ J X) : ∃ (Φ : GrothendieckTopology.Point.{w} J) (_ : P Φ) (x : Φ.fiber.obj X),
      ∀ (Y : C) (f : Y ⟶ X) (y : Φ.fiber.obj Y), R f → Φ.fiber.map f y ≠ x := by
  by_contra h
  push Not at h
  refine hR ?_
  let κ := Σ Y : C, {f : Y ⟶ X // R f}
  have hgen : Sieve.ofArrows (fun k : κ => k.1) (fun k => k.2.1) = R := by
    refine le_antisymm ?_ fun Y f hf => Sieve.ofArrows_mk (fun k : κ => k.1) (fun k => k.2.1) ⟨Y, f, hf⟩
    intro Z g hg
    obtain ⟨k, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
    exact R.downward_closed k.2.2 a
  rw [← hgen]
  refine (hP.jointly_reflect_ofArrows_mem (fun k : κ => k.2.1)).2 fun Φ x => ?_
  obtain ⟨Y, f, y, hf, hy⟩ := h Φ.obj Φ.property x
  exact ⟨⟨Y, f, hf⟩, y, hy⟩

/-- IV.6.5 b): a conservative class of points of a small site contains a conservative family indexed by a small set. (SGA says this for the class of all
points of a topos.) -/
theorem exists_small_conservativeFamily {P : ObjectProperty (GrothendieckTopology.Point.{w} J)} (hP : P.IsConservativeFamilyOfPoints) :
    ∃ (ι : Type w) (Φ : ι → GrothendieckTopology.Point.{w} J), (∀ i, P (Φ i)) ∧ (ObjectProperty.ofObj Φ).IsConservativeFamilyOfPoints := by
  let ι := {p : Σ X : C, Sieve X // p.2 ∉ J p.1}
  choose Φ hΦ x hx using fun i : ι => exists_point_of_not_mem J hP i.1.2 i.2
  refine ⟨ι, Φ, hΦ, ObjectProperty.IsConservativeFamilyOfPoints.mk' fun X R hR => ?_⟩
  by_contra h
  let i : ι := ⟨⟨X, R⟩, h⟩
  obtain ⟨Y, f, hf, y, hy⟩ := hR ⟨Φ i, ObjectProperty.ofObj_apply Φ i⟩ (x i)
  exact hx i Y f y hf hy

/-- IV.6.5 b): if the class of all points of a small site is conservative, then the site has enough points in mathlib's sense, which asks for a small
conservative family. -/
theorem hasEnoughPoints_of_isConservativeFamilyOfPoints_top
    (h : (⊤ : ObjectProperty (GrothendieckTopology.Point.{w} J)).IsConservativeFamilyOfPoints) : GrothendieckTopology.HasEnoughPoints.{w} J := by
  obtain ⟨ι, Φ, -, hΦ⟩ := exists_small_conservativeFamily J h
  exact ⟨⟨_, inferInstance, hΦ⟩⟩

end SGA.SGA4.ExposeIV
