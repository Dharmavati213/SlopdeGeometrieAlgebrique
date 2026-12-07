/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.CoherentDepth
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.CompleteIntersection

/-!
# SGA 2, Exposé XIV, 1.11: homotopical purity for complete intersections

`SGA.SGA2.ExposeXIV.CoherentDepth` proves the case of complete intersections of XIV.1.11 and assumes
that the local rings have depth `≥ 2`. This follows from the dimension, because complete
intersections are Cohen–Macaulay (`le_depth_of_isCompleteIntersectionRing`). So XIV.1.11 holds as
SGA states it.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing
open SGA.SGA1.ExposeXIII

namespace SGA.SGA2.ExposeXIV

/-- The depth of a complete intersection is its dimension; in particular it is `≥ n` if the
dimension is. -/
theorem le_depth_of_isCompleteIntersectionRing (A : Type u) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (hA : LocalCompleteIntersection.IsCompleteIntersectionRing A) (n : ℕ)
    (h : (n : WithBot ℕ∞) ≤ ringKrullDim A) : (n : ℕ∞) ≤ Module.depth A (maximalIdeal A) A := by
  have h1 : (Module.depth A (maximalIdeal A) A : WithBot ℕ∞) = ringKrullDim A :=
    Stacks.PuncturedSpectrumPicard.isMaximalCohenMacaulay_of_isCompleteIntersectionRing A hA
  rw [← h1] at h
  exact_mod_cast h

variable {X : Scheme.{u}} (U : X.Opens) [IsLocallyNoetherian X]

/-- **XIV.1.11, homotopical purity, complete intersections**: let `X` be locally noetherian and
suppose that the local rings of `X` at the points of `Y` (the complement of `U`) are complete
intersections of dimension `≥ 3`. Then every locally constant sheaf of finite groups has étale
`Y`-depth `≥ 3`. "Complete intersection" is the notion of Stacks 09Q3. -/
theorem hasEtaleDepthGroup_three_of_three_le_ringKrullDim (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat))
    (hfin : IsLocallyConstantFiniteSheaf (PresheafOfGroups.toSheaf F hF))
    (h : ∀ y, y ∉ U → LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk y) ∧
      3 ≤ ringKrullDim (X.presheaf.stalk y)) :
    HasEtaleDepthGroup U F hF 3 :=
  hasEtaleDepthGroup_three_of_isCompleteIntersectionRing_stalk U F hF hfin fun y hy ↦
    ⟨(h y hy).1, (h y hy).2, le_depth_of_isCompleteIntersectionRing _ (h y hy).1 2
      (le_trans (by norm_num) (h y hy).2)⟩

/-- **XIV.1.11, homotopical purity, complete intersections**: `prof hop_Y(X) ≥ 3` if the local rings
of `X` at the points of `Y` are complete intersections of dimension `≥ 3`. -/
theorem hasHomotopicalDepthThree_of_three_le_ringKrullDim (L : Set ℕ)
    (h : ∀ y, y ∉ U → LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk y) ∧
      3 ≤ ringKrullDim (X.presheaf.stalk y)) :
    HasHomotopicalDepthThree U L :=
  hasHomotopicalDepthThree_of_isCompleteIntersectionRing U L fun y hy ↦
    ⟨(h y hy).1, (h y hy).2, le_depth_of_isCompleteIntersectionRing _ (h y hy).1 2
      (le_trans (by norm_num) (h y hy).2)⟩

end SGA.SGA2.ExposeXIV
