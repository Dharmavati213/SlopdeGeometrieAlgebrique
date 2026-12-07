/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.RegularQuotient
import SGA.SGA2.ExposeX.Purity

/-!
# SGA 2, Exposé X, 3.4 (ii): complete intersections of dimension at least three are pure

`SGA.SGA2.ExposeX.Purity` proves X.3.4 (ii) and assumes that the depth is `≥ 2`. A complete
intersection is Cohen–Macaulay, so this follows from the dimension
(`isPure_of_isCompleteIntersectionRing_of_three_le`). The case of SGA's definition, a quotient
`B/(t₁, …, t_k)` of a regular local ring by a regular sequence, is
`isPure_of_isRegularQuotient`.
-/

universe u

open IsLocalRing

namespace SGA.SGA2.ExposeX

variable (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- **X.3.4 (ii)**: a noetherian local ring of dimension `≥ 3` which is a complete intersection (in
the sense of Stacks 09Q3) is pure. -/
theorem isPure_of_isCompleteIntersectionRing_of_three_le
    (hA : LocalCompleteIntersection.IsCompleteIntersectionRing A) (hdim : 3 ≤ ringKrullDim A) :
    IsPure A := by
  have h1 : (Module.depth A (maximalIdeal A) A : WithBot ℕ∞) = ringKrullDim A :=
    Stacks.PuncturedSpectrumPicard.isMaximalCohenMacaulay_of_isCompleteIntersectionRing A hA
  have key (n : ℕ) (hn : (n : WithBot ℕ∞) ≤ ringKrullDim A) :
      (n : ℕ∞) ≤ Module.depth A (maximalIdeal A) A := by
    rw [← h1] at hn
    exact_mod_cast hn
  exact isPure_of_isCompleteIntersectionRing A hA hdim (key 2 (le_trans (by norm_num) hdim))

/-- **X.3.4 (ii)** with SGA's definition of a complete intersection: if `A` is the quotient of a
regular local ring by a regular sequence, and `dim A = n ≥ 3`, then `A` is pure. -/
theorem isPure_of_isRegularQuotient {n : ℕ} (hA : IsRegularQuotient A n) (hn : 3 ≤ n) :
    IsPure A :=
  isPure_of_isCompleteIntersectionRing_of_three_le A hA.isCompleteIntersectionRing (by
    rw [hA.ringKrullDim_eq]
    exact_mod_cast hn)

end SGA.SGA2.ExposeX
