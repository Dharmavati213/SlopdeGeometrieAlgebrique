/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Elements that are algebraic over a graded algebra

Let `A` be a domain that is an algebra over a field `k`, and `E` and `F` finite dimensional subspaces with `1 ∈ F`. The powers `E ^ m` are the steps of a
graded algebra.

* `Submodule.exists_denominator`: suppose that every element of `F` is a zero of a nonzero polynomial with coefficients in some `E ^ m`. Then there are
  numbers `D` and `m` and a nonzero `b ∈ E ^ m` such that `b F ^ (D + 1) ⊆ E ^ m F ^ D`.
* `Submodule.isIntegral_of_mul_le`: if `E ^ M F ^ (D + 1) ⊆ E ^ M F ^ D` and `E ^ M` is not zero, the elements of `F` are integral over `k`.
-/

open Polynomial

namespace Submodule

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {E F : Submodule k A}

lemma one_le_pow_of_one_le (hF : 1 ≤ F) (D : ℕ) : 1 ≤ F ^ D := by
  induction D with
  | zero => rw [pow_zero]
  | succ D ih => exact (mul_one (1 : Submodule k A)).symm.le.trans (by rw [pow_succ]; exact mul_le_mul' ih hF)

lemma pow_le_pow_of_one_le (hF : 1 ≤ F) {D D' : ℕ} (h : D ≤ D') : F ^ D ≤ F ^ D' := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact (mul_one (F ^ D)).symm.le.trans (mul_le_mul_right (one_le_pow_of_one_le hF e) _)

/-- Suppose that every element of `F` is a zero of a nonzero polynomial with coefficients in some `E ^ m`. Then there are numbers `D` and `m` and a nonzero
`b ∈ E ^ m` such that `b F ^ (D + 1) ⊆ E ^ m F ^ D`. -/
theorem exists_denominator [IsDomain A] (hF : 1 ≤ F) (hfg : F.FG)
    (hrel : ∀ φ ∈ F, ∃ (m : ℕ) (q : A[X]), (∀ j, q.coeff j ∈ E ^ m) ∧ q ≠ 0 ∧ q.eval φ = 0) :
    ∃ (D m : ℕ) (b : A), b ≠ 0 ∧ b ∈ E ^ m ∧ span k {b} * F ^ (D + 1) ≤ E ^ m * F ^ D := by
  have key (V : Submodule k A) (hV : V.FG) : V ≤ F → ∃ (D m : ℕ) (b : A) (W : Submodule k A), b ≠ 0 ∧ b ∈ E ^ m ∧ 1 ≤ W ∧ W ≤ F ^ D ∧
      span k {b} * V * W ≤ E ^ m * W := by
    induction V, hV using Submodule.fg_induction with
    | singleton φ =>
      intro hφ
      rw [span_singleton_le_iff_mem] at hφ
      obtain ⟨m, q, hq, hq0, hqφ⟩ := hrel φ hφ
      let W : Submodule k A := span k ((fun i ↦ φ ^ i) '' (Finset.range q.natDegree : Set ℕ))
      have hW (i : ℕ) (hi : i < q.natDegree) : φ ^ i ∈ W := subset_span ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr hi), rfl⟩
      have hd : 0 < q.natDegree := by
        by_contra h0
        rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0), eval_C] at hqφ
        refine hq0 ?_
        rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0), hqφ, C_0]
      refine ⟨q.natDegree, m, q.leadingCoeff, W, leadingCoeff_ne_zero.mpr hq0, hq _, ?_, ?_, ?_⟩
      · rw [one_le, ← pow_zero φ]
        exact hW 0 hd
      · refine span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        exact pow_le_pow_of_one_le hF (Finset.mem_range.mp (Finset.mem_coe.mp hi)).le (pow_mem_pow F hφ i)
      · rw [span_mul_span, Set.singleton_mul_singleton, span_mul_span, span_le]
        rintro _ ⟨_, rfl, _, ⟨i, hi, rfl⟩, rfl⟩
        have hi' : i < q.natDegree := Finset.mem_range.mp (Finset.mem_coe.mp hi)
        change q.leadingCoeff * φ * φ ^ i ∈ E ^ m * W
        rw [mul_assoc, ← pow_succ']
        rcases Nat.lt_or_ge (i + 1) q.natDegree with h | h
        · exact mul_mem_mul (hq _) (hW _ h)
        · have h1 : i + 1 = q.natDegree := le_antisymm hi' h
          rw [eval_eq_sum_range, Finset.sum_range_succ] at hqφ
          rw [h1, leadingCoeff, eq_neg_of_add_eq_zero_right hqφ]
          refine neg_mem (sum_mem fun j hj ↦ mul_mem_mul (hq j) (hW j (Finset.mem_range.mp hj)))
    | sup V V' _ _ ih ih' =>
      intro hV
      obtain ⟨D, m, b, W, hb0, hb, hW1, hWD, hW⟩ := ih (le_sup_left.trans hV)
      obtain ⟨D', m', b', W', hb0', hb', hW1', hWD', hW'⟩ := ih' (le_sup_right.trans hV)
      have hbE : span k {b} ≤ E ^ m := (span_singleton_le_iff_mem _ _).mpr hb
      have hbE' : span k {b'} ≤ E ^ m' := (span_singleton_le_iff_mem _ _).mpr hb'
      refine ⟨D + D', m + m', b * b', W * W', mul_ne_zero hb0 hb0', ?_, ?_, ?_, ?_⟩
      · rw [pow_add]
        exact mul_mem_mul hb hb'
      · exact (mul_one (1 : Submodule k A)).symm.le.trans (mul_le_mul' hW1 hW1')
      · rw [pow_add]
        exact mul_le_mul' hWD hWD'
      · have e : span k {b * b'} = span k {b} * span k {b'} := by rw [span_mul_span, Set.singleton_mul_singleton]
        rw [e, mul_sup, sup_mul, pow_add]
        refine sup_le ?_ ?_
        · have h1 : span k {b} * span k {b'} * V * (W * W') = span k {b} * V * W * (span k {b'} * W') := by ring
          have h2 : E ^ m * E ^ m' * (W * W') = E ^ m * W * (E ^ m' * W') := by ring
          rw [h1, h2]
          exact mul_le_mul' hW (mul_le_mul_left hbE' _)
        · have h1 : span k {b} * span k {b'} * V' * (W * W') = span k {b} * W * (span k {b'} * V' * W') := by ring
          have h2 : E ^ m * E ^ m' * (W * W') = E ^ m * W * (E ^ m' * W') := by ring
          rw [h1, h2]
          exact mul_le_mul' (mul_le_mul_left hbE _) hW'
  obtain ⟨D, m, b, W, hb0, hb, hW1, hWD, hW⟩ := key F hfg le_rfl
  have hj (j : ℕ) : span k {b} ^ j * F ^ j * W ≤ E ^ (m * j) * W := by
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_zero, pow_zero, one_mul]
    | succ j ih =>
      have h1 : span k {b} ^ (j + 1) * F ^ (j + 1) * W = span k {b} ^ j * F ^ j * (span k {b} * F * W) := by ring
      have h2 : E ^ (m * (j + 1)) * W = E ^ m * (E ^ (m * j) * W) := by ring
      have h3 : span k {b} ^ j * F ^ j * (E ^ m * W) = E ^ m * (span k {b} ^ j * F ^ j * W) := by ring
      rw [h1, h2]
      refine (mul_le_mul_right hW _).trans ?_
      rw [h3]
      exact mul_le_mul_right ih _
  refine ⟨D, m * (D + 1), b ^ (D + 1), pow_ne_zero _ hb0, ?_, ?_⟩
  · rw [pow_mul]
    exact pow_mem_pow _ hb _
  · rw [← Set.singleton_pow, ← span_pow]
    refine (mul_one _).symm.le.trans ((mul_le_mul_right hW1 _).trans ((hj (D + 1)).trans (mul_le_mul_right hWD _)))

/-- If `E ^ M F ^ (D + 1) ⊆ E ^ M F ^ D` and `E ^ M` is not zero, the elements of `F` are integral over `k`. -/
theorem isIntegral_of_mul_le [IsDomain A] (hF : 1 ≤ F) (hfg : F.FG) (hE : E.FG) {M D : ℕ} (hM : E ^ M ≠ ⊥) (h : E ^ M * F ^ (D + 1) ≤ E ^ M * F ^ D)
    {f : A} (hf : f ∈ F) : IsIntegral k f := by
  refine isIntegral_of_smul_mem_submodule (E ^ M * F ^ D) (fun h0 ↦ hM ?_) ((hE.pow M).mul (hfg.pow D)) f fun w hw ↦ h ?_
  · refine eq_bot_iff.mpr ?_
    rw [← h0]
    exact (mul_one (E ^ M)).symm.le.trans (mul_le_mul_right (one_le_pow_of_one_le hF D) _)
  · have h1 : E ^ M * F ^ (D + 1) = F * (E ^ M * F ^ D) := by ring
    rw [h1]
    exact mul_mem_mul hf hw

end Submodule
