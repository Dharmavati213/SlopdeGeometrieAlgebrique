/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.PairsOfRoots

/-!
# SGA 3, Exposé XXI, 3.1.1: a root that is a positive combination of other roots

* `exists_pairing_pos_of_nsmul_eq_sum`: 3.1.1. If a root `α` is a positive combination of roots `α_i` different from `α`, then for some `i` with a nonzero coefficient,
  `(α^*, α_i) > 0` and `α - α_i` is a root.
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup M'] (P : RootDatum ι M M')

/-- XXI 3.1.1: let `α = α_k` and `α_{a 1}, …, α_{a n}` be roots, with `α` different from all `α_{a i}`. If `d α = ∑ c_i α_{a i}` with natural numbers `c_i` and `d > 0`, then
there is an `i` with `c_i ≠ 0`, `(α^*, α_{a i}) > 0`, and `α - α_{a i}` is a root. (SGA: `α = ∑ q_i α_i` with `q_i ∈ ℚ₊`. Clearing denominators gives the form here; in a root
datum `M` has no torsion, so the two forms are the same.) -/
theorem exists_pairing_pos_of_nsmul_eq_sum {n : ℕ} (a : Fin n → ι) (c : Fin n → ℕ) {d : ℕ} (hd : 0 < d) (k : ι) (hne : ∀ i, a i ≠ k)
    (h : d • P.root k = ∑ i, c i • P.root (a i)) : ∃ i, c i ≠ 0 ∧ 0 < P.pairing (a i) k ∧ P.root k - P.root (a i) ∈ range P.root := by
  let φ : M →ₗ[ℤ] ℤ := P.toLinearMap.flip (P.coroot k)
  have hφ (j : ι) : φ (P.root j) = P.pairing j k := rfl
  have e := congrArg φ h
  rw [map_nsmul, map_sum] at e
  simp only [map_nsmul, hφ, nsmul_eq_mul, P.pairing_same] at e
  obtain ⟨i, hci, hpos⟩ : ∃ i, c i ≠ 0 ∧ 0 < P.pairing (a i) k := by
    by_contra! hc
    have h1 : ∑ i, (c i : ℤ) * P.pairing (a i) k ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
      by_cases h0 : c i = 0
      · rw [h0, Nat.cast_zero, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hc i h0)
    rw [← e] at h1
    have h2 : (0 : ℤ) < d := by exact_mod_cast hd
    omega
  refine ⟨i, hci, hpos, ?_⟩
  have h2 := sub_mem_of_pairing_pos (P := P) (i := a i) (j := k) hpos (hne i)
  rw [← P.neg_mem_range_root_iff, neg_sub]
  exact h2

end SGA.SGA3.ExposeXXI
