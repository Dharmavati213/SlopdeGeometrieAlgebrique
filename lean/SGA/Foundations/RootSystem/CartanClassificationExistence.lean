/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.RootSystem.CartanClassificationMain

/-!
# The matrices in the classification are Cartan matrices

* `isFiniteCartan_of_pos`: a criterion. Suppose that `d_i A_ij` is symmetric for some `d_i > 0`, and that there is a vector `x` such that all `x_i` and all
  `∑ A_ij x_j` are positive. Then the form `∑ d_i A_ij y_i y_j` is positive definite.
* `isFiniteCartan_A` and so on: all matrices of the classification are Cartan matrices.

The criterion: put `y_i = x_i z_i`. Then the form is the sum of `d_i x_i (∑ A_ij x_j) z_i ^ 2` over `i` and of `-d_i A_ij x_i x_j (z_i - z_j) ^ 2 / 2` over all
`i` and `j`.
-/

open Matrix Set

namespace CartanRoots

section Criterion

variable {Δ : Type*} [Fintype Δ] [DecidableEq Δ] {A : Matrix Δ Δ ℤ}

/-- A criterion for Cartan matrices: there is a vector `x` such that all `x_i` and all `∑ A_ij x_j` are positive. -/
theorem isFiniteCartan_of_pos (hd : ∀ i, A i i = 2) (ho : ∀ i j, i ≠ j → A i j ≤ 0) (d : Δ → ℤ) (hd0 : ∀ i, 0 < d i)
    (hs : ∀ i j, d i * A i j = d j * A j i) (x : Δ → ℤ) (hx : ∀ i, 0 < x i) (hAx : ∀ i, 0 < ∑ j, A i j * x j) : A.IsFiniteCartan where
  diag := hd
  offDiag_nonpos := ho
  zero_comm i j := by
    have key (i j : Δ) (h : A i j = 0) : A j i = 0 := by
      have h1 := hs i j
      rw [h, mul_zero, zero_eq_mul] at h1
      exact h1.resolve_left (hd0 j).ne'
    exact ⟨key i j, key j i⟩
  exists_posDef := by
    refine ⟨d, hd0, PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j ↦ ?_) fun y hy ↦ ?_⟩
    · rw [conjTranspose_apply, diagonal_mul, diagonal_mul, star_trivial, hs]
    · rw [star_trivial]
      have hQ : y ⬝ᵥ (diagonal d * A) *ᵥ y = ∑ i, ∑ j, d i * A i j * (y i * y j) := by
        simp only [dotProduct, mulVec, diagonal_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hQ]
      -- with rational numbers
      let z (i : Δ) : ℚ := y i / x i
      have hx0 (i : Δ) : (x i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hx i).ne'
      have hz (i : Δ) : (y i : ℚ) = x i * z i := by
        change (y i : ℚ) = x i * (y i / x i)
        rw [mul_div_cancel₀ _ (hx0 i)]
      let s (i j : Δ) : ℚ := d i * A i j * x i * x j
      have hsymm (i j : Δ) : s i j = s j i := by
        have h1 : ((d i * A i j : ℤ) : ℚ) = (d j * A j i : ℤ) := by rw [hs]
        push_cast at h1
        change (d i : ℚ) * A i j * x i * x j = d j * A j i * x j * x i
        rw [h1]
        ring
      have h1 : ((∑ i, ∑ j, d i * A i j * (y i * y j) : ℤ) : ℚ) = ∑ i, ∑ j, s i j * (z i * z j) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hz i, hz j]
        change _ = (d i : ℚ) * A i j * x i * x j * (z i * z j)
        ring
      have h2 : ∑ i, ∑ j, s i j * z j ^ 2 = ∑ i, ∑ j, s i j * z i ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm]
      have h3 : ∑ i, ∑ j, s i j * (z i * z j) = ∑ i, ∑ j, s i j * z i ^ 2 + ∑ i, ∑ j, -s i j * (z i - z j) ^ 2 / 2 := by
        have h4 : ∑ i, ∑ j, s i j * z i ^ 2 = ∑ i, ∑ j, (s i j * z i ^ 2 + s i j * z j ^ 2) / 2 := by
          have h5 : ∑ i, ∑ j, (s i j * z i ^ 2 + s i j * z j ^ 2) / 2 = (∑ i, ∑ j, s i j * z i ^ 2 + ∑ i, ∑ j, s i j * z j ^ 2) / 2 := by
            rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ div_eq_mul_inv _ _
          rw [h5, h2]
          ring
        rw [h4, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h4 : 0 ≤ ∑ i, ∑ j, -s i j * (z i - z j) ^ 2 / 2 := by
        refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
        by_cases hij : i = j
        · rw [hij, sub_self, zero_pow two_ne_zero, mul_zero, zero_div]
        · refine div_nonneg (mul_nonneg (neg_nonneg.mpr ?_) (sq_nonneg _)) zero_le_two
          have h5 : d i * A i j * x i * x j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (hd0 i).le (ho i j hij)) (hx i).le) (hx j).le
          have h6 : ((d i * A i j * x i * x j : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h5
          push_cast at h6
          exact h6
      have h5 (i : Δ) : ∑ j, s i j * z i ^ 2 = d i * x i * ((∑ j, A i j * x j : ℤ) : ℚ) * z i ^ 2 := by
        rw [← Finset.sum_mul]
        congr 1
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (d i : ℚ) * A i j * x i * x j = _
        ring
      have hc (i : Δ) : (0 : ℚ) < d i * x i * ((∑ j, A i j * x j : ℤ) : ℚ) :=
        mul_pos (mul_pos (Int.cast_pos.mpr (hd0 i)) (Int.cast_pos.mpr (hx i))) (Int.cast_pos.mpr (hAx i))
      have h6 : 0 < ∑ i, ∑ j, s i j * z i ^ 2 := by
        simp only [h5]
        obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
          by_contra! h
          exact hy (funext h)
        refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hc i).le (sq_nonneg _)) ⟨i, Finset.mem_univ i, mul_pos (hc i) (pow_two_pos_of_ne_zero ?_)⟩
        exact div_ne_zero (Int.cast_ne_zero.mpr hi) (hx0 i)
      have h7 : (0 : ℚ) < ((∑ i, ∑ j, d i * A i j * (y i * y j) : ℤ) : ℚ) := by
        rw [h1, h3]
        exact add_pos_of_pos_of_nonneg h6 h4
      exact_mod_cast h7

/-- A row sum, with natural numbers as indices. The list contains all `j` such that the entry is not zero. -/
lemma sum_row_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℤ} {e : ℕ → ℕ → ℤ} (he : ∀ i j : Fin N, M i j = e i j) (X : ℕ → ℤ) (i : Fin N) (l : List ℕ)
    (hl : l.Nodup) (hl' : ∀ j ∈ l, j < N) (hz : ∀ j < N, j ∉ l → e i j = 0) : ∑ j, M i j * X j = (l.map fun j ↦ e i j * X j).sum := by
  have h1 : (l.map fun j ↦ e i j * X j).sum = ∑ j ∈ l.toFinset, e i j * X j := (List.sum_toFinset _ hl).symm
  rw [h1, ← Finset.sum_subset (Finset.filter_subset (fun j : Fin N ↦ j.val ∈ l) Finset.univ) fun j _ hj ↦ ?_]
  · refine Finset.sum_bij (fun j _ ↦ j.val) (fun j hj ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hj).2) (fun j _ j' _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, hl' j (List.mem_toFinset.mp hj)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hj⟩, rfl⟩) fun j _ ↦ ?_
    rw [he]
  · rw [he, hz j j.2 fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), zero_mul]

/-- The criterion, with natural numbers as indices. -/
lemma isFiniteCartan_of_nat {N : ℕ} {M : Matrix (Fin N) (Fin N) ℤ} {e : ℕ → ℕ → ℤ} (he : ∀ i j : Fin N, M i j = e i j) (hd : ∀ i, M i i = 2)
    (ho : ∀ i j, i ≠ j → M i j ≤ 0) (d : ℕ → ℤ) (hd0 : ∀ i, 0 < d i) (hs : ∀ i < N, ∀ j < N, d i * e i j = d j * e j i) (X : ℕ → ℤ)
    (hX : ∀ i < N, 0 < X i) (hr : ∀ i < N, ∃ l : List ℕ, l.Nodup ∧ (∀ j ∈ l, j < N) ∧ (∀ j < N, j ∉ l → e i j = 0) ∧
      0 < (l.map fun j ↦ e i j * X j).sum) : M.IsFiniteCartan := by
  refine isFiniteCartan_of_pos hd ho (fun i ↦ d i) (fun i ↦ hd0 i) (fun i j ↦ ?_) (fun i ↦ X i) (fun i ↦ hX i i.2) fun i ↦ ?_
  · rw [he, he]
    exact hs i i.2 j j.2
  · obtain ⟨l, hl, hl', hz, h⟩ := hr i i.2
    rwa [sum_row_eq he X i l hl hl' hz]

end Criterion

/-- Evaluates the entries of the matrices and the coordinates of the vectors, when all conditions follow from the context. -/
local macro "entries" : tactic => `(tactic| simp (disch := omega) only [tA, tB, tC, tD, ite_eq_left, ite_eq_right, List.map_cons, List.map_nil,
  List.sum_cons, List.sum_nil, ↓reduceIte, true_or, or_true, true_and, and_true])

/-- The side conditions on a list of neighbours. -/
local macro "nbrs" : tactic => `(tactic| (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_false_eq_true, and_true,
  forall_eq_or_imp, forall_eq, not_or, IsEmpty.forall_iff, implies_true]; try omega))

/-- All neighbours of a vertex are in the list. -/
local macro "others" : tactic =>
  `(tactic| (intro j hj hjl; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hjl; simp only [tA, tB, tC, tD, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, or_false, ↓reduceIte]; split_ifs <;> omega))

section Families

variable (n : ℕ)

/-- `A_n` is a Cartan matrix. -/
theorem isFiniteCartan_A : (CartanMatrix.A n).IsFiniteCartan := by
  refine isFiniteCartan_of_nat A_eq (congrFun (CartanMatrix.A_diag n)) (CartanMatrix.A_apply_le_zero_of_ne n) (fun _ ↦ 1) (fun _ ↦ one_pos)
    (fun i hi j hj ↦ ?_) (fun i : ℕ ↦ ((i : ℤ) + 1) * ((n : ℤ) - i)) (fun i hi ↦ mul_pos (by omega) (by omega)) fun i hi ↦ ?_
  · simp only [tA]
    split_ifs <;> omega
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · by_cases h1 : n = 1
      · subst h1
        refine ⟨[0], by nbrs, by nbrs, by others, ?_⟩
        entries
        norm_num
      · refine ⟨[0, 1], by nbrs, by nbrs, by others, ?_⟩
        entries
        refine lt_of_lt_of_eq (two_pos : (0 : ℤ) < 2) ?_
        push_cast
        ring
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      by_cases h1 : j + 2 = n
      · subst h1
        refine ⟨[j, j + 1], by nbrs, by nbrs, by others, ?_⟩
        entries
        refine lt_of_lt_of_eq (two_pos : (0 : ℤ) < 2) ?_
        push_cast
        ring
      · refine ⟨[j, j + 1, j + 2], by nbrs, by nbrs, by others, ?_⟩
        entries
        refine lt_of_lt_of_eq (two_pos : (0 : ℤ) < 2) ?_
        push_cast
        ring

/-- `C_n` is a Cartan matrix. -/
theorem isFiniteCartan_C : (CartanMatrix.C n).IsFiniteCartan := by
  refine isFiniteCartan_of_nat C_eq (CartanMatrix.C_diag n) (CartanMatrix.C_off_diag_nonpos n) (fun i ↦ if i + 1 = n then 1 else 2)
    (fun i ↦ by split_ifs <;> norm_num) (fun i hi j hj ↦ ?_)
    (fun i : ℕ ↦ ((i : ℤ) + 1) * (2 * (n : ℤ) - 1 - i)) (fun i hi ↦ mul_pos (by omega) (by omega)) fun i hi ↦ ?_
  · simp only [tC]
    split_ifs <;> omega
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · by_cases h1 : n = 1
      · subst h1
        refine ⟨[0], by nbrs, by nbrs, by others, ?_⟩
        entries
        norm_num
      · refine ⟨[0, 1], by nbrs, by nbrs, by others, ?_⟩
        entries
        refine lt_of_lt_of_eq (two_pos : (0 : ℤ) < 2) ?_
        push_cast
        ring
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      by_cases h1 : j + 2 = n
      · subst h1
        refine ⟨[j, j + 1], by nbrs, by nbrs, by others, ?_⟩
        entries
        refine lt_of_lt_of_eq (two_pos : (0 : ℤ) < 2) ?_
        push_cast
        ring
      · refine ⟨[j, j + 1, j + 2], by nbrs, by nbrs, by others, ?_⟩
        entries
        refine lt_of_lt_of_eq (two_pos : (0 : ℤ) < 2) ?_
        push_cast
        ring

/-- `B_n` is a Cartan matrix. -/
theorem isFiniteCartan_B : (CartanMatrix.B n).IsFiniteCartan := by
  refine isFiniteCartan_of_nat B_eq (CartanMatrix.B_diag n) (CartanMatrix.B_off_diag_nonpos n) (fun i ↦ if i + 1 = n then 2 else 1)
    (fun i ↦ by split_ifs <;> norm_num) (fun i hi j hj ↦ ?_)
    (fun i : ℕ ↦ if i + 1 = n then (n : ℤ) * (n + 1) else 2 * (((i : ℤ) + 1) * (2 * (n : ℤ) - i))) (fun i hi ↦ ?_) fun i hi ↦ ?_
  · simp only [tB]
    split_ifs <;> omega
  · split_ifs with h
    · exact mul_pos (by omega) (by omega)
    · exact mul_pos two_pos (mul_pos (by omega) (by omega))
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · by_cases h1 : n = 1
      · subst h1
        refine ⟨[0], by nbrs, by nbrs, by others, ?_⟩
        entries
        norm_num
      refine ⟨[0, 1], by nbrs, by nbrs, by others, ?_⟩
      by_cases h2 : n = 2
      · subst h2
        entries
        norm_num
      · entries
        refine lt_of_lt_of_eq (four_pos : (0 : ℤ) < 4) ?_
        push_cast
        ring
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      by_cases h1 : j + 2 = n
      · subst h1
        refine ⟨[j, j + 1], by nbrs, by nbrs, by others, ?_⟩
        entries
        refine lt_of_lt_of_eq (four_pos : (0 : ℤ) < 4) ?_
        push_cast
        ring
      refine ⟨[j, j + 1, j + 2], by nbrs, by nbrs, by others, ?_⟩
      by_cases h2 : j + 3 = n
      · subst h2
        entries
        refine lt_of_lt_of_eq (four_pos : (0 : ℤ) < 4) ?_
        push_cast
        ring
      · entries
        refine lt_of_lt_of_eq (four_pos : (0 : ℤ) < 4) ?_
        push_cast
        ring

/-- `D_n` is a Cartan matrix, for `n ≥ 4`. -/
theorem isFiniteCartan_D (m : ℕ) : (CartanMatrix.D (m + 4)).IsFiniteCartan := by
  have hD := D_eq (n := m + 4) (by omega)
  refine isFiniteCartan_of_nat hD (CartanMatrix.D_diag _) (CartanMatrix.D_off_diag_nonpos _) (fun _ ↦ 1) (fun _ ↦ one_pos) (fun i hi j hj ↦ ?_)
    (fun i : ℕ ↦ if m + 2 ≤ i then ((m : ℤ) + 4) * (m + 3) else 2 * (((i : ℤ) + 1) * (2 * m + 6 - i))) (fun i hi ↦ ?_) fun i hi ↦ ?_
  · simp only [tD]
    split_ifs <;> omega
  · split_ifs with h
    · exact mul_pos (by omega) (by omega)
    · exact mul_pos two_pos (mul_pos (by omega) (by omega))
  · obtain rfl | h1 := eq_or_ne i (m + 3)
    · refine ⟨[m + 1, m + 3], by nbrs, by nbrs, by others, ?_⟩
      entries
      refine lt_of_lt_of_eq (four_pos : (0 : ℤ) < 4) ?_
      push_cast
      ring
    obtain rfl | h2 := eq_or_ne i (m + 2)
    · refine ⟨[m + 1, m + 2], by nbrs, by nbrs, by others, ?_⟩
      entries
      refine lt_of_lt_of_eq (four_pos : (0 : ℤ) < 4) ?_
      push_cast
      ring
    obtain rfl | h3 := eq_or_ne i (m + 1)
    · refine ⟨[m, m + 1, m + 2, m + 3], by nbrs, by nbrs, by others, ?_⟩
      entries
      refine lt_of_lt_of_eq (four_pos : (0 : ℤ) < 4) ?_
      push_cast
      ring
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · refine ⟨[0, 1], by nbrs, by nbrs, by others, ?_⟩
      entries
      refine lt_of_lt_of_eq (four_pos : (0 : ℤ) < 4) ?_
      push_cast
      ring
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨[j, j + 1, j + 2], by nbrs, by nbrs, by others, ?_⟩
      entries
      refine lt_of_lt_of_eq (four_pos : (0 : ℤ) < 4) ?_
      push_cast
      ring

end Families

section Exceptional

/-- `E_6` is a Cartan matrix. -/
theorem isFiniteCartan_E6 : (CartanMatrix.E 6).IsFiniteCartan :=
  isFiniteCartan_of_pos (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) 1 (fun _ ↦ one_pos)
    (fun i j ↦ by rw [Pi.one_apply, Pi.one_apply, one_mul, one_mul]; exact (CartanMatrix.E_isSymm 6).apply j i) ![16, 22, 30, 42, 30, 16] (by decide) (by decide)

/-- `E_7` is a Cartan matrix. -/
theorem isFiniteCartan_E7 : (CartanMatrix.E 7).IsFiniteCartan :=
  isFiniteCartan_of_pos (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7) 1 (fun _ ↦ one_pos)
    (fun i j ↦ by rw [Pi.one_apply, Pi.one_apply, one_mul, one_mul]; exact (CartanMatrix.E_isSymm 7).apply j i) ![34, 49, 66, 96, 75, 52, 27] (by decide)
    (by decide)

/-- `E_8` is a Cartan matrix. -/
theorem isFiniteCartan_E8 : (CartanMatrix.E 8).IsFiniteCartan :=
  isFiniteCartan_of_pos (CartanMatrix.E_diag 8) (CartanMatrix.E_off_diag_nonpos 8) 1 (fun _ ↦ one_pos)
    (fun i j ↦ by rw [Pi.one_apply, Pi.one_apply, one_mul, one_mul]; exact (CartanMatrix.E_isSymm 8).apply j i) ![92, 136, 182, 270, 220, 168, 114, 58]
    (by decide) (by decide)

/-- `F_4` is a Cartan matrix. -/
theorem isFiniteCartan_F4 : CartanMatrix.F₄.IsFiniteCartan :=
  isFiniteCartan_of_pos CartanMatrix.F₄_diag CartanMatrix.F₄_off_diag_nonpos ![1, 1, 2, 2] (by decide) (fun i ↦ by fin_cases i <;> decide) ![22, 42, 30, 16]
    (by decide) (by decide)

/-- `G_2` is a Cartan matrix. -/
theorem isFiniteCartan_G2 : CartanMatrix.G₂.IsFiniteCartan :=
  isFiniteCartan_of_pos CartanMatrix.G₂_diag CartanMatrix.G₂_off_diag_nonpos ![1, 3] (by decide) (fun i ↦ by fin_cases i <;> decide) ![5, 3] (by decide)
    (by decide)

end Exceptional

/-- A matrix which is a Cartan matrix after a numbering of the vertices is a Cartan matrix. -/
lemma HasType.isFiniteCartan {Δ : Type*} [Fintype Δ] [DecidableEq Δ] {A : Matrix Δ Δ ℤ} {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} (h : HasType A M)
    (hM : M.IsFiniteCartan) : A.IsFiniteCartan := by
  obtain ⟨g, hg, h⟩ := h
  let e := Equiv.ofBijective g hg
  have h1 : A = M.submatrix e.symm e.symm := by
    ext i j
    rw [submatrix_apply, ← h]
    have he (x : Δ) : g (e.symm x) = x := e.apply_symm_apply x
    rw [he, he]
  rw [h1]
  exact isFiniteCartan_submatrix hM e.symm.injective

/-- XXI 7.4.6: every matrix of the list is a Cartan matrix. -/
theorem IsListed.isFiniteCartan {Δ : Type*} [Fintype Δ] [DecidableEq Δ] {A : Matrix Δ Δ ℤ} (h : IsListed A) : A.IsFiniteCartan := by
  rcases h with ⟨m, _, h1⟩ | ⟨m, _, h1⟩ | ⟨m, _, h1⟩ | ⟨m, hm, h1⟩ | h1 | h1 | h1 | h1 | h1
  · exact h1.isFiniteCartan (isFiniteCartan_A m)
  · exact h1.isFiniteCartan (isFiniteCartan_B m)
  · exact h1.isFiniteCartan (isFiniteCartan_C m)
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 4 := ⟨m - 4, by omega⟩
    exact h1.isFiniteCartan (isFiniteCartan_D l)
  · exact h1.isFiniteCartan isFiniteCartan_E6
  · exact h1.isFiniteCartan isFiniteCartan_E7
  · exact h1.isFiniteCartan isFiniteCartan_E8
  · exact h1.isFiniteCartan isFiniteCartan_F4
  · exact h1.isFiniteCartan isFiniteCartan_G2

end CartanRoots
