/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.RootSystem.CartanClassification

/-!
# The classification of Cartan matrices: adding one vertex to `A_n` or `B_n`

`listed_or_bad_A`, `listed_or_bad_B`: if `T` is one of these matrices, the matrix `ext T k a b` is listed or bad (see `CartanClassification`).
`C_n` and `D_n` are in `CartanClassificationMain`.

The matrices are written with natural numbers as indices (`natExt`), so that the computations can be done by `omega`.
-/

open Matrix Set

namespace CartanRoots

section Nat

/-- The entries of `ext T k a b`, for natural numbers as indices. -/
def natExt (t : ℕ → ℕ → ℤ) (n k : ℕ) (a b : ℤ) (i j : ℕ) : ℤ :=
  if i < n then (if j < n then t i j else if i = k then a else 0) else if j < n then (if j = k then b else 0) else 2

lemma ext_eq_natExt {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {t : ℕ → ℕ → ℤ} (ht : ∀ i j : Fin n, T i j = t i j) (k : Fin n) (a b : ℤ)
    (i j : Fin (n + 1)) : ext T k a b i j = natExt t n k a b i j := by
  rw [ext, of_apply, natExt]
  by_cases hi : i.val < n
  · rw [dite_eq_left hi, ite_eq_left hi]
    by_cases hj : j.val < n
    · rw [dite_eq_left hj, ite_eq_left hj]
      exact ht _ _
    · rw [dite_eq_right hj, ite_eq_right hj]
  · rw [dite_eq_right hi, ite_eq_right hi]

/-- A criterion for "bad", with natural numbers as indices: for each `i` with `x_i > 0`, it is enough to look at some neighbours of `i`. -/
lemma bad_of_nat {N : ℕ} {M : Matrix (Fin N) (Fin N) ℤ} (hd : ∀ i, M i i = 2) (ho : ∀ i j, i ≠ j → M i j ≤ 0) {e : ℕ → ℕ → ℤ}
    (he : ∀ i j : Fin N, M i j = e i j) (X : ℕ → ℤ) (hX : ∀ i < N, 0 ≤ X i) (hne : ∃ i < N, X i ≠ 0)
    (hr : ∀ i < N, 0 < X i → ∃ l : List ℕ, l.Nodup ∧ (∀ j ∈ l, j < N ∧ j ≠ i) ∧ 2 * X i + (l.map fun j ↦ e i j * X j).sum ≤ 0) : Bad M := by
  obtain ⟨i₀, hi₀, hne⟩ := hne
  refine ⟨fun i ↦ X i, fun i ↦ hX i i.2, ⟨⟨i₀, hi₀⟩, hne⟩, fun i hi ↦ ?_⟩
  obtain ⟨l, hl, hl', hs⟩ := hr i i.2 hi
  let S : Finset (Fin N) := Finset.univ.filter fun j ↦ j.val ∈ l
  have hiS : i ∉ S := fun h ↦ (hl' _ (Finset.mem_filter.mp h).2).2 rfl
  refine (sum_row_le hd ho (x := fun i : Fin N ↦ X i) (fun i ↦ hX i i.2) S hiS).trans (le_trans (le_of_eq ?_) hs)
  congr 1
  have h1 : (l.map fun j ↦ e i j * X j).sum = ∑ j ∈ l.toFinset, e i j * X j := (List.sum_toFinset _ hl).symm
  rw [h1]
  refine Finset.sum_bij (fun j _ ↦ j.val) (fun j hj ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hj).2) (fun j _ j' _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (hl' j (List.mem_toFinset.mp hj)).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hj⟩, rfl⟩)
    fun j _ ↦ ?_
  rw [he]

/-- A renumbering, with natural numbers as indices. -/
lemma hasType_of_nat {N : ℕ} {M M' : Matrix (Fin N) (Fin N) ℤ} {e e' : ℕ → ℕ → ℤ} (he : ∀ i j : Fin N, M i j = e i j)
    (he' : ∀ i j : Fin N, M' i j = e' i j) (g : ℕ → ℕ) (hg : ∀ i < N, g i < N) (hinj : ∀ i < N, ∀ j < N, g i = g j → i = j)
    (h : ∀ i < N, ∀ j < N, e (g i) (g j) = e' i j) : HasType M M' :=
  HasType.of_injective (fun i ↦ ⟨g i, hg i i.2⟩) (fun i j hij ↦ Fin.ext (hinj i i.2 j j.2 (Fin.mk.inj_iff.mp hij)))
    fun i j ↦ by rw [he, he']; exact h i i.2 j j.2

/-- The entries of `A_n`. -/
def tA (i j : ℕ) : ℤ := if i = j then 2 else if i + 1 = j ∨ j + 1 = i then -1 else 0

/-- The entries of `B_n`. -/
def tB (n i j : ℕ) : ℤ := if i = j then 2 else if i + 1 = j then (if j = n - 1 then -2 else -1) else if j + 1 = i then -1 else 0

/-- The entries of `C_n`. -/
def tC (n i j : ℕ) : ℤ := if i = j then 2 else if i + 1 = j then -1 else if j + 1 = i then (if i = n - 1 then -2 else -1) else 0

/-- The entries of `D_n`, for `n ≥ 3`. -/
def tD (n i j : ℕ) : ℤ :=
  if i = j then 2 else if i + 1 = j ∧ j + 2 < n then -1 else if j + 1 = i ∧ i + 2 < n then -1
  else if i + 3 = n ∧ (j + 2 = n ∨ j + 1 = n) then -1 else if j + 3 = n ∧ (i + 2 = n ∨ i + 1 = n) then -1 else 0

lemma A_eq {n : ℕ} (i j : Fin n) : CartanMatrix.A n i j = tA i j := by
  rw [CartanMatrix.A, of_apply, tA]
  simp only [Fin.ext_iff]

lemma B_eq {n : ℕ} (i j : Fin n) : CartanMatrix.B n i j = tB n i j := by
  rw [CartanMatrix.B, of_apply, tB]
  simp only [Fin.ext_iff]

lemma C_eq {n : ℕ} (i j : Fin n) : CartanMatrix.C n i j = tC n i j := by
  rw [CartanMatrix.C, of_apply, tC]
  simp only [Fin.ext_iff]

lemma D_eq {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) : CartanMatrix.D n i j = tD n i j := by
  rw [CartanMatrix.D, of_apply, tD]
  simp only [Fin.ext_iff, ite_eq_right (show ¬ n ≤ 2 by omega)]

end Nat

/-- Evaluates the entries of the matrices and the coordinates of the vectors, when all conditions follow from the context. -/
local macro "entries" : tactic => `(tactic| simp (disch := omega) only [natExt, tA, tB, tC, tD, ite_eq_left, ite_eq_right, List.map_cons, List.map_nil,
  List.sum_cons, List.sum_nil, ↓reduceIte, true_or, or_true, true_and, and_true])

/-- The side conditions on a list of neighbours. -/
local macro "nbrs" : tactic => `(tactic| (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_false_eq_true, and_true,
  forall_eq_or_imp, forall_eq, not_or, IsEmpty.forall_iff, implies_true]; try omega))

section TypeA

variable {n : ℕ} (k : Fin n)

lemma ext_A_eq (a b : ℤ) (i j : Fin (n + 1)) : ext (CartanMatrix.A n) k a b i j = natExt tA n k a b i j := ext_eq_natExt A_eq k a b i j

lemma diag_A (i : Fin n) : CartanMatrix.A n i i = 2 := congrFun (CartanMatrix.A_diag n) i

/-- The vertex is two steps from one end and five or more from the other: `Ẽ_8`. -/
lemma bad_A_one (hk : k.val + 3 = n) (hn : 8 ≤ n) : Bad (ext (CartanMatrix.A n) k (-1) (-1)) := by
  refine bad_of_nat (ext_diag diag_A) (ext_offDiag (CartanMatrix.A_apply_le_zero_of_ne n) (by omega) (by omega)) (ext_A_eq k (-1) (-1))
    (fun i ↦ if i = n then 3 else if k.val ≤ i then 6 - 2 * ((i : ℤ) - k.val) else if k.val ≤ i + 5 then 6 - ((k.val : ℤ) - i) else 0)
    (fun i hi ↦ ?_) ⟨n, by omega, by simp⟩ fun i hi hXi ↦ ?_
  · split_ifs <;> omega
  · obtain ⟨k, hk'⟩ := k
    dsimp only at hk hXi ⊢
    obtain rfl | h := eq_or_ne i n
    · refine ⟨[k], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h1 := eq_or_ne i k
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨[j, j + 2, n], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h2 := eq_or_ne i (k + 1)
    · refine ⟨[k, k + 2], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h3 := eq_or_ne i (k + 2)
    · refine ⟨[k + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    have h4 : i < k := by omega
    by_cases h5 : k ≤ i + 4
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨[j, j + 2], by nbrs, by nbrs, ?_⟩
      entries
      omega
    by_cases h6 : k = i + 5
    · refine ⟨[i + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    · exfalso
      revert hXi
      entries
      omega

/-- The vertex is three or more steps from both ends: `Ẽ_7`. -/
lemma bad_A_two (hk : k.val + 4 ≤ n) (hk3 : 3 ≤ k.val) : Bad (ext (CartanMatrix.A n) k (-1) (-1)) := by
  refine bad_of_nat (ext_diag diag_A) (ext_offDiag (CartanMatrix.A_apply_le_zero_of_ne n) (by omega) (by omega)) (ext_A_eq k (-1) (-1))
    (fun i ↦ if i = n then 2 else if k.val ≤ i then (if i ≤ k.val + 3 then 4 - ((i : ℤ) - k.val) else 0)
      else if k.val ≤ i + 3 then 4 - ((k.val : ℤ) - i) else 0)
    (fun i hi ↦ ?_) ⟨n, by omega, by simp⟩ fun i hi hXi ↦ ?_
  · split_ifs <;> omega
  · obtain ⟨k, hk'⟩ := k
    dsimp only at hk hk3 hXi ⊢
    obtain rfl | h := eq_or_ne i n
    · refine ⟨[k], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h1 := eq_or_ne i k
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨[j, j + 2, n], by nbrs, by nbrs, ?_⟩
      entries
      omega
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · by_cases h3 : k ≤ i + 2
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        refine ⟨[j, j + 2], by nbrs, by nbrs, ?_⟩
        entries
        omega
      by_cases h4 : k = i + 3
      · refine ⟨[i + 1], by nbrs, by nbrs, ?_⟩
        entries
        omega
      · exfalso
        revert hXi
        entries
        omega
    · by_cases h3 : i ≤ k + 2
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        refine ⟨[j, j + 2], by nbrs, by nbrs, ?_⟩
        entries
        omega
      by_cases h4 : i = k + 3
      · subst h4
        refine ⟨[k + 2], by nbrs, by nbrs, ?_⟩
        entries
        omega
      · exfalso
        revert hXi
        entries
        omega

/-- A double link in the middle of a path. -/
lemma bad_A_double (hk : k.val + 2 ≤ n) (hk1 : 1 ≤ k.val) {a b : ℤ} (hab : (a = -2 ∧ b = -1) ∨ (a = -1 ∧ b = -2)) :
    Bad (ext (CartanMatrix.A n) k a b) := by
  refine bad_of_nat (ext_diag diag_A) (ext_offDiag (CartanMatrix.A_apply_le_zero_of_ne n) (by omega) (by omega)) (ext_A_eq k a b)
    (fun i ↦ if i = n then -b else if i = k.val then 2 else if i + 1 = k.val ∨ i = k.val + 1 then 1 else 0)
    (fun i hi ↦ ?_) ⟨k.val, by omega, by simp [k.2.ne]⟩ fun i hi hXi ↦ ?_
  · split_ifs <;> omega
  · obtain ⟨k, hk'⟩ := k
    dsimp only at hk hk1 hXi ⊢
    obtain rfl | h := eq_or_ne i n
    · refine ⟨[k], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h1 := eq_or_ne i k
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨[j, j + 2, n], by nbrs, by nbrs, ?_⟩
      entries
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    obtain rfl | h2 := eq_or_ne k (i + 1)
    · refine ⟨[i + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h3 := eq_or_ne i (k + 1)
    · refine ⟨[k], by nbrs, by nbrs, ?_⟩
      entries
      omega
    · exfalso
      revert hXi
      entries
      omega

/-- Numbering the path from the other end. -/
lemma hasType_A_reverse {a b : ℤ} (k' : Fin n) (hk : k.val + k'.val + 1 = n) : HasType (ext (CartanMatrix.A n) k a b) (ext (CartanMatrix.A n) k' a b) := by
  refine hasType_of_nat (ext_A_eq k a b) (ext_A_eq k' a b) (fun i ↦ if i = n then n else n - 1 - i) (fun i hi ↦ ?_) (fun i hi j hj hij ↦ ?_)
    fun i hi j hj ↦ ?_
  · split_ifs <;> omega
  · split_ifs at hij <;> omega
  · by_cases h1 : i = n <;> by_cases h2 : j = n
    · entries
    · by_cases h3 : j = k'.val
      · entries
      · entries
    · by_cases h3 : i = k'.val
      · entries
      · entries
    · by_cases h3 : i = j
      · entries
      by_cases h4 : i + 1 = j ∨ j + 1 = i
      · entries
      · entries

/-- A triple link between two vertices. -/
lemma hasType_G2 {a b : ℤ} (h : (a = -3 ∧ b = -1) ∨ (a = -1 ∧ b = -3)) : HasType (ext (CartanMatrix.A 1) 0 a b) CartanMatrix.G₂ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact HasType.of_eq fun i ↦ by fin_cases i <;> decide
  · exact HasType.of_injective ![1, 0] (by decide) fun i ↦ by fin_cases i <;> decide

/-- Adding a vertex to `A_n`. -/
theorem listed_or_bad_A {a b : ℤ} (hab : LinkPair a b) : IsListed (ext (CartanMatrix.A n) k a b) ∨ Bad (ext (CartanMatrix.A n) k a b) := by
  -- the vertex is in the second half
  suffices H : ∀ k : Fin n, n ≤ 2 * k.val + 1 → IsListed (ext (CartanMatrix.A n) k a b) ∨ Bad (ext (CartanMatrix.A n) k a b) by
    by_cases hk : n ≤ 2 * k.val + 1
    · exact H k hk
    · have h1 := hasType_A_reverse (a := a) (b := b) k ⟨n - 1 - k.val, by omega⟩ (by dsimp only; omega)
      exact (H _ (by dsimp only; omega)).imp h1.isListed h1.bad
  intro k hk2
  have hk := k.2
  rcases hab with ⟨rfl, rfl⟩ | h | h | h | h
  · by_cases h1 : k.val + 1 = n
    · -- `A_{n+1}`
      refine Or.inl (Or.inl ⟨n + 1, by omega, HasType.of_eq fun i j ↦ ?_⟩)
      rw [ext_A_eq, A_eq]
      have hi := i.2
      have hj := j.2
      by_cases h2 : i.val = n <;> by_cases h3 : j.val = n
      · entries
      · by_cases h4 : j.val = k.val
        · entries
        · entries
      · by_cases h4 : i.val = k.val
        · entries
        · entries
      · entries
    by_cases h1 : k.val + 2 = n
    · -- `D_{n+1}`
      refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨n + 1, by omega, HasType.of_eq fun i j ↦ ?_⟩))))
      rw [ext_A_eq, D_eq (by omega)]
      have hi := i.2
      have hj := j.2
      generalize i.val = i at *
      generalize j.val = j at *
      obtain ⟨k, hk'⟩ := k
      dsimp only at *
      rw [natExt, tA, tD]
      split_ifs <;> omega
    by_cases h1 : k.val + 3 = n
    · by_cases h8 : 8 ≤ n
      · exact Or.inr (bad_A_one k h1 h8)
      · left
        have h5 : n = 5 ∨ n = 6 ∨ n = 7 := by omega
        rcases h5 with rfl | rfl | rfl
        · obtain rfl : k = 2 := Fin.ext (by change k.val = 2; omega)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (HasType.of_injective ![0, 5, 1, 2, 3, 4] (by decide) (fun i ↦ by fin_cases i <;> decide))))))
        · obtain rfl : k = 3 := Fin.ext (by change k.val = 3; omega)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (HasType.of_injective ![5, 6, 4, 3, 2, 1, 0] (by decide) (fun i ↦ by fin_cases i <;> decide)))))))
        · obtain rfl : k = 4 := Fin.ext (by change k.val = 4; omega)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (HasType.of_injective ![6, 7, 5, 4, 3, 2, 1, 0] (by decide) (fun i ↦ by fin_cases i <;> decide))))))))
    · exact Or.inr (bad_A_two k (by omega) (by omega))
  · by_cases h1 : k.val + 1 = n
    · -- `B_{n+1}`
      obtain ⟨rfl, rfl⟩ := h
      refine Or.inl (Or.inr (Or.inl ⟨n + 1, by omega, HasType.of_eq fun i j ↦ ?_⟩))
      rw [ext_A_eq, B_eq]
      have hi := i.2
      have hj := j.2
      generalize i.val = i at *
      generalize j.val = j at *
      obtain ⟨k, hk'⟩ := k
      dsimp only at *
      rw [natExt, tA, tB]
      split_ifs <;> omega
    · exact Or.inr (bad_A_double k (by omega) (by omega) (Or.inl h))
  · by_cases h1 : k.val + 1 = n
    · obtain ⟨rfl, rfl⟩ := h
      by_cases hn : n = 1
      · -- `C_2 = B_2`
        subst hn
        obtain rfl : k = 0 := Subsingleton.elim _ _
        exact Or.inl (Or.inr (Or.inl ⟨2, le_rfl, HasType.of_injective ![1, 0] (by decide) (fun i ↦ by fin_cases i <;> decide)⟩))
      -- `C_{n+1}`
      refine Or.inl (Or.inr (Or.inr (Or.inl ⟨n + 1, by omega, HasType.of_eq fun i j ↦ ?_⟩)))
      rw [ext_A_eq, C_eq]
      have hi := i.2
      have hj := j.2
      generalize i.val = i at *
      generalize j.val = j at *
      obtain ⟨k, hk'⟩ := k
      dsimp only at *
      rw [natExt, tA, tC]
      split_ifs <;> omega
    · exact Or.inr (bad_A_double k (by omega) (by omega) (Or.inr h))
  all_goals
    by_cases hn : n = 1
    · subst hn
      obtain rfl : k = 0 := Subsingleton.elim _ _
      left
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hasType_G2 ?_))))))))
      first | exact Or.inl h | exact Or.inr h
    · right
      have h1 : CartanMatrix.A n k ⟨k.val - 1, by omega⟩ ≤ -1 := by
        rw [A_eq]
        entries
        exact le_rfl
      have h2 : CartanMatrix.A n ⟨k.val - 1, by omega⟩ k ≤ -1 := by
        rw [A_eq]
        entries
        exact le_rfl
      refine ext_bad_of_triple diag_A (CartanMatrix.A_apply_le_zero_of_ne n) (fun h0 ↦ ?_) h1 h2 ?_
      · have h3 : k.val - 1 = k.val := congrArg Fin.val h0
        omega
      · first | exact Or.inl h | exact Or.inr h

end TypeA

section TypeB

variable {n : ℕ} (k : Fin n)

lemma ext_B_eq (a b : ℤ) (i j : Fin (n + 1)) : ext (CartanMatrix.B n) k a b i j = natExt (tB n) n k a b i j := ext_eq_natExt B_eq k a b i j

/-- A vertex in the middle of `B_n`. -/
lemma bad_B_middle (hk : k.val + 2 ≤ n) (hk1 : 1 ≤ k.val) : Bad (ext (CartanMatrix.B n) k (-1) (-1)) := by
  refine bad_of_nat (ext_diag (CartanMatrix.B_diag _)) (ext_offDiag (CartanMatrix.B_off_diag_nonpos n) (by omega) (by omega)) (ext_B_eq k (-1) (-1))
    (fun i ↦ if i = n then 1 else if i + 1 = k.val then 1 else if i + 1 = n then 1 else if k.val ≤ i then 2 else 0)
    (fun i hi ↦ ?_) ⟨n, by omega, by simp⟩ fun i hi hXi ↦ ?_
  · split_ifs <;> omega
  · obtain ⟨k, hk'⟩ := k
    dsimp only at hk hk1 hXi ⊢
    obtain rfl | h := eq_or_ne i n
    · refine ⟨[k], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h1 := eq_or_ne k (i + 1)
    · refine ⟨[i + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain rfl | h2 := eq_or_ne i (m + 1)
    · refine ⟨[m], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h3 := eq_or_ne i k
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨[j, j + 2, m + 2], by nbrs, by nbrs, ?_⟩
      obtain rfl | h4 := eq_or_ne m (j + 1)
      · entries
        omega
      · entries
        omega
    by_cases h5 : k < i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨[j, j + 2], by nbrs, by nbrs, ?_⟩
      obtain rfl | h4 := eq_or_ne m (j + 1)
      · entries
        omega
      · entries
        omega
    · exfalso
      revert hXi
      entries
      omega

/-- The last vertex of `B_n`, `n ≥ 4`: `F̃_4`. -/
lemma bad_B_last (hk : k.val + 1 = n) (hn : 4 ≤ n) : Bad (ext (CartanMatrix.B n) k (-1) (-1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  refine bad_of_nat (ext_diag (CartanMatrix.B_diag _)) (ext_offDiag (CartanMatrix.B_off_diag_nonpos _) (by omega) (by omega)) (ext_B_eq k (-1) (-1))
    (fun i ↦ if i = m then 1 else if i = m + 1 then 2 else if i = m + 2 then 3 else if i = m + 3 then 2 else if i = m + 4 then 1 else 0)
    (fun i hi ↦ ?_) ⟨m, by omega, by simp⟩ fun i hi hXi ↦ ?_
  · split_ifs <;> omega
  · obtain ⟨k, hk'⟩ := k
    obtain rfl : k = m + 3 := by dsimp only at hk; omega
    obtain rfl | h := eq_or_ne i m
    · refine ⟨[i + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h1 := eq_or_ne i (m + 1)
    · refine ⟨[m, m + 2], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h2 := eq_or_ne i (m + 2)
    · refine ⟨[m + 1, m + 3], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h3 := eq_or_ne i (m + 3)
    · refine ⟨[m + 2, m + 4], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h4 := eq_or_ne i (m + 4)
    · refine ⟨[m + 3], by nbrs, by nbrs, ?_⟩
      entries
      omega
    · exfalso
      revert hXi
      entries
      omega

/-- A second double link. -/
lemma bad_B_double (hn : 2 ≤ n) {a b : ℤ} (hab : (a = -2 ∧ b = -1) ∨ (a = -1 ∧ b = -2)) : Bad (ext (CartanMatrix.B n) k a b) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k, hk⟩ := k
  by_cases hkm : k = m + 1
  · subst hkm
    refine bad_of_nat (ext_diag (CartanMatrix.B_diag _)) (ext_offDiag (CartanMatrix.B_off_diag_nonpos _) (by omega) (by omega)) (ext_B_eq ⟨m + 1, hk⟩ a b)
      (fun i ↦ if i = m + 2 then -b else if i = m ∨ i = m + 1 then 2 else 0) (fun i hi ↦ ?_) ⟨m, by omega, by simp⟩ fun i hi hXi ↦ ?_
    · split_ifs <;> omega
    · obtain rfl | h := eq_or_ne i (m + 2)
      · refine ⟨[m + 1], by nbrs, by nbrs, ?_⟩
        entries
        omega
      obtain rfl | h1 := eq_or_ne i m
      · refine ⟨[i + 1], by nbrs, by nbrs, ?_⟩
        entries
        omega
      obtain rfl | h2 := eq_or_ne i (m + 1)
      · refine ⟨[m, m + 2], by nbrs, by nbrs, ?_⟩
        entries
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · exfalso
        revert hXi
        entries
        omega
  · refine bad_of_nat (ext_diag (CartanMatrix.B_diag _)) (ext_offDiag (CartanMatrix.B_off_diag_nonpos _) (by omega) (by omega)) (ext_B_eq ⟨k, hk⟩ a b)
      (fun i ↦ if i = m + 2 then -b else if i = m + 1 then 1 else if k ≤ i then 2 else 0) (fun i hi ↦ ?_) ⟨m + 1, by omega, by simp⟩ fun i hi hXi ↦ ?_
    · split_ifs <;> omega
    · obtain rfl | h := eq_or_ne i (m + 2)
      · refine ⟨[k], by nbrs, by nbrs, ?_⟩
        entries
        omega
      obtain rfl | h1 := eq_or_ne i (m + 1)
      · refine ⟨[m], by nbrs, by nbrs, ?_⟩
        entries
        omega
      obtain rfl | h2 := eq_or_ne i k
      · refine ⟨[i + 1, m + 2], by nbrs, by nbrs, ?_⟩
        obtain rfl | h4 := eq_or_ne m i
        · entries
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        · entries
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      by_cases h5 : k < i
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        refine ⟨[j, j + 2], by nbrs, by nbrs, ?_⟩
        obtain rfl | h4 := eq_or_ne m (j + 1)
        · entries
          omega
        · entries
          omega
      · exfalso
        revert hXi
        entries
        omega

/-- Adding a vertex to `B_n`, `n ≥ 2`. -/
theorem listed_or_bad_B (hn : 2 ≤ n) {a b : ℤ} (hab : LinkPair a b) : IsListed (ext (CartanMatrix.B n) k a b) ∨ Bad (ext (CartanMatrix.B n) k a b) := by
  rcases hab with ⟨rfl, rfl⟩ | h | h | h | h
  · by_cases h0 : k.val = 0
    · -- `B_{n+1}`
      refine Or.inl (Or.inr (Or.inl ⟨n + 1, by omega, hasType_of_nat (ext_B_eq k (-1) (-1)) B_eq (fun i ↦ if i = 0 then n else i - 1) (fun i hi ↦ ?_)
        (fun i hi j hj hij ↦ ?_) fun i hi j hj ↦ ?_⟩))
      · split_ifs <;> omega
      · split_ifs at hij <;> omega
      · obtain ⟨k, hk⟩ := k
        dsimp only at h0
        subst h0
        obtain rfl | hi0 := eq_or_ne i 0 <;> obtain rfl | hj0 := eq_or_ne j 0
        · entries
        · obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          obtain rfl | h1 := eq_or_ne j 0
          · entries
          · entries
        · obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          obtain rfl | h1 := eq_or_ne i 0
          · entries
          · entries
        · obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
          obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), natExt, ite_eq_left (by omega), ite_eq_left (by omega), tB, tB]
          split_ifs <;> omega
    by_cases h1 : k.val + 1 = n
    · by_cases h4 : 4 ≤ n
      · exact Or.inr (bad_B_last k h1 h4)
      · left
        have h5 : n = 2 ∨ n = 3 := by omega
        rcases h5 with rfl | rfl
        · obtain rfl : k = 1 := Fin.ext (by change k.val = 1; omega)
          exact Or.inr (Or.inr (Or.inl ⟨3, le_rfl, HasType.of_injective ![2, 1, 0] (by decide) (fun i ↦ by fin_cases i <;> decide)⟩))
        · obtain rfl : k = 2 := Fin.ext (by change k.val = 2; omega)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (HasType.of_eq (fun i ↦ by fin_cases i <;> decide)))))))))
    · exact Or.inr (bad_B_middle k (by omega) (by omega))
  · exact Or.inr (bad_B_double k hn (Or.inl h))
  · exact Or.inr (bad_B_double k hn (Or.inr h))
  all_goals
    right
    obtain ⟨k, hk⟩ := k
    obtain ⟨u, hu, huk, hu'⟩ : ∃ u, u < n ∧ u ≠ k ∧ (u + 1 = k ∨ k + 1 = u) := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact ⟨1, by omega, by omega, by omega⟩
      · exact ⟨k - 1, by omega, by omega, by omega⟩
    refine ext_bad_of_triple (u := ⟨u, hu⟩) (CartanMatrix.B_diag _) (CartanMatrix.B_off_diag_nonpos n) (fun h0 ↦ huk (congrArg Fin.val h0)) ?_ ?_ ?_
    · rw [B_eq, tB]
      dsimp only
      split_ifs <;> omega
    · rw [B_eq, tB]
      dsimp only
      split_ifs <;> omega
    · first | exact Or.inl h | exact Or.inr h

end TypeB

end CartanRoots
