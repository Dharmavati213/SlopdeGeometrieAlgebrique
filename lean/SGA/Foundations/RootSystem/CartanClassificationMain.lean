/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.RootSystem.CartanClassificationFamilies

/-!
# The classification of Cartan matrices

* `listed_or_bad_C`, `listed_or_bad_D`: adding one vertex to `C_n` or `D_n` (see `CartanClassification`).
* `isListed_of_isFiniteCartan`: a connected Cartan matrix is one of `A_n`, `B_n`, `C_n`, `D_n`, `E_6`, `E_7`, `E_8`, `F_4`, `G_2`, after a numbering of the
  vertices.

The proof is an induction on the number of vertices. The vector with all coordinates `1` shows that there is a vertex with at most one neighbour. Without this
vertex the matrix is still connected, so it is in the list. Then one looks at all ways to add a vertex.
-/

open Matrix Set

namespace CartanRoots

/-- Evaluates the entries of the matrices and the coordinates of the vectors, when all conditions follow from the context. -/
local macro "entries" : tactic => `(tactic| simp (disch := omega) only [natExt, tA, tB, tC, tD, ite_eq_left, ite_eq_right, List.map_cons, List.map_nil,
  List.sum_cons, List.sum_nil, ↓reduceIte, true_or, or_true, true_and, and_true])

/-- The side conditions on a list of neighbours. -/
local macro "nbrs" : tactic => `(tactic| (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_false_eq_true, and_true,
  forall_eq_or_imp, forall_eq, not_or, IsEmpty.forall_iff, implies_true]; try omega))

section TypeC

variable {n : ℕ} (k : Fin n)

lemma ext_C_eq (a b : ℤ) (i j : Fin (n + 1)) : ext (CartanMatrix.C n) k a b i j = natExt (tC n) n k a b i j := ext_eq_natExt C_eq k a b i j

/-- A vertex in the middle of `C_n`. -/
lemma bad_C_middle (hk : k.val + 2 ≤ n) (hk1 : 1 ≤ k.val) : Bad (ext (CartanMatrix.C n) k (-1) (-1)) := by
  refine bad_of_nat (ext_diag (CartanMatrix.C_diag _)) (ext_offDiag (CartanMatrix.C_off_diag_nonpos n) (by omega) (by omega)) (ext_C_eq k (-1) (-1))
    (fun i ↦ if i = n then 1 else if i + 1 = k.val then 1 else if k.val ≤ i then 2 else 0)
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
      entries
      omega
    by_cases h5 : k < i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨[j, j + 2], by nbrs, by nbrs, ?_⟩
      entries
      omega
    · exfalso
      revert hXi
      entries
      omega

/-- The last vertex of `C_n`, `n ≥ 4`. -/
lemma bad_C_last (hk : k.val + 1 = n) (hn : 4 ≤ n) : Bad (ext (CartanMatrix.C n) k (-1) (-1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  refine bad_of_nat (ext_diag (CartanMatrix.C_diag _)) (ext_offDiag (CartanMatrix.C_off_diag_nonpos _) (by omega) (by omega)) (ext_C_eq k (-1) (-1))
    (fun i ↦ if i = m then 1 else if i = m + 1 then 2 else if i = m + 2 then 3 else if i = m + 3 then 4 else if i = m + 4 then 2 else 0)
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
lemma bad_C_double (hn : 2 ≤ n) {a b : ℤ} (hab : (a = -2 ∧ b = -1) ∨ (a = -1 ∧ b = -2)) : Bad (ext (CartanMatrix.C n) k a b) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k, hk⟩ := k
  by_cases hkm : k = m + 1
  · subst hkm
    refine bad_of_nat (ext_diag (CartanMatrix.C_diag _)) (ext_offDiag (CartanMatrix.C_off_diag_nonpos _) (by omega) (by omega)) (ext_C_eq ⟨m + 1, hk⟩ a b)
      (fun i ↦ if i = m + 2 then -b else if i = m then 1 else if i = m + 1 then 2 else 0) (fun i hi ↦ ?_) ⟨m, by omega, by simp⟩ fun i hi hXi ↦ ?_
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
  · refine bad_of_nat (ext_diag (CartanMatrix.C_diag _)) (ext_offDiag (CartanMatrix.C_off_diag_nonpos _) (by omega) (by omega)) (ext_C_eq ⟨k, hk⟩ a b)
      (fun i ↦ if i = m + 2 then -b else if k ≤ i then 2 else 0) (fun i hi ↦ ?_) ⟨k, by omega, by simp; omega⟩ fun i hi hXi ↦ ?_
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
        entries
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      by_cases h5 : k < i
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        refine ⟨[j, j + 2], by nbrs, by nbrs, ?_⟩
        entries
        omega
      · exfalso
        revert hXi
        entries
        omega

/-- Adding a vertex to `C_n`, `n ≥ 3`. -/
theorem listed_or_bad_C (hn : 3 ≤ n) {a b : ℤ} (hab : LinkPair a b) : IsListed (ext (CartanMatrix.C n) k a b) ∨ Bad (ext (CartanMatrix.C n) k a b) := by
  rcases hab with ⟨rfl, rfl⟩ | h | h | h | h
  · by_cases h0 : k.val = 0
    · -- `C_{n+1}`
      refine Or.inl (Or.inr (Or.inr (Or.inl ⟨n + 1, by omega, hasType_of_nat (ext_C_eq k (-1) (-1)) C_eq (fun i ↦ if i = 0 then n else i - 1) (fun i hi ↦ ?_)
        (fun i hi j hj hij ↦ ?_) fun i hi j hj ↦ ?_⟩)))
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
          rw [ite_eq_right (by omega), ite_eq_right (by omega), natExt, ite_eq_left (by omega), ite_eq_left (by omega), tC, tC]
          split_ifs <;> omega
    by_cases h1 : k.val + 1 = n
    · by_cases h4 : 4 ≤ n
      · exact Or.inr (bad_C_last k h1 h4)
      · left
        obtain rfl : n = 3 := by omega
        obtain rfl : k = 2 := Fin.ext (by change k.val = 2; omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (HasType.of_injective ![3, 2, 1, 0] (by decide) (fun i ↦ by fin_cases i <;> decide)))))))))
    · exact Or.inr (bad_C_middle k (by omega) (by omega))
  · exact Or.inr (bad_C_double k (by omega) (Or.inl h))
  · exact Or.inr (bad_C_double k (by omega) (Or.inr h))
  all_goals
    right
    obtain ⟨k, hk⟩ := k
    obtain ⟨u, hu, huk, hu'⟩ : ∃ u, u < n ∧ u ≠ k ∧ (u + 1 = k ∨ k + 1 = u) := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact ⟨1, by omega, by omega, by omega⟩
      · exact ⟨k - 1, by omega, by omega, by omega⟩
    refine ext_bad_of_triple (u := ⟨u, hu⟩) (CartanMatrix.C_diag _) (CartanMatrix.C_off_diag_nonpos n) (fun h0 ↦ huk (congrArg Fin.val h0)) ?_ ?_ ?_
    · rw [C_eq, tC]
      dsimp only
      split_ifs <;> omega
    · rw [C_eq, tC]
      dsimp only
      split_ifs <;> omega
    · first | exact Or.inl h | exact Or.inr h

end TypeC

section TypeD

variable {m : ℕ} (k : Fin (m + 4))

lemma ext_D_eq (a b : ℤ) (i j : Fin (m + 4 + 1)) : ext (CartanMatrix.D (m + 4)) k a b i j = natExt (tD (m + 4)) (m + 4) k a b i j :=
  ext_eq_natExt (D_eq (by omega)) k a b i j

/-- A vertex in the middle of `D_n`, `n = m + 4`: the vertices `1, …, m + 1`. -/
lemma bad_D_middle (hk : k.val ≤ m + 1) (hk1 : 1 ≤ k.val) : Bad (ext (CartanMatrix.D (m + 4)) k (-1) (-1)) := by
  refine bad_of_nat (ext_diag (CartanMatrix.D_diag _)) (ext_offDiag (CartanMatrix.D_off_diag_nonpos _) (by omega) (by omega)) (ext_D_eq k (-1) (-1))
    (fun i ↦ if i + 1 = k.val then 1 else if m + 2 ≤ i then 1 else if k.val ≤ i then 2 else 0)
    (fun i hi ↦ ?_) ⟨m + 4, by omega, by simp⟩ fun i hi hXi ↦ ?_
  · split_ifs <;> omega
  · obtain ⟨k, hk'⟩ := k
    dsimp only at hk hk1 hXi ⊢
    obtain rfl | h := eq_or_ne i (m + 4)
    · refine ⟨[k], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h1 := eq_or_ne k (i + 1)
    · refine ⟨[i + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h2 := eq_or_ne i (m + 2)
    · refine ⟨[m + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h2' := eq_or_ne i (m + 3)
    · refine ⟨[m + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h3 := eq_or_ne i k
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain rfl | h4 := eq_or_ne j m
      · refine ⟨[j, j + 2, j + 3, j + 4], by nbrs, by nbrs, ?_⟩
        entries
        omega
      · refine ⟨[j, j + 2, m + 4], by nbrs, by nbrs, ?_⟩
        entries
        omega
    by_cases h5 : k < i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain rfl | h4 := eq_or_ne j m
      · refine ⟨[j, j + 2, j + 3], by nbrs, by nbrs, ?_⟩
        entries
        omega
      · refine ⟨[j, j + 2], by nbrs, by nbrs, ?_⟩
        entries
        omega
    · exfalso
      revert hXi
      entries
      omega

/-- The end of a short arm of `D_n`, `n ≥ 8`: `Ẽ_8`. -/
lemma bad_D_short (hk : k.val = m + 2) (hm : 4 ≤ m) : Bad (ext (CartanMatrix.D (m + 4)) k (-1) (-1)) := by
  refine bad_of_nat (ext_diag (CartanMatrix.D_diag _)) (ext_offDiag (CartanMatrix.D_off_diag_nonpos _) (by omega) (by omega)) (ext_D_eq k (-1) (-1))
    (fun i ↦ if i = m + 4 then 2 else if i = m + 3 then 3 else if i = m + 2 then 4 else if m + 1 ≤ i + 5 then 6 - ((m : ℤ) + 1 - i) else 0)
    (fun i hi ↦ ?_) ⟨m + 4, by omega, by simp⟩ fun i hi hXi ↦ ?_
  · split_ifs <;> omega
  · obtain ⟨k, hk'⟩ := k
    dsimp only at hk
    subst hk
    obtain rfl | h := eq_or_ne i (m + 4)
    · refine ⟨[m + 2], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h1 := eq_or_ne i (m + 3)
    · refine ⟨[m + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h2 := eq_or_ne i (m + 2)
    · refine ⟨[m + 1, m + 4], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h3 := eq_or_ne i (m + 1)
    · refine ⟨[m, m + 2, m + 3], by nbrs, by nbrs, ?_⟩
      entries
      omega
    by_cases h4 : m + 1 ≤ i + 4
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨[j, j + 2], by nbrs, by nbrs, ?_⟩
      entries
      omega
    by_cases h5 : m + 1 = i + 5
    · refine ⟨[i + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    · exfalso
      revert hXi
      entries
      omega

/-- A double link to a vertex of the path of `D_n`. -/
lemma bad_D_double (hk : k.val ≤ m + 1) {a b : ℤ} (hab : (a = -2 ∧ b = -1) ∨ (a = -1 ∧ b = -2)) : Bad (ext (CartanMatrix.D (m + 4)) k a b) := by
  refine bad_of_nat (ext_diag (CartanMatrix.D_diag _)) (ext_offDiag (CartanMatrix.D_off_diag_nonpos _) (by omega) (by omega)) (ext_D_eq k a b)
    (fun i ↦ if i = m + 4 then -b else if m + 2 ≤ i then 1 else if k.val ≤ i then 2 else 0)
    (fun i hi ↦ ?_) ⟨m + 2, by omega, by simp⟩ fun i hi hXi ↦ ?_
  · split_ifs <;> omega
  · obtain ⟨k, hk'⟩ := k
    dsimp only at hk hXi ⊢
    obtain rfl | h := eq_or_ne i (m + 4)
    · refine ⟨[k], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h2 := eq_or_ne i (m + 2)
    · refine ⟨[m + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h2' := eq_or_ne i (m + 3)
    · refine ⟨[m + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h3 := eq_or_ne i k
    · obtain rfl | h4 := eq_or_ne i (m + 1)
      · refine ⟨[m + 2, m + 3, m + 4], by nbrs, by nbrs, ?_⟩
        entries
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · refine ⟨[i + 1, m + 4], by nbrs, by nbrs, ?_⟩
        entries
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    by_cases h5 : k < i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain rfl | h4 := eq_or_ne j m
      · refine ⟨[j, j + 2, j + 3], by nbrs, by nbrs, ?_⟩
        entries
        omega
      · refine ⟨[j, j + 2], by nbrs, by nbrs, ?_⟩
        entries
        omega
    · exfalso
      revert hXi
      entries
      omega

/-- A double link to the end of a short arm of `D_n`. -/
lemma bad_D_double_short (hk : k.val = m + 2) {a b : ℤ} (hab : (a = -2 ∧ b = -1) ∨ (a = -1 ∧ b = -2)) :
    Bad (ext (CartanMatrix.D (m + 4)) k a b) := by
  refine bad_of_nat (ext_diag (CartanMatrix.D_diag _)) (ext_offDiag (CartanMatrix.D_off_diag_nonpos _) (by omega) (by omega)) (ext_D_eq k a b)
    (fun i ↦ if i = m + 4 then -b else if i = m + 2 ∨ i = m + 1 then 2 else if i = m + 3 ∨ i = m then 1 else 0)
    (fun i hi ↦ ?_) ⟨m + 2, by omega, by simp⟩ fun i hi hXi ↦ ?_
  · split_ifs <;> omega
  · obtain ⟨k, hk'⟩ := k
    dsimp only at hk
    subst hk
    obtain rfl | h := eq_or_ne i (m + 4)
    · refine ⟨[m + 2], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h1 := eq_or_ne i (m + 3)
    · refine ⟨[m + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h2 := eq_or_ne i (m + 2)
    · refine ⟨[m + 1, m + 4], by nbrs, by nbrs, ?_⟩
      entries
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    obtain rfl | h3 := eq_or_ne i (m + 1)
    · refine ⟨[m, m + 2, m + 3], by nbrs, by nbrs, ?_⟩
      entries
      omega
    obtain rfl | h4 := eq_or_ne i m
    · refine ⟨[i + 1], by nbrs, by nbrs, ?_⟩
      entries
      omega
    · exfalso
      revert hXi
      entries
      omega

/-- The two short arms of `D_n` can be exchanged. -/
lemma hasType_D_swap {a b : ℤ} (k' : Fin (m + 4)) (hk : k.val = m + 3) (hk' : k'.val = m + 2) :
    HasType (ext (CartanMatrix.D (m + 4)) k a b) (ext (CartanMatrix.D (m + 4)) k' a b) := by
  refine hasType_of_nat (ext_D_eq k a b) (ext_D_eq k' a b) (fun i ↦ if i = m + 2 then m + 3 else if i = m + 3 then m + 2 else i) (fun i hi ↦ ?_)
    (fun i hi j hj hij ↦ ?_) fun i hi j hj ↦ ?_
  · split_ifs <;> omega
  · split_ifs at hij <;> omega
  · rw [hk, hk']
    obtain rfl | h1 := eq_or_ne i (m + 2)
    · obtain rfl | h2 := eq_or_ne j (m + 2)
      · entries
      obtain rfl | h3 := eq_or_ne j (m + 3)
      · entries
      obtain rfl | h4 := eq_or_ne j (m + 4)
      · entries
      obtain rfl | h5 := eq_or_ne j (m + 1)
      · entries
      · entries
    obtain rfl | h1' := eq_or_ne i (m + 3)
    · obtain rfl | h2 := eq_or_ne j (m + 2)
      · entries
      obtain rfl | h3 := eq_or_ne j (m + 3)
      · entries
      obtain rfl | h4 := eq_or_ne j (m + 4)
      · entries
      obtain rfl | h5 := eq_or_ne j (m + 1)
      · entries
      · entries
    obtain rfl | h2 := eq_or_ne j (m + 2)
    · obtain rfl | h4 := eq_or_ne i (m + 4)
      · entries
      obtain rfl | h5 := eq_or_ne i (m + 1)
      · entries
      · entries
    obtain rfl | h3 := eq_or_ne j (m + 3)
    · obtain rfl | h4 := eq_or_ne i (m + 4)
      · entries
      obtain rfl | h5 := eq_or_ne i (m + 1)
      · entries
      · entries
    simp (disch := omega) only [ite_eq_right]
    obtain rfl | h4 := eq_or_ne i (m + 4) <;> obtain rfl | h5 := eq_or_ne j (m + 4)
    · entries
    · entries
    · entries
    · simp (disch := omega) only [natExt, ite_eq_left]

/-- Adding a vertex to `D_n`, `n ≥ 4`. -/
theorem listed_or_bad_D {a b : ℤ} (hab : LinkPair a b) :
    IsListed (ext (CartanMatrix.D (m + 4)) k a b) ∨ Bad (ext (CartanMatrix.D (m + 4)) k a b) := by
  -- not the last short arm
  suffices H : ∀ k : Fin (m + 4), k.val ≤ m + 2 → IsListed (ext (CartanMatrix.D (m + 4)) k a b) ∨ Bad (ext (CartanMatrix.D (m + 4)) k a b) by
    by_cases hk : k.val ≤ m + 2
    · exact H k hk
    · have h1 := hasType_D_swap (a := a) (b := b) k ⟨m + 2, by omega⟩ (by omega) rfl
      exact (H ⟨m + 2, by omega⟩ le_rfl).imp h1.isListed h1.bad
  intro k hk2
  rcases hab with ⟨rfl, rfl⟩ | h | h | h | h
  · by_cases h0 : k.val = 0
    · -- `D_{n+1}`
      refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨m + 4 + 1, by omega, hasType_of_nat (ext_D_eq k (-1) (-1)) (D_eq (by omega))
        (fun i ↦ if i = 0 then m + 4 else i - 1) (fun i hi ↦ ?_) (fun i hi j hj hij ↦ ?_) fun i hi j hj ↦ ?_⟩))))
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
          rw [ite_eq_right (by omega), ite_eq_right (by omega), natExt, ite_eq_left (by omega), ite_eq_left (by omega), tD, tD]
          split_ifs <;> omega
    by_cases h1 : k.val ≤ m + 1
    · exact Or.inr (bad_D_middle k h1 (by omega))
    by_cases hm : 4 ≤ m
    · exact Or.inr (bad_D_short k (by omega) hm)
    · left
      have h5 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases h5 with rfl | rfl | rfl | rfl
      · obtain rfl : k = 2 := Fin.ext (by change k.val = 2; omega)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨5, by omega, HasType.of_injective ![4, 2, 1, 0, 3] (by decide) (fun i ↦ by fin_cases i <;> decide)⟩)))
      · obtain rfl : k = 3 := Fin.ext (by change k.val = 3; omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (HasType.of_injective ![0, 4, 1, 2, 3, 5] (by decide) (fun i ↦ by fin_cases i <;> decide))))))
      · obtain rfl : k = 4 := Fin.ext (by change k.val = 4; omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (HasType.of_injective ![6, 5, 4, 3, 2, 1, 0] (by decide) (fun i ↦ by fin_cases i <;> decide)))))))
      · obtain rfl : k = 5 := Fin.ext (by change k.val = 5; omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (HasType.of_injective ![7, 6, 5, 4, 3, 2, 1, 0] (by decide) (fun i ↦ by fin_cases i <;> decide))))))))
  · by_cases h1 : k.val ≤ m + 1
    · exact Or.inr (bad_D_double k h1 (Or.inl h))
    · exact Or.inr (bad_D_double_short k (by omega) (Or.inl h))
  · by_cases h1 : k.val ≤ m + 1
    · exact Or.inr (bad_D_double k h1 (Or.inr h))
    · exact Or.inr (bad_D_double_short k (by omega) (Or.inr h))
  all_goals
    right
    obtain ⟨k, hk⟩ := k
    dsimp only at hk2
    obtain ⟨u, hu, huk, hu'⟩ : ∃ u, u < m + 4 ∧ u ≠ k ∧ ((k = 0 ∧ u = 1) ∨ (u + 1 = k ∧ k ≤ m + 1) ∨ (k = m + 2 ∧ u = m + 1)) := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact ⟨1, by omega, by omega, by omega⟩
      · by_cases h1 : k ≤ m + 1
        · exact ⟨k - 1, by omega, by omega, by omega⟩
        · exact ⟨m + 1, by omega, by omega, by omega⟩
    refine ext_bad_of_triple (u := ⟨u, hu⟩) (CartanMatrix.D_diag _) (CartanMatrix.D_off_diag_nonpos _) (fun h0 ↦ huk (congrArg Fin.val h0)) ?_ ?_ ?_
    · rw [D_eq (by omega), tD]
      dsimp only
      split_ifs <;> omega
    · rw [D_eq (by omega), tD]
      dsimp only
      split_ifs <;> omega
    · first | exact Or.inl h | exact Or.inr h

end TypeD

section Main

/-- A matrix is connected, if the vertices are not a disjoint union of two nonempty sets without links between them. -/
def IsConn {Δ : Type*} (A : Matrix Δ Δ ℤ) : Prop := ∀ s : Set Δ, (∀ i ∈ s, ∀ j ∉ s, A i j = 0) → s = ∅ ∨ s = univ

/-- A submatrix of a finite Cartan matrix, for some of the vertices. -/
lemma isFiniteCartan_submatrix {Δ Δ' : Type*} [Fintype Δ] [DecidableEq Δ] [Fintype Δ'] [DecidableEq Δ'] {A : Matrix Δ Δ ℤ} (hA : A.IsFiniteCartan)
    {f : Δ' → Δ} (hf : Function.Injective f) : (A.submatrix f f).IsFiniteCartan where
  diag i := hA.diag _
  offDiag_nonpos i j hij := hA.offDiag_nonpos _ _ (hf.ne hij)
  zero_comm i j := hA.zero_comm _ _
  exists_posDef := by
    obtain ⟨d, hd, h⟩ := hA.exists_posDef
    refine ⟨d ∘ f, fun i ↦ hd _, ?_⟩
    have h1 : diagonal (d ∘ f) * A.submatrix f f = (diagonal d * A).submatrix f f := by
      ext i j
      rw [diagonal_mul, submatrix_apply, submatrix_apply, diagonal_mul]
      rfl
    rw [h1]
    exact h.submatrix hf

/-- The entries of a finite Cartan matrix at a link. -/
lemma linkPair_of_ne_zero {Δ : Type*} [Fintype Δ] [DecidableEq Δ] {A : Matrix Δ Δ ℤ} (hA : A.IsFiniteCartan) {i j : Δ} (hij : i ≠ j)
    (h : A i j ≠ 0) : LinkPair (A i j) (A j i) := by
  have h1 : A i j ≤ -1 := by
    have := hA.offDiag_nonpos i j hij
    omega
  have h2 : A j i ≤ -1 := by
    have h3 := hA.offDiag_nonpos j i hij.symm
    have h4 : A j i ≠ 0 := fun h0 ↦ h ((hA.zero_comm i j).mpr h0)
    omega
  have h3 : A i j * A j i ≤ 3 := by
    by_contra hlt
    push Not at hlt
    refine not_bad hA ⟨fun l ↦ if l = i then -A i j else if l = j then 2 else 0, fun l ↦ ?_, ⟨j, ?_⟩, fun l hl ↦ ?_⟩
    · dsimp only
      split_ifs <;> omega
    · dsimp only
      rw [ite_eq_right hij.symm, ite_eq_left rfl]
      norm_num
    · dsimp only at hl
      have hx (l : Δ) : 0 ≤ if l = i then -A i j else if l = j then 2 else 0 := by split_ifs <;> omega
      by_cases hli : l = i
      · subst hli
        refine row_one hA.diag hA.offDiag_nonpos hx hij.symm ?_
        rw [ite_eq_left rfl, ite_eq_right hij.symm, ite_eq_left rfl]
        omega
      by_cases hlj : l = j
      · subst hlj
        refine row_one hA.diag hA.offDiag_nonpos hx hij ?_
        rw [ite_eq_left rfl, ite_eq_right hli, ite_eq_left rfl]
        linarith
      · rw [ite_eq_right hli, ite_eq_right hlj] at hl
        exact absurd hl (lt_irrefl 0)
  have h4 : -3 ≤ A i j := by nlinarith
  have h5 : -3 ≤ A j i := by nlinarith
  generalize A i j = a at *
  generalize A j i = b at *
  have ha : a = -1 ∨ a = -2 ∨ a = -3 := by omega
  have hb : b = -1 ∨ b = -2 ∨ b = -3 := by omega
  rw [LinkPair]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega

/-- The classification of Cartan matrices (XXI 7.4.6): a connected finite Cartan matrix with at least one vertex has one of the types `A_n` (`n ≥ 1`),
`B_n` (`n ≥ 2`), `C_n` (`n ≥ 3`), `D_n` (`n ≥ 4`), `E_6`, `E_7`, `E_8`, `F_4`, `G_2`. -/
theorem isListed_of_isFiniteCartan {Δ : Type*} [Fintype Δ] [DecidableEq Δ] [Nonempty Δ] {A : Matrix Δ Δ ℤ} (hA : A.IsFiniteCartan) (hc : IsConn A) :
    IsListed A := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card Δ = n + 1 := ⟨Fintype.card Δ - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  induction n generalizing Δ with
  | zero =>
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hn
    refine Or.inl ⟨1, le_rfl, fun _ ↦ i₀, ⟨fun i j _ ↦ Subsingleton.elim i j, fun i ↦ ⟨0, (hi₀ i).symm⟩⟩, fun i j ↦ ?_⟩
    rw [hA.diag, Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  | succ n ih =>
    -- a vertex with at most one neighbour
    obtain ⟨v, hv⟩ : ∃ v, 0 < ∑ j, A v j * 1 := by
      by_contra! h
      exact not_bad hA ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ⟨Classical.arbitrary Δ, one_ne_zero⟩, fun i _ ↦ h i⟩
    have huniq : ∀ j k, j ≠ v → k ≠ v → A v j ≠ 0 → A v k ≠ 0 → j = k := fun j k hj hk hj0 hk0 ↦ by
      by_contra hjk
      refine hv.not_ge (row_two hA.diag hA.offDiag_nonpos (fun _ ↦ zero_le_one) hj hk hjk ?_)
      have h1 := hA.offDiag_nonpos v j hj.symm
      have h2 := hA.offDiag_nonpos v k hk.symm
      omega
    obtain ⟨k, hkv, hk⟩ : ∃ k, k ≠ v ∧ A v k ≠ 0 := by
      by_contra! h
      rcases hc {v} (fun i hi j hj ↦ by rw [mem_singleton_iff.mp hi]; exact h j hj) with h1 | h1
      · exact absurd h1 (singleton_ne_empty v)
      · have h2 : Fintype.card Δ ≤ 1 := Fintype.card_le_one_iff.mpr fun x y ↦ by
          have hx : x ∈ ({v} : Set Δ) := h1 ▸ mem_univ x
          have hy : y ∈ ({v} : Set Δ) := h1 ▸ mem_univ y
          rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]
        omega
    have hzero (j : Δ) (hj : j ≠ v) (hjk : j ≠ k) : A v j = 0 := by
      by_contra h0
      exact hjk (huniq j k hj hkv h0 hk)
    have hzero' (j : Δ) (hj : j ≠ v) (hjk : j ≠ k) : A j v = 0 := (hA.zero_comm v j).mp (hzero j hj hjk)
    -- the other vertices
    let Δ' := {x : Δ // x ≠ v}
    let A' : Matrix Δ' Δ' ℤ := A.submatrix Subtype.val Subtype.val
    have hA' : A'.IsFiniteCartan := isFiniteCartan_submatrix hA Subtype.val_injective
    have hcard : Fintype.card Δ' = n + 1 := by
      have h1 : Fintype.card Δ' = Fintype.card Δ - 1 := by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    have : Nonempty Δ' := ⟨⟨k, hkv⟩⟩
    have hc' : IsConn A' := fun s hs ↦ by
      by_cases hks : (⟨k, hkv⟩ : Δ') ∈ s
      · have h0 : ∀ i ∈ Subtype.val '' s ∪ {v}, ∀ j ∉ Subtype.val '' s ∪ {v}, A i j = 0 := by
          intro i hi j hj
          have hjv : j ≠ v := fun h ↦ hj (Or.inr h)
          have hjs : (⟨j, hjv⟩ : Δ') ∉ s := fun h ↦ hj (Or.inl ⟨_, h, rfl⟩)
          rcases hi with ⟨y, hy, rfl⟩ | hi
          · exact hs y hy ⟨j, hjv⟩ hjs
          · rw [mem_singleton_iff.mp hi]
            refine hzero j hjv fun h ↦ hjs ?_
            subst h
            exact hks
        rcases hc (Subtype.val '' s ∪ {v}) h0 with h1 | h1
        · exact absurd h1 (Nonempty.ne_empty ⟨v, Or.inr rfl⟩)
        · refine Or.inr (eq_univ_of_forall fun x ↦ ?_)
          have hx : x.1 ∈ Subtype.val '' s ∪ {v} := h1 ▸ mem_univ _
          rcases hx with ⟨y, hy, hyx⟩ | hx
          · rwa [← Subtype.ext hyx]
          · exact absurd hx x.2
      · have h0 : ∀ i ∈ Subtype.val '' s, ∀ j ∉ Subtype.val '' s, A i j = 0 := by
          rintro _ ⟨y, hy, rfl⟩ j hj
          by_cases hjv : j = v
          · rw [hjv]
            refine hzero' y.1 y.2 fun h ↦ hks ?_
            rwa [← show y = ⟨k, hkv⟩ from Subtype.ext h]
          · exact hs y hy ⟨j, hjv⟩ fun h ↦ hj ⟨_, h, rfl⟩
        rcases hc (Subtype.val '' s) h0 with h1 | h1
        · exact Or.inl (image_eq_empty.mp h1)
        · have hv' : v ∈ Subtype.val '' s := h1 ▸ mem_univ v
          obtain ⟨y, -, hy⟩ := hv'
          exact absurd hy y.2
    have hL : IsListed A' := ih hA' hc' hcard
    -- the whole matrix is an extension
    have hlink : LinkPair (A k v) (A v k) := linkPair_of_ne_zero hA hkv fun h0 ↦ hk ((hA.zero_comm k v).mp h0)
    have key {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} (hM : HasType A' M) : ∃ k₀ : Fin m, HasType A (ext M k₀ (A k v) (A v k)) := by
      obtain ⟨g, hg, hgM⟩ := hM
      obtain ⟨k₀, hk₀⟩ := hg.2 ⟨k, hkv⟩
      have hk₀' : (g k₀).1 = k := congrArg Subtype.val hk₀
      have hgk (i : Fin m) (hi : i ≠ k₀) : (g i).1 ≠ k := fun h ↦ hi (hg.1 (Subtype.ext (h.trans hk₀'.symm)))
      refine ⟨k₀, fun i ↦ if hi : i.val < m then (g ⟨i.val, hi⟩).1 else v, ⟨fun i j hij ↦ ?_, fun x ↦ ?_⟩, fun i j ↦ ?_⟩
      · dsimp only at hij
        split_ifs at hij with h1 h2 h2
        · exact Fin.ext (Fin.mk.inj_iff.mp (hg.1 (Subtype.ext hij)))
        · exact absurd hij (g _).2
        · exact absurd hij.symm (g _).2
        · exact Fin.ext (by omega)
      · by_cases hx : x = v
        · exact ⟨Fin.last m, by dsimp only; rw [dite_eq_right (show ¬ (Fin.last m).val < m from lt_irrefl m), hx]⟩
        · obtain ⟨i, hi⟩ := hg.2 ⟨x, hx⟩
          refine ⟨i.castSucc, ?_⟩
          dsimp only
          rw [dite_eq_left (show i.castSucc.val < m from i.2)]
          exact congrArg Subtype.val hi
      · rw [ext, of_apply]
        dsimp only
        by_cases h1 : i.val < m <;> by_cases h2 : j.val < m
        · rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h1, dite_eq_left h2]
          exact hgM _ _
        · rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h1, dite_eq_right h2]
          by_cases h3 : i.val = k₀.val
          · rw [ite_eq_left h3, show (⟨i.val, h1⟩ : Fin m) = k₀ from Fin.ext h3, hk₀']
          · rw [ite_eq_right h3]
            exact hzero' _ (g _).2 (hgk _ fun h4 ↦ h3 (congrArg Fin.val h4))
        · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, ite_eq_left h2]
          by_cases h3 : j.val = k₀.val
          · rw [ite_eq_left h3, show (⟨j.val, h2⟩ : Fin m) = k₀ from Fin.ext h3, hk₀']
          · rw [ite_eq_right h3]
            exact hzero _ (g _).2 (hgk _ fun h4 ↦ h3 (congrArg Fin.val h4))
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, ite_eq_right h2]
          exact hA.diag v
    have done {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} (hM : HasType A' M)
        (h : ∀ k₀ : Fin m, IsListed (ext M k₀ (A k v) (A v k)) ∨ Bad (ext M k₀ (A k v) (A v k))) : IsListed A := by
      obtain ⟨k₀, hk₀⟩ := key hM
      exact (h k₀).elim hk₀.isListed fun hb ↦ absurd (hk₀.bad hb) (not_bad hA)
    rcases hL with ⟨m, hm, h1⟩ | ⟨m, hm, h1⟩ | ⟨m, hm, h1⟩ | ⟨m, hm, h1⟩ | h1 | h1 | h1 | h1 | h1
    · exact done h1 fun k₀ ↦ listed_or_bad_A k₀ hlink
    · exact done h1 fun k₀ ↦ listed_or_bad_B k₀ hm hlink
    · exact done h1 fun k₀ ↦ listed_or_bad_C k₀ hm hlink
    · obtain ⟨l, rfl⟩ : ∃ l, m = l + 4 := ⟨m - 4, by omega⟩
      exact done h1 fun k₀ ↦ listed_or_bad_D k₀ hlink
    · exact done h1 fun k₀ ↦ listed_or_bad_E6 k₀ hlink
    · exact done h1 fun k₀ ↦ listed_or_bad_E7 k₀ hlink
    · exact done h1 fun k₀ ↦ listed_or_bad_E8 k₀ hlink
    · exact done h1 fun k₀ ↦ listed_or_bad_F4 k₀ hlink
    · exact done h1 fun k₀ ↦ listed_or_bad_G2 k₀ hlink

end Main

end CartanRoots
