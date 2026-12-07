/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.RootSystem.OfCartanMatrix

/-!
# The classification of Cartan matrices: adding one vertex

* `Bad A`: there is a vector `x ≥ 0`, not zero, such that `∑ A_ij x_j ≤ 0` for all `i` with `x_i > 0`. A finite Cartan matrix is not bad (`not_bad`).
* `ext T k a b`: the matrix `T` with one more vertex, which is linked to the vertex `k` only.
* `HasType A M`: `A` is the matrix `M` after a numbering of the vertices. `IsListed A`: `A` has one of the types `A_n`, `B_n`, `C_n`, `D_n`, `E_6`, `E_7`,
  `E_8`, `F_4`, `G_2`.
* `listed_or_bad_E6` and so on: if `T` is `E_6`, `E_7`, `E_8`, `F_4` or `G_2`, then `ext T k a b` is listed or bad.

The families are in `CartanClassificationFamilies`. The theorem is in `CartanClassificationMain`.
-/

open Matrix Set

namespace CartanRoots

section Bad

variable {Δ : Type*} [Fintype Δ] {A : Matrix Δ Δ ℤ}

/-- There is a vector `x ≥ 0`, not zero, such that `∑ A_ij x_j ≤ 0` for all `i` with `x_i > 0`. -/
def Bad (A : Matrix Δ Δ ℤ) : Prop := ∃ x : Δ → ℤ, (∀ i, 0 ≤ x i) ∧ (∃ i, x i ≠ 0) ∧ ∀ i, 0 < x i → ∑ j, A i j * x j ≤ 0

/-- A finite Cartan matrix is not bad: the form would not be positive on `x`. -/
theorem not_bad [DecidableEq Δ] (hA : A.IsFiniteCartan) : ¬ Bad A := by
  rintro ⟨x, hx, ⟨i, hi⟩, h⟩
  have h1 : 0 < form hA x x := form_pos hA fun h0 ↦ hi (congrFun h0 i)
  refine h1.not_ge (Finset.sum_nonpos fun j _ ↦ ?_)
  rcases (hx j).eq_or_lt with h2 | h2
  · rw [← h2, mul_zero, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (len_pos hA j).le h2.le) (h j h2)

variable [DecidableEq Δ] (hd : ∀ i, A i i = 2) (ho : ∀ i j, i ≠ j → A i j ≤ 0) {x : Δ → ℤ} (hx : ∀ i, 0 ≤ x i)

include hd ho hx in
/-- A row sum is at most the sum over the diagonal entry and some other entries. -/
lemma sum_row_le {i : Δ} (S : Finset Δ) (hi : i ∉ S) : ∑ j, A i j * x j ≤ 2 * x i + ∑ j ∈ S, A i j * x j := by
  rw [← Finset.sum_add_sum_compl (insert i S), Finset.sum_insert hi, hd]
  refine add_le_iff_nonpos_right _ |>.mpr (Finset.sum_nonpos fun j hj ↦ ?_)
  have hij : i ≠ j := fun h ↦ by
    subst h
    exact (Finset.mem_compl.mp hj) (Finset.mem_insert_self i S)
  exact mul_nonpos_of_nonpos_of_nonneg (ho i j hij) (hx j)

include hd ho hx in
lemma row_one {i j : Δ} (hj : j ≠ i) (h : 2 * x i + A i j * x j ≤ 0) : ∑ j, A i j * x j ≤ 0 := by
  refine (sum_row_le hd ho hx {j} (by simpa using hj.symm)).trans ?_
  rwa [Finset.sum_singleton]

include hd ho hx in
lemma row_two {i j k : Δ} (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) (h : 2 * x i + (A i j * x j + A i k * x k) ≤ 0) : ∑ j, A i j * x j ≤ 0 := by
  refine (sum_row_le hd ho hx {j, k} (by simp [hj.symm, hk.symm])).trans ?_
  rwa [Finset.sum_pair hjk]

include hd ho hx in
lemma row_three {i j k l : Δ} (hj : j ≠ i) (hk : k ≠ i) (hl : l ≠ i) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (h : 2 * x i + (A i j * x j + (A i k * x k + A i l * x l)) ≤ 0) : ∑ j, A i j * x j ≤ 0 := by
  refine (sum_row_le hd ho hx {j, k, l} (by simp [hj.symm, hk.symm, hl.symm])).trans ?_
  rwa [Finset.sum_insert (by simp [hjk, hjl]), Finset.sum_pair hkl]

include hd ho hx in
lemma row_four {i j k l m : Δ} (hj : j ≠ i) (hk : k ≠ i) (hl : l ≠ i) (hm : m ≠ i) (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m) (hkl : k ≠ l)
    (hkm : k ≠ m) (hlm : l ≠ m) (h : 2 * x i + (A i j * x j + (A i k * x k + (A i l * x l + A i m * x m))) ≤ 0) : ∑ j, A i j * x j ≤ 0 := by
  refine (sum_row_le hd ho hx {j, k, l, m} (by simp [hj.symm, hk.symm, hl.symm, hm.symm])).trans ?_
  rwa [Finset.sum_insert (by simp [hjk, hjl, hjm]), Finset.sum_insert (by simp [hkl, hkm]), Finset.sum_pair hlm]

end Bad

section Types

variable {Δ : Type*}

/-- The matrix `A` is `M`, after a numbering of the vertices. -/
def HasType (A : Matrix Δ Δ ℤ) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ g : Fin m → Δ, Function.Bijective g ∧ ∀ i j, A (g i) (g j) = M i j

/-- The matrix has one of the types of the list. -/
def IsListed (A : Matrix Δ Δ ℤ) : Prop :=
  (∃ n, 1 ≤ n ∧ HasType A (CartanMatrix.A n)) ∨ (∃ n, 2 ≤ n ∧ HasType A (CartanMatrix.B n)) ∨ (∃ n, 3 ≤ n ∧ HasType A (CartanMatrix.C n)) ∨
    (∃ n, 4 ≤ n ∧ HasType A (CartanMatrix.D n)) ∨ HasType A (CartanMatrix.E 6) ∨ HasType A (CartanMatrix.E 7) ∨ HasType A (CartanMatrix.E 8) ∨
    HasType A CartanMatrix.F₄ ∨ HasType A CartanMatrix.G₂

lemma HasType.trans {A : Matrix Δ Δ ℤ} {m m' : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {M' : Matrix (Fin m') (Fin m') ℤ} (h : HasType A M)
    (h' : HasType M M') : HasType A M' := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', hg', h'⟩ := h'
  exact ⟨g ∘ g', hg.comp hg', fun i j ↦ (h _ _).trans (h' i j)⟩

lemma HasType.isListed {A : Matrix Δ Δ ℤ} {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} (h : HasType A M) (hM : IsListed M) : IsListed A := by
  rcases hM with ⟨n, hn, h1⟩ | ⟨n, hn, h1⟩ | ⟨n, hn, h1⟩ | ⟨n, hn, h1⟩ | h1 | h1 | h1 | h1 | h1
  · exact Or.inl ⟨n, hn, h.trans h1⟩
  · exact Or.inr (Or.inl ⟨n, hn, h.trans h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n, hn, h.trans h1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn, h.trans h1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans h1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans h1))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans h1)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans h1))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h.trans h1))))))))

lemma HasType.bad [Fintype Δ] {A : Matrix Δ Δ ℤ} {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} (h : HasType A M) (hM : Bad M) : Bad A := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨x, hx, ⟨i, hi⟩, hb⟩ := hM
  let e := Equiv.ofBijective g hg
  have he (j : Fin m) : e.symm (g j) = j := e.symm_apply_apply j
  refine ⟨x ∘ e.symm, fun j ↦ hx _, ⟨g i, by rwa [Function.comp_apply, he]⟩, fun j hj ↦ ?_⟩
  obtain ⟨j, rfl⟩ := hg.2 j
  rw [Function.comp_apply, he] at hj
  refine le_trans (le_of_eq ?_) (hb j hj)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Function.comp_apply, e.symm_apply_apply]
  exact congrArg (· * x l) (h j l)

lemma HasType.of_injective {m : ℕ} {A M : Matrix (Fin m) (Fin m) ℤ} (g : Fin m → Fin m) (hg : Function.Injective g) (h : ∀ i j, A (g i) (g j) = M i j) :
    HasType A M := ⟨g, Finite.injective_iff_bijective.mp hg, h⟩

lemma HasType.refl {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : HasType M M := ⟨id, Function.bijective_id, fun _ _ ↦ rfl⟩

lemma HasType.of_eq {m : ℕ} {A M : Matrix (Fin m) (Fin m) ℤ} (h : ∀ i j, A i j = M i j) : HasType A M := ⟨id, Function.bijective_id, h⟩

end Types

section Extension

/-- The matrix `T` with one more vertex (the last one), linked to the vertex `k` only. The new entries are `a` (row `k`) and `b` (the new row). -/
def ext {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) (a b : ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  .of fun i j ↦ if hi : i.val < n then (if hj : j.val < n then T ⟨i.val, hi⟩ ⟨j.val, hj⟩ else if i.val = k.val then a else 0)
    else if j.val < n then (if j.val = k.val then b else 0) else 2

/-- The possible pairs of entries at a link. -/
def LinkPair (a b : ℤ) : Prop := (a = -1 ∧ b = -1) ∨ (a = -2 ∧ b = -1) ∨ (a = -1 ∧ b = -2) ∨ (a = -3 ∧ b = -1) ∨ (a = -1 ∧ b = -3)

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {k : Fin n} {a b : ℤ}

lemma ext_diag (hd : ∀ i, T i i = 2) (i : Fin (n + 1)) : ext T k a b i i = 2 := by
  rw [ext, of_apply]
  split_ifs with h
  · exact hd _
  · rfl

lemma ext_offDiag (ho : ∀ i j, i ≠ j → T i j ≤ 0) (ha : a ≤ 0) (hb : b ≤ 0) (i j : Fin (n + 1)) (hij : i ≠ j) : ext T k a b i j ≤ 0 := by
  rw [ext, of_apply]
  split_ifs with h1 h2 h3 h4 h5
  · exact ho _ _ fun h ↦ hij (Fin.ext (Fin.mk.inj_iff.mp h))
  · exact ha
  · exact le_rfl
  · exact hb
  · exact le_rfl
  · exact absurd (Fin.ext (by omega)) hij

lemma LinkPair.nonpos (h : LinkPair a b) : a ≤ 0 ∧ b ≤ 0 := by
  rcases h with h | h | h | h | h <;> omega

/-- A triple link with another neighbour is bad. -/
lemma ext_bad_of_triple (hd : ∀ i, T i i = 2) (ho : ∀ i j, i ≠ j → T i j ≤ 0) {u : Fin n} (hu : u ≠ k) (h1 : T k u ≤ -1) (h2 : T u k ≤ -1)
    (hab : (a = -3 ∧ b = -1) ∨ (a = -1 ∧ b = -3)) : Bad (ext T k a b) := by
  have hnp : a ≤ 0 ∧ b ≤ 0 := by omega
  have hd' := ext_diag (k := k) (a := a) (b := b) hd
  have ho' := ext_offDiag (k := k) ho hnp.1 hnp.2
  let v : Fin (n + 1) := Fin.last n
  have huk : u.castSucc ≠ k.castSucc := fun h ↦ hu (Fin.castSucc_injective n h)
  have hku : k.castSucc ≠ u.castSucc := huk.symm
  have hvk : v ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
  have hvu : v ≠ u.castSucc := (Fin.castSucc_lt_last u).ne'
  have e1 : ext T k a b k.castSucc u.castSucc = T k u := by
    rw [ext, of_apply, dite_eq_left (show k.castSucc.val < n from k.2), dite_eq_left (show u.castSucc.val < n from u.2)]
    rfl
  have e2 : ext T k a b u.castSucc k.castSucc = T u k := by
    rw [ext, of_apply, dite_eq_left (show u.castSucc.val < n from u.2), dite_eq_left (show k.castSucc.val < n from k.2)]
    rfl
  have e3 : ext T k a b k.castSucc v = a := by
    rw [ext, of_apply, dite_eq_left (show k.castSucc.val < n from k.2), dite_eq_right (show ¬ v.val < n from lt_irrefl n), ite_eq_left (show k.castSucc.val = k.val from rfl)]
  have e4 : ext T k a b v k.castSucc = b := by
    rw [ext, of_apply, dite_eq_right (show ¬ v.val < n from lt_irrefl n), ite_eq_left (show k.castSucc.val < n from k.2), ite_eq_left (show k.castSucc.val = k.val from rfl)]
  let x : Fin (n + 1) → ℤ := fun i ↦ if i = k.castSucc then 2 else if i = u.castSucc then 1 else if i = v then -b else 0
  have hxk : x k.castSucc = 2 := ite_eq_left rfl
  have hxu : x u.castSucc = 1 := by rw [show x u.castSucc = if u.castSucc = k.castSucc then 2 else if u.castSucc = u.castSucc then 1 else if u.castSucc = v then -b else 0 from rfl,
    ite_eq_right huk, ite_eq_left rfl]
  have hxv : x v = -b := by rw [show x v = if v = k.castSucc then 2 else if v = u.castSucc then 1 else if v = v then -b else 0 from rfl,
    ite_eq_right hvk, ite_eq_right hvu, ite_eq_left rfl]
  have hx (i) : 0 ≤ x i := by
    change 0 ≤ if i = k.castSucc then (2 : ℤ) else if i = u.castSucc then 1 else if i = v then -b else 0
    split_ifs <;> omega
  refine ⟨x, hx, ⟨k.castSucc, by rw [hxk]; norm_num⟩, fun i hi ↦ ?_⟩
  by_cases hik : i = k.castSucc
  · subst hik
    refine row_two hd' ho' hx huk hvk hvu.symm ?_
    rw [hxk, hxu, hxv, e1, e3]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  by_cases hiu : i = u.castSucc
  · subst hiu
    refine row_one hd' ho' hx hku ?_
    rw [hxk, hxu, e2]
    omega
  by_cases hiv : i = v
  · subst hiv
    refine row_one hd' ho' hx hvk.symm ?_
    rw [hxk, hxv, e4]
    omega
  · have h0 : x i = 0 := by
      change (if i = k.castSucc then (2 : ℤ) else if i = u.castSucc then 1 else if i = v then -b else 0) = 0
      rw [ite_eq_right hik, ite_eq_right hiu, ite_eq_right hiv]
    omega

end Extension

section Exceptional

/-- Adding a vertex to `G_2`. -/
theorem listed_or_bad_G2 (k : Fin 2) {a b : ℤ} (hab : LinkPair a b) : IsListed (ext CartanMatrix.G₂ k a b) ∨ Bad (ext CartanMatrix.G₂ k a b) := by
  right
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k
  · exact ⟨![2, 1, 1], by decide⟩
  · exact ⟨![3, 2, 1], by decide⟩
  · exact ⟨![2, 1, 1], by decide⟩
  · exact ⟨![3, 2, 1], by decide⟩
  · exact ⟨![2, 1, 2], by decide⟩
  · exact ⟨![3, 2, 2], by decide⟩
  · exact ⟨![2, 1, 1], by decide⟩
  · exact ⟨![3, 2, 1], by decide⟩
  · exact ⟨![2, 1, 3], by decide⟩
  · exact ⟨![3, 2, 3], by decide⟩

/-- Adding a vertex to `F_4`. -/
theorem listed_or_bad_F4 (k : Fin 4) {a b : ℤ} (hab : LinkPair a b) : IsListed (ext CartanMatrix.F₄ k a b) ∨ Bad (ext CartanMatrix.F₄ k a b) := by
  right
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h
  · fin_cases k
    · exact ⟨![2, 3, 2, 1, 1], by decide⟩
    · exact ⟨![1, 2, 1, 0, 1], by decide⟩
    · exact ⟨![0, 2, 2, 1, 1], by decide⟩
    · exact ⟨![2, 4, 3, 2, 1], by decide⟩
  · fin_cases k
    · exact ⟨![2, 2, 1, 0, 1], by decide⟩
    · exact ⟨![0, 2, 1, 0, 1], by decide⟩
    · exact ⟨![0, 2, 2, 0, 1], by decide⟩
    · exact ⟨![0, 2, 2, 2, 1], by decide⟩
  · fin_cases k
    · exact ⟨![2, 2, 1, 0, 2], by decide⟩
    · exact ⟨![0, 2, 1, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 1, 1], by decide⟩
  all_goals
    have hu : ∃ u : Fin 4, u ≠ k ∧ CartanMatrix.F₄ k u ≤ -1 ∧ CartanMatrix.F₄ u k ≤ -1 := by fin_cases k <;> decide
    obtain ⟨u, hu, h1, h2⟩ := hu
    refine ext_bad_of_triple (by decide) (fun i ↦ by fin_cases i <;> decide) hu h1 h2 ?_
    first | exact Or.inl h | exact Or.inr h

/-- Adding a vertex to `E_6`. -/
theorem listed_or_bad_E6 (k : Fin 6) {a b : ℤ} (hab : LinkPair a b) : IsListed (ext (CartanMatrix.E 6) k a b) ∨ Bad (ext (CartanMatrix.E 6) k a b) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h
  · fin_cases k
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (HasType.of_injective ![5, 1, 4, 3, 2, 0, 6] (by decide) (fun i ↦ by fin_cases i <;> decide))))))))
    · exact Or.inr ⟨![1, 2, 2, 3, 2, 1, 1], by decide⟩
    · exact Or.inr ⟨![1, 1, 2, 2, 1, 0, 1], by decide⟩
    · exact Or.inr ⟨![0, 1, 1, 2, 1, 0, 1], by decide⟩
    · exact Or.inr ⟨![0, 1, 1, 2, 2, 1, 1], by decide⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (HasType.of_eq (fun i ↦ by fin_cases i <;> decide))))))))
  · right
    fin_cases k
    · exact ⟨![2, 1, 2, 2, 1, 0, 1], by decide⟩
    · exact ⟨![0, 2, 1, 2, 1, 0, 1], by decide⟩
    · exact ⟨![0, 1, 2, 2, 1, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 1], by decide⟩
  · right
    fin_cases k
    · exact ⟨![2, 1, 2, 2, 1, 0, 2], by decide⟩
    · exact ⟨![0, 2, 1, 2, 1, 0, 2], by decide⟩
    · exact ⟨![0, 1, 2, 2, 1, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 2], by decide⟩
  all_goals
    right
    have hu : ∃ u : Fin 6, u ≠ k ∧ CartanMatrix.E 6 k u ≤ -1 ∧ CartanMatrix.E 6 u k ≤ -1 := by fin_cases k <;> decide
    obtain ⟨u, hu, h1, h2⟩ := hu
    refine ext_bad_of_triple (by decide) (fun i ↦ by fin_cases i <;> decide) hu h1 h2 ?_
    first | exact Or.inl h | exact Or.inr h

/-- Adding a vertex to `E_7`. -/
theorem listed_or_bad_E7 (k : Fin 7) {a b : ℤ} (hab : LinkPair a b) : IsListed (ext (CartanMatrix.E 7) k a b) ∨ Bad (ext (CartanMatrix.E 7) k a b) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h
  · fin_cases k
    · exact Or.inr ⟨![2, 2, 3, 4, 3, 2, 1, 1], by decide⟩
    · exact Or.inr ⟨![1, 2, 2, 3, 2, 1, 0, 1], by decide⟩
    · exact Or.inr ⟨![1, 1, 2, 2, 1, 0, 0, 1], by decide⟩
    · exact Or.inr ⟨![0, 1, 1, 2, 1, 0, 0, 1], by decide⟩
    · exact Or.inr ⟨![0, 1, 1, 2, 2, 1, 0, 1], by decide⟩
    · exact Or.inr ⟨![0, 1, 1, 2, 2, 2, 1, 1], by decide⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (HasType.of_eq (fun i ↦ by fin_cases i <;> decide)))))))))
  · right
    fin_cases k
    · exact ⟨![2, 1, 2, 2, 1, 0, 0, 1], by decide⟩
    · exact ⟨![0, 2, 1, 2, 1, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 2, 2, 1, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 0, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 2, 1], by decide⟩
  · right
    fin_cases k
    · exact ⟨![2, 1, 2, 2, 1, 0, 0, 2], by decide⟩
    · exact ⟨![0, 2, 1, 2, 1, 0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 2, 2, 1, 0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 0, 0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 2, 2], by decide⟩
  all_goals
    right
    have hu : ∃ u : Fin 7, u ≠ k ∧ CartanMatrix.E 7 k u ≤ -1 ∧ CartanMatrix.E 7 u k ≤ -1 := by fin_cases k <;> decide
    obtain ⟨u, hu, h1, h2⟩ := hu
    refine ext_bad_of_triple (by decide) (fun i ↦ by fin_cases i <;> decide) hu h1 h2 ?_
    first | exact Or.inl h | exact Or.inr h

/-- Adding a vertex to `E_8`. -/
theorem listed_or_bad_E8 (k : Fin 8) {a b : ℤ} (hab : LinkPair a b) : IsListed (ext (CartanMatrix.E 8) k a b) ∨ Bad (ext (CartanMatrix.E 8) k a b) := by
  right
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h
  · fin_cases k
    · exact ⟨![2, 2, 3, 4, 3, 2, 1, 0, 1], by decide⟩
    · exact ⟨![1, 2, 2, 3, 2, 1, 0, 0, 1], by decide⟩
    · exact ⟨![1, 1, 2, 2, 1, 0, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 1, 0, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 1, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 1, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 2, 1, 1], by decide⟩
    · exact ⟨![2, 3, 4, 6, 5, 4, 3, 2, 1], by decide⟩
  · fin_cases k
    · exact ⟨![2, 1, 2, 2, 1, 0, 0, 0, 1], by decide⟩
    · exact ⟨![0, 2, 1, 2, 1, 0, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 2, 2, 1, 0, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 0, 0, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 0, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 0, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 2, 0, 1], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 2, 2, 1], by decide⟩
  · fin_cases k
    · exact ⟨![2, 1, 2, 2, 1, 0, 0, 0, 2], by decide⟩
    · exact ⟨![0, 2, 1, 2, 1, 0, 0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 2, 2, 1, 0, 0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 0, 0, 0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 0, 0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 2, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1, 2, 2, 2, 2, 2, 2], by decide⟩
  all_goals
    have hu : ∃ u : Fin 8, u ≠ k ∧ CartanMatrix.E 8 k u ≤ -1 ∧ CartanMatrix.E 8 u k ≤ -1 := by fin_cases k <;> decide
    obtain ⟨u, hu, h1, h2⟩ := hu
    refine ext_bad_of_triple (by decide) (fun i ↦ by fin_cases i <;> decide) hu h1 h2 ?_
    first | exact Or.inl h | exact Or.inr h

end Exceptional

end CartanRoots
