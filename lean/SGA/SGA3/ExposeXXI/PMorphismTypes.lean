/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.DynkinAutomorphismList
import SGA.SGA3.ExposeXXI.PMorphismLengths
import SGA.SGA3.ExposeXXI.DynkinClassification


/-!
# SGA 3, Exposé XXI, 7.5.2: the types of the `p`-morphisms with non-constant `q`

* `rootForm_eq_of_isSymm`: in an irreducible reduced datum whose Cartan matrix is symmetric (the
  types `A`, `D`, `E`), all roots have the same `ℓ`: on the simple roots by `ell_mul_cartan_symm`
  and the connectedness of the diagram, on all roots because every root is conjugate to a simple
  one (`exists_mem_support`).
* `PMorphism.q_eq_of_isSymm`, `PMorphism.hasType_of_q_ne`: so, for a `p`-morphism onto such a
  datum, `q` is constant; if `q` is not constant the target is of type `B_n`, `C_n`, `F_4` or `G_2`.

* `PMorphism.p_eq_three_of_G₂`, `PMorphism.p_eq_two_of_F₄`, `PMorphism.p_eq_two_of_B_or_C`: onto
  `G₂` (lengths in the ratio 3, `rootForm_G₂`) `p = 3`; onto `F₄`, `B_n`, `C_n` (ratio 2,
  `rootForm_F₄`, `rootForm_B`, `rootForm_C`) `p = 2`.

Missing from SGA's list: the source of each case (`B_n → C_n`, `C_n → B_n`, `F_4 → F_4`,
`G_2 → G_2`).
-/

open Matrix

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'} [Fintype ι]
  [P.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M']

/-- **XXI 7.5.2**: in an irreducible reduced root datum whose Cartan matrix is symmetric (types
`A`, `D`, `E`), all roots have the same `ℓ`. -/
theorem rootForm_eq_of_isSymm (hP : IsIrreducibleDatum P) (b : P.Base) (hsym : (cartan b).IsSymm)
    (i j : ι) : P.RootForm (P.root i) (P.root i) = P.RootForm (P.root j) (P.root j) := by
  have hsimple (k₀ : b.support) (k : b.support) :
      P.RootForm (P.root k.1) (P.root k.1) = P.RootForm (P.root k₀.1) (P.root k₀.1) := by
    let s : Set b.support := {k | P.RootForm (P.root k.1) (P.root k.1) =
      P.RootForm (P.root k₀.1) (P.root k₀.1)}
    have hs : ∀ a ∈ s, ∀ c ∉ s, cartan b a c = 0 := by
      intro a ha c hc
      by_contra h0
      apply hc
      have e := ell_mul_cartan_symm b a c
      rw [show cartan b c a = cartan b a c from congrFun (congrFun hsym a) c] at e
      have := mul_right_cancel₀ h0 e
      change _ = _
      rw [← this]
      exact ha
    rcases isConn_cartan b hP s hs with h | h
    · exact absurd (show k₀ ∈ s from rfl) (h ▸ Set.notMem_empty k₀)
    · exact (h ▸ Set.mem_univ k : k ∈ s)
  have hconj (i : ι) : ∃ k : b.support,
      P.RootForm (P.root i) (P.root i) = P.RootForm (P.root k.1) (P.root k.1) := by
    obtain ⟨w, -, k, hk, hwk⟩ := exists_mem_support b i
    refine ⟨⟨k, hk⟩, ?_⟩
    rw [← hwk]
    exact rootForm_indexEquiv w k
  obtain ⟨ki, hi⟩ := hconj i
  obtain ⟨kj, hj⟩ := hconj j
  rw [hi, hj, hsimple ki kj]

omit [Fintype ι] [P.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M'] in
/-- A matrix of a symmetric type is symmetric. -/
lemma isSymm_of_hasType (b : P.Base) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm)
    (h : CartanRoots.HasType (cartan b) A) : (cartan b).IsSymm := by
  obtain ⟨g, hg, hgA⟩ := h
  ext i j
  obtain ⟨i', rfl⟩ := hg.2 i
  obtain ⟨j', rfl⟩ := hg.2 j
  rw [Matrix.transpose_apply, hgA, hgA]
  exact congrFun (congrFun hA i') j'

section PMorphism

variable {ι₁ M₁ N₁ : Type*} [AddCommGroup M₁] [AddCommGroup N₁] {R₁ : RootDatum ι₁ M₁ N₁} {p : ℕ}
  [Module.Finite ℤ M] [Module.Finite ℤ M']

omit [Fintype ι] in
/-- **XXI 7.5.2**: for a target whose Cartan matrix is symmetric, `q` is constant. -/
theorem PMorphism.q_eq_of_isSymm [Finite ι] (f : PMorphism R₁ P p) (hp : 0 < p)
    (hP : IsIrreducibleDatum P)
    (b : P.Base) (hsym : (cartan b).IsSymm) (i j : ι) : f.q i = f.q j :=
  have := Fintype.ofFinite ι
  f.q_eq_of_ell_eq hp hP (rootForm_eq_of_isSymm hP b hsym i j)

omit [Fintype ι] in
/-- **XXI 7.5.2**: if `q` is not constant, the target is of type `B_n` (`n ≥ 2`), `C_n` (`n ≥ 3`),
`F_4` or `G_2`. -/
theorem PMorphism.hasType_of_q_ne [Finite ι] (f : PMorphism R₁ P p) (hp : 0 < p)
    (hP : IsIrreducibleDatum P)
    (b : P.Base) {i j : ι} (hne : f.q i ≠ f.q j) :
    (∃ n, 2 ≤ n ∧ CartanRoots.HasType (cartan b) (CartanMatrix.B n)) ∨
      (∃ n, 3 ≤ n ∧ CartanRoots.HasType (cartan b) (CartanMatrix.C n)) ∨
      CartanRoots.HasType (cartan b) CartanMatrix.F₄ ∨
      CartanRoots.HasType (cartan b) CartanMatrix.G₂ := by
  have : Nonempty ι := ⟨i⟩
  have hsym (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.IsSymm)
      (h : CartanRoots.HasType (cartan b) A) : False :=
    hne (f.q_eq_of_isSymm hp hP b (isSymm_of_hasType b hA h) i j)
  rcases isListed_cartan b hP with ⟨n, -, h⟩ | hB | hC | ⟨n, -, h⟩ | h | h | h | hF | hG
  · exact (hsym n _ (CartanMatrix.A_isSymm n) h).elim
  · exact Or.inl hB
  · exact Or.inr (Or.inl hC)
  · exact (hsym n _ (CartanMatrix.D_isSymm n) h).elim
  · exact (hsym 6 _ (CartanMatrix.E_isSymm 6) h).elim
  · exact (hsym 7 _ (CartanMatrix.E_isSymm 7) h).elim
  · exact (hsym 8 _ (CartanMatrix.E_isSymm 8) h).elim
  · exact Or.inr (Or.inr (Or.inl hF))
  · exact Or.inr (Or.inr (Or.inr hG))

variable [Module.Free ℤ M₁] [Module.Free ℤ N₁]

omit [Fintype ι] [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M] [Module.Finite ℤ M'] in
/-- In a datum of type `G₂`, every root has the length of one of the two simple roots, and these
are in the ratio `3`. -/
lemma rootForm_G₂ [Fintype ι] (b : P.Base)
    (h : CartanRoots.HasType (cartan b) CartanMatrix.G₂) : ∃ c : ℤ, 0 < c ∧
    ∀ k : ι, P.RootForm (P.root k) (P.root k) = c ∨ P.RootForm (P.root k) (P.root k) = 3 * c := by
  obtain ⟨g, hg, hgA⟩ := h
  refine ⟨P.RootForm (P.root (g 0).1) (P.root (g 0).1), ell_root_pos P _, fun k ↦ ?_⟩
  have key := ell_mul_cartan_symm b (g 0) (g 1)
  rw [hgA, hgA] at key
  simp only [CartanMatrix.G₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at key
  obtain ⟨w, -, k₀, hk₀, hwk⟩ := exists_mem_support b k
  obtain ⟨x, hx⟩ := hg.2 ⟨k₀, hk₀⟩
  rw [← hwk, rootForm_indexEquiv w k₀]
  fin_cases x
  · left
    rw [show k₀ = (g 0).1 from congrArg Subtype.val hx.symm]
  · right
    rw [show k₀ = (g 1).1 from congrArg Subtype.val hx.symm]
    linarith

/-- `3` does not divide a power of `2`. -/
lemma not_three_dvd_two_pow (e : ℕ) : ¬ 3 ∣ 2 ^ e := fun h ↦ by
  have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h)
  omega

omit [Fintype ι] in
/-- **XXI 7.5.2**: a `p`-morphism onto a datum of type `G₂` with `q` not constant has `p = 3`. -/
theorem PMorphism.p_eq_three_of_G₂ [Finite ι] [Finite ι₁]
    (f : PMorphism R₁ P p) (hp : 0 < p) (hP : IsIrreducibleDatum P) (b : P.Base)
    (h : CartanRoots.HasType (cartan b) CartanMatrix.G₂) {i j : ι} (hne : f.q i ≠ f.q j) :
    p = 3 := by
  have := Fintype.ofFinite ι
  obtain ⟨hp23, hq⟩ := f.p_eq_two_or_three hp hP hne
  rcases hp23 with rfl | rfl
  · exfalso
    obtain ⟨c, hc, hlen⟩ := rootForm_G₂ b h
    have hdiff : P.RootForm (P.root i) (P.root i) ≠ P.RootForm (P.root j) (P.root j) :=
      fun e ↦ hne (f.q_eq_of_ell_eq hp hP e)
    have h3 (a b' : ι) (ha : P.RootForm (P.root a) (P.root a) = c)
        (hb : P.RootForm (P.root b') (P.root b') = 3 * c)
        (hq' : (f.q a : ℤ) * P.RootForm (P.root a) (P.root a) =
          f.q b' * P.RootForm (P.root b') (P.root b')) : False := by
      rw [ha, hb] at hq'
      have h1 : (f.q a : ℤ) = 3 * f.q b' := by
        have := mul_right_cancel₀ hc.ne' (show (f.q a : ℤ) * c = (3 * f.q b') * c by linarith)
        exact this
      have h2 : f.q a = 3 * f.q b' := by exact_mod_cast h1
      exact not_three_dvd_two_pow (f.exponent a) ⟨f.q b', h2⟩
    rcases hlen i with hi | hi <;> rcases hlen j with hj | hj
    · exact hdiff (hi.trans hj.symm)
    · exact h3 i j hi hj hq
    · exact h3 j i hj hi hq.symm
    · exact hdiff (hi.trans hj.symm)
  · rfl

omit [Fintype ι] [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M] [Module.Finite ℤ M'] in
/-- In a datum of type `F₄`, every root has length `c` or `2 c`. -/
lemma rootForm_F₄ [Fintype ι] (b : P.Base)
    (h : CartanRoots.HasType (cartan b) CartanMatrix.F₄) : ∃ c : ℤ, 0 < c ∧
    ∀ k : ι, P.RootForm (P.root k) (P.root k) = c ∨ P.RootForm (P.root k) (P.root k) = 2 * c := by
  obtain ⟨g, hg, hgA⟩ := h
  refine ⟨P.RootForm (P.root (g 0).1) (P.root (g 0).1), ell_root_pos P _, fun k ↦ ?_⟩
  have k01 := ell_mul_cartan_symm b (g 0) (g 1)
  have k12 := ell_mul_cartan_symm b (g 1) (g 2)
  have k23 := ell_mul_cartan_symm b (g 2) (g 3)
  rw [hgA, hgA] at k01 k12 k23
  simp [CartanMatrix.F₄] at k01 k12 k23
  obtain ⟨w, -, k₀, hk₀, hwk⟩ := exists_mem_support b k
  obtain ⟨x, hx⟩ := hg.2 ⟨k₀, hk₀⟩
  rw [← hwk, rootForm_indexEquiv w k₀]
  fin_cases x
  · left
    rw [show k₀ = (g 0).1 from congrArg Subtype.val hx.symm]
  · left
    rw [show k₀ = (g 1).1 from congrArg Subtype.val hx.symm]
    linarith
  · right
    rw [show k₀ = (g 2).1 from congrArg Subtype.val hx.symm]
    linarith
  · right
    rw [show k₀ = (g 3).1 from congrArg Subtype.val hx.symm]
    linarith

/-- `2` does not divide a power of `3`. -/
lemma not_two_dvd_three_pow (e : ℕ) : ¬ 2 ∣ 3 ^ e := fun h ↦ by
  have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h)
  omega

lemma B_apply_succ {n m : ℕ} (hm : m + 2 < n) :
    CartanMatrix.B n ⟨m, by omega⟩ ⟨m + 1, by omega⟩ = -1 ∧
      CartanMatrix.B n ⟨m + 1, by omega⟩ ⟨m, by omega⟩ = -1 := by
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.mk.injEq]
  constructor <;> split_ifs <;> omega

lemma B_apply_last {n : ℕ} (hn : 2 ≤ n) :
    CartanMatrix.B n ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ = -2 ∧
      CartanMatrix.B n ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ = -1 := by
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.mk.injEq]
  constructor <;> split_ifs <;> omega

omit [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M] [Module.Finite ℤ M'] in
/-- In a datum of type `B_n`, `n ≥ 2`, every root has length `c` or `2 c`. -/
lemma rootForm_B (b : P.Base) {n : ℕ} (hn : 2 ≤ n)
    (h : CartanRoots.HasType (cartan b) (CartanMatrix.B n)) : ∃ c : ℤ, 0 < c ∧
    ∀ k : ι, P.RootForm (P.root k) (P.root k) = c ∨ P.RootForm (P.root k) (P.root k) = 2 * c := by
  obtain ⟨g, hg, hgA⟩ := h
  let ℓ (m : ℕ) (hm : m < n) : ℤ := P.RootForm (P.root (g ⟨m, hm⟩).1) (P.root (g ⟨m, hm⟩).1)
  have chain : ∀ m (hm : m + 2 ≤ n), ℓ m (by omega) = ℓ 0 (by omega) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have e := ell_mul_cartan_symm b (g ⟨m, by omega⟩) (g ⟨m + 1, by omega⟩)
      rw [hgA, hgA, (B_apply_succ (n := n) (m := m) (by omega)).1,
        (B_apply_succ (n := n) (m := m) (by omega)).2] at e
      rw [← ih (by omega)]
      change _ = P.RootForm (P.root (g ⟨m, by omega⟩).1) (P.root (g ⟨m, by omega⟩).1)
      linarith
  have last : ℓ (n - 1) (by omega) = 2 * ℓ 0 (by omega) := by
    have e := ell_mul_cartan_symm b (g ⟨n - 2, by omega⟩) (g ⟨n - 1, by omega⟩)
    rw [hgA, hgA, (B_apply_last hn).1, (B_apply_last hn).2] at e
    have h1 := chain (n - 2) (by omega)
    change P.RootForm (P.root (g ⟨n - 2, _⟩).1) (P.root (g ⟨n - 2, _⟩).1) = _ at h1
    change P.RootForm (P.root (g ⟨n - 1, _⟩).1) (P.root (g ⟨n - 1, _⟩).1) = _
    linarith
  refine ⟨ℓ 0 (by omega), ell_root_pos P _, fun k ↦ ?_⟩
  obtain ⟨w, -, k₀, hk₀, hwk⟩ := exists_mem_support b k
  obtain ⟨x, hx⟩ := hg.2 ⟨k₀, hk₀⟩
  rw [← hwk, rootForm_indexEquiv w k₀, show k₀ = (g x).1 from congrArg Subtype.val hx.symm]
  by_cases hx2 : x.val + 2 ≤ n
  · left
    exact chain x.val hx2
  · right
    rw [show x = ⟨n - 1, by omega⟩ from Fin.ext (show x.val = n - 1 by omega)]
    exact last

lemma C_apply_succ {n m : ℕ} (hm : m + 2 < n) :
    CartanMatrix.C n ⟨m, by omega⟩ ⟨m + 1, by omega⟩ = -1 ∧
      CartanMatrix.C n ⟨m + 1, by omega⟩ ⟨m, by omega⟩ = -1 := by
  simp only [CartanMatrix.C, Matrix.of_apply, Fin.mk.injEq]
  constructor <;> split_ifs <;> omega

lemma C_apply_last {n : ℕ} (hn : 2 ≤ n) :
    CartanMatrix.C n ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ = -1 ∧
      CartanMatrix.C n ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ = -2 := by
  simp only [CartanMatrix.C, Matrix.of_apply, Fin.mk.injEq]
  constructor <;> split_ifs <;> omega

omit [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M] [Module.Finite ℤ M'] in
/-- In a datum of type `C_n`, `n ≥ 2`, every root has length `c` or `2 c`. -/
lemma rootForm_C (b : P.Base) {n : ℕ} (hn : 2 ≤ n)
    (h : CartanRoots.HasType (cartan b) (CartanMatrix.C n)) : ∃ c : ℤ, 0 < c ∧
    ∀ k : ι, P.RootForm (P.root k) (P.root k) = c ∨ P.RootForm (P.root k) (P.root k) = 2 * c := by
  obtain ⟨g, hg, hgA⟩ := h
  let ℓ (m : ℕ) (hm : m < n) : ℤ := P.RootForm (P.root (g ⟨m, hm⟩).1) (P.root (g ⟨m, hm⟩).1)
  have chain : ∀ m (hm : m + 2 ≤ n), ℓ m (by omega) = ℓ 0 (by omega) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have e := ell_mul_cartan_symm b (g ⟨m, by omega⟩) (g ⟨m + 1, by omega⟩)
      rw [hgA, hgA, (C_apply_succ (n := n) (m := m) (by omega)).1,
        (C_apply_succ (n := n) (m := m) (by omega)).2] at e
      rw [← ih (by omega)]
      change _ = P.RootForm (P.root (g ⟨m, by omega⟩).1) (P.root (g ⟨m, by omega⟩).1)
      linarith
  have last : ℓ 0 (by omega) = 2 * ℓ (n - 1) (by omega) := by
    have e := ell_mul_cartan_symm b (g ⟨n - 2, by omega⟩) (g ⟨n - 1, by omega⟩)
    rw [hgA, hgA, (C_apply_last hn).1, (C_apply_last hn).2] at e
    have h1 := chain (n - 2) (by omega)
    change P.RootForm (P.root (g ⟨n - 2, _⟩).1) (P.root (g ⟨n - 2, _⟩).1) = _ at h1
    change _ = 2 * P.RootForm (P.root (g ⟨n - 1, _⟩).1) (P.root (g ⟨n - 1, _⟩).1)
    linarith
  refine ⟨ℓ (n - 1) (by omega), ell_root_pos P _, fun k ↦ ?_⟩
  obtain ⟨w, -, k₀, hk₀, hwk⟩ := exists_mem_support b k
  obtain ⟨x, hx⟩ := hg.2 ⟨k₀, hk₀⟩
  rw [← hwk, rootForm_indexEquiv w k₀, show k₀ = (g x).1 from congrArg Subtype.val hx.symm]
  by_cases hx2 : x.val + 2 ≤ n
  · right
    exact (chain x.val hx2).trans last
  · left
    rw [show x = ⟨n - 1, by omega⟩ from Fin.ext (show x.val = n - 1 by omega)]

/-- If the roots of the target have the lengths `c` and `2 c`, and `q` is not constant, then
`p = 2`. -/
theorem PMorphism.p_eq_two_of_lengths [Finite ι₁] (f : PMorphism R₁ P p) (hp : 0 < p)
    (hP : IsIrreducibleDatum P)
    (hlen : ∃ c : ℤ, 0 < c ∧ ∀ k : ι, P.RootForm (P.root k) (P.root k) = c ∨
      P.RootForm (P.root k) (P.root k) = 2 * c) {i j : ι} (hne : f.q i ≠ f.q j) : p = 2 := by
  obtain ⟨hp23, hq⟩ := f.p_eq_two_or_three hp hP hne
  rcases hp23 with rfl | rfl
  · rfl
  · exfalso
    obtain ⟨c, hc, hlen⟩ := hlen
    have hdiff : P.RootForm (P.root i) (P.root i) ≠ P.RootForm (P.root j) (P.root j) :=
      fun e ↦ hne (f.q_eq_of_ell_eq hp hP e)
    have h2 (a b' : ι) (ha : P.RootForm (P.root a) (P.root a) = c)
        (hb : P.RootForm (P.root b') (P.root b') = 2 * c)
        (hq' : (f.q a : ℤ) * P.RootForm (P.root a) (P.root a) =
          f.q b' * P.RootForm (P.root b') (P.root b')) : False := by
      rw [ha, hb] at hq'
      have h1 : (f.q a : ℤ) = 2 * f.q b' :=
        mul_right_cancel₀ hc.ne' (show (f.q a : ℤ) * c = (2 * f.q b') * c by linarith)
      have h2 : f.q a = 2 * f.q b' := by exact_mod_cast h1
      exact not_two_dvd_three_pow (f.exponent a) ⟨f.q b', h2⟩
    rcases hlen i with hi | hi <;> rcases hlen j with hj | hj
    · exact hdiff (hi.trans hj.symm)
    · exact h2 i j hi hj hq
    · exact h2 j i hj hi hq.symm
    · exact hdiff (hi.trans hj.symm)

omit [Fintype ι] in
/-- **XXI 7.5.2**: a `p`-morphism onto a datum of type `F₄` with `q` not constant has `p = 2`. -/
theorem PMorphism.p_eq_two_of_F₄ [Finite ι] [Finite ι₁] (f : PMorphism R₁ P p) (hp : 0 < p)
    (hP : IsIrreducibleDatum P) (b : P.Base) (h : CartanRoots.HasType (cartan b) CartanMatrix.F₄)
    {i j : ι} (hne : f.q i ≠ f.q j) : p = 2 := by
  have := Fintype.ofFinite ι
  exact f.p_eq_two_of_lengths hp hP (rootForm_F₄ b h) hne

omit [Fintype ι] in
/-- **XXI 7.5.2**: onto `B_n` or `C_n` (`n ≥ 2`) with `q` not constant, `p = 2`. -/
theorem PMorphism.p_eq_two_of_B_or_C [Finite ι] [Finite ι₁] (f : PMorphism R₁ P p) (hp : 0 < p)
    (hP : IsIrreducibleDatum P) (b : P.Base) {n : ℕ}
    (hn : 2 ≤ n) (h : CartanRoots.HasType (cartan b) (CartanMatrix.B n) ∨
      CartanRoots.HasType (cartan b) (CartanMatrix.C n)) {i j : ι} (hne : f.q i ≠ f.q j) :
    p = 2 := by
  have := Fintype.ofFinite ι
  refine f.p_eq_two_of_lengths hp hP ?_ hne
  rcases h with h | h
  · exact rootForm_B b hn h
  · exact rootForm_C b hn h


end PMorphism

end SGA.SGA3.ExposeXXI
