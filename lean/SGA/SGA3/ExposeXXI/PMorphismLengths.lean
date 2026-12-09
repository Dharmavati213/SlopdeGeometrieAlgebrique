/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.Decomposition

/-!
# SGA 3, Exposé XXI, 7.5.2: the exponents of a `p`-morphism depend only on the lengths

* `PMorphism.q_weylGroup` (from 6.8.4): `q(w(α)) = q(α)` for `w` in the Weyl group.
* `PMorphism.q_eq_of_ell_eq` (7.5.2, first sentence): for an irreducible reduced target, `q(α)`
  depends only on the length of `α` (7.2.2). Lengths are the `ℓ(α)` of 1.2.1, as elsewhere.
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M N ι₂ M₂ N₂ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] {P : RootDatum ι M N} {Q : RootDatum ι₂ M₂ N₂} {p : ℕ}

/-- XXI.6.8.4, for the whole Weyl group: `q(w(α)) = q(α)`. -/
theorem PMorphism.q_weylGroup [Q.IsReduced] (f : PMorphism P Q p) (hp : 0 < p) {w : Q.Aut}
    (hw : w ∈ Q.weylGroup) (j : ι₂) : f.q (RootPairing.Equiv.indexHom Q w j) = f.q j := by
  induction hw using Subgroup.closure_induction generalizing j with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact (f.indexEquiv_reflectionPerm hp i j).2
  | one => rfl
  | mul w w' _ _ h h' =>
    rw [map_mul, Equiv.Perm.mul_apply, h, h']
  | inv w _ h =>
    rw [map_inv]
    have := h ((RootPairing.Equiv.indexHom Q w)⁻¹ j)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
    exact this.symm

/-- **XXI.7.5.2**, first sentence: for a `p`-morphism to an irreducible reduced root datum, `q(α)`
depends only on the length of `α`. -/
theorem PMorphism.q_eq_of_ell_eq [Fintype ι₂] [Q.IsReduced] [Module.Free ℤ M₂] [Module.Finite ℤ M₂]
    [Module.Free ℤ N₂] [Module.Finite ℤ N₂] (f : PMorphism P Q p) (hp : 0 < p)
    (hQ : IsIrreducibleDatum Q) {i j : ι₂}
    (h : Q.RootForm (Q.root i) (Q.root i) = Q.RootForm (Q.root j) (Q.root j)) : f.q i = f.q j := by
  obtain ⟨w, hw, hwi⟩ := exists_weylGroup_of_ell_eq hQ h
  rw [← hwi]
  exact (f.q_weylGroup hp hw i).symm

section Exponents

variable [Fintype ι₂] [Q.IsReduced] [Module.Free ℤ M₂] [Module.Finite ℤ M₂] [Module.Free ℤ N₂]
  [Module.Finite ℤ N₂]

/-- The arithmetic of 7.5.2 for two non-orthogonal roots `α`, `β` with `q(β) = n q(α)`, `n ≥ 2`:
then `n` is `2` or `3` and `ℓ(α) = n ℓ(β)`. -/
private lemma exponent_arith {a b y la lb : ℤ} {n : ℕ} (hn : 2 ≤ n) (ha : a ≠ 0)
    (hla : 0 < la) (hlb : 0 < lb)
    (hab : 0 ≤ b * a ∧ b * a ≤ 4) (hb : b = n * y) (hl : la * a = lb * b)
    (hcases : la = lb ∨ la = 2 * lb ∨ la = 3 * lb ∨ lb = 2 * la ∨ lb = 3 * la) (hne : la ≠ lb) :
    (n = 2 ∨ n = 3) ∧ la = n * lb := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hb
    subst hb
    rw [mul_zero] at hl
    rcases mul_eq_zero.mp hl with h | h <;> omega
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hay : 1 ≤ a * y := by
    rcases hab with ⟨h1, h2⟩
    rw [hb] at h1 h2
    have hne0 : a * y ≠ 0 := mul_ne_zero ha hy
    by_contra h
    push Not at h
    have : a * y ≤ -1 := by omega
    nlinarith
  have hn4 : (n : ℤ) ≤ 4 := by rw [hb] at hab; nlinarith [hab.2]
  have hay2 : a * y ≤ 2 := by rw [hb] at hab; nlinarith [hab.2]
  have hA : |a| ≤ 2 := by
    calc |a| ≤ |a| * |y| := le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hy)
      _ = |a * y| := (abs_mul _ _).symm
      _ ≤ 2 := abs_le.mpr ⟨by linarith, hay2⟩
  have hY : |y| ≤ 2 := by
    calc |y| ≤ |a| * |y| := le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs ha)
      _ = |a * y| := (abs_mul _ _).symm
      _ ≤ 2 := abs_le.mpr ⟨by linarith, hay2⟩
  rw [abs_le] at hA hY
  have hn4' : n ≤ 4 := by exact_mod_cast hn4
  subst hb
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hY1, hY2⟩ := hY
  interval_cases n <;> interval_cases a <;> interval_cases y <;> push_cast at * <;>
    first | omega | exact ⟨by simp, by omega⟩ | exact absurd hab.2 id

/-- XXI.7.5.2 for two non-orthogonal roots with different exponents. -/
private lemma PMorphism.exponent_pair [Finite ι] [Module.Free ℤ M] [Module.Free ℤ N]
    (f : PMorphism P Q p) (hp : 0 < p) (hQ : IsIrreducibleDatum Q) {i j : ι₂}
    (h0 : Q.pairing i j ≠ 0) (hqne : f.q i ≠ f.q j) (hlt : f.exponent i < f.exponent j) :
    (p = 2 ∨ p = 3) ∧
      (f.q i : ℤ) * Q.RootForm (Q.root i) (Q.root i) = f.q j * Q.RootForm (Q.root j) (Q.root j) := by
  have hp2 : 2 ≤ p := by
    rcases Nat.lt_or_ge p 2 with h | h
    · have : p = 1 := by omega
      subst this
      simp [PMorphism.q] at hqne
    · exact h
  set n := p ^ (f.exponent j - f.exponent i) with hn
  have hqj : f.q j = f.q i * n := by
    simp only [PMorphism.q, hn, ← pow_add]
    congr 1
    omega
  have hn2 : 2 ≤ n := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hqpos : (0 : ℤ) < f.q i := by exact_mod_cast f.q_pos hp i
  have hl : Q.RootForm (Q.root i) (Q.root i) ≠ Q.RootForm (Q.root j) (Q.root j) :=
    fun h ↦ hqne (f.q_eq_of_ell_eq hp hQ h)
  have h2 := f.q_mul_pairing j i
  have hb : Q.pairing i j = n * P.pairing (f.indexEquiv i) (f.indexEquiv j) := by
    rw [hqj] at h2
    push_cast at h2
    refine mul_left_cancel₀ hqpos.ne' ?_
    linear_combination -h2
  have ha : Q.pairing j i ≠ 0 := fun h ↦ h0 (Q.pairing_eq_zero_iff.mp h)
  obtain ⟨hn23, hlij⟩ := exponent_arith hn2 ha (ell_root_pos Q i) (ell_root_pos Q j)
    (pairing_mul_pairing_mem (P := Q) i j) hb
    (ell_mul_pairing (P := Q) i j) (ell_cases hQ i j) hl
  refine ⟨?_, ?_⟩
  · have : p ≤ n := Nat.le_self_pow (by omega) p
    omega
  · rw [hqj, hlij]
    push_cast
    ring

/-- **XXI.7.5.2**, second sentence: for a `p`-morphism to an irreducible reduced root datum, if `q`
is not constant then `p` is `2` or `3`, and `q(α) ℓ(α)` is the same for all roots `α` (here: for
the two roots compared). -/
theorem PMorphism.p_eq_two_or_three [Finite ι] [Module.Free ℤ M] [Module.Free ℤ N]
    (f : PMorphism P Q p) (hp : 0 < p) (hQ : IsIrreducibleDatum Q) {i j : ι₂}
    (hne : f.q i ≠ f.q j) :
    (p = 2 ∨ p = 3) ∧
      (f.q i : ℤ) * Q.RootForm (Q.root i) (Q.root i) = f.q j * Q.RootForm (Q.root j) (Q.root j) := by
  -- move `i` by the Weyl group so that it is not orthogonal to `j`
  obtain ⟨w, hw, hwij⟩ := exists_pairing_ne_zero hQ j i
  have hq : f.q (w.indexEquiv i) = f.q i := f.q_weylGroup hp hw i
  have hl := ell_indexEquiv hw i
  have hne' : f.q (w.indexEquiv i) ≠ f.q j := by rwa [hq]
  suffices (p = 2 ∨ p = 3) ∧ (f.q (w.indexEquiv i) : ℤ) *
      Q.RootForm (Q.root (w.indexEquiv i)) (Q.root (w.indexEquiv i)) =
        f.q j * Q.RootForm (Q.root j) (Q.root j) by
    rwa [hq, hl] at this
  rcases lt_or_gt_of_ne (fun h : f.exponent (w.indexEquiv i) = f.exponent j ↦
    hne' (by simp [PMorphism.q, h])) with hlt | hgt
  · exact f.exponent_pair hp hQ hwij hne' hlt
  · obtain ⟨h1, h2⟩ := f.exponent_pair hp hQ
      (fun h ↦ hwij (Q.pairing_eq_zero_iff.mp h)) hne'.symm hgt
    exact ⟨h1, h2.symm⟩

end Exponents

end SGA.SGA3.ExposeXXI
