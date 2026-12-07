/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# SGA 4, Exposé XIX, 7.3: power series that become series in the `p`-th powers of the variables

Let `k` be a field of characteristic `p`. Let `f` be a power series over `k` in finitely many variables. Suppose that for each variable `x_i` some
invertible multiple of `f` is a series in `x_i^p` and the other variables. Then some invertible multiple of `f` is a series in the `p`-th powers
of all the variables (`exists_isUnit_forall_dvd`). SGA leaves the proof to the reader.

Proof. Write `∂` for the derivative in one variable `x`. Series in `x^p` and the other variables are the `g` with `∂g = 0`. Put
`P(g) = ∑_{m < p} (-x)^m/m! ∂^m g`. Then `∂(P(g)) = 0`, because `∂^p = 0`. If `g` divides `∂g`, then `g` divides each `∂^m g`, and `P(g) = w g` with
`w = 1 +` (a multiple of `x`), so `w` is invertible. Do this for one variable after the other. The derivatives in the other variables commute with
`P`, so nothing is lost.
-/

universe u v

open MvPowerSeries Finsupp

namespace SGA.SGA4.ExposeXIX

variable {σ : Type v} {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

/-- `f` is a series in `x_i^p` and in the other variables. -/
def IsSeriesInPthPower (p : ℕ) (i : σ) (f : MvPowerSeries σ k) : Prop := ∀ m, coeff m f ≠ 0 → p ∣ m i

omit hp in
/-- The series in `x_i^p` and the other variables are those whose derivative in `x_i` is zero. -/
theorem isSeriesInPthPower_iff (i : σ) (f : MvPowerSeries σ k) : IsSeriesInPthPower p i f ↔ pderiv k i f = 0 := by
  classical
  constructor
  · intro h
    ext d
    rw [coeff_pderiv, map_zero]
    by_cases hd : coeff (d + single i 1) f = 0
    · rw [hd, zero_mul]
    · have h₁ := h _ hd
      rw [add_apply, single_eq_same] at h₁
      have h₂ : ((d i + 1 : ℕ) : k) = 0 := (CharP.cast_eq_zero_iff k p _).2 h₁
      rw [Nat.cast_add, Nat.cast_one] at h₂
      rw [h₂, mul_zero]
  · intro h m hm
    by_contra hdvd
    have hpos : 0 < m i := Nat.pos_of_ne_zero fun h0 ↦ hdvd (h0 ▸ dvd_zero p)
    have hle : single i 1 ≤ m := single_le_iff.2 hpos
    have h₁ : coeff (m - single i 1) (pderiv k i f) = 0 := by rw [h, map_zero]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle, tsub_apply, single_eq_same] at h₁
    have h₂ : (((m i - 1 : ℕ) : k) + 1) = ((m i : ℕ) : k) := by
      exact_mod_cast congrArg (Nat.cast (R := k)) (Nat.sub_add_cancel hpos)
    rw [h₂] at h₁
    rcases mul_eq_zero.1 h₁ with h₃ | h₃
    · exact hm h₃
    · exact hdvd ((CharP.cast_eq_zero_iff k p _).1 h₃)

omit hp [CharP k p] in
/-- The coefficients of the iterated derivatives. -/
theorem coeff_iterate_pderiv (i : σ) (j : ℕ) (f : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    coeff d ((pderiv k i)^[j] f) = coeff (d + single i j) f * ((d i + 1).ascFactorial j : ℕ) := by
  classical
  induction j generalizing d with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, ih, add_assoc, ← single_add, add_comm 1 j, add_apply, single_eq_same, mul_assoc]
    congr 1
    have h : (d i + 1) * (d i + 1 + 1).ascFactorial j = (d i + 1).ascFactorial (j + 1) := by
      rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    have h' := congrArg (Nat.cast (R := k)) h
    push_cast at h' ⊢
    rw [← h']
    ring

/-- In characteristic `p`, the `p`-th iterated derivative is zero. -/
theorem iterate_pderiv_eq_zero (i : σ) (f : MvPowerSeries σ k) : (pderiv k i)^[p] f = 0 := by
  ext d
  rw [coeff_iterate_pderiv, map_zero]
  have h : p ∣ (d i + 1).ascFactorial p := (Nat.dvd_factorial hp.out.pos le_rfl).trans (Nat.factorial_dvd_ascFactorial _ _)
  rw [(CharP.cast_eq_zero_iff k p _).2 h, mul_zero]

omit hp [CharP k p] in
/-- Derivatives in two variables commute. -/
theorem pderiv_comm (i j : σ) (f : MvPowerSeries σ k) : pderiv k i (pderiv k j f) = pderiv k j (pderiv k i f) := by
  classical
  ext d
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [add_apply, add_apply, single_eq_of_ne hij.symm, single_eq_of_ne hij, add_zero, add_zero]
    ring

/-- The coefficient `(-x)^m/m!`. -/
noncomputable def expCoeff (k : Type u) [Field k] (i : σ) (m : ℕ) : MvPowerSeries σ k := ((m.factorial : k)⁻¹) • (-(X i : MvPowerSeries σ k)) ^ m

omit hp [CharP k p] in
theorem expCoeff_zero (i : σ) : expCoeff k i 0 = 1 := by simp [expCoeff]

omit hp in
/-- The derivative of `(-x)^(m+1)/(m+1)!` is `-(-x)^m/m!`, for `m + 1 < p`. -/
theorem pderiv_expCoeff_succ (i : σ) {m : ℕ} (hm : m + 1 < p) : pderiv k i (expCoeff k i (m + 1)) = -expCoeff k i m := by
  have h₁ : ((m + 1 : ℕ) : k) ≠ 0 := fun h ↦ (Nat.not_dvd_of_pos_of_lt m.succ_pos hm) ((CharP.cast_eq_zero_iff k p _).1 h)
  have h₂ : pderiv k i ((-(X i : MvPowerSeries σ k)) ^ (m + 1)) = -((m + 1 : ℕ) : k) • (-(X i : MvPowerSeries σ k)) ^ m := by
    rw [Derivation.leibniz_pow, map_neg, pderiv_X_self, Nat.add_sub_cancel, smul_neg, neg_smul, smul_eq_mul, mul_one, Nat.cast_smul_eq_nsmul]
    exact smul_neg _ _
  rw [expCoeff, expCoeff, Derivation.map_smul, h₂, neg_smul, smul_neg, smul_smul]
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ h₁, one_mul]

/-- The operator `P(f) = ∑_{m < N} (-x)^m/m! ∂^m f`. -/
noncomputable def expSum (i : σ) (N : ℕ) (f : MvPowerSeries σ k) : MvPowerSeries σ k :=
  ∑ m ∈ Finset.range N, expCoeff k i m * (pderiv k i)^[m] f

omit hp in
/-- The derivative of the sum up to `N ≤ p - 1` has one term only. -/
theorem pderiv_expSum_succ (i : σ) (f : MvPowerSeries σ k) {N : ℕ} (hN : N < p) :
    pderiv k i (expSum i (N + 1) f) = expCoeff k i N * (pderiv k i)^[N + 1] f := by
  induction N with
  | zero => simp [expSum, expCoeff_zero]
  | succ N ih =>
    rw [expSum, Finset.sum_range_succ, map_add]
    have h := ih (by omega)
    rw [expSum] at h
    rw [h, Derivation.leibniz, pderiv_expCoeff_succ i hN, ← Function.iterate_succ_apply' (pderiv k i) (N + 1), smul_eq_mul, smul_eq_mul]
    ring

/-- The derivative of `P(f)` is zero. -/
theorem pderiv_expSum (i : σ) (f : MvPowerSeries σ k) : pderiv k i (expSum i p f) = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, p = N + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  rw [hN, pderiv_expSum_succ i f (by omega), ← hN, iterate_pderiv_eq_zero, mul_zero]

omit hp [CharP k p] in
/-- If the derivative of `f` in another variable is zero, so is that of `P(f)`. -/
theorem pderiv_expSum_of_ne {i j : σ} (hij : i ≠ j) (N : ℕ) {f : MvPowerSeries σ k} (hf : pderiv k i f = 0) : pderiv k i (expSum j N f) = 0 := by
  classical
  have h₁ (m : ℕ) : pderiv k i ((pderiv k j)^[m] f) = 0 := by
    induction m with
    | zero => exact hf
    | succ m ih => rw [Function.iterate_succ_apply', pderiv_comm, ih, map_zero]
  have h₂ (m : ℕ) : pderiv k i (expCoeff k j m) = 0 := by
    rw [expCoeff, Derivation.map_smul, Derivation.leibniz_pow, map_neg, pderiv_X, Pi.single_eq_of_ne hij.symm]
    simp
  rw [expSum, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [Derivation.leibniz, h₁, h₂, smul_zero, smul_zero, add_zero]

omit [CharP k p] in
/-- If `f` divides its derivative, then `P(f)` is an invertible multiple of `f`. -/
theorem exists_isUnit_expSum_eq (i : σ) {f : MvPowerSeries σ k} (hf : f ∣ pderiv k i f) : ∃ w, IsUnit w ∧ expSum i p f = w * f := by
  obtain ⟨a, ha⟩ := hf
  have h₁ (m : ℕ) : ∃ b, (pderiv k i)^[m] f = b * f ∧ (m = 0 → b = 1) := by
    induction m with
    | zero => exact ⟨1, by simp, fun _ ↦ rfl⟩
    | succ m ih =>
      obtain ⟨b, hb, -⟩ := ih
      refine ⟨b * a + pderiv k i b, ?_, fun h ↦ absurd h m.succ_ne_zero⟩
      rw [Function.iterate_succ_apply', hb, Derivation.leibniz, ha, smul_eq_mul, smul_eq_mul]
      ring
  choose b hb hb₀ using h₁
  refine ⟨∑ m ∈ Finset.range p, expCoeff k i m * b m, ?_, ?_⟩
  · rw [isUnit_iff_constantCoeff, map_sum]
    obtain ⟨N, hN⟩ : ∃ N, p = N + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
    rw [hN, Finset.sum_range_succ', Finset.sum_eq_zero, expCoeff_zero, hb₀ 0 rfl]
    · simp
    · intro m _
      simp [expCoeff]
  · rw [expSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hb, mul_assoc]

omit hp [CharP k p] in
/-- If an invertible multiple of `f` has derivative zero, then `f` divides its derivative. -/
theorem dvd_pderiv_of_isUnit (i : σ) {f u : MvPowerSeries σ k} (hu : IsUnit u) (h : pderiv k i (u * f) = 0) : f ∣ pderiv k i f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have h₁ : f ∣ u * pderiv k i f := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact (dvd_mul_right f _).neg_right
  exact (hu.dvd_mul_left).1 h₁

omit hp [CharP k p] in
/-- If `f` divides its derivative, so does every invertible multiple of `f`. -/
theorem dvd_pderiv_mul_of_isUnit (i : σ) {f u : MvPowerSeries σ k} (hu : IsUnit u) (h : f ∣ pderiv k i f) : u * f ∣ pderiv k i (u * f) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hu.mul_left_dvd]
  exact dvd_add (h.mul_left u) (dvd_mul_right f _)

/-- XIX.7.3: let `k` be a field of characteristic `p`, and `f` a power series over `k` in finitely many variables. Suppose that for each variable `x_i`
there is an invertible series `u_i` such that `u_i f` is a series in `x_i^p` and in the other variables. Then there is an invertible series `v` such that
`v f` is a series in the `p`-th powers of the variables. (SGA does not say "of characteristic `p`", but this is the situation of 7.3.0.) -/
theorem exists_isUnit_forall_dvd [Finite σ] (f : MvPowerSeries σ k) (h : ∀ i : σ, ∃ u, IsUnit u ∧ IsSeriesInPthPower p i (u * f)) :
    ∃ v, IsUnit v ∧ ∀ m, coeff m (v * f) ≠ 0 → ∀ i, p ∣ m i := by
  classical
  have hdvd (i : σ) : f ∣ pderiv k i f := by
    obtain ⟨u, hu, hu'⟩ := h i
    exact dvd_pderiv_of_isUnit i hu ((isSeriesInPthPower_iff i _).1 hu')
  have key (S : Finset σ) : ∃ v, IsUnit v ∧ ∀ i ∈ S, pderiv k i (v * f) = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, isUnit_one, by simp⟩
    | insert j S hj ih =>
      obtain ⟨v, hv, hS⟩ := ih
      obtain ⟨w, hw, e⟩ := exists_isUnit_expSum_eq (p := p) j (dvd_pderiv_mul_of_isUnit j hv (hdvd j))
      refine ⟨w * v, hw.mul hv, fun i hi ↦ ?_⟩
      rw [mul_assoc, ← e]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact pderiv_expSum i _
      · exact pderiv_expSum_of_ne (ne_of_mem_of_not_mem hi hj) p (hS i hi)
  have := Fintype.ofFinite σ
  obtain ⟨v, hv, hS⟩ := key Finset.univ
  exact ⟨v, hv, fun m hm i ↦ (isSeriesInPthPower_iff i _).2 (hS i (Finset.mem_univ i)) m hm⟩

end SGA.SGA4.ExposeXIX
