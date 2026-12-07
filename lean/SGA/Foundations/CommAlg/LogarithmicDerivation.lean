/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Logarithmic derivations and tame extensions

Let `E ⊇ K` be fields and `v` a discrete valuation of `E`. A derivation `D` of `E` is
*logarithmic* for `v` if `v(D x) ≤ v(x)` for every `x`. Suppose that `E` is tame over `K`: the
residue field is algebraic and separable over the one of `K`, some power of each value is a value of
`K`, and the integers `e ≠ 0` are units. If `D` is logarithmic on `K` and its pole order along `v`
is bounded, then `D` is logarithmic on `E`.

* `Valuation.map_derivation_le_of_tame`: the statement above;
* `Valuation.map_derivation_lt_one_of_tame`: if `D` moreover sends the integers of `K` to
  non-units, then it sends the integers of `E` to non-units.

The proof lowers the pole order step by step. Each step uses the equation of an element of the
residue field, and one radical.
-/

open Polynomial WithZero

namespace Valuation

variable {K E : Type*} [Field K] [Field E] [Algebra K E] (v : Valuation E ℤᵐ⁰)
  (D : Derivation ℤ E E)

/-- In `ℤᵐ⁰`, a value smaller than `1` is at most `exp (-1)`. -/
lemma le_exp_neg_one_of_lt_one {a : ℤᵐ⁰} (h : a < 1) : a ≤ exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_le
  · rw [← WithZero.exp_log ha] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

/-- The derivative of `f(x)`, for a polynomial `f` whose coefficients are not constants: it is
`∑ D(fᵢ) xⁱ + f'(x) D(x)`. -/
lemma derivation_aeval_eq (f : K[X]) (x : E) :
    D (aeval x f) = (∑ i ∈ Finset.range (f.natDegree + 1),
      x ^ i * D (algebraMap K E (f.coeff i))) + aeval x (derivative f) * D x := by
  rw [aeval_eq_sum_range, map_sum]
  have h : aeval x (derivative f) =
      ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i) • ((i : E) * x ^ (i - 1)) := by
    conv_lhs => rw [f.as_sum_range]
    rw [derivative_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [derivative_monomial, aeval_monomial, Algebra.smul_def, map_mul, map_natCast, mul_assoc]
  rw [h, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

variable {v D}

/-- If `D` is logarithmic on `K` with pole order at most `N + 1` on `E`, and `x` is a unit that
satisfies an equation with a simple root in the residue field, then `D x` has pole order at most
`N`. -/
lemma derivation_unit_le {x : E} (hx : v x = 1) {N : ℕ}
    (hbd : ∀ y, v (D y) ≤ exp ((N : ℤ) + 1) * v y)
    (hK : ∀ a : K, v (D (algebraMap K E a)) ≤ v (algebraMap K E a))
    (hres : ∃ f : K[X], (∀ i, v (algebraMap K E (f.coeff i)) ≤ 1) ∧ v (aeval x f) < 1 ∧
      v (aeval x (derivative f)) = 1) :
    v (D x) ≤ exp (N : ℤ) := by
  obtain ⟨f, hf, hfx, hf'⟩ := hres
  have h1 : (1 : ℤᵐ⁰) ≤ exp (N : ℤ) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; positivity
  have hsum : v (∑ i ∈ Finset.range (f.natDegree + 1),
      x ^ i * D (algebraMap K E (f.coeff i))) ≤ exp (N : ℤ) := by
    refine Valuation.map_sum_le _ fun i _ ↦ ?_
    rw [map_mul, map_pow, hx, one_pow, one_mul]
    exact ((hK _).trans (hf i)).trans h1
  have hD : v (D (aeval x f)) ≤ exp (N : ℤ) := by
    refine (hbd _).trans ?_
    calc exp ((N : ℤ) + 1) * v (aeval x f)
        ≤ exp ((N : ℤ) + 1) * exp (-1 : ℤ) := mul_le_mul_right (le_exp_neg_one_of_lt_one hfx) _
      _ = exp (N : ℤ) := by rw [← WithZero.exp_add]; congr 1; ring
  have hmul : v (aeval x (derivative f) * D x) ≤ exp (N : ℤ) := by
    have : aeval x (derivative f) * D x = D (aeval x f) -
        ∑ i ∈ Finset.range (f.natDegree + 1), x ^ i * D (algebraMap K E (f.coeff i)) := by
      rw [derivation_aeval_eq]; ring
    rw [this]
    exact (v.map_sub _ _).trans (max_le hD hsum)
  rwa [map_mul, hf', one_mul] at hmul

/-- **Tame extensions and logarithmic derivations**: a derivation of `E` which is logarithmic on
`K` and has bounded pole order is logarithmic on `E`, when `E` is tame over `K` for `v`. -/
theorem map_derivation_le_of_tame
    (hK : ∀ a : K, v (D (algebraMap K E a)) ≤ v (algebraMap K E a))
    (hres : ∀ x : E, v x = 1 → ∃ f : K[X], (∀ i, v (algebraMap K E (f.coeff i)) ≤ 1) ∧
      v (aeval x f) < 1 ∧ v (aeval x (derivative f)) = 1)
    (hram : ∀ x : E, x ≠ 0 → ∃ (e : ℕ) (a : K), e ≠ 0 ∧ a ≠ 0 ∧ v x ^ e = v (algebraMap K E a))
    (hn : ∀ e : ℕ, e ≠ 0 → v (e : E) = 1)
    (hbd : ∃ N : ℕ, ∀ x, v (D x) ≤ exp (N : ℤ) * v x) (x : E) : v (D x) ≤ v x := by
  obtain ⟨N, hN⟩ := hbd
  induction N generalizing x with
  | zero => simpa using hN x
  | succ N ih =>
    refine ih (x := x) fun x ↦ ?_
    have hN' : ∀ y, v (D y) ≤ exp ((N : ℤ) + 1) * v y := fun y ↦ by simpa using hN y
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    obtain ⟨e, a, he, ha, hea⟩ := hram x hx
    have ha' : algebraMap K E a ≠ 0 := by simpa using ha
    -- `x ^ e = a c` with `c` a unit
    set c : E := x ^ e / algebraMap K E a with hc
    have hvc : v c = 1 := by
      rw [hc, map_div₀, map_pow, hea, div_self ((v.ne_zero_iff).2 ha')]
    have hc0 : c ≠ 0 := (v.ne_zero_iff).1 (by rw [hvc]; exact one_ne_zero)
    have hxc : x ^ e = algebraMap K E a * c := by rw [hc, mul_div_cancel₀ _ ha']
    have hDc : v (D c) ≤ exp (N : ℤ) := derivation_unit_le hvc hN' hK (hres c hvc)
    have key : (e : E) * D x * (algebraMap K E a * c) =
        x * (algebraMap K E a * D c + c * D (algebraMap K E a)) := by
      have h := congrArg D hxc
      rw [Derivation.leibniz_pow, Derivation.leibniz] at h
      simp only [smul_eq_mul, nsmul_eq_mul] at h
      rw [← h, ← hxc]
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
      ring
    have h1 : (1 : ℤᵐ⁰) ≤ exp (N : ℤ) := by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; positivity
    have hle : v (algebraMap K E a * D c + c * D (algebraMap K E a)) ≤
        exp (N : ℤ) * v (algebraMap K E a) := by
      refine (v.map_add _ _).trans (max_le ?_ ?_)
      · rw [map_mul, mul_comm]
        exact mul_le_mul_left hDc _
      · rw [map_mul, hvc, one_mul]
        exact (hK a).trans (le_mul_of_one_le_left' h1)
    have hva : v (algebraMap K E a) ≠ 0 := (v.ne_zero_iff).2 ha'
    have h2 := congrArg v key
    rw [map_mul, map_mul, map_mul, hn e he, one_mul, hvc, mul_one, map_mul] at h2
    have h3 : v (D x) * v (algebraMap K E a) ≤ (exp (N : ℤ) * v x) * v (algebraMap K E a) := by
      rw [h2, mul_assoc, mul_left_comm]
      exact mul_le_mul_right hle _
    exact le_of_mul_le_mul_right h3 (zero_lt_iff.2 hva)

/-- A logarithmic derivation which kills the residue field of `K` kills the residue field of `E`:
it sends the integers of `E` to non-units. -/
theorem map_derivation_lt_one_of_tame
    (hD : ∀ x, v (D x) ≤ v x)
    (hK : ∀ a : K, v (algebraMap K E a) ≤ 1 → v (D (algebraMap K E a)) < 1)
    (hres : ∀ x : E, v x = 1 → ∃ f : K[X], (∀ i, v (algebraMap K E (f.coeff i)) ≤ 1) ∧
      v (aeval x f) < 1 ∧ v (aeval x (derivative f)) = 1)
    (x : E) (hx : v x ≤ 1) : v (D x) < 1 := by
  rcases hx.lt_or_eq with hx | hx
  · exact (hD x).trans_lt hx
  obtain ⟨f, hf, hfx, hf'⟩ := hres x hx
  have hsum : v (∑ i ∈ Finset.range (f.natDegree + 1),
      x ^ i * D (algebraMap K E (f.coeff i))) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ ↦ ?_
    rw [map_mul, map_pow, hx, one_pow, one_mul]
    exact hK _ (hf i)
  have hmul : v (aeval x (derivative f) * D x) < 1 := by
    have : aeval x (derivative f) * D x = D (aeval x f) -
        ∑ i ∈ Finset.range (f.natDegree + 1), x ^ i * D (algebraMap K E (f.coeff i)) := by
      rw [derivation_aeval_eq]; ring
    rw [this]
    exact (v.map_sub _ _).trans_lt (max_lt ((hD _).trans_lt hfx) hsum)
  rwa [map_mul, hf', one_mul] at hmul

end Valuation
