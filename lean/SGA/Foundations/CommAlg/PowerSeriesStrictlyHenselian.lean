/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.StrictHenselization
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Power series over a separably closed field, and the equation `rᵖ - r = t / X`

* `PowerSeries.isStrictlyHenselian`: the ring of power series over a separably closed field is strictly henselian.
* `LaurentSeries.pow_sub_add_single_ne_zero`: the equation `rᵖ - r + t X⁻¹ = 0` has no solution in Laurent series over a field, if `p ≥ 2` and `t ≠ 0`. (Compare the poles.)
-/

open IsLocalRing

namespace PowerSeries

/-- Power series over a field form a henselian local ring. -/
theorem henselianLocalRing (K : Type*) [Field K] : HenselianLocalRing (PowerSeries K) where
  is_henselian f hf a₀ h₁ h₂ := by
    rw [maximalIdeal_eq_span_X] at h₁ ⊢
    exact HenselianRing.is_henselian f hf a₀ h₁ (h₂.map (Ideal.Quotient.mk _))

/-- Power series over a separably closed field form a strictly henselian local ring. -/
theorem isStrictlyHenselian (K : Type*) [Field K] [IsSepClosed K] : IsStrictlyHenselian (PowerSeries K) where
  toHenselianLocalRing := henselianLocalRing K
  isSepClosed_residueField := IsSepClosed.of_ringEquiv' (residueFieldOfPowerSeries (k := K)).symm

end PowerSeries

namespace LaurentSeries

/-- The equation `rᵖ - r + t X⁻¹ = 0` has no solution in Laurent series over a field, if `p ≥ 2` and `t ≠ 0`. -/
theorem pow_sub_add_single_ne_zero {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p) {t : K} (ht : t ≠ 0) (r : LaurentSeries K) :
    r ^ p - r + HahnSeries.single (-1 : ℤ) t ≠ 0 := by
  intro h
  have hcoeff (n : ℤ) : (r ^ p).coeff n - r.coeff n + (HahnSeries.single (-1 : ℤ) t).coeff n = 0 := by
    have h₁ := congrArg (fun s : LaurentSeries K ↦ s.coeff n) h
    simpa using h₁
  have hsingle : (HahnSeries.single (-1 : ℤ) t).coeff (-1) = t := HahnSeries.coeff_single_same _ _
  by_cases hr : r = 0
  · have h₁ := hcoeff (-1)
    rw [hr, zero_pow (by omega), hsingle] at h₁
    simp only [HahnSeries.coeff_zero, sub_zero, zero_add] at h₁
    exact ht h₁
  have hrp : r ^ p ≠ 0 := pow_ne_zero p hr
  have hord : (r ^ p).order = p * r.order := by
    rw [HahnSeries.order_pow, nsmul_eq_mul]
  by_cases hn : 0 ≤ r.order
  · have h₁ := hcoeff (-1)
    have h₂ : (r ^ p).coeff (-1) = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by
      rw [hord]
      have h₃ : (0 : ℤ) ≤ p * r.order := mul_nonneg (Int.natCast_nonneg p) hn
      omega)
    have h₃ : r.coeff (-1) = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    rw [h₂, h₃, hsingle, sub_zero, zero_add] at h₁
    exact ht h₁
  · have hlt : (r ^ p).order < r.order := by
      rw [hord]
      have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
    have h₁ := hcoeff (r ^ p).order
    rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, sub_zero] at h₁
    have h₂ : (r ^ p).coeff (r ^ p).order ≠ 0 := by
      rw [← HahnSeries.leadingCoeff_eq]
      exact HahnSeries.leadingCoeff_ne_zero.2 hrp
    by_cases h₃ : (r ^ p).order = -1
    · rw [hord] at h₃
      have h₄ : (p : ℤ) ∣ 1 := ⟨-r.order, by linarith⟩
      have h₅ : p ∣ 1 := by exact_mod_cast h₄
      have := Nat.le_of_dvd one_pos h₅
      omega
    · rw [HahnSeries.coeff_single_of_ne h₃, add_zero] at h₁
      exact h₂ h₁

end LaurentSeries
