/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# SGA 4, Exposé XIX, 1.3: the units of `A[1/x]`

Let `A` be a domain and `x` a prime element. A unit of `A[1/x]` is a unit of `A` times a power of
`x` (`exists_unit_eq`). If every unit of `A` is an `n`-th power, then every unit of `A[1/x]` is an
`n`-th power times a power of `x` (`exists_eq_pow_mul_zpow`), and `x^m` is an `n`-th power if and
only if `n` divides `m` (`zpow_isPow_iff`). So the units modulo `n`-th powers are `ℤ/n`, with
generator `x`.

This is the algebraic part of XIX.1.3. There `A` is a strictly local regular ring, `x` is a local
parameter and `n` is invertible in `A`. The other part is the Kummer sequence, which is not here.
-/

namespace SGA.SGA4.ExposeXIX

variable {A : Type*} [CommRing A] (x : A) (B : Type*) [CommRing B] [Algebra A B]
  [IsLocalization.Away x B]

/-- The element `x` as a unit of `A[1/x]`. -/
noncomputable def parameterUnit : Bˣ := (IsLocalization.Away.algebraMap_isUnit (S := B) x).unit

/-- A unit of `A` as a unit of `A[1/x]`. -/
noncomputable def unitOfBase : Aˣ →* Bˣ := Units.map (algebraMap A B : A →* B)

@[simp]
theorem coe_parameterUnit : (parameterUnit x B : B) = algebraMap A B x := rfl

@[simp]
theorem coe_unitOfBase (a : Aˣ) : (unitOfBase B a : B) = algebraMap A B a := rfl

variable {x} [IsDomain A] (hx : Prime x)

include hx

theorem algebraMap_injective : Function.Injective (algebraMap A B) :=
  IsLocalization.injective B (M := Submonoid.powers x) (by
    rw [Submonoid.powers_le]
    exact mem_nonZeroDivisors_of_ne_zero hx.ne_zero)

/-- The units of `A[1/x]` are the units of `A` times the powers of `x`. -/
theorem exists_unit_eq (u : Bˣ) :
    ∃ (a : Aˣ) (m : ℤ), u = unitOfBase B a * parameterUnit x B ^ m := by
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (S := B) x (u : B)
  obtain ⟨l, c, hc⟩ := IsLocalization.Away.surj (S := B) x ((u⁻¹ : Bˣ) : B)
  have hac : a * c = x ^ (k + l) := by
    apply algebraMap_injective B hx
    rw [map_mul, ← ha, ← hc, map_pow, pow_add, mul_mul_mul_comm, Units.mul_inv, one_mul]
  obtain ⟨i, -, w, hw⟩ := (dvd_prime_pow hx (k + l)).1 ⟨c, hac.symm⟩
  refine ⟨w⁻¹, (i : ℤ) - k, ?_⟩
  have h1 : u * parameterUnit x B ^ k * unitOfBase B w = parameterUnit x B ^ i := by
    apply Units.ext
    push_cast
    rw [coe_parameterUnit, ha, coe_unitOfBase, ← map_mul, hw, map_pow]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← h1, map_inv, mul_assoc u, mul_comm u, mul_comm _ u]
  simp [mul_comm, mul_assoc, mul_left_comm]

/-- A unit of `A` times `x^m` is `1` only if `m = 0`. -/
theorem eq_zero_of_unit_mul_zpow_eq_one {a : Aˣ} {m : ℤ}
    (h : unitOfBase B a * parameterUnit x B ^ m = 1) : m = 0 := by
  -- it is enough to treat positive exponents
  have key : ∀ (b : Aˣ) (k : ℕ), unitOfBase B b * parameterUnit x B ^ (k + 1) = 1 → False := by
    intro b k hk
    have h1 : (b : A) * x ^ (k + 1) = 1 := by
      apply algebraMap_injective B hx
      have := congrArg (Units.val) hk
      push_cast at this
      rw [map_mul, map_pow, map_one]
      exact this
    exact hx.not_isUnit (isUnit_of_dvd_one (Dvd.intro_left ((b : A) * x ^ k) (by
      rw [mul_assoc, ← pow_succ, h1])))
  rcases m with m | m
  · rcases m with _ | m
    · rfl
    · exact (key a m (by rw [← zpow_natCast]; exact h)).elim
  · refine (key a⁻¹ m ?_).elim
    rw [zpow_negSucc, mul_inv_eq_one] at h
    rw [map_inv, ← h, inv_mul_cancel]

variable {n : ℕ}

/-- If every unit of `A` is an `n`-th power, every unit of `A[1/x]` is an `n`-th power times a power
of `x`. -/
theorem exists_eq_pow_mul_zpow (hn : ∀ a : Aˣ, ∃ b : Aˣ, b ^ n = a) (u : Bˣ) :
    ∃ (v : Bˣ) (m : ℤ), u = v ^ n * parameterUnit x B ^ m := by
  obtain ⟨a, m, rfl⟩ := exists_unit_eq B hx u
  obtain ⟨b, rfl⟩ := hn a
  exact ⟨unitOfBase B b, m, by rw [map_pow]⟩

/-- The power `x^m` is an `n`-th power in `A[1/x]` if and only if `n` divides `m`. -/
theorem zpow_isPow_iff (m : ℤ) : (∃ v : Bˣ, v ^ n = parameterUnit x B ^ m) ↔ (n : ℤ) ∣ m := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨a, k, rfl⟩ := exists_unit_eq B hx v
    have h : unitOfBase B (a ^ n) * parameterUnit x B ^ (k * n - m) = 1 := by
      rw [zpow_sub, ← hv, zpow_mul, zpow_natCast, map_pow, mul_pow, ← mul_assoc, mul_inv_cancel]
    exact ⟨k, by have := eq_zero_of_unit_mul_zpow_eq_one B hx h; linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨parameterUnit x B ^ k, by rw [mul_comm, zpow_mul, zpow_natCast]⟩

end SGA.SGA4.ExposeXIX
