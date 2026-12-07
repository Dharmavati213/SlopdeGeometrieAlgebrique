/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.GrauertRemmertCriterion
import SGA.Foundations.CommAlg.IntegralClosureAdjoinRoot

/-!
# The factors of an integral closure

* `GrauertRemmertCriterion.dvd_of_integralClosure`: the integral closure of a domain in the algebra of a monic polynomial contains its integral
  fractions.
* `GrauertRemmertCriterion.isDomain_factor`: if a finite product of noetherian local rings is reduced and contains its integral fractions, then each
  factor is an integrally closed domain.
-/

open Polynomial

namespace GrauertRemmertCriterion

section Closure

variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A] {P : A[X]}

/-- The integral closure in the algebra of a monic polynomial contains its integral fractions. -/
theorem dvd_of_integralClosure (hP : P.Monic) {B : Subalgebra A (SeparableClosure.Total A P)} (hB : ∀ x, x ∈ B ↔ IsIntegral A x) {f g : B} (hg : g ∈ nonZeroDivisors B)
    (h : IsIntegralFraction f g) : g ∣ f := by
  let K := FractionRing A
  let L := SeparableClosure.Total A P
  have hfin : Module.Finite K L := SeparableClosure.finite_total hP
  have hart : IsArtinianRing L := IsArtinianRing.of_finite K L
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  -- `g` is a unit of `L`
  have hgL : (g : L) ∈ nonZeroDivisors L := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    have hxalg : IsAlgebraic A x := (IsFractionRing.isAlgebraic_iff A K L).mpr (Algebra.IsIntegral.isIntegral (R := K) x).isAlgebraic
    obtain ⟨a, ha, hax⟩ := hxalg.exists_integral_multiple
    have h1 : (⟨a • x, (hB _).mpr hax⟩ : B) * g = 0 := Subtype.ext (by
      change a • x * (g : L) = 0
      rw [smul_mul_assoc, hx, smul_zero])
    have h2 := congrArg Subtype.val ((mem_nonZeroDivisors_iff_right.mp hg) _ h1)
    have h3 : a • x = 0 := h2
    have h4 : algebraMap A K a ≠ 0 := fun h ↦ ha (hinj (by rw [h, map_zero]))
    rw [← IsScalarTower.algebraMap_smul K a x] at h3
    exact (smul_eq_zero.mp h3).resolve_left h4
  obtain ⟨u, hu⟩ : IsUnit (g : L) := IsArtinianRing.isUnit_of_mem_nonZeroDivisors hgL
  obtain ⟨n, a, hn, hrel⟩ := h
  -- the fraction is integral
  have hint : IsIntegral A ((f : L) * ↑u⁻¹) := by
    have hBi : Algebra.IsIntegral A B := ⟨fun x ↦ by
      have h1 : IsIntegral A (x : L) := (hB _).mp x.2
      exact (isIntegral_algHom_iff B.val Subtype.val_injective).mp h1⟩
    refine isIntegral_trans (A := B) _ ?_
    have hdeg : (∑ i ∈ Finset.range n, C (a i) * X ^ i).degree < (n : WithBot ℕ) :=
      (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi ↦
        (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)))
    refine ⟨X ^ n + ∑ i ∈ Finset.range n, C (a i) * X ^ i, monic_X_pow_add hdeg, ?_⟩
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    have h1 := congrArg (algebraMap B L) hrel
    rw [map_add, map_pow, map_sum, map_zero] at h1
    have h2 := congrArg (fun z ↦ (↑u⁻¹ : L) ^ n * z) h1
    simp only [mul_zero] at h2
    rw [← h2, mul_add, mul_pow, mul_comm ((↑u⁻¹ : L) ^ n), Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hi' := (Finset.mem_range.mp hi).le
    have e1 : (↑u⁻¹ : L) ^ n = (↑u⁻¹ : L) ^ (n - i) * (↑u⁻¹ : L) ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    have e2 : (↑u⁻¹ : L) ^ (n - i) * (g : L) ^ (n - i) = 1 := by rw [← mul_pow, ← hu, Units.inv_mul, one_pow]
    rw [map_mul, map_mul, map_pow, map_pow, mul_pow, e1]
    change algebraMap B L (a i) * ((f : L) ^ i * (↑u⁻¹ : L) ^ i) =
      (↑u⁻¹ : L) ^ (n - i) * (↑u⁻¹ : L) ^ i * (algebraMap B L (a i) * (f : L) ^ i * (g : L) ^ (n - i))
    calc algebraMap B L (a i) * ((f : L) ^ i * (↑u⁻¹ : L) ^ i)
        = ((↑u⁻¹ : L) ^ (n - i) * (g : L) ^ (n - i)) * (algebraMap B L (a i) * ((f : L) ^ i * (↑u⁻¹ : L) ^ i)) := by rw [e2, one_mul]
      _ = _ := by ring
  refine ⟨⟨(f : L) * ↑u⁻¹, (hB _).mpr hint⟩, Subtype.ext ?_⟩
  change (f : L) = (g : L) * ((f : L) * ↑u⁻¹)
  rw [← hu, mul_left_comm, Units.mul_inv, mul_one]

end Closure

section Product

variable {ι : Type*} {F : ι → Type*} [∀ i, CommRing (F i)] [∀ i, IsLocalRing (F i)] [∀ i, IsNoetherianRing (F i)]

/-- The factors of a reduced product of noetherian local rings that contains its integral fractions are integrally closed domains. -/
theorem isDomain_factor (hred : IsReduced (∀ i, F i))
    (h : ∀ f g : ∀ i, F i, g ∈ nonZeroDivisors (∀ i, F i) → IsIntegralFraction f g → g ∣ f) (i : ι) : IsDomain (F i) ∧ IsIntegrallyClosed (F i) := by
  classical
  have hredi : IsReduced (F i) := by
    refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
    have h1 : IsNilpotent (Function.update (0 : ∀ i, F i) i x) := by
      refine ⟨n + 1, funext fun j ↦ ?_⟩
      rw [Pi.pow_apply, Pi.zero_apply]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, pow_succ, hn, zero_mul]
      · rw [Function.update_of_ne hj, Pi.zero_apply, zero_pow (Nat.succ_ne_zero n)]
    have h2 := congrFun (hred.eq_zero _ h1) i
    rwa [Function.update_self] at h2
  refine isDomain_and_isIntegrallyClosed fun f g hg hfg ↦ ?_
  obtain ⟨n, a, hn, hrel⟩ := hfg
  let f' : ∀ j, F j := Function.update 0 i f
  let g' : ∀ j, F j := Function.update 1 i g
  have hg' : g' ∈ nonZeroDivisors (∀ j, F j) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    funext j
    have h1 := congrFun hx j
    rw [Pi.mul_apply, Pi.zero_apply] at h1
    by_cases hj : j = i
    · subst hj
      rw [show g' j = g from Function.update_self _ _ _] at h1
      exact (mem_nonZeroDivisors_iff_right.mp hg) _ h1
    · rw [show g' j = 1 from Function.update_of_ne hj _ _, mul_one] at h1
      exact h1
  have hfg' : IsIntegralFraction f' g' := by
    refine ⟨n, fun k ↦ Function.update 0 i (a k), hn, funext fun j ↦ ?_⟩
    rw [Pi.add_apply, Pi.pow_apply, Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.mul_apply, Pi.pow_apply]
    by_cases hj : j = i
    · subst hj
      simp only [f', g', Function.update_self]
      exact hrel
    · rw [show f' j = 0 from Function.update_of_ne hj _ _, zero_pow hn, zero_add]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Function.update_of_ne hj, Pi.zero_apply, zero_mul, zero_mul]
  obtain ⟨c, hc⟩ := h f' g' hg' hfg'
  refine ⟨c i, ?_⟩
  have h1 := congrFun hc i
  rw [Pi.mul_apply] at h1
  simpa only [f', g', Function.update_self] using h1

end Product

end GrauertRemmertCriterion
