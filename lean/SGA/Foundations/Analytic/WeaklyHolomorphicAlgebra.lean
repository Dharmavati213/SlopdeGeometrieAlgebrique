/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Algebra for weakly holomorphic functions

Let `A → B` be a homomorphism of rings, `P` a prime ideal of `B`, `Q = P ∩ A` and `y ∈ B`.

* `exists_minimal_polynomial`: if `y` is integral over `A` modulo `P`, there is a polynomial `μ` of least degree with
  leading coefficient `c ∉ Q` and `μ(y) ∈ P`. Then `μ'(y) ∉ P`, and for every `r` with `r(y) ∈ P` some `cᵏ r` is a
  multiple of `μ` modulo `Q`.
* `exists_multiple_mem`: if `g ∉ P` is integral over `A` modulo `P`, some `d ∈ A`, `d ∉ Q`, is a multiple of `g` modulo `P`.
* `sum_roots_interpolation`: for a polynomial `p` over a field and a finite set `T` of roots, the formula
  `f(t) p'(t) = ∑ₘ pₘ ∑_{l < m} tˡ ∑_{u ∈ T} f(u) u^{m-1-l}` for `t ∈ T`.
-/

open Polynomial

namespace AnalyticGeometry.WeaklyHolomorphic

section Minimal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (P : Ideal B) [hP : P.IsPrime] (y : B)

omit [CommRing B] [Algebra A B] in
/-- Pseudo-division: some `cᵏ r` is `μ q + ρ` with `deg ρ < deg μ`, where `c` is the leading coefficient of `μ`. -/
lemma exists_pseudo_division (μ : A[X]) :
    ∀ (n : ℕ) (r : A[X]), r.natDegree < n → ∃ (k : ℕ) (q ρ : A[X]),
      C μ.leadingCoeff ^ k * r = μ * q + ρ ∧ (ρ = 0 ∨ ρ.natDegree < μ.natDegree) := by
  intro n
  induction n with
  | zero => exact fun r hr ↦ absurd hr (Nat.not_lt_zero _)
  | succ n ih =>
    intro r hr
    by_cases hlt : r.natDegree < μ.natDegree
    · exact ⟨0, 0, r, by simp, Or.inr hlt⟩
    by_cases hd0 : r.natDegree = 0
    · -- then `μ` is a constant
      have hμ0 : μ.natDegree = 0 := by omega
      refine ⟨1, r, 0, ?_, Or.inl rfl⟩
      rw [pow_one, add_zero]
      congr 1
      conv_rhs => rw [eq_C_of_natDegree_eq_zero hμ0]
      rw [leadingCoeff, hμ0]
    let s : A[X] := C μ.leadingCoeff * r - C r.leadingCoeff * X ^ (r.natDegree - μ.natDegree) * μ
    have hs : s.natDegree < r.natDegree := by
      refine lt_of_le_of_ne ?_ ?_
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact natDegree_C_mul_le _ _
        · refine natDegree_mul_le.trans ?_
          have := natDegree_C_mul_X_pow_le r.leadingCoeff (r.natDegree - μ.natDegree)
          omega
      · intro h
        have h1 : s.coeff r.natDegree = 0 := by
          have e : (C r.leadingCoeff * X ^ (r.natDegree - μ.natDegree) * μ).coeff r.natDegree =
              r.leadingCoeff * μ.leadingCoeff := by
            rw [mul_assoc, coeff_C_mul, X_pow_mul, coeff_mul_X_pow', ite_eq_left (Nat.sub_le _ _)]
            congr 2
            omega
          change (C μ.leadingCoeff * r - C r.leadingCoeff * X ^ (r.natDegree - μ.natDegree) * μ).coeff
            r.natDegree = 0
          rw [coeff_sub, coeff_C_mul, e]
          change μ.leadingCoeff * r.leadingCoeff - _ = 0
          ring
        rw [← h] at h1
        have h2 : s = 0 := leadingCoeff_eq_zero.mp h1
        rw [h2, natDegree_zero] at h
        exact hd0 h.symm
    obtain ⟨k, q, ρ, e, hρ⟩ := ih s (by omega)
    refine ⟨k + 1, q + C μ.leadingCoeff ^ k * (C r.leadingCoeff * X ^ (r.natDegree - μ.natDegree)), ρ, ?_, hρ⟩
    have e' : C μ.leadingCoeff ^ k * (C μ.leadingCoeff * r -
      C r.leadingCoeff * X ^ (r.natDegree - μ.natDegree) * μ) = μ * q + ρ := e
    linear_combination e'

/-- A polynomial of least degree that is zero at `y` modulo `P` and has a leading coefficient outside `P ∩ A`. -/
theorem exists_minimal_polynomial (hn : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A))
    (hint : ∃ p : A[X], p.Monic ∧ aeval y p ∈ P) :
    ∃ μ : A[X], μ.leadingCoeff ∉ P.comap (algebraMap A B) ∧ aeval y μ ∈ P ∧ aeval y μ.derivative ∉ P ∧
      ∀ r : A[X], aeval y r ∈ P → ∃ (k : ℕ) (q ρ : A[X]),
        C μ.leadingCoeff ^ k * r = μ * q + ρ ∧ ∀ i, ρ.coeff i ∈ P.comap (algebraMap A B) := by
  classical
  set Q := P.comap (algebraMap A B) with hQ
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have hex : ∃ N, ∃ p : A[X], p.leadingCoeff ∉ Q ∧ aeval y p ∈ P ∧ p.natDegree = N := by
    obtain ⟨p, hp, hpP⟩ := hint
    refine ⟨_, p, ?_, hpP, rfl⟩
    rw [hp.leadingCoeff]
    exact fun h ↦ hQp.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  obtain ⟨μ, hμc, hμP, hμN⟩ := Nat.find_spec hex
  have hmin (p : A[X]) (hpc : p.leadingCoeff ∉ Q) (hpP : aeval y p ∈ P) : μ.natDegree ≤ p.natDegree := by
    rw [hμN]
    exact Nat.find_min' hex ⟨p, hpc, hpP, rfl⟩
  have hμd : μ.natDegree ≠ 0 := by
    intro h
    apply hμc
    rw [eq_C_of_natDegree_eq_zero h, aeval_C] at hμP
    rw [leadingCoeff, h]
    exact hμP
  -- a polynomial of smaller degree that is zero at `y` has its coefficients in `Q`
  have hsmall : ∀ (n : ℕ) (ρ : A[X]), ρ.natDegree < n → ρ.natDegree < μ.natDegree → aeval y ρ ∈ P →
      ∀ i, ρ.coeff i ∈ Q := by
    intro n
    induction n with
    | zero => exact fun ρ h ↦ absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro ρ hn hd hρ i
      have hl : ρ.leadingCoeff ∈ Q := by
        by_contra hl
        exact absurd (hmin ρ hl hρ) (not_le.mpr hd)
      by_cases hρd : ρ.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero hρd, coeff_C]
        split_ifs
        · rwa [leadingCoeff, hρd] at hl
        · exact Q.zero_mem
      have hle := eraseLead_natDegree_le ρ
      have he : aeval y ρ.eraseLead ∈ P := by
        have e : ρ.eraseLead = ρ - C ρ.leadingCoeff * X ^ ρ.natDegree := by
          rw [eq_sub_iff_add_eq, eraseLead_add_C_mul_X_pow]
        rw [e, map_sub, map_mul, aeval_C]
        exact P.sub_mem hρ (P.mul_mem_right _ hl)
      have hi := ih ρ.eraseLead (by omega) (by omega) he i
      rw [← eraseLead_add_C_mul_X_pow ρ, coeff_add, coeff_C_mul_X_pow]
      refine Q.add_mem hi ?_
      split_ifs
      · exact hl
      · exact Q.zero_mem
  refine ⟨μ, hμc, hμP, fun hder ↦ ?_, fun r hr ↦ ?_⟩
  · -- the derivative has smaller degree, and its leading coefficient is not in `Q`
    have hlt := natDegree_derivative_lt hμd
    have h1 := hsmall _ μ.derivative (Nat.lt_succ_self _) hlt hder (μ.natDegree - 1)
    rw [coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hμd)] at h1
    have h2 : ((↑(μ.natDegree - 1) : A) + 1) = (μ.natDegree : A) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hμd)]
    rw [h2] at h1
    rcases hQp.mem_or_mem h1 with h | h
    · exact hμc h
    · exact hQp.ne_top (Q.eq_top_of_isUnit_mem h (hn _ hμd))
  · obtain ⟨k, q, ρ, e, hρ⟩ := exists_pseudo_division μ _ r (Nat.lt_succ_self _)
    refine ⟨k, q, ρ, e, ?_⟩
    rcases hρ with rfl | hρ
    · intro i
      rw [coeff_zero]
      exact Q.zero_mem
    · refine hsmall _ ρ (Nat.lt_succ_self _) hρ ?_
      have e' : ρ = C μ.leadingCoeff ^ k * r - μ * q := by linear_combination -e
      rw [e', map_sub, map_mul, map_mul]
      exact P.sub_mem (P.mul_mem_left _ hr) (P.mul_mem_right _ hμP)

/-- An element outside `P` that is integral over `A` modulo `P` divides, modulo `P`, some element of `A` outside `P`. -/
theorem exists_multiple_mem {g : B} (hg : g ∉ P) (hint : ∃ p : A[X], p.Monic ∧ aeval g p ∈ P) :
    ∃ (d : A) (v : B), d ∉ P.comap (algebraMap A B) ∧ algebraMap A B d - v * g ∈ P := by
  classical
  have hex : ∃ N, ∃ p : A[X], p.Monic ∧ p.natDegree = N ∧ aeval g p ∈ P := by
    obtain ⟨p, hp, hpP⟩ := hint
    exact ⟨_, p, hp, rfl, hpP⟩
  obtain ⟨p, hpm, hpN, hpP⟩ := Nat.find_spec hex
  have hN₀ : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hpN
    rw [eq_one_of_monic_natDegree_zero hpm hpN, map_one] at hpP
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr hpP)
  have hdecomp : aeval g p = g * aeval g p.divX + algebraMap A B (p.coeff 0) := by
    conv_lhs => rw [← X_mul_divX_add p]
    rw [map_add, map_mul, aeval_X, aeval_C]
  refine ⟨p.coeff 0, -aeval g p.divX, fun hc ↦ ?_, ?_⟩
  · have h₁ : g * aeval g p.divX ∈ P := by
      have := P.sub_mem hpP (Ideal.mem_comap.mp hc)
      rwa [hdecomp, add_sub_cancel_right] at this
    have h₂ : aeval g p.divX ∈ P := (hP.mem_or_mem h₁).resolve_left hg
    have h₃ : p.divX.Monic := by
      rw [Monic, leadingCoeff, natDegree_divX_eq_natDegree_tsub_one, coeff_divX,
        Nat.sub_add_cancel (by omega)]
      exact hpm
    exact Nat.find_min hex (show p.divX.natDegree < Nat.find hex by
      rw [natDegree_divX_eq_natDegree_tsub_one, hpN]
      omega) ⟨p.divX, h₃, rfl, h₂⟩
  · have e : algebraMap A B (p.coeff 0) - -aeval g p.divX * g = aeval g p := by
      rw [hdecomp]
      ring
    rw [e]
    exact hpP

end Minimal

section Roots

variable {K : Type*} [Field K]

/-- For a polynomial `p` and a finite set `T` of roots, a function `f` on `T` is given by its power sums. -/
theorem sum_roots_interpolation (p : K[X]) (T : Finset K) (hT : ∀ t ∈ T, p.eval t = 0) (f : K → K) (t : K)
    (ht : t ∈ T) : f t * p.derivative.eval t =
      ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m *
        ∑ l ∈ Finset.range m, t ^ l * ∑ u ∈ T, f u * u ^ (m - 1 - l) := by
  let D (u : K) : K := ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m *
    ∑ l ∈ Finset.range m, t ^ l * u ^ (m - 1 - l)
  have hD (u : K) : D u * (t - u) = p.eval t - p.eval u := by
    rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, (Commute.all t u).geom_sum₂_mul]
    ring
  have hDt : D t = p.derivative.eval t := by
    rw [derivative_eval, sum_over_range _ (by simp)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [geom_sum₂_self, mul_assoc]
  have hsum : ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m *
      ∑ l ∈ Finset.range m, t ^ l * ∑ u ∈ T, f u * u ^ (m - 1 - l) = ∑ u ∈ T, f u * D u := by
    simp only [D, Finset.mul_sum]
    rw [Finset.sum_comm (s := T)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  rw [hsum, Finset.sum_eq_single t, hDt]
  · intro u hu hut
    have h1 := hD u
    rw [hT t ht, hT u hu, sub_self] at h1
    rw [(mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr (Ne.symm hut)), mul_zero]
  · exact fun h ↦ absurd ht h

end Roots

end AnalyticGeometry.WeaklyHolomorphic
