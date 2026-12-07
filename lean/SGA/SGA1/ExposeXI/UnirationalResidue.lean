/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalFormTrace

/-!
# Laurent polynomials and constants (used for XI.1.4)

Let `K = k(x₀, …, x_n)`.

* `exists_mul_prod_pow_eq`: an element of `K` whose only poles are along the hyperplanes `x_j = 0`
  is a polynomial divided by a power of `x₀ ⋯ x_n`;
* `eq_zero_of_sum_eq_constant`: if a constant is a sum of such elements, one vanishing along
  `x_j = 0` for each `j`, and one vanishing at infinity, then the constant is `0`. This is the
  computation of the top cohomology of projective space;
* `exists_constant_of_forall_mem`: an element of `K` without poles, also at infinity, is constant.
-/

universe u

open MvPolynomial
open SGA.SGA1.ExposeXI.RegularForms

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k] {n : ℕ}

local notation "Pol" => PolRing k n
local notation "Fr" => RatField k n

/-- The product `x₀ ⋯ x_n`. -/
noncomputable def prodX (k : Type u) [Field k] (n : ℕ) : PolRing k n :=
  ∏ j : Fin (n + 1), X (ULift.up j)

lemma prime_coord (j : Fin (n + 1)) : Prime (X (ULift.up j) : Pol) :=
  MvPolynomial.X_prime

lemma prodX_ne_zero : prodX k n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ ↦ X_ne_zero _

lemma prodX_eq (j : Fin (n + 1)) : prodX k n =
    X (ULift.up j) * ∏ l ∈ Finset.univ.erase j, (X (ULift.up l) : Pol) :=
  (Finset.mul_prod_erase Finset.univ (fun l ↦ (X (ULift.up l) : Pol)) (Finset.mem_univ j)).symm

/-- The exponent `(e, …, e)`. -/
noncomputable def constExp (n e : ℕ) : RatVar n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ e

lemma constExp_apply (e : ℕ) (j : RatVar n) : constExp n e j = e := rfl

lemma prodX_pow_eq_monomial (e : ℕ) : prodX k n ^ e = monomial (constExp n e) 1 := by
  classical
  have h : ∀ t : Finset (Fin (n + 1)), ∏ j ∈ t, (X (ULift.up j) : Pol) ^ e =
      monomial (∑ j ∈ t, Finsupp.single (ULift.up j) e) 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial,
        one_mul]
  rw [prodX, ← Finset.prod_pow, h]
  congr 2
  ext ⟨j⟩
  rw [Finsupp.finsetSum_apply, constExp_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, ite_eq_right]
    rintro ⟨rfl⟩
    exact hb rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- A polynomial `N` divisible by `x_j^{e + 1}` has no term `(x₀ ⋯ x_n)^e`. -/
lemma coeff_constExp_eq_zero {e : ℕ} (j : RatVar n) {N : Pol} (h : X j ^ (e + 1) ∣ N) :
    coeff (constExp n e) N = 0 := by
  classical
  obtain ⟨q, rfl⟩ := h
  rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right]
  intro hle
  have := hle j
  rw [Finsupp.single_eq_same, constExp_apply] at this
  omega

/-- An element of `K` whose only poles are along the hyperplanes `x_j = 0` is a polynomial divided
by a power of `x₀ ⋯ x_n`. -/
theorem exists_mul_prod_pow_eq (f : Fr)
    (h : ∀ (π : Pol) (hπ : Prime π), (∀ j : Fin (n + 1), ¬ Associated π (X (ULift.up j))) →
      f ∈ primeValuationSubring π hπ) :
    ∃ (e : ℕ) (N : Pol), f * algebraMap Pol Fr (prodX k n ^ e) = algebraMap Pol Fr N := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Pol) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : algebraMap Pol Fr b ≠ 0 := algebraMap_ne_zero' hb0
  set f := algebraMap Pol Fr a / algebraMap Pol Fr b with hf
  set e := b.totalDegree with he
  have hfb : f * algebraMap Pol Fr b = algebraMap Pol Fr a := div_mul_cancel₀ _ hbF
  obtain ⟨N, hN⟩ := mem_range_of_forall_mem_primeValuationSubring
    (f * algebraMap Pol Fr (prodX k n ^ e)) fun π hπ ↦ by
    by_cases hassoc : ∃ j : Fin (n + 1), Associated π (X (ULift.up j))
    · obtain ⟨j, hj⟩ := hassoc
      obtain ⟨r, b', hb', hbb'⟩ := WfDvdMonoid.max_power_factor hb0 (prime_coord (k := k) j).irreducible
      have hb'0 : b' ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hbb'
        exact hb0 hbb'
      have hr : r ≤ e := by
        rw [he, hbb', totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero _)) hb'0,
          totalDegree_X_pow]
        omega
      refine ⟨a * X (ULift.up j) ^ (e - r) *
        (∏ l ∈ Finset.univ.erase j, (X (ULift.up l) : Pol)) ^ e, b', fun hd ↦ hb' ?_, ?_⟩
      · exact hj.symm.dvd.trans hd
      · have e1 : prodX k n ^ e = X (ULift.up j) ^ r * (X (ULift.up j) ^ (e - r) *
            (∏ l ∈ Finset.univ.erase j, (X (ULift.up l) : Pol)) ^ e) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr, ← mul_pow, prodX_eq j]
        have hfb' : f * algebraMap Pol Fr (X (ULift.up j) ^ r * b') = algebraMap Pol Fr a := by
          rw [← hbb', hfb]
        rw [e1]
        simp only [map_mul, map_pow] at hfb' ⊢
        rw [← hfb']
        ring
    · push Not at hassoc
      exact mul_mem (h π hπ hassoc) (algebraMap_mem_primeValuationSubring π hπ _)
  exact ⟨e, N, hN.symm⟩

/-- The exponent in `exists_mul_prod_pow_eq` can be enlarged. -/
lemma exists_mul_prod_pow_eq_of_le {f : Fr} {e e' : ℕ} (he : e ≤ e')
    (h : ∃ N : Pol, f * algebraMap Pol Fr (prodX k n ^ e) = algebraMap Pol Fr N) :
    ∃ N : Pol, f * algebraMap Pol Fr (prodX k n ^ e') = algebraMap Pol Fr N := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N * prodX k n ^ (e' - e), ?_⟩
  rw [← Nat.add_sub_cancel' he, pow_add, map_mul, ← mul_assoc, hN, map_mul,
    Nat.add_sub_cancel_left]

/-- **The top cohomology of projective space**: if a constant is a sum of elements of `K` with
poles only along the hyperplanes `x_j = 0`, one vanishing along `x_j = 0` for each `j`, and one
vanishing at infinity, then the constant is `0`. -/
theorem eq_zero_of_sum_eq_constant (c : k) (f : Fin (n + 1) → Fr) (g : Fr)
    (hsum : algebraMap k Fr c = ∑ j, f j + g)
    (hf : ∀ (j : Fin (n + 1)) (π : Pol) (hπ : Prime π),
      (∀ j : Fin (n + 1), ¬ Associated π (X (ULift.up j))) → f j ∈ primeValuationSubring π hπ)
    (hg : ∀ (π : Pol) (hπ : Prime π), (∀ j : Fin (n + 1), ¬ Associated π (X (ULift.up j))) →
      g ∈ primeValuationSubring π hπ)
    (hfX : ∀ j : Fin (n + 1), f j * (algebraMap Pol Fr (X (ULift.up j)))⁻¹ ∈
      primeValuationSubring (X (ULift.up j)) (prime_coord j))
    (hgX : IsSmallAtInfinity (k := k) (ULift.up 0 : RatVar n) g) : c = 0 := by
  classical
  -- a common denominator
  choose ef Nf hNf using fun j ↦ exists_mul_prod_pow_eq (f j) (hf j)
  obtain ⟨eg, Ng, hNg⟩ := exists_mul_prod_pow_eq g hg
  set e := (Finset.univ.sup ef) ⊔ eg with he
  choose N hN using fun j ↦ exists_mul_prod_pow_eq_of_le (e' := e)
    (le_sup_of_le_left (Finset.le_sup (Finset.mem_univ j))) ⟨Nf j, hNf j⟩
  obtain ⟨M, hM⟩ := exists_mul_prod_pow_eq_of_le (e' := e) le_sup_right ⟨Ng, hNg⟩
  have hinj := IsFractionRing.injective Pol Fr
  -- the identity of polynomials
  have key : C c * prodX k n ^ e = ∑ j, N j + M := by
    apply hinj
    rw [map_mul, map_add, map_sum, ← hM, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, hsum, add_mul, Finset.sum_mul]
    simp only [hN]
  have hcoeff := congrArg (coeff (constExp n e)) key
  rw [prodX_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl, coeff_add,
    coeff_sum] at hcoeff
  -- the terms along the hyperplanes
  have hNj (j : Fin (n + 1)) : coeff (constExp n e) (N j) = 0 := by
    refine coeff_constExp_eq_zero (ULift.up j) ?_
    obtain ⟨a, b, hb, hab⟩ := hfX j
    have hX0 : algebraMap Pol Fr (X (ULift.up j)) ≠ 0 := algebraMap_ne_zero' (X_ne_zero _)
    refine (prime_coord j).pow_dvd_of_dvd_mul_right (e + 1) hb ?_
    refine ⟨a * (∏ l ∈ Finset.univ.erase j, (X (ULift.up l) : Pol)) ^ e, hinj ?_⟩
    rw [map_mul, ← hN, map_mul, map_mul, ← hab]
    have e1 : prodX k n ^ e = X (ULift.up j) ^ e *
        (∏ l ∈ Finset.univ.erase j, (X (ULift.up l) : Pol)) ^ e := by
      rw [← mul_pow, prodX_eq j]
    rw [e1, map_mul, map_pow _ (X (ULift.up j)) (e + 1), map_pow _ (X (ULift.up j)) e, pow_succ]
    field_simp
  -- the term at infinity
  have hM0 : coeff (constExp n e) M = 0 := by
    obtain ⟨a, b, hb, hab, hdeg⟩ := hgX
    by_cases hM' : M = 0
    · rw [hM', coeff_zero]
    refine coeff_eq_zero_of_totalDegree_lt ?_
    have h1 : M * X (ULift.up 0) * b = a * prodX k n ^ e := by
      apply hinj
      rw [map_mul, map_mul, ← hM, map_mul, ← hab]
      ring
    have hP0 : prodX k n ^ e ≠ 0 := pow_ne_zero _ prodX_ne_zero
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h1
      exact mul_ne_zero (mul_ne_zero hM' (X_ne_zero _)) hb h1
    have h2 := congrArg totalDegree h1
    rw [totalDegree_mul_of_isDomain (mul_ne_zero hM' (X_ne_zero _)) hb,
      totalDegree_mul_of_isDomain hM' (X_ne_zero _), totalDegree_X,
      totalDegree_mul_of_isDomain ha0 hP0, prodX_pow_eq_monomial,
      totalDegree_monomial _ one_ne_zero] at h2
    have h3 : ((constExp n e).sum fun _ e ↦ e) = ∑ i ∈ (constExp n e).support, constExp n e i := rfl
    rw [h3] at h2
    omega
  rw [Finset.sum_eq_zero fun j _ ↦ hNj j, hM0, add_zero] at hcoeff
  exact hcoeff

/-- An element of `K` without poles, also at infinity, is constant. -/
theorem exists_constant_of_forall_mem (f : Fr)
    (h : ∀ (π : Pol) (hπ : Prime π), f ∈ primeValuationSubring π hπ)
    (h' : f ∈ infinityValuationSubring (k := k) (σ := RatVar n)) :
    ∃ c : k, f = algebraMap k Fr c := by
  obtain ⟨N, rfl⟩ := mem_range_of_forall_mem_primeValuationSubring f h
  obtain ⟨a, b, hb, hab, hdeg⟩ := h'
  rw [← map_mul] at hab
  have hab' := IsFractionRing.injective Pol Fr hab
  refine ⟨coeff 0 N, ?_⟩
  rw [IsScalarTower.algebraMap_apply k Pol Fr, MvPolynomial.algebraMap_eq,
    ← totalDegree_eq_zero_iff_eq_C.1 ?_]
  by_cases hN : N = 0
  · rw [hN, totalDegree_zero]
  · have := congrArg totalDegree hab'
    rw [totalDegree_mul_of_isDomain hN hb] at this
    omega

end SGA.SGA1.ExposeXI
