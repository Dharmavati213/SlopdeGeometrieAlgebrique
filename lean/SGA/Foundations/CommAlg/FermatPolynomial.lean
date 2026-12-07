/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Fermat polynomial is irreducible

Let `k` be an algebraically closed field and `n ≥ 2` an integer that is not zero in `k`. The
polynomial `x₁ⁿ + ⋯ + x_Nⁿ` is irreducible over `k` if `N ≥ 3` (`irreducible_fermatPoly`). The proof
is Eisenstein's criterion, by induction on `N`.
-/

open Polynomial

namespace MvPolynomial

variable (k : Type*) [Field k]

/-- The Fermat polynomial `x₁ⁿ + ⋯ + x_Nⁿ`. -/
noncomputable def fermatPoly (N n : ℕ) : MvPolynomial (Fin N) k := ∑ i, X i ^ n

lemma fermatPoly_isHomogeneous (N n : ℕ) : (fermatPoly k N n).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  simpa using (isHomogeneous_X k i).pow n

lemma finSuccEquiv_fermatPoly (N n : ℕ) : finSuccEquiv k N (fermatPoly k (N + 1) n) =
    Polynomial.X ^ n + Polynomial.C (fermatPoly k N n) := by
  simp [fermatPoly, Fin.sum_univ_succ, finSuccEquiv_X_zero, finSuccEquiv_X_succ]

/-- Eisenstein's criterion for `xⁿ + g`. -/
lemma irreducible_X_pow_add_C {A : Type*} [CommRing A] [IsDomain A] {n : ℕ} (hn : 0 < n) {g p : A}
    (hp : Prime p) (hpg : p ∣ g) (hpg2 : ¬ p ^ 2 ∣ g) :
    Irreducible (Polynomial.X ^ n + Polynomial.C g : A[X]) := by
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ ?_
  · rw [(monic_X_pow_add_C g hn.ne').leadingCoeff]
    exact fun h ↦ hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  · intro m hm
    rw [degree_X_pow_add_C hn] at hm
    have hmn : m < n := by exact_mod_cast hm
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hmn.ne, zero_add,
      Polynomial.coeff_C]
    split_ifs
    · exact Ideal.mem_span_singleton.2 hpg
    · exact zero_mem _
  · rw [degree_X_pow_add_C hn]
    exact_mod_cast hn
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hn.ne, zero_add,
      Polynomial.coeff_C_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hpg2
  · exact (monic_X_pow_add_C g hn.ne').isPrimitive

variable [IsAlgClosed k]

/-- The Fermat polynomial in `N ≥ 2` variables has a prime factor that occurs once. -/
lemma exists_prime_dvd_fermatPoly {n : ℕ} (hn : 2 ≤ n) (hnk : (n : k) ≠ 0) (N : ℕ) :
    ∃ p : MvPolynomial (Fin (N + 2)) k, Prime p ∧ p ∣ fermatPoly k (N + 2) n ∧
      ¬ p ^ 2 ∣ fermatPoly k (N + 2) n := by
  induction N with
  | zero =>
    obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < n by omega)
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hξ
      exact (neg_ne_zero.2 one_ne_zero) hξ.symm
    let a : MvPolynomial (Fin 1) k := C ξ * X 0
    have ha0 : a ≠ 0 := mul_ne_zero (by simpa using hξ0) (X_ne_zero 0)
    have hQ : finSuccEquiv k 1 (fermatPoly k 2 n) =
        Polynomial.X ^ n + Polynomial.C (X 0 ^ n) := by
      rw [finSuccEquiv_fermatPoly]
      simp [fermatPoly]
    have haX : a ^ n + X 0 ^ n = 0 := by
      simp only [a]
      rw [mul_pow, ← MvPolynomial.C_pow, hξ, map_neg, map_one, neg_one_mul,
        neg_add_cancel]
    let q : (MvPolynomial (Fin 1) k)[X] := Polynomial.X - Polynomial.C a
    refine ⟨(finSuccEquiv k 1).symm q, ?_, ?_, ?_⟩
    · refine (MulEquiv.prime_iff (finSuccEquiv k 1).toMulEquiv).1 ?_
      change Prime (finSuccEquiv k 1 ((finSuccEquiv k 1).symm q))
      rw [AlgEquiv.apply_symm_apply]
      exact prime_X_sub_C a
    · have h1 : q ∣ finSuccEquiv k 1 (fermatPoly k 2 n) := by
        rw [hQ, Polynomial.dvd_iff_isRoot]
        simp [haX]
      have h2 := map_dvd (finSuccEquiv k 1).symm h1
      rwa [AlgEquiv.symm_apply_apply] at h2
    · intro h
      have h1 := map_dvd (finSuccEquiv k 1) h
      rw [map_pow, AlgEquiv.apply_symm_apply, hQ] at h1
      obtain ⟨r, hr⟩ := h1
      have h2 := congrArg (fun f ↦ (derivative f).eval a) hr
      simp only [q, derivative_add, derivative_X_pow, derivative_C, add_zero, derivative_mul,
        pow_two, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, mul_zero] at h2
      have h3 : (n : MvPolynomial (Fin 1) k) * a ^ (n - 1) = 0 := by
        simpa using h2
      refine mul_ne_zero ?_ (pow_ne_zero _ ha0) h3
      rw [← map_natCast (MvPolynomial.C : k →+* MvPolynomial (Fin 1) k) n]
      exact fun h0 ↦ hnk (MvPolynomial.C_injective _ _ (h0.trans (map_zero _).symm))
  | succ N ih =>
    obtain ⟨p, hp, hpg, hpg2⟩ := ih
    have hirr : Irreducible (fermatPoly k (N + 2 + 1) n) := by
      rw [← MulEquiv.irreducible_iff (finSuccEquiv k (N + 2)).toMulEquiv]
      change Irreducible (finSuccEquiv k (N + 2) (fermatPoly k (N + 2 + 1) n))
      rw [finSuccEquiv_fermatPoly]
      exact irreducible_X_pow_add_C (by omega) hp hpg hpg2
    refine ⟨fermatPoly k (N + 2 + 1) n, hirr.prime, dvd_rfl, fun h ↦ hirr.not_isUnit ?_⟩
    obtain ⟨r, hr⟩ := h
    have h1 : fermatPoly k (N + 2 + 1) n * 1 =
        fermatPoly k (N + 2 + 1) n * (fermatPoly k (N + 2 + 1) n * r) := by
      rw [mul_one, ← mul_assoc, ← pow_two]
      exact hr
    exact IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hirr.ne_zero h1).symm

/-- The Fermat polynomial in at least three variables is irreducible. -/
theorem irreducible_fermatPoly {n : ℕ} (hn : 2 ≤ n) (hnk : (n : k) ≠ 0) (N : ℕ) :
    Irreducible (fermatPoly k (N + 3) n) := by
  obtain ⟨p, hp, hpg, hpg2⟩ := exists_prime_dvd_fermatPoly k hn hnk N
  rw [← MulEquiv.irreducible_iff (finSuccEquiv k (N + 2)).toMulEquiv]
  change Irreducible (finSuccEquiv k (N + 2) (fermatPoly k (N + 2 + 1) n))
  rw [finSuccEquiv_fermatPoly]
  exact irreducible_X_pow_add_C (by omega) hp hpg hpg2

end MvPolynomial
