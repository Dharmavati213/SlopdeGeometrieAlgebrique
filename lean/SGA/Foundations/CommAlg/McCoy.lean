/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fintype.Option

/-!
# McCoy's theorem for polynomials in several variables

Mathlib has McCoy's theorem for `R[X]` (`Polynomial.notMem_nonZeroDivisors_iff`): a polynomial
killed by a nonzero polynomial is killed by a nonzero constant. Here:

* `polynomial_exists_smul_eq_zero`: the same for a set of polynomials killed by one nonzero
  polynomial: one nonzero constant kills them all. The proof is Mathlib's.
* `mvPolynomial_exists_smul_eq_zero`: the same in finitely many variables, by induction on the
  variables, through `MvPolynomial (Option σ) R ≃ MvPolynomial σ R[X]`. The set form is what makes
  the induction work: a polynomial over `R[X]` is killed by a constant of `R[X]`, which kills all
  its coefficients.
* `mvPolynomial_eq_zero_of_mul_eq_zero`: a polynomial in finitely many variables that no nonzero
  constant kills is a non-zero-divisor; for example one with a unit coefficient.
-/

open Polynomial

namespace SGA.Foundations

/-- If a set `T` of polynomials is killed by no nonzero constant, then a polynomial `Q` with
`P * Q = 0` for all `P ∈ T` is zero. (Mathlib's `Polynomial.eq_zero_of_mul_eq_zero_of_smul` is
the case of one polynomial; the proof is the same.) -/
theorem polynomial_eq_zero_of_forall_mul_eq_zero {R : Type*} [CommSemiring R] (T : Set R[X])
    (h : ∀ r : R, (∀ P ∈ T, r • P = 0) → r = 0) (Q : R[X]) (hQ : ∀ P ∈ T, P * Q = 0) :
    Q = 0 := by
  suffices H : ∀ P ∈ T, ∀ i, P.coeff i • Q = 0 by
    rw [← leadingCoeff_eq_zero]
    refine h _ fun P hP ↦ ?_
    simpa [Polynomial.ext_iff, mul_comm Q.leadingCoeff] using
      fun i ↦ congr_arg (·.coeff Q.natDegree) (H P hP i)
  intro P hP
  apply Nat.strong_decreasing_induction
  · use P.natDegree
    intro i hi
    rw [coeff_eq_zero_of_natDegree_lt hi, zero_smul]
  intro l IH
  obtain _ | hl := (natDegree_smul_le (P.coeff l) Q).lt_or_eq
  · apply polynomial_eq_zero_of_forall_mul_eq_zero T h (P.coeff l • Q)
    intro P' hP'
    rw [smul_eq_C_mul, mul_left_comm, hQ P' hP', mul_zero]
  suffices P.coeff l * Q.leadingCoeff = 0 by
    rwa [← leadingCoeff_eq_zero, ← coeff_natDegree, coeff_smul, hl, coeff_natDegree, smul_eq_mul]
  let m := Q.natDegree
  suffices (P * Q).coeff (l + m) = P.coeff l * Q.leadingCoeff by
    rw [← this, hQ P hP, coeff_zero]
  rw [coeff_mul]
  apply Finset.sum_eq_single (l, m) _ (by simp)
  simp only [Finset.mem_antidiagonal, ne_eq, Prod.forall, Prod.mk.injEq, not_and]
  intro i j hij H
  obtain hi | rfl | hi := lt_trichotomy i l
  · have hj : m < j := by lia
    rw [coeff_eq_zero_of_natDegree_lt hj, mul_zero]
  · lia
  · rw [← coeff_C_mul, ← smul_eq_C_mul, IH _ hi, coeff_zero]
termination_by Q.natDegree

/-- **McCoy's theorem**, for a set of polynomials: if a nonzero polynomial kills every element of
`T`, so does a nonzero constant. -/
theorem polynomial_exists_smul_eq_zero {R : Type*} [CommSemiring R] {T : Set R[X]} {Q : R[X]}
    (hQ0 : Q ≠ 0) (hQ : ∀ P ∈ T, P * Q = 0) : ∃ a : R, a ≠ 0 ∧ ∀ P ∈ T, a • P = 0 := by
  by_contra! H
  refine hQ0 (polynomial_eq_zero_of_forall_mul_eq_zero T (fun r hr ↦ ?_) Q hQ)
  by_contra hr0
  obtain ⟨P, hP, hne⟩ := H r hr0
  exact hne (hr P hP)

universe u v

/-- The statement of McCoy's theorem in the variables `σ`, over all rings in universe `v`. -/
private def McCoyStatement (σ : Type u) : Prop :=
  ∀ (R : Type v) [CommSemiring R] (T : Set (MvPolynomial σ R)) (Q : MvPolynomial σ R),
    Q ≠ 0 → (∀ P ∈ T, P * Q = 0) → ∃ a : R, a ≠ 0 ∧ ∀ P ∈ T, a • P = 0

private lemma mcCoyStatement_of_equiv {σ τ : Type u} (e : σ ≃ τ)
    (h : McCoyStatement.{u, v} σ) : McCoyStatement.{u, v} τ := by
  intro R _ T Q hQ0 hQ
  let f := MvPolynomial.renameEquiv R e.symm
  obtain ⟨a, ha, haT⟩ := h R (f '' T) (f Q)
    (fun h0 ↦ hQ0 (f.injective (h0.trans (map_zero f).symm)))
    (by rintro _ ⟨P, hP, rfl⟩; rw [← map_mul, hQ P hP, map_zero])
  refine ⟨a, ha, fun P hP ↦ f.injective ?_⟩
  rw [map_smul, haT _ ⟨P, hP, rfl⟩, map_zero]

private lemma mcCoyStatement_empty : McCoyStatement.{u, v} PEmpty := by
  intro R _ T Q hQ0 hQ
  let e := MvPolynomial.isEmptyAlgEquiv R PEmpty
  have hQe : algebraMap R _ (e Q) = Q := by
    have := e.symm.commutes (e Q)
    rw [Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.symm_apply_apply] at this
    exact this.symm
  refine ⟨e Q, fun h0 ↦ hQ0 (e.injective (h0.trans (map_zero e).symm)), fun P hP ↦ ?_⟩
  rw [Algebra.smul_def, hQe, mul_comm]
  exact hQ P hP

private lemma mcCoyStatement_option {σ : Type u} (h : McCoyStatement.{u, v} σ) :
    McCoyStatement.{u, v} (Option σ) := by
  intro R _ T Q hQ0 hQ
  let e := MvPolynomial.optionEquivRight R σ
  obtain ⟨a', ha', haT⟩ := h R[X] (e '' T) (e Q)
    (fun h0 ↦ hQ0 (e.injective (h0.trans (map_zero e).symm)))
    (by rintro _ ⟨P, hP, rfl⟩; rw [← map_mul, hQ P hP, map_zero])
  obtain ⟨a, ha, haT'⟩ := polynomial_exists_smul_eq_zero (T := {t | ∃ P ∈ T, ∃ m,
    t = (e P).coeff m}) ha' (by
      rintro _ ⟨P, hP, m, rfl⟩
      have := congr_arg (MvPolynomial.coeff m) (haT _ ⟨P, hP, rfl⟩)
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_zero, smul_eq_mul] at this
      rw [mul_comm]
      exact this)
  refine ⟨a, ha, fun P hP ↦ e.injective ?_⟩
  rw [map_smul, map_zero]
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_zero]
  exact haT' _ ⟨P, hP, m, rfl⟩

/-- **McCoy's theorem** in finitely many variables, for a set of polynomials: if a nonzero
polynomial kills every element of `T`, so does a nonzero constant. -/
theorem mvPolynomial_exists_smul_eq_zero {σ : Type u} [Finite σ] {R : Type v} [CommSemiring R]
    {T : Set (MvPolynomial σ R)} {Q : MvPolynomial σ R} (hQ0 : Q ≠ 0)
    (hQ : ∀ P ∈ T, P * Q = 0) : ∃ a : R, a ≠ 0 ∧ ∀ P ∈ T, a • P = 0 := by
  have := Fintype.ofFinite σ
  have key : McCoyStatement.{u, v} σ :=
    Fintype.induction_empty_option (P := fun α _ ↦ McCoyStatement.{u, v} α)
      (fun _ _ _ e h ↦ mcCoyStatement_of_equiv e h) mcCoyStatement_empty
      (fun _ _ h ↦ mcCoyStatement_option h) σ
  exact key R T Q hQ0 hQ

/-- A polynomial in finitely many variables that no nonzero constant kills is a
non-zero-divisor. -/
theorem mvPolynomial_eq_zero_of_mul_eq_zero {σ : Type u} [Finite σ] {R : Type v}
    [CommSemiring R] {f g : MvPolynomial σ R} (hf : ∀ a : R, a • f = 0 → a = 0)
    (h : f * g = 0) : g = 0 := by
  by_contra hg
  obtain ⟨a, ha, haf⟩ := mvPolynomial_exists_smul_eq_zero (T := {f}) hg (by
    rintro _ rfl
    exact h)
  exact ha (hf a (haf f rfl))

end SGA.Foundations
