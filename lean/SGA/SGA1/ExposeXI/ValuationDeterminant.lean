/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalFormsAlgebra
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Valuation.Basic

/-!
# Determinants of logarithmic derivatives at a place (used for XI.1.4)

Let `v` be a valuation of a field `E ⊇ k` of characteristic `0`, and `D₀, …, D_n` derivations of
`E` that are logarithmic for `v`, such that `D_{j₀}` maps integers to non-units. A form
`h dz₁ ∧ … ∧ dz_n ∧ dθ/θ` is represented by `h det(D_j z₁, …, D_j z_n, D_j θ/θ)`.

* `valuation_mul_det_lt_one`: this number is a non-unit if `h, zᵢ, θ` are integers and one of the
  following holds: `θ` is a unit; `h` is a non-unit; the residues of the `zᵢ` are algebraically
  dependent over `k`;
* `exists_polynomial_valuation_lt_one`: the third case holds if the `zᵢ` lie in a subfield of
  transcendence degree `n` that is not contained in the ring of integers.
-/

open MvPolynomial WithZero

namespace SGA.SGA1.ExposeXI

section Matrix

variable {E : Type*} [Field E] (v : Valuation E ℤᵐ⁰)

/-- The determinant of a matrix of integers is an integer. -/
lemma valuation_det_le_one {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n E)
    (hM : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul]
  refine mul_le_one' ?_ ?_
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · rw [map_prod]
    exact Finset.prod_le_one' fun i _ ↦ hM _ _

/-- The determinant of a matrix of integers with a column of non-units is a non-unit. -/
lemma valuation_det_lt_one_of_column {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n E)
    (hM : ∀ i j, v (M i j) ≤ 1) (j₀ : n) (h : ∀ i, v (M i j₀) < 1) : v M.det < 1 := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul]
  have h1 : v (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine (mul_le_mul' h1 le_rfl).trans_lt ?_
  rw [one_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
  calc _ ≤ v (M (σ j₀) j₀) * 1 :=
        mul_le_mul' le_rfl (Finset.prod_le_one' fun i _ ↦ hM _ _)
    _ < 1 := by rw [mul_one]; exact h _

/-- The determinant of a matrix of integers with a row of non-units is a non-unit. -/
lemma valuation_det_lt_one_of_row {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n E)
    (hM : ∀ i j, v (M i j) ≤ 1) (i₀ : n) (h : ∀ j, v (M i₀ j) < 1) : v M.det < 1 := by
  rw [← Matrix.det_transpose]
  exact valuation_det_lt_one_of_column v M.transpose (fun i j ↦ hM j i) i₀ h

/-- **The determinant of a matrix of integers whose column `j₀` consists of non-units, except for
its last entry, is a non-unit if the complementary minor is.** -/
lemma valuation_det_lt_one_of_minor {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (hM : ∀ i j, v (M i j) ≤ 1) (j₀ : Fin (n + 1)) (h : ∀ i : Fin n, v (M i.castSucc j₀) < 1)
    (hminor : v (M.submatrix Fin.castSucc j₀.succAbove).det < 1) : v M.det < 1 := by
  rw [Matrix.det_succ_column M j₀]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ ↦ ?_
  have hs : v ((-1 : E) ^ ((i : ℕ) + (j₀ : ℕ))) = 1 := by
    rw [map_pow, Valuation.map_neg, map_one, one_pow]
  rw [map_mul, map_mul, hs, one_mul]
  have hm : v (M.submatrix i.succAbove j₀.succAbove).det ≤ 1 :=
    valuation_det_le_one v _ fun _ _ ↦ hM _ _
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succAbove_last]
    calc _ ≤ 1 * v (M.submatrix Fin.castSucc j₀.succAbove).det := mul_le_mul' (hM _ _) le_rfl
      _ < 1 := by rwa [one_mul]
  | cast i =>
    calc _ ≤ v (M i.castSucc j₀) * 1 := mul_le_mul' le_rfl hm
      _ < 1 := by rw [mul_one]; exact h i

end Matrix

section Polynomial

variable {k : Type*} [Field k]

/-- `deg (∂a/∂x_i) < deg a` if `∂a/∂x_i ≠ 0`. -/
lemma totalDegree_pderiv_lt {σ : Type*} (i : σ) (a : MvPolynomial σ k) (h : pderiv i a ≠ 0) :
    (pderiv i a).totalDegree < a.totalDegree := by
  classical
  obtain ⟨s, hs, hdeg⟩ : ∃ s ∈ (pderiv i a).support,
      (pderiv i a).totalDegree = s.sum fun _ e ↦ e := by
    rw [totalDegree]
    exact Finset.exists_mem_eq_sup _ (support_nonempty.2 h) _
  rw [mem_support_iff, coeff_pderiv] at hs
  have hs' : s + Finsupp.single i 1 ∈ a.support := by
    rw [mem_support_iff]
    exact fun h0 ↦ hs (by rw [h0]; simp)
  have := le_totalDegree hs'
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at this
  omega

/-- In characteristic `0`, a non-constant polynomial has a non-zero partial derivative. -/
lemma exists_pderiv_ne_zero {σ : Type*} [CharZero k] (a : MvPolynomial σ k)
    (h : a.totalDegree ≠ 0) : ∃ i, pderiv i a ≠ 0 := by
  classical
  by_contra! hall
  refine h (Nat.eq_zero_of_not_pos fun hpos ↦ ?_)
  obtain ⟨s, hs, hdeg⟩ : ∃ s ∈ a.support, a.totalDegree = s.sum fun _ e ↦ e := by
    rw [totalDegree]
    refine Finset.exists_mem_eq_sup _ (support_nonempty.2 ?_) _
    rintro rfl
    exact absurd hpos (by simp)
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra! h0
    rw [hdeg, Finsupp.sum] at hpos
    exact hpos.ne' (Finset.sum_eq_zero fun i _ ↦ h0 i)
  have hle : Finsupp.single i 1 ≤ s := by
    rw [Finsupp.single_le_iff]; omega
  set m : σ →₀ ℕ := s - Finsupp.single i 1 with hm
  have key := coeff_pderiv (i := i) a m
  rw [hall i, coeff_zero, hm, tsub_add_cancel_of_le hle, ← hm] at key
  have h1 : coeff s a ≠ 0 := mem_support_iff.1 hs
  have h2 : ((m i : ℕ) : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m i)
  exact (mul_ne_zero h1 h2) key.symm

end Polynomial

/-- The chain rule: `D(P(z)) = ∑ ∂P/∂xᵢ(z) D(zᵢ)`. -/
lemma derivation_aeval_mvPolynomial {k E σ : Type*} [Fintype σ] [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) (z : σ → E) (P : MvPolynomial σ k) :
    D (aeval z P) = ∑ i, aeval z (pderiv i P) * D (z i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [← algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    have h (j : σ) : aeval z (pderiv j (p * X i)) * D (z j) =
        aeval z p * (if j = i then D (z j) else 0) + z i * (aeval z (pderiv j p) * D (z j)) := by
      rw [pderiv_mul, pderiv_X]
      by_cases hj : j = i
      · subst hj
        simp
        ring
      · rw [ite_eq_right hj, Pi.single_eq_of_ne' hj]
        simp
        ring
    rw [Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]

section Dependent

variable {k E : Type*} [Field k] [CharZero k] [Field E] [Algebra k E] (v : Valuation E ℤᵐ⁰)
  (hk : ∀ c : k, c ≠ 0 → v (algebraMap k E c) = 1)

include hk

omit [CharZero k] in
lemma valuation_aeval_le_one {σ : Type*} {z : σ → E} (hz : ∀ i, v (z i) ≤ 1)
    (P : MvPolynomial σ k) : v (aeval z P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (hk a ha).le
  | add p q hp hq =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hz i)

/-- If the residues of `z₁, …, z_n` satisfy a non-trivial polynomial relation over `k`, then the
matrix `(D_j z_i)` is singular modulo `v`, for logarithmic derivations `D_j`. -/
theorem valuation_det_lt_one_of_dependent {n : ℕ} (D : Fin n → Derivation k E E)
    (hD : ∀ j x, v (D j x) ≤ v x) {z : Fin n → E} (hz : ∀ i, v (z i) ≤ 1)
    (hdep : ∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ v (aeval z P) < 1) :
    v (Matrix.of fun i j ↦ D j (z i)).det < 1 := by
  classical
  -- a relation of minimal degree
  let S : Set ℕ := {d | ∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ v (aeval z P) < 1 ∧
    P.totalDegree = d}
  have hS : S.Nonempty := by
    obtain ⟨P, hP0, hP⟩ := hdep
    exact ⟨_, P, hP0, hP, rfl⟩
  obtain ⟨P, hP0, hP, hPd⟩ := Nat.sInf_mem hS
  have hmin (Q : MvPolynomial (Fin n) k) (hQ0 : Q ≠ 0) (hQ : Q.totalDegree < P.totalDegree) :
      v (aeval z Q) = 1 := by
    refine le_antisymm (valuation_aeval_le_one v hk hz Q) (not_lt.1 fun hlt ↦ ?_)
    have : sInf S ≤ Q.totalDegree := Nat.sInf_le ⟨Q, hQ0, hlt, rfl⟩
    omega
  have hPnc : P.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0, aeval_C] at hP
    have hc : coeff 0 P ≠ 0 := fun h ↦ hP0 (by rw [h0, h, C_0])
    exact absurd (hk _ hc) hP.ne
  obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero P hPnc
  have hu : v (aeval z (pderiv i₀ P)) = 1 := hmin _ hi₀ (totalDegree_pderiv_lt i₀ P hi₀)
  -- the derivative of the relation
  set M : Matrix (Fin n) (Fin n) E := Matrix.of fun i j ↦ D j (z i) with hM
  have hMle (i j) : v (M i j) ≤ 1 := (hD j _).trans (hz i)
  have hrow := Matrix.det_updateRow_sum M i₀ fun i ↦ aeval z (pderiv i P)
  have hlt : v (M.updateRow i₀ (∑ i, aeval z (pderiv i P) • M i)).det < 1 := by
    have hval (j : Fin n) : (∑ i, aeval z (pderiv i P) • M i) j = D j (aeval z P) := by
      rw [Finset.sum_apply, derivation_aeval_mvPolynomial]
      rfl
    refine valuation_det_lt_one_of_row v _ (fun i j ↦ ?_) i₀ fun j ↦ ?_
    · by_cases h : i = i₀
      · subst h
        rw [Matrix.updateRow_self, hval]
        exact (hD j _).trans hP.le
      · rw [Matrix.updateRow_ne h]
        exact hMle i j
    · rw [Matrix.updateRow_self, hval]
      exact (hD j _).trans_lt hP
  rw [hrow, smul_eq_mul, map_mul, hu, one_mul] at hlt
  exact hlt

omit [CharZero k] hk in
/-- If the subfield `F ⊆ E` has transcendence degree at most `n` over `k` and is not contained in
the ring of integers of `v`, then `n` elements `z₁, …, z_n` of a subring `R` of integers with field
of fractions `F` have algebraically dependent residues. -/
theorem exists_polynomial_valuation_lt_one {F : Type*} [Field F] [Algebra k F] [Algebra F E]
    [IsScalarTower k F E] {n : ℕ} (htr : Algebra.trdeg k F ≤ n) (R : Subalgebra k F)
    (hR : ∀ a ∈ R, v (algebraMap F E a) ≤ 1)
    (hfrac : ∀ x : F, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b)
    (hF : ∃ x : F, 1 < v (algebraMap F E x)) (z : Fin n → F) (hz : ∀ i, z i ∈ R) :
    ∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ v (aeval (fun i ↦ algebraMap F E (z i)) P) < 1 := by
  have hzE (P : MvPolynomial (Fin n) k) : aeval (fun i ↦ algebraMap F E (z i)) P =
      algebraMap F E (aeval z P) := by
    rw [← aeval_algebraMap_apply]
    rfl
  have hzR (P : MvPolynomial (Fin n) k) : aeval z P ∈ R :=
    by
      have h2 := comp_aeval_apply (fun i ↦ (⟨z i, hz i⟩ : R)) R.val P
      have h3 : aeval z P = R.val (aeval (fun i ↦ (⟨z i, hz i⟩ : R)) P) := by
        rw [h2]; rfl
      rw [h3]
      exact Subtype.coe_prop _
  by_cases hind : AlgebraicIndependent k z
  swap
  · rw [algebraicIndependent_iff] at hind
    push Not at hind
    obtain ⟨P, hP, hP0⟩ := hind
    exact ⟨P, hP0, by rw [hzE, hP, map_zero, map_zero]; exact zero_lt_one⟩
  -- a non-unit of `R`
  obtain ⟨x, hx⟩ := hF
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  have hvb : v (algebraMap F E b) < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have h1 : v (algebraMap F E b) = 1 := le_antisymm (hR b hb) hge
    rw [map_div₀, map_div₀, h1, div_one] at hx
    exact absurd hx (not_lt.2 (hR a ha))
  have htb : IsTranscendenceBasis k z := by
    refine hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    have := Cardinal.lift_le.{0}.2 htr
    simpa using this
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range z)) F := htb.isAlgebraic
  obtain ⟨q, hq0, hq⟩ := (Algebra.IsAlgebraic.isAlgebraic
    (R := Algebra.adjoin k (Set.range z)) b).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hb0)
  have hadj (c : Algebra.adjoin k (Set.range z)) :
      ∃ P : MvPolynomial (Fin n) k, aeval z P = (c : F) := by
    obtain ⟨c, hc⟩ := c
    rw [Algebra.adjoin_range_eq_range_aeval] at hc
    exact hc
  obtain ⟨P, hP⟩ := hadj (q.coeff 0)
  refine ⟨P, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hP
    exact hq0 (Subtype.ext hP.symm)
  · rw [hzE, hP]
    -- `q(b) = 0`, so the constant coefficient is a multiple of `b`
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ'] at hq
    simp only [pow_zero, pow_succ] at hq
    have h0 : ((q.coeff 0 : Algebra.adjoin k (Set.range z)) : F) =
        -(∑ i ∈ Finset.range q.natDegree, ((q.coeff (i + 1) : Algebra.adjoin k (Set.range z)) : F) *
          (b ^ i * b)) := by
      rw [eq_neg_iff_add_eq_zero, ← hq, add_comm]
      refine congrArg₂ _ rfl ?_
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [h0, map_neg, Valuation.map_neg, map_sum]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ ↦ ?_
    obtain ⟨Q, hQ⟩ := hadj (q.coeff (i + 1))
    rw [← hQ, map_mul, map_mul, map_mul, map_mul]
    calc _ ≤ 1 * (1 * v (algebraMap F E b)) := by
          refine mul_le_mul' (hR _ (hzR Q)) (mul_le_mul' ?_ le_rfl)
          rw [map_pow, map_pow]
          exact pow_le_one' (hR b hb) i
      _ < 1 := by rwa [one_mul, one_mul]

/-- **Forms at a place.** Let `D₀, …, D_n` be logarithmic derivations, `D_{j₀}` mapping integers to
non-units, and `h, z₁, …, z_n, θ` integers with `θ ≠ 0`. The number
`h det(D_j z₁, …, D_j z_n, D_j θ / θ)`, which represents the form `h dz₁ ∧ … ∧ dz_n ∧ dθ/θ`, is a
non-unit if `θ` is a unit, or `h` is a non-unit, or the residues of the `zᵢ` are algebraically
dependent over `k`. -/
theorem valuation_mul_det_lt_one {n : ℕ} (D : Fin (n + 1) → Derivation k E E)
    (hD : ∀ j x, v (D j x) ≤ v x) (j₀ : Fin (n + 1)) (hD₀ : ∀ x, v x ≤ 1 → v (D j₀ x) < 1)
    {h θ : E} {z : Fin n → E} (hh : v h ≤ 1) (hz : ∀ i, v (z i) ≤ 1) (hθ : v θ ≤ 1) (hθ0 : θ ≠ 0)
    (hcase : v θ = 1 ∨ v h < 1 ∨
      ∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ v (aeval z P) < 1) :
    v (h * (Matrix.of (Fin.snoc (α := fun _ ↦ Fin (n + 1) → E) (fun i j ↦ D j (z i))
      (fun j ↦ D j θ / θ)) : Matrix (Fin (n + 1)) (Fin (n + 1)) E).det) < 1 := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) E := Matrix.of
    (Fin.snoc (α := fun _ ↦ Fin (n + 1) → E) (fun i j ↦ D j (z i)) (fun j ↦ D j θ / θ)) with hM
  have hM1 (i : Fin n) (j) : M i.castSucc j = D j (z i) := by
    simp [hM]
  have hM2 (j) : M (Fin.last n) j = D j θ / θ := by
    simp [hM]
  have hvθ : v θ ≠ 0 := (v.ne_zero_iff).2 hθ0
  have hlog (j) : v (D j θ / θ) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hD j θ) zero_le
  have hMle (i j) : v (M i j) ≤ 1 := by
    induction i using Fin.lastCases with
    | last => rw [hM2]; exact hlog j
    | cast i => rw [hM1]; exact (hD j _).trans (hz i)
  rw [map_mul]
  rcases hcase with h1 | h1 | h1
  · have : v M.det < 1 := by
      refine valuation_det_lt_one_of_column v M hMle j₀ fun i ↦ ?_
      induction i using Fin.lastCases with
      | last =>
        rw [hM2, map_div₀, h1, div_one]
        exact hD₀ θ hθ
      | cast i => rw [hM1]; exact hD₀ _ (hz i)
    calc _ ≤ 1 * v M.det := mul_le_mul' hh le_rfl
      _ < 1 := by rwa [one_mul]
  · calc _ ≤ v h * 1 := mul_le_mul' le_rfl (valuation_det_le_one v M hMle)
      _ < 1 := by rwa [mul_one]
  · have : v M.det < 1 := by
      refine valuation_det_lt_one_of_minor v M hMle j₀ (fun i ↦ ?_) ?_
      · rw [hM1]; exact hD₀ _ (hz i)
      · have hmin := valuation_det_lt_one_of_dependent v hk (fun j ↦ D (j₀.succAbove j))
          (fun j x ↦ hD _ x) hz h1
        convert hmin using 3
        ext i j
        rw [Matrix.submatrix_apply, hM1, Matrix.of_apply]
    calc _ ≤ 1 * v M.det := mul_le_mul' hh le_rfl
      _ < 1 := by rwa [one_mul]

end Dependent

end SGA.SGA1.ExposeXI
