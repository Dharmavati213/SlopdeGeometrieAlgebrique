/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# The Jacobson formulas in characteristic `p`

Let `A` be an associative algebra over a commutative ring `R` of characteristic `p`.

* `LieAlgebra.lie_pow_char`: `[x^p, y] = (ad x)^p y`.
* `LieAlgebra.nestedBracket x y n r`: the sum, over the maps `t` from `{1, …, n}` to `{x, y}` which take the
  value `x` exactly `r` times, of the brackets `[t(1), [t(2), … [t(n), y] … ]]`.
* `LieAlgebra.jacobsonSum R p x y`: the sum of `(1/r) nestedBracket x y (p-1) r` for `0 < r < p`.
* `LieAlgebra.add_pow_char`: `(x + y)^p = x^p + y^p - jacobsonSum R p x y`.

The proof of the last formula differentiates `(x + y T)^p` with respect to `T`.

## References

* SGA 3, Exposé VII_A, 5.1.
-/

open Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

section NestedBracket

variable {L : Type*} [LieRing L]

/-- The sum, over the maps `t` from `{1, …, n}` to `{x, y}` which take the value `x` exactly `r` times, of
the brackets `[t(1), [t(2), … [t(n), y] … ]]`. -/
def nestedBracket (x y : L) : ℕ → ℕ → L
  | 0, 0 => y
  | 0, _ + 1 => 0
  | n + 1, 0 => ⁅y, nestedBracket x y n 0⁆
  | n + 1, r + 1 => ⁅x, nestedBracket x y n r⁆ + ⁅y, nestedBracket x y n (r + 1)⁆

lemma nestedBracket_eq_zero (x y : L) {n r : ℕ} (h : n < r) : nestedBracket x y n r = 0 := by
  induction n generalizing r with
  | zero =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rfl
  | succ n ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    rw [Nat.succ_eq_add_one, nestedBracket, ih (by omega), ih (by omega), lie_zero, lie_zero, add_zero]

/-- The brackets are compatible with homomorphisms. -/
lemma map_nestedBracket {L' : Type*} [LieRing L'] (f : L →+ L') (hf : ∀ a b, f ⁅a, b⁆ = ⁅f a, f b⁆)
    (x y : L) (n r : ℕ) : f (nestedBracket x y n r) = nestedBracket (f x) (f y) n r := by
  induction n generalizing r with
  | zero => cases r <;> simp [nestedBracket]
  | succ n ih => cases r <;> simp [nestedBracket, hf, ih]

variable (R : Type*) [CommRing R] (p : ℕ) [CharP R p] [LieAlgebra R L]

/-- The inverse of the integer `r` in a ring of characteristic `p`. -/
noncomputable def charInv (r : ℕ) : R := ZMod.castHom (dvd_refl p) R ((r : ZMod p)⁻¹)

variable {p} in
lemma charInv_mul [Fact p.Prime] {r : ℕ} (h0 : 0 < r) (hr : r < p) : charInv R p r * (r : R) = 1 := by
  have h1 : ((r : ZMod p)⁻¹) * (r : ZMod p) = 1 := by
    refine inv_mul_cancel₀ ?_
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h0 hr
  have h2 := congrArg (ZMod.castHom (dvd_refl p) R) h1
  rwa [map_mul, map_one, map_natCast] at h2

variable {p} in
lemma charInv_sub [Fact p.Prime] {r : ℕ} (hr : r < p) :
    charInv R p (p - r) = - charInv R p r := by
  rw [charInv, charInv, ← map_neg]
  congr 1
  rw [Nat.cast_sub hr.le, ZMod.natCast_self, zero_sub, inv_neg]

/-- The sum of `(1/r) nestedBracket x y (p-1) r` for `0 < r < p`. -/
noncomputable def jacobsonSum (x y : L) : L :=
  ∑ r ∈ Finset.Ioo 0 p, charInv R p r • nestedBracket x y (p - 1) r

end NestedBracket

section Associative

/-- The binomial coefficients of `p - 1`, modulo `p`. -/
lemma choose_pred_zmod {p : ℕ} [hp : Fact p.Prime] {m : ℕ} (hm : m < p) :
    (((p - 1).choose m : ℕ) : ZMod p) = (-1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : p = (p - 1) + 1 := by have := hp.out.one_lt; omega
    have h2 : ((p.choose (m + 1) : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.Prime.dvd_choose_self hp.out (by omega) hm
    have h3 : p.choose (m + 1) = (p - 1).choose m + (p - 1).choose (m + 1) := by
      conv_lhs => rw [h1]
      exact Nat.choose_succ_succ _ _
    rw [h3, Nat.cast_add, ih (by omega)] at h2
    rw [pow_succ, eq_neg_of_add_eq_zero_right h2]
    ring

variable {B : Type*} [Ring B] {p : ℕ} [hp : Fact p.Prime] (hB : (p : B) = 0)

include hB in
lemma choose_mul_neg_one {m : ℕ} (hm : m < p) :
    ((-1) ^ (p - 1 - m) * ((p - 1).choose m : B)) = 1 := by
  have h1 : (((-1) ^ (p - 1 - m) * ((p - 1).choose m : ℤ) : ℤ) : ZMod p) = 1 := by
    push_cast
    rw [choose_pred_zmod hm, ← pow_add]
    have : p - 1 - m + m = p - 1 := by omega
    rw [this]
    exact ZMod.pow_card_sub_one_eq_one (by simp)
  have h2 : ((((-1) ^ (p - 1 - m) * ((p - 1).choose m : ℤ) - 1 : ℤ)) : ZMod p) = 0 := by
    push_cast at h1 ⊢
    rw [h1, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h2
  have h3 := congrArg (Int.cast : ℤ → B) hq
  push_cast at h3
  rw [hB, zero_mul, sub_eq_zero] at h3
  exact h3

include hB in
/-- In characteristic `p`: `(x - y)^(p-1) = Σ x^i y^(p-1-i)` for commuting elements. -/
lemma sub_pow_pred_eq_sum {x y : B} (h : Commute x y) :
    (x - y) ^ (p - 1) = ∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i) := by
  have hp1 : p - 1 + 1 = p := by have := hp.out.one_lt; omega
  rw [sub_eq_add_neg, (h.neg_right).add_pow, hp1]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [neg_pow, mul_assoc, mul_assoc, ((Nat.cast_commute _ _).symm).eq, ← mul_assoc (_ ^ (p - 1 - i)),
    choose_mul_neg_one hB (Finset.mem_range.mp hi), one_mul]

include hB in
/-- In characteristic `p`: `(x - y)^p = x^p - y^p` for commuting elements. -/
lemma sub_pow_prime_of_commute {x y : B} (h : Commute x y) : (x - y) ^ p = x ^ p - y ^ p := by
  obtain ⟨r, hr⟩ := Commute.exists_add_pow_prime_eq hp.out ((h.sub_left (Commute.refl y)))
  simp only [sub_add_cancel, hB, zero_mul, add_zero] at hr
  rw [hr, add_sub_cancel_right]

variable {R A : Type*} [CommRing R] [CharP R p] [Ring A] [Algebra R A]

lemma natCast_end_eq_zero (R A : Type*) (p : ℕ) [CommRing R] [CharP R p] [Ring A] [Algebra R A] :
    (p : Module.End R A) = 0 := by
  ext a
  rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]
  rfl

/-- The operator `ad x` on an associative algebra. -/
lemma ad_pow_eq (x : A) (n : ℕ) :
    (ad R A x) ^ n = (LinearMap.mulLeft R x - LinearMap.mulRight R x) ^ n := by
  rw [ad_eq_lmul_left_sub_lmul_right]
  rfl

/-- VII_A 5.1 (i): the first Jacobson formula, `ad (x^p) = (ad x)^p`. -/
theorem ad_pow_char (x : A) : ad R A (x ^ p) = (ad R A x) ^ p := by
  rw [ad_pow_eq, sub_pow_prime_of_commute (natCast_end_eq_zero R A p)
    (LinearMap.commute_mulLeft_right ..), LinearMap.pow_mulLeft, LinearMap.pow_mulRight,
    ad_eq_lmul_left_sub_lmul_right]
  rfl

/-- In characteristic `p`: `(ad z)^(p-1) w = Σ z^i w z^(p-1-i)`. -/
lemma ad_pow_pred_apply (z w : A) :
    ((ad R A z) ^ (p - 1)) w = ∑ i ∈ Finset.range p, z ^ i * w * z ^ (p - 1 - i) := by
  rw [ad_pow_eq, sub_pow_pred_eq_sum (natCast_end_eq_zero R A p)
    (LinearMap.commute_mulLeft_right ..), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.pow_mulLeft, LinearMap.pow_mulRight, Module.End.mul_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, mul_assoc]

/-- The derivative of a power, in a ring which need not be commutative. -/
lemma derivative_pow_eq_sum (z : A[X]) (n : ℕ) :
    derivative (z ^ n) = ∑ i ∈ Finset.range n, z ^ i * derivative z * z ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivative_mul, ih, Finset.sum_mul, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      rw [mul_assoc, ← pow_succ]
      congr 2
      omega
    · simp

variable (R) in
/-- The coefficients of `(ad (x + y T))^n y`. -/
lemma coeff_ad_pow (x y : A) (n m : ℕ) :
    (((ad R A[X] (C x + C y * X)) ^ n) (C y)).coeff m =
      if m ≤ n then nestedBracket x y n (n - m) else 0 := by
  have key : ∀ (q : A[X]) (m : ℕ), ((ad R A[X] (C x + C y * X)) q).coeff m =
      ⁅x, q.coeff m⁆ + if m = 0 then 0 else ⁅y, q.coeff (m - 1)⁆ := by
    intro q m
    rw [ad_apply, Ring.lie_def, Ring.lie_def, coeff_sub, add_mul, mul_add, coeff_add, coeff_add,
      coeff_C_mul, coeff_mul_C, mul_assoc, coeff_C_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [ite_eq_left rfl, coeff_X_mul_zero, ← mul_assoc q, coeff_mul_X_zero, mul_zero, add_zero, add_zero,
        add_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      rw [X_mul, coeff_mul_X, ← mul_assoc q, coeff_mul_X, coeff_mul_C]
      simp only [Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        add_tsub_cancel_right, Ring.lie_def]
      abel
  induction n generalizing m with
  | zero =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [nestedBracket]
    · rw [ite_eq_right (by omega), pow_zero, Module.End.one_apply, coeff_C, ite_eq_right (by omega)]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, key, ih]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [ite_eq_left (Nat.zero_le _), ite_eq_left rfl, ite_eq_left (Nat.zero_le _), add_zero, Nat.sub_zero,
        Nat.sub_zero, nestedBracket, nestedBracket_eq_zero x y (Nat.lt_succ_self n), lie_zero, add_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      rw [Nat.succ_eq_add_one, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, ih]
      rcases lt_trichotomy m n with h | h | h
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        have e1 : n + 1 - (m + 1) = (n - (m + 1)) + 1 := by omega
        have e2 : n - m = (n - (m + 1)) + 1 := by omega
        rw [e1, e2, nestedBracket]
      · subst h
        rw [ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_left le_rfl, lie_zero, zero_add, Nat.sub_self,
          Nat.sub_self, nestedBracket]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), lie_zero, lie_zero, add_zero]

variable (R) in
/-- VII_A 5.1 (ii): the second Jacobson formula,
`(x + y)^p = x^p + y^p - Σ_{0 < r < p} (1/r) Σ_t [t(1), [t(2), … [t(p-1), y] … ]]`, where `t` ranges over
the maps from `{1, …, p-1}` to `{x, y}` which take the value `x` exactly `r` times. -/
theorem add_pow_char (x y : A) : (x + y) ^ p = x ^ p + y ^ p - jacobsonSum R p x y := by
  have hp0 : 0 < p := hp.out.pos
  let z : A[X] := C x + C y * X
  have hdeg : z.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C]
      exact Nat.zero_le _
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hdegp : (z ^ p).natDegree < p + 1 :=
    Nat.lt_succ_of_le ((natDegree_pow_le).trans (by nlinarith))
  -- evaluation at `1`
  have heval : (z ^ p).eval 1 = (x + y) ^ p := by
    let φ : A[X] →+* A := eval₂RingHom' (RingHom.id A) 1 fun a ↦ Commute.one_right _
    have h1 : φ z = x + y := by simp [φ, z, eval₂RingHom']
    have h2 := map_pow φ z p
    rw [h1] at h2
    exact h2
  -- the extreme coefficients
  have hc0 : (z ^ p).coeff 0 = x ^ p := by
    have h1 := map_pow (constantCoeff (R := A)) z p
    have h2 : constantCoeff z = x := by simp [z]
    rw [h2] at h1
    exact h1
  have hcp : (z ^ p).coeff p = y ^ p := by
    have h1 := coeff_pow_of_natDegree_le (m := p) hdeg
    rw [mul_one] at h1
    rw [h1]
    congr 1
    simp [z, coeff_C]
  -- the other coefficients
  have hci : ∀ i ∈ Finset.Ioo 0 p, (z ^ p).coeff i =
      charInv R p i • nestedBracket x y (p - 1) (p - i) := by
    intro i hi
    obtain ⟨hi0, hip⟩ := Finset.mem_Ioo.mp hi
    have hderiv : derivative z = C y := by simp [z]
    have h1 : derivative (z ^ p) = ((ad R A[X] z) ^ (p - 1)) (C y) := by
      rw [derivative_pow_eq_sum, hderiv, ad_pow_pred_apply (R := R)]
    have h2 := congrArg (fun q ↦ q.coeff (i - 1)) h1
    simp only [coeff_derivative] at h2
    rw [coeff_ad_pow R x y, ite_eq_left (by omega)] at h2
    have e1 : i - 1 + 1 = i := by omega
    have e2 : p - 1 - (i - 1) = p - i := by omega
    rw [e1, e2] at h2
    have e3 : ((i - 1 : ℕ) : A) + 1 = (i : A) := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, e1]
    rw [e3] at h2
    rw [← h2, ← Nat.cast_commute, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R, smul_smul,
      charInv_mul R hi0 hip, one_smul]
  rw [← heval, eval_eq_sum_range' hdegp]
  simp only [one_pow, mul_one]
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp0, hc0, hcp]
  have h3 : ∑ i ∈ Finset.Ico (0 + 1) p, (z ^ p).coeff i = - jacobsonSum R p x y := by
    have e : Finset.Ico (0 + 1) p = Finset.Ioo 0 p := by
      ext i
      simp [Nat.succ_le_iff]
    rw [e, jacobsonSum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun i _ ↦ p - i) (fun i _ ↦ p - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hi
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hi
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hi
      omega
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hi
      omega
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hi
      rw [hci i hi, ← neg_smul, charInv_sub R h2, neg_neg]
  rw [h3]
  abel

end Associative

end LieAlgebra
