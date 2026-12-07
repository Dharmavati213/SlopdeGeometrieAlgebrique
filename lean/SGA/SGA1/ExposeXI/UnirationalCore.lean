/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalCoordinates
import SGA.SGA1.ExposeXI.UnirationalPairing

/-!
# Regular terms (used for XI.1.4)

Let `E` be a finite extension of `K = k(x₀, …, x_n)`, whose coordinates are the quotients of
`n + 2` general sections. For an index `e` of a section, `IsRegularOff e Y` says that the form
`Y dx₀ ∧ … ∧ dx_n` on `E` is regular at all places at which the sections other than `e` are good.

* `isGood_of_ne`: at such a place these sections are good;
* `IsRegularOff.prime`, `IsRegularOff.infinity`: the trace of `Y`;
* `constant_eq_zero`: if the trace of `z` is a constant times `1 / (x₀ ⋯ x_n)`, and `z` is a sum of
  terms `Y_e` with `IsRegularOff e Y_e`, then the constant is `0`;
* `isRegularOff_mul_formPair`: a criterion for terms built from forms on a subfield `F`.
-/

universe u

open MvPolynomial WithZero IsDedekindDomain
open SGA.SGA1.ExposeXI.RegularForms

namespace SGA.SGA1.ExposeXI

section Pderiv

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

/-- A prime polynomial does not divide all its partial derivatives. -/
lemma exists_not_dvd_pderiv {π : PolRing k n} (hπ : Prime π) :
    ∃ j₀ : Fin (n + 1), ¬ π ∣ pderiv (ULift.up j₀) π := by
  have hdeg : π.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply hπ.not_isUnit
    rw [h0]
    refine IsUnit.map C (IsUnit.mk0 _ fun h1 ↦ hπ.ne_zero ?_)
    rw [h0, h1, C_0]
  obtain ⟨⟨j₀⟩, hj₀⟩ := exists_pderiv_ne_zero π hdeg
  refine ⟨j₀, fun hd ↦ ?_⟩
  obtain ⟨q, hq⟩ := hd
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hj₀ hq
  have h1 := totalDegree_pderiv_lt _ π hj₀
  rw [hq, totalDegree_mul_of_isDomain hπ.ne_zero hq0] at h1
  omega

end Pderiv

section Assoc

variable {k : Type u} [Field k] {σ : Type u}

/-- Associated primes have the same valuation ring. -/
lemma mem_primeValuationSubring_of_associated {π π' : MvPolynomial σ k} (hπ : Prime π)
    (hπ' : Prime π') (h : Associated π π') {x : FractionRing (MvPolynomial σ k)}
    (hx : x ∈ primeValuationSubring π hπ) : x ∈ primeValuationSubring π' hπ' := by
  obtain ⟨a, b, hb, hab⟩ := hx
  exact ⟨a, b, fun hd ↦ hb (h.dvd.trans hd), hab⟩

lemma associated_X_iff {i j : σ} : Associated (X i : MvPolynomial σ k) (X j) ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Associated.refl _⟩
  simpa [X_dvd_X] using h.dvd

end Assoc

section Regular

-- All the statements below are about the same extension `E` of `k(x₀, …, x_n)`.
set_option linter.unusedSectionVars false

variable {k E ι : Type u} [Field k] [CharZero k] [Field E] [Algebra k E] [Fintype ι] {n : ℕ}
  {P R : ι → E} {t : E} {C : Fin (n + 2) → ι → k} {c : Fin (n + 2) → k}
  [Algebra (RatField k n) E] [IsScalarTower k (RatField k n) E]
  [FiniteDimensional (RatField k n) E] [Algebra.IsSeparable (RatField k n) E]

/-- The form `Y dx₀ ∧ … ∧ dx_n` is regular at all places at which the sections other than the one
of index `e` have no zero. -/
def IsRegularOff (k : Type u) [Field k] {E : Type u} [Field E] (n : ℕ) [Algebra (RatField k n) E]
    [FiniteDimensional (RatField k n) E] [Algebra.IsSeparable (RatField k n) E]
    (e : ℕ) (Y : E) : Prop :=
  (∀ (π : PolRing k n) (hπ : Prime π) (j₀ : Fin (n + 1)), ¬ π ∣ pderiv (ULift.up j₀) π →
    (∀ j : Fin (n + 1), Associated π (X (ULift.up j)) → ((baseIdx n).succAbove j).val = e) →
    ∀ [IsDiscreteValuationRing (primeValuationSubring π hπ)],
    ∀ v ∈ places (primeValuationSubring π hπ) E,
      v (algebraMap (RatField k n) E (primeRow π j₀ j₀) * Y) < 1) ∧
  (e = n → ∀ [IsDiscreteValuationRing (infinityValuationSubring (k := k) (σ := RatVar n))],
    ∀ v ∈ places (infinityValuationSubring (k := k) (σ := RatVar n)) E,
      v (coordE k (n := n) E 0 ^ (n + 1) * Y) < 1)

lemma IsRegularOff.add {e : ℕ} {Y Z : E} (hY : IsRegularOff k n e Y) (hZ : IsRegularOff k n e Z) :
    IsRegularOff k n e (Y + Z) := by
  refine ⟨fun π hπ j₀ hj₀ ha _ v hv ↦ ?_, fun he _ v hv ↦ ?_⟩
  · rw [mul_add]
    exact (v.map_add _ _).trans_lt (max_lt (hY.1 π hπ j₀ hj₀ ha v hv) (hZ.1 π hπ j₀ hj₀ ha v hv))
  · rw [mul_add]
    exact (v.map_add _ _).trans_lt (max_lt (hY.2 he v hv) (hZ.2 he v hv))

lemma IsRegularOff.neg {e : ℕ} {Y : E} (hY : IsRegularOff k n e Y) : IsRegularOff k n e (-Y) := by
  refine ⟨fun π hπ j₀ hj₀ ha _ v hv ↦ ?_, fun he _ v hv ↦ ?_⟩
  · rw [mul_neg, v.map_neg]
    exact hY.1 π hπ j₀ hj₀ ha v hv
  · rw [mul_neg, v.map_neg]
    exact hY.2 he v hv

lemma IsRegularOff.zero (e : ℕ) : IsRegularOff k (E := E) n e 0 := by
  refine ⟨fun π hπ j₀ hj₀ ha _ v hv ↦ ?_, fun he _ v hv ↦ ?_⟩ <;>
  · rw [mul_zero, map_zero]
    exact zero_lt_one

lemma IsRegularOff.sign {e : ℕ} {Y : E} (hY : IsRegularOff k n e Y) (m : ℕ) :
    IsRegularOff k n e ((-1) ^ m * Y) := by
  rcases neg_one_pow_eq_or E m with h | h
  · rwa [h, one_mul]
  · rw [h, neg_one_mul]
    exact hY.neg

/-- The trace of a regular term, at a prime polynomial. -/
lemma IsRegularOff.prime {e : ℕ} {Y : E} (hY : IsRegularOff k n e Y) {π : PolRing k n}
    (hπ : Prime π)
    (ha : ∀ j : Fin (n + 1), Associated π (X (ULift.up j)) → ((baseIdx n).succAbove j).val = e) :
    Algebra.trace (RatField k n) E Y ∈ primeValuationSubring π hπ := by
  obtain ⟨j₀, hj₀⟩ := exists_not_dvd_pderiv hπ
  have := (isDiscreteValuationRing_primeValuationSubring π hπ).1
  exact trace_mem_prime hπ hj₀ fun v hv ↦ hY.1 π hπ j₀ hj₀ ha v hv

/-- The trace of a regular term, at infinity. -/
lemma IsRegularOff.infinity {Y : E} (hY : IsRegularOff k n n Y) :
    IsSmallAtInfinity (k := k) (ULift.up 0 : RatVar n)
      (algebraMap (PolRing k n) (RatField k n) (X (ULift.up 0)) ^ (n + 1) *
        Algebra.trace (RatField k n) E Y) := by
  have := (isDiscreteValuationRing_infinityValuationSubring (k := k) (ULift.up 0 : RatVar n)).1
  exact trace_mem_infinity 0 fun v hv ↦ hY.2 rfl v hv

/-- **A constant that is a sum of regular terms is zero.** -/
theorem constant_eq_zero (z : E) (a : k)
    (ha : algebraMap (PolRing k n) (RatField k n) (prodX k n) * Algebra.trace (RatField k n) E z =
      algebraMap k (RatField k n) a)
    (Y : ℕ → E) (hY : ∀ e < n + 2, IsRegularOff k n e (Y e))
    (hz : z = ∑ e ∈ Finset.range (n + 2), Y e) : a = 0 := by
  let W := algebraMap (PolRing k n) (RatField k n) (prodX k n)
  let f (j : Fin (n + 1)) : RatField k n :=
    W * Algebra.trace (RatField k n) E (Y ((baseIdx n).succAbove j).val)
  let g : RatField k n := W * Algebra.trace (RatField k n) E (Y n)
  have hWmem (π : PolRing k n) (hπ : Prime π) : W ∈ primeValuationSubring π hπ :=
    algebraMap_mem_primeValuationSubring _ _ _
  refine eq_zero_of_sum_eq_constant a f g ?_ (fun j π hπ hna ↦ ?_) (fun π hπ hna ↦ ?_)
    (fun j ↦ ?_) ?_
  · -- the sum
    rw [← ha, hz, map_sum, Finset.mul_sum, Finset.sum_range, Fin.sum_univ_succAbove _ (baseIdx n),
      add_comm]
    rfl
  · exact mul_mem (hWmem π hπ) ((hY _ ((baseIdx n).succAbove j).2).prime hπ
      fun i hi ↦ absurd hi (hna i))
  · exact mul_mem (hWmem π hπ) ((hY n (by omega)).prime hπ fun i hi ↦ absurd hi (hna i))
  · -- along `x_j = 0`
    have h1 : f j * (algebraMap (PolRing k n) (RatField k n) (X (ULift.up j)))⁻¹ =
        algebraMap (PolRing k n) (RatField k n)
          (∏ l ∈ Finset.univ.erase j, (X (ULift.up l) : PolRing k n)) *
          Algebra.trace (RatField k n) E (Y ((baseIdx n).succAbove j).val) := by
      have hX : algebraMap (PolRing k n) (RatField k n) (X (ULift.up j)) ≠ 0 :=
        algebraMap_ne_zero' (X_ne_zero _)
      change W * _ * _ = _
      have hW : W = algebraMap (PolRing k n) (RatField k n) (X (ULift.up j)) *
          algebraMap (PolRing k n) (RatField k n)
            (∏ l ∈ Finset.univ.erase j, (X (ULift.up l) : PolRing k n)) := by
        rw [← map_mul, ← prodX_eq j]
      rw [hW]
      field_simp
    rw [h1]
    refine mul_mem (algebraMap_mem_primeValuationSubring _ _ _)
      ((hY _ ((baseIdx n).succAbove j).2).prime (prime_coord j) fun i hi ↦ ?_)
    rw [associated_X_iff] at hi
    obtain rfl : j = i := congrArg ULift.down hi
    rfl
  · -- at infinity
    have h1 := (hY n (by omega)).infinity
    have hX : algebraMap (PolRing k n) (RatField k n) (X (ULift.up 0)) ≠ 0 :=
      algebraMap_ne_zero' (X_ne_zero _)
    have hunit : W / algebraMap (PolRing k n) (RatField k n) (X (ULift.up 0) ^ (n + 1)) ∈
        infinityValuationSubring (k := k) (σ := RatVar n) := by
      refine div_mem_infinityValuationSubring (pow_ne_zero _ (X_ne_zero _)) ?_
      rw [totalDegree_X_pow, prodX]
      refine (totalDegree_finsetProd _ _).trans ?_
      simp
    have h2 := IsSmallAtInfinity.mul hunit h1
    convert h2 using 1
    change W * _ = _
    rw [map_pow]
    field_simp

section Places

variable (h : IsGeneral P R t C c) (hξ : ∀ j : Fin (n + 1), coordE k E j = quot P R t C c j)

include h hξ

/-- At a place over a prime polynomial, the sections other than the one of index `e` are good. -/
lemma isGood_of_prime {e : ℕ} {π : PolRing k n} {hπ : Prime π}
    (ha : ∀ j : Fin (n + 1), Associated π (X (ULift.up j)) → ((baseIdx n).succAbove j).val = e)
    [IsDiscreteValuationRing (primeValuationSubring π hπ)] {v : Valuation E ℤᵐ⁰}
    (hv : v ∈ places (primeValuationSubring π hπ) E) (s : Fin (n + 2)) (hs : s.val ≠ e) :
    IsGood P R t v.valuationSubring (C s) (c s) := by
  have hconst : ∀ a : k, algebraMap k E a ∈ v.valuationSubring := fun a ↦ by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [map_zero]; exact zero_mem _
    · exact (valuation_constant (algebraMap_mem_prime (k := k) π hπ) hv a ha0).le
  have hq (j : Fin (n + 1)) : quot P R t C c j ∈ v.valuationSubring := by
    rw [← hξ]
    exact (valuation_algebraMap_le_one_iff hv).2 (algebraMap_mem_primeValuationSubring _ _ _)
  have hb := h.isGood_base hconst hq
  by_cases hsb : s = baseIdx n
  · rw [hsb]
    exact hb
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hsb
    refine h.isGood_of_inv_mem hconst hb ?_
    have hnd : ¬ π ∣ (X (ULift.up j) : PolRing k n) := fun hd ↦
      hs (ha j (hπ.associated_of_dvd (prime_coord j) hd))
    have h1 : v (coordE k E j) = 1 := valuation_algebraMap_eq_one hv
      (algebraMap_mem_primeValuationSubring _ _ _) (inv_mem_primeValuationSubring _ hnd)
      (algebraMap_ne_zero' (X_ne_zero _))
    rw [← hξ, Valuation.mem_valuationSubring_iff, map_inv₀, h1, inv_one]

/-- At a place at infinity, the sections other than the base section are good. -/
lemma isGood_of_infinity
    [IsDiscreteValuationRing (infinityValuationSubring (k := k) (σ := RatVar n))]
    {v : Valuation E ℤᵐ⁰} (hv : v ∈ places (infinityValuationSubring (k := k) (σ := RatVar n)) E)
    (s : Fin (n + 2)) (hs : s.val ≠ n) : IsGood P R t v.valuationSubring (C s) (c s) := by
  have hconst : ∀ a : k, algebraMap k E a ∈ v.valuationSubring := fun a ↦ by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [map_zero]; exact zero_mem _
    · exact (valuation_constant (algebraMap_mem_infinity (k := k)) hv a ha0).le
  have hsb : s ≠ baseIdx n := by
    rintro rfl
    exact hs rfl
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hsb
  refine h.isGood_of_not_base hconst (fun hb ↦ ?_) (fun i l ↦ ?_) j
  · -- the base section is not good
    have h1 : quot P R t C c 0 ∈ v.valuationSubring := secVal_div_mem hconst hb
    rw [← hξ, Valuation.mem_valuationSubring_iff] at h1
    have h2 : v (algebraMap (RatField k n) E (infinityUniformizer k (0 : Fin (n + 1)))) < 1 := by
      refine (valuation_algebraMap_lt_one_iff hv _).2 ?_
      rw [(isDiscreteValuationRing_infinityValuationSubring (k := k) (ULift.up 0 : RatVar n)).2]
      exact Ideal.mem_span_singleton_self _
    have h3 : v (coordE k E (0 : Fin (n + 1)) * algebraMap (RatField k n) E
        (infinityUniformizer k (0 : Fin (n + 1)))) = 1 := by
      have : coordE k E (0 : Fin (n + 1)) * algebraMap (RatField k n) E
          (infinityUniformizer k (0 : Fin (n + 1))) = 1 := by
        rw [coordE, ← map_mul]
        change algebraMap (RatField k n) E (_ * (algebraMap _ _ _)⁻¹) = 1
        rw [mul_inv_cancel₀ (algebraMap_ne_zero' (X_ne_zero _)), map_one]
      rw [this, map_one]
    rw [map_mul] at h3
    have h4 : v (coordE k E (0 : Fin (n + 1))) * v (algebraMap (RatField k n) E
        (infinityUniformizer k (0 : Fin (n + 1)))) < 1 := by
      calc _ ≤ 1 * v (algebraMap (RatField k n) E (infinityUniformizer k (0 : Fin (n + 1)))) :=
            mul_le_mul' h1 le_rfl
        _ < 1 := by rwa [one_mul]
    exact h4.ne h3
  · rw [← hξ, ← hξ, Valuation.mem_valuationSubring_iff, ← map_div₀,
      valuation_algebraMap_le_one_iff hv]
    refine div_mem_infinityValuationSubring (X_ne_zero _) ?_
    rw [totalDegree_X, totalDegree_X]

variable {F : Type u} [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]

/-- **A criterion for regular terms**: the term `η ω ∧ dθ/θ`, where `ω` is a form with coefficients
in a subring `A` of `F`, `η, θ ∈ E`. At a place at which the sections other than the one of index
`e` are good, the elements of `A`, `η` and `θ` must be integers, and one of the following must hold:
`θ` is a unit; `η` is a non-unit; `F` is not contained in the ring of integers. -/
theorem isRegularOff_mul_formPair {e : ℕ} (htr : Algebra.trdeg k F ≤ n) {A : Subalgebra k F}
    (hfrac : ∀ x : F, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {ω : ⋀[F]^n Ω[F⁄k]}
    (hω : ω ∈ regForms k n A) {η θ : E} (hθ0 : θ ≠ 0)
    (H : ∀ v : Valuation E ℤᵐ⁰, (∀ a : k, a ≠ 0 → v (algebraMap k E a) = 1) →
      (∀ s : Fin (n + 2), s.val ≠ e → IsGood P R t v.valuationSubring (C s) (c s)) →
      (∀ a ∈ A, v (algebraMap F E a) ≤ 1) ∧ v η ≤ 1 ∧ v θ ≤ 1 ∧
        (v θ = 1 ∨ v η < 1 ∨ ∃ x : F, 1 < v (algebraMap F E x))) :
    IsRegularOff k n e (η * formPair (partials k n E) (logVec (partials k n E) θ) ω) := by
  -- the statement at one place
  have key (v : Valuation E ℤᵐ⁰) (T : E) (hv1 : ∀ a : k, a ≠ 0 → v (algebraMap k E a) = 1)
      (hgood : ∀ s : Fin (n + 2), s.val ≠ e → IsGood P R t v.valuationSubring (C s) (c s))
      (hT : ∀ {h θ : E} {z : Fin n → E}, v h ≤ 1 → (∀ i, v (z i) ≤ 1) → v θ ≤ 1 → θ ≠ 0 →
        (v θ = 1 ∨ v h < 1 ∨ ∃ Q : MvPolynomial (Fin n) k, Q ≠ 0 ∧ v (aeval z Q) < 1) →
        v (T * (h * formDet (partials k n E) z θ)) < 1) :
      v (T * (η * formPair (partials k n E) (logVec (partials k n E) θ) ω)) < 1 := by
    obtain ⟨hA, hη, hθ, hcase⟩ := H v hv1 hgood
    induction hω using AddSubgroup.closure_induction with
    | mem ω hω =>
      obtain ⟨a, ha, z, hz, rfl⟩ := hω
      have e1 : T * (η * formPair (partials k n E) (logVec (partials k n E) θ)
          (a • exteriorPower.ιMulti F n fun i ↦ KaehlerDifferential.D k F (z i))) =
          T * ((η * algebraMap F E a) * formDet (partials k n E)
            (fun i ↦ algebraMap F E (z i)) θ) := by
        rw [map_smul, formPair_ιMulti, Algebra.smul_def]
        ring
      rw [e1]
      refine hT ?_ (fun i ↦ hA _ (hz i)) hθ hθ0 ?_
      · rw [map_mul]
        exact mul_le_one' hη (hA a ha)
      · rcases hcase with h1 | h1 | h1
        · exact Or.inl h1
        · refine Or.inr (Or.inl ?_)
          rw [map_mul]
          calc _ ≤ v η * 1 := mul_le_mul' le_rfl (hA a ha)
            _ < 1 := by rwa [mul_one]
        · exact Or.inr (Or.inr (exists_polynomial_valuation_lt_one v htr A hA hfrac h1 z hz))
    | zero =>
      rw [map_zero, mul_zero, mul_zero, map_zero]
      exact zero_lt_one
    | add ω ω' _ _ h1 h2 =>
      rw [map_add, mul_add, mul_add]
      exact (v.map_add _ _).trans_lt (max_lt h1 h2)
    | neg ω _ h1 =>
      rw [map_neg, mul_neg, mul_neg, v.map_neg]
      exact h1
  refine ⟨fun π hπ j₀ hj₀ ha _ v hv ↦ ?_, fun he _ v hv ↦ ?_⟩
  · exact key v _ (valuation_constant (algebraMap_mem_prime (k := k) π hπ) hv)
      (isGood_of_prime h hξ ha hv)
      fun hh hz hθ hθ0 hc ↦ valuation_formDet_prime hπ hv hj₀ hh hz hθ hθ0 hc
  · subst he
    exact key v _ (valuation_constant (algebraMap_mem_infinity (k := k)) hv)
      (isGood_of_infinity h hξ hv)
      fun hh hz hθ hθ0 hc ↦ valuation_formDet_infinity 0 hv hh hz hθ hθ0 hc

end Places

end Regular

end SGA.SGA1.ExposeXI
