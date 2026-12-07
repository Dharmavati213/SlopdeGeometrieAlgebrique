/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Roots which kill inertia

Let `O → O'` be a local injection of discrete valuation rings, and `σ` an automorphism of `O'` of prime order `ℓ`, invertible in `O`, which acts
trivially on the residue field. Suppose that `σ` fixes an element `x` whose power `x ^ n` is an element `c` of `O`. If `ℓ ^ M` divides `n`, and
`c` lies in the maximal ideal `𝔪` but not in `𝔪 ^ (M + 1)`, then `σ` is the identity on `O`.

This is the content of Abhyankar's lemma (SGA 1 X.3.6): once a root of high order of `c` is added, nothing is ramified any more. The
ramification indices need not be known.
-/

open IsLocalRing

namespace IsDiscreteValuationRing

section Aut

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- An automorphism of order `ℓ`, invertible in `O`, with `τ ϖ - ϖ ∈ 𝔪 ^ 2` and trivial on the residue field, is the identity. -/
theorem ringEquiv_eq_self_of_sub_mem_sq (τ : O ≃+* O) (hτ : ∀ y, τ y - y ∈ maximalIdeal O) {ϖ : O} (hϖ : Irreducible ϖ)
    (h2 : τ ϖ - ϖ ∈ maximalIdeal O ^ 2) {ℓ : ℕ} (hℓ : ∀ y, (τ : O → O)^[ℓ] y = y) (hu : IsUnit (ℓ : O)) (y : O) : τ y = y := by
  have hm : maximalIdeal O = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hpow : ∀ k, maximalIdeal O ^ k = Ideal.span {ϖ ^ k} := fun k => by rw [hm, Ideal.span_singleton_pow]
  -- `τ` acts trivially on the graded ring
  have hgr : ∀ k, ∀ z ∈ maximalIdeal O ^ k, τ z - z ∈ maximalIdeal O ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro z _; simpa using hτ z
    | succ k ih =>
      intro z hz
      rw [hpow, Ideal.mem_span_singleton] at hz
      obtain ⟨w, rfl⟩ := hz
      have e : τ (ϖ ^ (k + 1) * w) - ϖ ^ (k + 1) * w =
          τ (ϖ ^ k * w) * (τ ϖ - ϖ) + (τ (ϖ ^ k * w) - ϖ ^ k * w) * ϖ := by
        simp only [map_mul, map_pow]
        ring
      have h3 : ϖ ^ k * w ∈ maximalIdeal O ^ k := by
        rw [hpow, Ideal.mem_span_singleton]; exact dvd_mul_right _ _
      have h4 := ih _ h3
      have h5 : τ (ϖ ^ k * w) ∈ maximalIdeal O ^ k := by
        have := add_mem (Ideal.pow_le_pow_right (Nat.le_succ k) h4) h3
        simpa using this
      rw [e]
      refine add_mem ?_ ?_
      · have := Ideal.mul_mem_mul h5 h2
        rwa [← pow_add] at this
      · have h6 : ϖ ∈ maximalIdeal O := hϖ.not_isUnit
        have := Ideal.mul_mem_mul h4 h6
        rwa [← pow_succ] at this
  -- `τ - 1` maps `O` to all powers of the maximal ideal
  have hall : ∀ k, ∀ z, τ z - z ∈ maximalIdeal O ^ k := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      have hz := ih z
      have hit : ∀ i, (τ : O → O)^[i] z - z - i * (τ z - z) ∈ maximalIdeal O ^ (k + 1) := by
        intro i
        induction i with
        | zero => simp
        | succ i ihi =>
          have e : (τ : O → O)^[i + 1] z - z - ((i + 1 : ℕ) : O) * (τ z - z) =
              (τ ((τ : O → O)^[i] z - z) - ((τ : O → O)^[i] z - z)) + ((τ : O → O)^[i] z - z - i * (τ z - z)) := by
            rw [Function.iterate_succ_apply', map_sub]
            push_cast
            ring
          have h7 : (τ : O → O)^[i] z - z ∈ maximalIdeal O ^ k := by
            have := add_mem (Ideal.pow_le_pow_right (Nat.le_succ k) ihi) (Ideal.mul_mem_left _ (i : O) hz)
            simpa using this
          rw [e]
          exact add_mem (hgr k _ h7) ihi
      have h8 := hit ℓ
      rw [hℓ z, sub_self, zero_sub, neg_mem_iff] at h8
      exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h8
  rw [← sub_eq_zero]
  have h9 : τ y - y ∈ (⨅ k : ℕ, maximalIdeal O ^ k : Ideal O) := by
    rw [Ideal.mem_iInf]
    exact fun k => hall k y
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsPrime.ne_top inferInstance)] at h9

end Aut

variable {O O' : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']

/-- Let `O → O'` be a local injection of discrete valuation rings, and `σ` an automorphism of `O'`, trivial on the residue field, which extends an
automorphism `τ` of `O`. Let `σ` have prime order `ℓ`, invertible in `O`, and fix an element `x` with `x ^ n = c ∈ O`, where `ℓ ^ M` divides `n`. If `c`
lies in the maximal ideal `𝔪`, but not in `𝔪 ^ (M + 1)`, then `τ` is the identity. -/
theorem ringEquiv_eq_self_of_root (i : O →+* O') [IsLocalHom i] (hi : Function.Injective i) (σ : O' ≃+* O') (τ : O ≃+* O)
    (hστ : ∀ y, σ (i y) = i (τ y)) (hσ : ∀ y, σ y - y ∈ maximalIdeal O') {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓu : IsUnit (ℓ : O))
    (hσℓ : ∀ y, (σ : O' → O')^[ℓ] y = y) {x : O'} (hx : σ x = x) {c : O} {M n : ℕ} (hn : ℓ ^ M ∣ n)
    (hc : c ∈ maximalIdeal O) (hcM : c ∉ maximalIdeal O ^ (M + 1)) (hxc : x ^ n = i c) (y : O) : τ y = y := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  obtain ⟨ϖ', hϖ'⟩ := exists_irreducible O'
  have hm : maximalIdeal O = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hm' : maximalIdeal O' = Ideal.span {ϖ'} := hϖ'.maximalIdeal_eq
  have hτ : ∀ y, τ y - y ∈ maximalIdeal O := fun y => by
    have h1 := hσ (i y)
    rw [hστ, ← map_sub] at h1
    by_contra h2
    exact h1 ((not_not.1 h2).map i)
  have hτℓ : ∀ y, (τ : O → O)^[ℓ] y = y := fun y => by
    refine hi ?_
    have h1 : ∀ k, i ((τ : O → O)^[k] y) = (σ : O' → O')^[k] (i y) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hστ, ih]
    rw [h1, hσℓ]
  by_contra hne
  -- write `σ ϖ' = z ϖ'`
  have hz : ∃ z : O', σ ϖ' = z * ϖ' := by
    have h1 : σ ϖ' ∈ maximalIdeal O' := by
      have := add_mem (hσ ϖ') (show ϖ' ∈ maximalIdeal O' from hϖ'.not_isUnit)
      simpa using this
    rw [hm', Ideal.mem_span_singleton'] at h1
    obtain ⟨z, hz⟩ := h1
    exact ⟨z, hz.symm⟩
  obtain ⟨z, hz⟩ := hz
  have hϖ'0 : ϖ' ≠ 0 := hϖ'.ne_zero
  let ρ := residue O'
  have hρ : ∀ y, ρ (σ y) = ρ y := fun y => by
    rw [← sub_eq_zero, ← map_sub]
    exact (residue_eq_zero_iff _).2 (hσ y)
  -- `z ^ ℓ` is one in the residue field
  have hzℓ : ρ z ^ ℓ = 1 := by
    have h1 : ∀ k, ∃ w, (σ : O' → O')^[k] ϖ' = w * ϖ' ∧ ρ w = ρ z ^ k := by
      intro k
      induction k with
      | zero => exact ⟨1, by simp, by simp⟩
      | succ k ih =>
        obtain ⟨w, hw, hw'⟩ := ih
        refine ⟨σ w * z, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hw, map_mul, hz, mul_assoc]
        · rw [map_mul, hρ, hw', pow_succ]
    obtain ⟨w, hw, hw'⟩ := h1 ℓ
    rw [hσℓ] at hw
    have h2 : w = 1 := by
      refine mul_right_cancel₀ hϖ'0 ?_
      rw [one_mul, ← hw]
    rw [← hw', h2, map_one]
  -- the valuations of `x` and `i ϖ`
  have hc0 : c ≠ 0 := fun h => hcM (h ▸ Ideal.zero_mem _)
  have hi0 : ∀ y, y ≠ 0 → i y ≠ 0 := fun y hy h => hy (hi (h.trans (map_zero i).symm))
  have hx0 : x ≠ 0 := by
    intro h0
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hxc
      have h1 : IsUnit (i c) := hxc ▸ isUnit_one
      exact hc (isUnit_of_map_unit i c h1)
    rw [h0, zero_pow hn0] at hxc
    exact hi0 c hc0 hxc.symm
  obtain ⟨a, u, hxu⟩ := eq_unit_mul_pow_irreducible hx0 hϖ'
  obtain ⟨b, v, hbv⟩ := eq_unit_mul_pow_irreducible (hi0 ϖ hϖ.ne_zero) hϖ'
  obtain ⟨e, w, hcw⟩ := eq_unit_mul_pow_irreducible hc0 hϖ
  -- an element `u ϖ' ^ k`, and its image by `σ`
  have hfix : ∀ (k : ℕ) (u : O'ˣ), σ (u * ϖ' ^ k) - u * ϖ' ^ k = (σ u * z ^ k - u) * ϖ' ^ k := fun k u => by
    rw [map_mul, map_pow, hz]
    ring
  have hza : ρ z ^ a = 1 := by
    have h1 : (σ u * z ^ a - u) * ϖ' ^ a = 0 := by
      rw [← hfix, ← hxu, hx, sub_self]
    have h2 : σ u * z ^ a - u = 0 := (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ hϖ'0)
    have h3 := congrArg ρ (sub_eq_zero.1 h2)
    rw [map_mul, hρ, map_pow] at h3
    have h4 : ρ u ≠ 0 := (u.isUnit.map ρ).ne_zero
    exact mul_left_cancel₀ h4 (by rw [h3, mul_one])
  have hzb : ρ z ^ b ≠ 1 := by
    intro h1
    refine hne (ringEquiv_eq_self_of_sub_mem_sq τ hτ hϖ ?_ hτℓ hℓu y)
    -- `τ ϖ = η ϖ`
    have h2 : τ ϖ ∈ maximalIdeal O := by
      have := add_mem (hτ ϖ) (show ϖ ∈ maximalIdeal O from hϖ.not_isUnit)
      simpa using this
    rw [hm, Ideal.mem_span_singleton'] at h2
    obtain ⟨η, hη⟩ := h2
    have h3 : i (η - 1) * (v * ϖ' ^ b) = (σ v * z ^ b - v) * ϖ' ^ b := by
      rw [← hfix, ← hbv, hστ, ← hη, map_mul, map_sub, map_one]
      ring
    have h4 : i (η - 1) * v = σ v * z ^ b - v := by
      refine mul_right_cancel₀ (pow_ne_zero b hϖ'0) ?_
      rw [← h3, mul_assoc]
    have h5 : ρ (i (η - 1)) = 0 := by
      have h6 : ρ (i (η - 1)) * ρ v = 0 := by
        rw [← map_mul, h4, map_sub, map_mul, hρ, map_pow, h1, mul_one, sub_self]
      exact (mul_eq_zero.1 h6).resolve_right (v.isUnit.map ρ).ne_zero
    have h6 : η - 1 ∈ maximalIdeal O := by
      intro h7
      exact (residue_eq_zero_iff _).1 h5 (h7.map i)
    have h7 : τ ϖ - ϖ = (η - 1) * ϖ := by rw [← hη]; ring
    rw [h7, sq]
    exact Ideal.mul_mem_mul h6 hϖ.not_isUnit
  -- divisibility by `ℓ`
  have hord : orderOf (ρ z) = ℓ := orderOf_eq_prime_iff (hp := ⟨hℓ⟩) |>.2 ⟨hzℓ, fun h => hzb (by rw [h, one_pow])⟩
  have hℓa : ℓ ∣ a := hord ▸ orderOf_dvd_of_pow_eq_one hza
  have hℓb : ¬ ℓ ∣ b := fun h => hzb (orderOf_dvd_iff_pow_eq_one.1 (hord ▸ h))
  have hval : a * n = e * b := by
    have h1 : ((u : O') * ϖ' ^ a) ^ n = i w * (v * ϖ' ^ b) ^ e := by
      rw [← hxu, hxc, hcw, map_mul, map_pow, hbv]
    have h2 : ((u ^ n : O'ˣ) : O') * ϖ' ^ (a * n) = ((Units.map (i : O →* O') w * v ^ e : O'ˣ) : O') * ϖ' ^ (b * e) := by
      push_cast
      rw [pow_mul, pow_mul, ← mul_pow, h1, mul_pow, mul_assoc]
      rfl
    rw [mul_comm e b]
    exact unit_mul_pow_congr_pow hϖ' hϖ' _ _ _ _ h2
  have hdvd : ℓ ^ (M + 1) ∣ e := by
    refine (Nat.Coprime.pow_left (M + 1) ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓb)).dvd_of_dvd_mul_right ?_
    rw [← hval, pow_succ, mul_comm (ℓ ^ M)]
    exact mul_dvd_mul hℓa hn
  have he0 : 0 < e := by
    rw [Nat.pos_iff_ne_zero]
    rintro rfl
    rw [pow_zero, mul_one] at hcw
    exact hc (hcw ▸ w.isUnit)
  have heM : e ≤ M := by
    by_contra hcon
    refine hcM ?_
    rw [hcw, hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact (pow_dvd_pow ϖ (by omega)).mul_left _
  have h1 : M + 1 < ℓ ^ (M + 1) := Nat.lt_pow_self hℓ.one_lt
  have h2 := Nat.le_of_dvd he0 hdvd
  omega

end IsDiscreteValuationRing
