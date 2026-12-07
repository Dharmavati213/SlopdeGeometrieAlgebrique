/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import SGA.Foundations.LinearGroup.ClosedOrbits

/-!
# Tori of matrices, and their fixed points in closed cones

Let `k` be an infinite field.

* `torusWeight t d`: the value of the character `d` at the point `t` of the torus `(kˣ) ^ r`.
* `IsTorusHom τ`: a homomorphism `τ` from `(kˣ) ^ r` to `GL n k` which is diagonal in some basis, with characters on the diagonal.
* `IsTorusHom.exists_eigenvector`: let `Z` be a closed stable cone for a group which contains the image of `τ`, not contained in the subspace `U`. Then
  `Z` contains an eigenvector of the torus which is not in `U`. So a torus has a fixed point on every closed set of the projective space that is stable.

The proof goes to a limit along one-parameter subgroups of the torus. Borel's fixed point theorem is not used.
-/

open MvPolynomial Matrix

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}

/-- The value of the character `d` at the point `t` of a torus. -/
def torusWeight (t : Fin r → kˣ) (d : Fin r → ℤ) : kˣ := ∏ c, t c ^ d c

lemma torusWeight_mul (t t' : Fin r → kˣ) (d : Fin r → ℤ) : torusWeight (t * t') d = torusWeight t d * torusWeight t' d := by
  simp only [torusWeight, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

lemma torusWeight_update (s : kˣ) (c : Fin r) (d : Fin r → ℤ) : torusWeight (Function.update 1 c s) d = s ^ d c := by
  rw [torusWeight, Finset.prod_eq_single c]
  · rw [Function.update_self]
  · intro c' _ hc'
    rw [Function.update_of_ne hc', Pi.one_apply, one_zpow]
  · exact fun h ↦ (h (Finset.mem_univ c)).elim

/-- A homomorphism from a torus to `GL n k` that is diagonal in some basis, with characters of the torus on the diagonal. -/
def IsTorusHom (τ : (Fin r → kˣ) →* GL n k) : Prop :=
  ∃ (b : Module.Basis n k (n → k)) (χ : n → Fin r → ℤ), ∀ t i, (τ t : Matrix n n k) *ᵥ b i = (torusWeight t (χ i) : k) • b i

/-- The linear automorphism defined by a matrix. -/
noncomputable def Matrix.GeneralLinearGroup.mulVecEquiv (g : GL n k) : (n → k) ≃ₗ[k] (n → k) :=
  LinearEquiv.ofLinearMap (mulVecLin (g : Matrix n n k)) (mulVecLin ((g⁻¹ : GL n k) : Matrix n n k))
    (by rw [← mulVecLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, mulVecLin_one])
    (by rw [← mulVecLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, mulVecLin_one])

/-- A conjugate of a torus is a torus. -/
lemma IsTorusHom.conj {τ : (Fin r → kˣ) →* GL n k} (h : IsTorusHom τ) (g : GL n k) : IsTorusHom ((MulAut.conj g).toMonoidHom.comp τ) := by
  obtain ⟨b, χ, hb⟩ := h
  refine ⟨b.map g.mulVecEquiv, χ, fun t i ↦ ?_⟩
  change ((g * τ t * g⁻¹ : GL n k) : Matrix n n k) *ᵥ ((g : Matrix n n k) *ᵥ b i) = _ • ((g : Matrix n n k) *ᵥ b i)
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, ← mulVec_mulVec, hb, mulVec_smul]

/-- The set of the characters that occur in a vector. -/
noncomputable def weightSupport [DecidableEq k] (b : Module.Basis n k (n → k)) (χ : n → Fin r → ℤ) (y : n → k) : Finset (Fin r → ℤ) :=
  (Finset.univ.filter fun i ↦ b.repr y i ≠ 0).image χ

/-- Let `Z` be a closed stable cone for a group which contains a torus, not contained in the subspace `U`. Then `Z` contains an eigenvector of the torus
which is not in `U`. -/
theorem IsTorusHom.exists_eigenvector [Infinite k] {τ : (Fin r → kˣ) →* GL n k} (h : IsTorusHom τ) {Γ : Subgroup (GL n k)} (hτ : ∀ t, τ t ∈ Γ)
    {U : Submodule k (n → k)} {Z : Set (n → k)} (hZ : MvPolynomial.IsZariskiClosed Z) (hZs : Γ.IsStableCone U Z) {x : n → k} (hx : x ∈ Z)
    (hxU : x ∉ U) : ∃ y ∈ Z, y ∉ U ∧ ∃ d : Fin r → ℤ, ∀ t, (τ t : Matrix n n k) *ᵥ y = (torusWeight t d : k) • y := by
  classical
  obtain ⟨b, χ, hb⟩ := h
  -- the action of the torus on a vector
  have hact (t : Fin r → kˣ) (y : n → k) : (τ t : Matrix n n k) *ᵥ y = ∑ i, (b.repr y i * (torusWeight t (χ i) : k)) • b i := by
    conv_lhs => rw [← b.sum_repr y]
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_smul, hb, smul_smul]
  induction hN : (weightSupport b χ x).card using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    by_cases hD : ∀ d ∈ weightSupport b χ x, ∀ d' ∈ weightSupport b χ x, d = d'
    · -- only one character occurs
      have hne : ∃ i, b.repr x i ≠ 0 := by
        by_contra hall
        push Not at hall
        refine hxU ?_
        rw [← b.sum_repr x]
        refine sum_mem fun i _ ↦ ?_
        rw [hall i, zero_smul]
        exact zero_mem _
      obtain ⟨i₀, hi₀⟩ := hne
      have hmem (i : n) (hi : b.repr x i ≠ 0) : χ i ∈ weightSupport b χ x := Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩
      refine ⟨x, hx, hxU, χ i₀, fun t ↦ ?_⟩
      rw [hact]
      conv_rhs => rw [← b.sum_repr x]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : b.repr x i = 0
      · rw [hi, zero_mul, zero_smul, smul_zero]
      · rw [hD _ (hmem i hi) _ (hmem i₀ hi₀), smul_smul, mul_comm]
    · push Not at hD
      obtain ⟨d, hd, d', hd', hdd'⟩ := hD
      obtain ⟨c, hc⟩ := Function.ne_iff.mp hdd'
      -- the smallest value of the one-parameter subgroup `c`
      obtain ⟨d₀, hd₀, hmin⟩ := (weightSupport b χ x).exists_min_image (fun d ↦ d c) ⟨d, hd⟩
      let m : ℤ := d₀ c
      have hle (i : n) (hi : b.repr x i ≠ 0) : m ≤ χ i c := hmin _ (Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩)
      let w (p : n) : Polynomial k := ∑ i, Polynomial.C (b.repr x i * b i p) * Polynomial.X ^ (χ i c - m).toNat
      have hw (s : kˣ) : (fun p ↦ (w p).eval (s : k)) = ((s ^ (-m) : kˣ) : k) • ((τ (Function.update 1 c s) : Matrix n n k) *ᵥ x) := by
        funext p
        rw [hact, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, torusWeight_update, Pi.smul_apply, smul_eq_mul]
        by_cases hi : b.repr x i = 0
        · rw [hi]
          ring
        · have h1 : (s : k) ^ (χ i c - m).toNat = ((s ^ (-m) * s ^ χ i c : kˣ) : k) := by
            obtain ⟨e, he⟩ := Int.le.dest (hle i hi)
            rw [← zpow_add, neg_add_eq_sub, ← he, add_sub_cancel_left, Int.toNat_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
          rw [h1, Units.val_mul]
          ring
      let x₀ : n → k := fun p ↦ (w p).eval 0
      have hx₀ : x₀ ∈ Z := by
        refine hZ.mem_of_infinite_curve w (A := {s | s ≠ 0}) ?_ (fun s hs ↦ ?_) 0
        · exact (Set.finite_singleton (0 : k)).infinite_compl
        · have h1 := hw (Units.mk0 s hs)
          rw [Units.val_mk0] at h1
          rw [h1]
          exact hZs.smul_mem _ (Units.ne_zero _) _ (hZs.mulVec_mem _ (hτ _) _ hx)
      have hx₀' : x₀ = ∑ i, (if χ i c = m then b.repr x i else 0) • b i := by
        funext p
        rw [Finset.sum_apply]
        refine (Polynomial.eval_finsetSum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]
        by_cases hi : b.repr x i = 0
        · rw [hi, zero_mul, zero_mul, ite_self, zero_mul]
        · by_cases him : χ i c = m
          · rw [ite_eq_left him, him, sub_self, Int.toNat_zero, pow_zero, mul_one]
          · have h1 : (χ i c - m).toNat ≠ 0 := by
              have := hle i hi
              lia
            rw [ite_eq_right him, zero_pow h1, mul_zero, zero_mul]
      have hrepr (i : n) : b.repr x₀ i = if χ i c = m then b.repr x i else 0 := by
        rw [hx₀', b.repr_sum_self]
      have hrepr' (i : n) : b.repr (x + -x₀) i = if χ i c = m then 0 else b.repr x i := by
        rw [map_add, map_neg, Finsupp.add_apply, Finsupp.neg_apply, hrepr]
        split_ifs
        · exact add_neg_cancel _
        · rw [neg_zero, add_zero]
      -- in `x₀` and in `x - x₀` fewer characters occur
      have hs₀ : weightSupport b χ x₀ ⊂ weightSupport b χ x := by
        have h1 (e : Fin r → ℤ) (he : e ∈ weightSupport b χ x₀) : e ∈ weightSupport b χ x ∧ e c = m := by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
          have h2 := (Finset.mem_filter.mp hi).2
          rw [hrepr] at h2
          by_cases him : χ i c = m
          · rw [ite_eq_left him] at h2
            exact ⟨Finset.mem_image.mpr ⟨i, by simp [h2], rfl⟩, him⟩
          · rw [ite_eq_right him] at h2
            exact (h2 rfl).elim
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ (h1 e he).1, fun heq ↦ hc ?_⟩
        rw [(h1 d (heq ▸ hd)).2, (h1 d' (heq ▸ hd')).2]
      have hs₁ : weightSupport b χ (x + -x₀) ⊂ weightSupport b χ x := by
        have h1 (e : Fin r → ℤ) (he : e ∈ weightSupport b χ (x + -x₀)) : e ∈ weightSupport b χ x ∧ e c ≠ m := by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
          have h2 := (Finset.mem_filter.mp hi).2
          rw [hrepr'] at h2
          by_cases him : χ i c = m
          · rw [ite_eq_left him] at h2
            exact (h2 rfl).elim
          · rw [ite_eq_right him] at h2
            exact ⟨Finset.mem_image.mpr ⟨i, by simp [h2], rfl⟩, him⟩
        exact Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ (h1 e he).1, fun heq ↦ (h1 d₀ (heq ▸ hd₀)).2 rfl⟩
      by_cases hxU₀ : x₀ ∈ U
      · refine ih _ (hN ▸ Finset.card_lt_card hs₁) (hZs.add_mem _ (neg_mem hxU₀) _ hx) (fun h ↦ hxU ?_) rfl
        have h1 := add_mem h hxU₀
        rwa [neg_add_cancel_right] at h1
      · exact ih _ (hN ▸ Finset.card_lt_card hs₀) hx₀ hxU₀ rfl
