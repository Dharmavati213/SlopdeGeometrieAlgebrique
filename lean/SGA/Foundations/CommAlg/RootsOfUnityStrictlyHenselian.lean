/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import SGA.Foundations.StrictHenselization

/-!
# Roots of unity in a strictly henselian ring

Let `R` be a strictly henselian ring and `n` an integer which is invertible in `R`. Then `R` has exactly
`n` roots of unity of order dividing `n`, and every ring map `θ : R → K` to a field sends them
bijectively onto those of `K` (`IsStrictlyHenselian.bijective_restrictRootsOfUnity`).

`PrimeToResidueTateModule R` is the limit of the groups `μ_n(R)` over the `n` invertible in `R`, for the
maps `μ_m(R) → μ_n(R)`, `ζ ↦ ζ^(m/n)` (`n ∣ m`). It is the group often written `∏ ℤ_ℓ(1)`, over the primes
`ℓ` different from the residue characteristic.
-/

open IsLocalRing Polynomial

/-- In a local ring in which `n` is invertible, an `n`-th root of unity congruent to `1` is `1`. -/
lemma IsLocalRing.eq_one_of_pow_eq_one_of_sub_one_mem {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (hn : IsUnit (n : R)) {x : R} (hx : x ^ n = 1) (h : x - 1 ∈ maximalIdeal R) : x = 1 := by
  have h₁ : residue R x = 1 := by
    rw [← map_one (residue R), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact h
  have h₂ : IsUnit (∑ i ∈ Finset.range n, x ^ i) := by
    rw [← isUnit_map_iff (residue R), map_sum]
    simp only [map_pow, h₁, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    simpa using hn.map (residue R)
  have h₃ := mul_geom_sum x n
  rw [hx, sub_self] at h₃
  exact sub_eq_zero.mp (h₂.mul_left_eq_zero.mp h₃)

namespace IsStrictlyHenselian

variable {R : Type*} [CommRing R] [IsStrictlyHenselian R] {n : ℕ}

lemma natCast_ne_zero (hn : IsUnit (n : R)) : n ≠ 0 := by
  rintro rfl
  rw [Nat.cast_zero, isUnit_zero_iff] at hn
  exact zero_ne_one hn

/-- The `n`-th roots of unity of the residue field lift. -/
lemma exists_pow_eq_one_residue_eq (hn : IsUnit (n : R)) {y : ResidueField R} (hy : y ^ n = 1) :
    ∃ x : R, x ^ n = 1 ∧ residue R x = y := by
  have hn0 := natCast_ne_zero hn
  obtain ⟨z, rfl⟩ := residue_surjective y
  have hz : IsUnit z := by
    rw [← isUnit_map_iff (residue R)]
    exact (isUnit_pow_iff hn0).mp (hy ▸ isUnit_one)
  obtain ⟨x, hx, hxz⟩ := HenselianLocalRing.is_henselian (X ^ n - C (1 : R))
    (monic_X_pow_sub_C _ hn0) z (by
      rw [← residue_eq_zero_iff]
      simp [hy]) (by
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_pow, eval_X,
        eval_C]
      exact hn.mul (hz.pow _))
  refine ⟨x, ?_, ?_⟩
  · simpa [IsRoot, sub_eq_zero] using hx
  · rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hxz

/-- For `n` invertible in the strictly henselian ring `R`, a ring map from `R` to a field `K` gives a
bijection from the `n`-th roots of unity of `R` to those of `K`. -/
theorem bijective_restrictRootsOfUnity (hn : IsUnit (n : R)) {K : Type*} [Field K] (θ : R →+* K) :
    Function.Bijective (restrictRootsOfUnity θ n) := by
  have hn0 := natCast_ne_zero hn
  have : NeZero n := ⟨hn0⟩
  have hinj : Function.Injective (restrictRootsOfUnity θ n) := by
    rw [injective_iff_map_eq_one]
    intro ζ hζ
    have h₁ : θ ((ζ : Rˣ) : R) = 1 := by
      have := congrArg (fun x : rootsOfUnity n K ↦ ((x : Kˣ) : K)) hζ
      simpa using this
    have h₂ : ((ζ : Rˣ) : R) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp ζ.2, Units.val_one]
    have h₃ : ((ζ : Rˣ) : R) = 1 := by
      refine eq_one_of_pow_eq_one_of_sub_one_mem hn h₂ fun h ↦ ?_
      have h₄ := h.map θ
      rw [map_sub, h₁, map_one, sub_self] at h₄
      exact not_isUnit_zero h₄
    exact Subtype.ext (Units.ext h₃)
  refine hinj.bijective_of_nat_card_le ?_
  have : NeZero (n : ResidueField R) := ⟨by
    have := hn.map (residue R)
    rw [map_natCast] at this
    exact this.ne_zero⟩
  have hsurj : Function.Surjective (restrictRootsOfUnity (residue R) n) := by
    intro y
    have hy : ((y : (ResidueField R)ˣ) : ResidueField R) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp y.2, Units.val_one]
    obtain ⟨x, hx, hxy⟩ := exists_pow_eq_one_residue_eq hn hy
    refine ⟨rootsOfUnity.mkOfPowEq x hx, Subtype.ext (Units.ext ?_)⟩
    simpa using hxy
  have hK : Nat.card (rootsOfUnity n K) ≤ n := by
    exact card_rootsOfUnity K n
  have hfin : Finite (rootsOfUnity n R) := Finite.of_injective _ hinj
  calc Nat.card (rootsOfUnity n K) ≤ n := hK
    _ = Nat.card (rootsOfUnity n (ResidueField R)) :=
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (ResidueField R) n).symm
    _ ≤ Nat.card (rootsOfUnity n R) := Nat.card_le_card_of_surjective _ hsurj

/-- A nonzero element `x` of a field `K` over the strictly henselian ring `R` and another `n`-th root `y`
of `x ^ n` differ by an `n`-th root of unity of `R`. -/
lemma exists_rootsOfUnity_mul_eq (hn : IsUnit (n : R)) {K : Type*} [Field K] (θ : R →+* K) {x y : K}
    (hx : x ≠ 0) (h : y ^ n = x ^ n) : ∃ ζ : rootsOfUnity n R, θ ((ζ : Rˣ) : R) * x = y := by
  have hn0 := natCast_ne_zero hn
  have : NeZero n := ⟨hn0⟩
  have h₁ : (y * x⁻¹) ^ n = 1 := by
    rw [mul_pow, h, inv_pow, mul_inv_cancel₀ (pow_ne_zero n hx)]
  obtain ⟨ζ, hζ⟩ := (bijective_restrictRootsOfUnity hn θ).2 (rootsOfUnity.mkOfPowEq _ h₁)
  refine ⟨ζ, ?_⟩
  have h₂ := congrArg (fun x : rootsOfUnity n K ↦ ((x : Kˣ) : K)) hζ
  have h₃ : θ ((ζ : Rˣ) : R) = y * x⁻¹ := by simpa using h₂
  rw [h₃, inv_mul_cancel_right₀ hx]

lemma rootsOfUnity_eq_of_mul_eq (hn : IsUnit (n : R)) {K : Type*} [Field K] (θ : R →+* K) {x : K}
    (hx : x ≠ 0) {ζ ζ' : rootsOfUnity n R}
    (h : θ ((ζ : Rˣ) : R) * x = θ ((ζ' : Rˣ) : R) * x) : ζ = ζ' := by
  refine (bijective_restrictRootsOfUnity hn θ).1 (Subtype.ext (Units.ext ?_))
  simpa using mul_right_cancel₀ hx h

end IsStrictlyHenselian

section Limit

variable (R : Type*) [CommRing R]

/-- The limit of the groups `μ_n(R)` over the integers `n` invertible in `R`, ordered by divisibility, for
the maps `μ_m(R) → μ_n(R)`, `ζ ↦ ζ ^ (m / n)`. -/
def PrimeToResidueTateModule : Subgroup ((n : {n : ℕ // IsUnit (n : R)}) → rootsOfUnity n.1 R) where
  carrier := {z | ∀ n m : {n : ℕ // IsUnit (n : R)}, n.1 ∣ m.1 → (z m : Rˣ) ^ (m.1 / n.1) = (z n : Rˣ)}
  one_mem' n m _ := by simp
  mul_mem' {z w} hz hw n m h := by
    simp only [Pi.mul_apply, Subgroup.coe_mul, mul_pow, hz n m h, hw n m h]
  inv_mem' {z} hz n m h := by
    simp only [Pi.inv_apply, InvMemClass.coe_inv, inv_pow, hz n m h]

namespace PrimeToResidueTateModule

variable {R}

lemma ext' {z w : PrimeToResidueTateModule R} (h : ∀ n, z.1 n = w.1 n) : z = w :=
  Subtype.ext (funext h)

/-- The topology of a limit of finite discrete groups. -/
instance : TopologicalSpace (PrimeToResidueTateModule R) :=
  .induced (fun z n ↦ z.1 n) (Pi.topologicalSpace (t₂ := fun _ ↦ ⊥))

lemma continuous_iff {Z : Type*} [TopologicalSpace Z] {g : Z → PrimeToResidueTateModule R} :
    Continuous g ↔ ∀ n, IsLocallyConstant fun z ↦ (g z).1 n := by
  let _ (n : {n : ℕ // IsUnit (n : R)}) : TopologicalSpace (rootsOfUnity n.1 R) := ⊥
  have (n : {n : ℕ // IsUnit (n : R)}) : DiscreteTopology (rootsOfUnity n.1 R) := ⟨rfl⟩
  rw [continuous_induced_rng, continuous_pi_iff]
  exact forall_congr' fun n ↦ (IsLocallyConstant.iff_continuous _).symm

instance : T2Space (PrimeToResidueTateModule R) := by
  let _ (n : {n : ℕ // IsUnit (n : R)}) : TopologicalSpace (rootsOfUnity n.1 R) := ⊥
  have (n : {n : ℕ // IsUnit (n : R)}) : DiscreteTopology (rootsOfUnity n.1 R) := ⟨rfl⟩
  exact (Topology.IsEmbedding.mk ⟨rfl⟩ fun _ _ h ↦ Subtype.ext h).t2Space

end PrimeToResidueTateModule

end Limit
