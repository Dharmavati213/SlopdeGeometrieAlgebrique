/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.ValuationDeterminant
import SGA.Foundations.CommAlg.LogarithmicPlace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Places over a rational function field (used for XI.1.4)

Let `F = k(x₀, …, x_n)`, `k` of characteristic `0`. The valuation ring `A_(π)` of a prime
polynomial `π`, and the valuation ring at infinity, are discrete valuation rings
(`isDiscreteValuationRing_primeValuationSubring`, `isDiscreteValuationRing_infinityValuationSubring`).
For each of them we give a basis of derivations that are logarithmic for it, and one of which kills
the residue field:

* for `π`: `(π / ∂_{j₀} π) ∂_{j₀}` and `∂_j - (∂_j π / ∂_{j₀} π) ∂_{j₀}`, where `π ∤ ∂_{j₀} π`;
* at infinity: `∑ x_l ∂_l` and `x_{j₀} ∂_j`.
-/

universe u

open MvPolynomial WithZero IsDedekindDomain
open SGA.SGA1.ExposeXI.RegularForms

namespace SGA.SGA1.ExposeXI

section Criterion

variable {K : Type*} [Field K] (V : ValuationSubring K) (ϖ : K)

/-- A valuation ring in which every element is a power of `ϖ` times a unit is a discrete valuation
ring with uniformizer `ϖ`. -/
theorem isDiscreteValuationRing_of_zpow (hϖ : ϖ ∈ V) (hϖ' : ϖ⁻¹ ∉ V) (hϖ0 : ϖ ≠ 0)
    (h : ∀ x : K, x ≠ 0 → ∃ (m : ℤ) (y : K), y ∈ V ∧ y⁻¹ ∈ V ∧ x = ϖ ^ m * y) :
    IsDiscreteValuationRing V ∧ IsLocalRing.maximalIdeal V = Ideal.span {⟨ϖ, hϖ⟩} := by
  -- a negative power of `ϖ` is not in `V`
  have hneg (m : ℤ) (y : K) (hy : y⁻¹ ∈ V) (hy0 : y ≠ 0) (hm : ϖ ^ m * y ∈ V) : 0 ≤ m := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ϖ ^ m ∈ V := by
      have := mul_mem hm hy
      rwa [mul_assoc, mul_inv_cancel₀ hy0, mul_one] at this
    apply hϖ'
    have h2 : ϖ⁻¹ = ϖ ^ m * ϖ ^ (-1 - m).toNat := by
      rw [← zpow_natCast, ← zpow_add₀ hϖ0, Int.toNat_of_nonneg (by omega), ← zpow_neg_one]
      congr 1
      ring
    rw [h2]
    exact mul_mem h1 (pow_mem hϖ _)
  have hunit (y : K) (hy : y ∈ V) (hy' : y⁻¹ ∈ V) (hy0 : y ≠ 0) : IsUnit (⟨y, hy⟩ : V) :=
    IsUnit.of_mul_eq_one ⟨y⁻¹, hy'⟩ (Subtype.ext (mul_inv_cancel₀ hy0))
  have hnu : ¬ IsUnit (⟨ϖ, hϖ⟩ : V) := by
    rintro ⟨a, ha⟩
    apply hϖ'
    have : (a : V) * ((a⁻¹ : Vˣ) : V) = 1 := a.mul_inv
    have h1 : ϖ * (((a⁻¹ : Vˣ) : V) : K) = 1 := by
      have := congrArg (fun x : V ↦ (x : K)) this
      simpa [ha] using this
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact Subtype.coe_prop _
  -- decomposition inside `V`
  have hdec (x : V) (hx : x ≠ 0) : ∃ (m : ℕ) (y : V), IsUnit y ∧ x = ⟨ϖ, hϖ⟩ ^ m * y := by
    have hx0 : (x : K) ≠ 0 := by simpa using hx
    obtain ⟨m, y, hy, hy', hxy⟩ := h x hx0
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hxy
      exact hx0 hxy
    have hm : 0 ≤ m := hneg m y hy' hy0 (hxy ▸ x.2)
    refine ⟨m.toNat, ⟨y, hy⟩, hunit y hy hy' hy0, Subtype.ext ?_⟩
    rw [hxy]
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [← zpow_natCast, Int.toNat_of_nonneg hm]
  have hirr : Irreducible (⟨ϖ, hϖ⟩ : V) := by
    refine ⟨hnu, fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hϖ0 (congrArg Subtype.val hab)
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hϖ0 (congrArg Subtype.val hab)
    obtain ⟨m, y, hy, rfl⟩ := hdec a ha0
    obtain ⟨l, y', hy', rfl⟩ := hdec b hb0
    have hp0 : (⟨ϖ, hϖ⟩ : V) ≠ 0 := fun h ↦ hϖ0 (congrArg Subtype.val h)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · left; simpa using hy
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · right; simpa using hy'
    exfalso
    apply hnu
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    have h2 : (⟨ϖ, hϖ⟩ : V) * 1 = ⟨ϖ, hϖ⟩ * (⟨ϖ, hϖ⟩ * (⟨ϖ, hϖ⟩ ^ m * ⟨ϖ, hϖ⟩ ^ l * y * y')) := by
      rw [mul_one]
      refine hab.trans ?_
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, pow_succ, pow_succ]
      ring
    exact IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hp0 h2).symm
  have hDVR : IsDiscreteValuationRing V := by
    refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨⟨ϖ, hϖ⟩, hirr, fun {x} hx ↦ ?_⟩
    obtain ⟨m, y, hy, rfl⟩ := hdec x hx
    exact ⟨m, associated_mul_unit_right _ _ hy⟩
  exact ⟨hDVR, hirr.maximalIdeal_eq⟩

end Criterion

section Rings

variable {k : Type u} [Field k] {σ : Type u}

local notation "Pol" => MvPolynomial σ k
local notation "Fr" => FractionRing (MvPolynomial σ k)

lemma algebraMap_ne_zero' {a : Pol} (ha : a ≠ 0) : algebraMap Pol Fr a ≠ 0 :=
  (IsFractionRing.injective Pol Fr).ne_iff' (map_zero _) |>.mpr ha

lemma algebraMap_mem_primeValuationSubring (π : Pol) (hπ : Prime π) (a : Pol) :
    algebraMap Pol Fr a ∈ primeValuationSubring π hπ :=
  ⟨a, 1, hπ.not_dvd_one, by simp⟩

lemma inv_mem_primeValuationSubring {π : Pol} (hπ : Prime π) {a : Pol} (ha : ¬ π ∣ a) :
    (algebraMap Pol Fr a)⁻¹ ∈ primeValuationSubring π hπ :=
  ⟨1, a, ha, by rw [inv_mul_cancel₀ (algebraMap_ne_zero' (by rintro rfl; exact ha (dvd_zero π))),
    map_one]⟩

lemma inv_notMem_primeValuationSubring {π : Pol} (hπ : Prime π) :
    (algebraMap Pol Fr π)⁻¹ ∉ primeValuationSubring π hπ := by
  rintro ⟨a, b, hb, h⟩
  apply hb
  refine ⟨a, IsFractionRing.injective Pol Fr ?_⟩
  rw [map_mul, ← h, mul_inv_cancel_left₀ (algebraMap_ne_zero' hπ.ne_zero)]

/-- The valuation ring `A_(π)` is a discrete valuation ring with uniformizer `π`. -/
theorem isDiscreteValuationRing_primeValuationSubring (π : Pol) (hπ : Prime π) :
    IsDiscreteValuationRing (primeValuationSubring π hπ) ∧
      IsLocalRing.maximalIdeal (primeValuationSubring π hπ) =
        Ideal.span {⟨algebraMap Pol Fr π, algebraMap_mem_primeValuationSubring π hπ π⟩} := by
  refine isDiscreteValuationRing_of_zpow _ _ _ (inv_notMem_primeValuationSubring hπ)
    (algebraMap_ne_zero' hπ.ne_zero) fun x hx ↦ ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨r, a', ha', rfl⟩ := WfDvdMonoid.max_power_factor ha0 hπ.irreducible
  obtain ⟨t, b', hb', rfl⟩ := WfDvdMonoid.max_power_factor hb0 hπ.irreducible
  have hπ0 := algebraMap_ne_zero' (k := k) hπ.ne_zero
  refine ⟨(r : ℤ) - t, algebraMap Pol Fr a' / algebraMap Pol Fr b', ?_, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_mem (algebraMap_mem_primeValuationSubring π hπ a')
      (inv_mem_primeValuationSubring hπ hb')
  · rw [inv_div, div_eq_mul_inv]
    exact mul_mem (algebraMap_mem_primeValuationSubring π hπ b')
      (inv_mem_primeValuationSubring hπ ha')
  · rw [zpow_sub₀ hπ0, zpow_natCast, zpow_natCast, map_mul, map_mul, map_pow, map_pow,
      mul_div_mul_comm]

lemma inv_X_mem_infinityValuationSubring (j : σ) :
    (algebraMap Pol Fr (X j))⁻¹ ∈ infinityValuationSubring (k := k) (σ := σ) :=
  ⟨1, X j, X_ne_zero j, by rw [inv_mul_cancel₀ (algebraMap_ne_zero' (X_ne_zero j)), map_one],
    by simp⟩

lemma X_notMem_infinityValuationSubring (j : σ) :
    algebraMap Pol Fr (X j) ∉ infinityValuationSubring (k := k) (σ := σ) := by
  rintro ⟨a, b, hb, h, hab⟩
  rw [← map_mul] at h
  have h' := IsFractionRing.injective Pol Fr h
  have h1 : (X j * b).totalDegree = 1 + b.totalDegree := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero j) hb, totalDegree_X]
  rw [h'] at h1
  omega

lemma div_mem_infinityValuationSubring {a b : Pol} (hb : b ≠ 0)
    (h : a.totalDegree ≤ b.totalDegree) :
    algebraMap Pol Fr a / algebraMap Pol Fr b ∈ infinityValuationSubring (k := k) (σ := σ) :=
  ⟨a, b, hb, div_mul_cancel₀ _ (algebraMap_ne_zero' hb), h⟩

/-- The valuation ring at infinity is a discrete valuation ring with uniformizer `1 / x_j`. -/
theorem isDiscreteValuationRing_infinityValuationSubring (j : σ) :
    IsDiscreteValuationRing (infinityValuationSubring (k := k) (σ := σ)) ∧
      IsLocalRing.maximalIdeal (infinityValuationSubring (k := k) (σ := σ)) =
        Ideal.span {⟨(algebraMap Pol Fr (X j))⁻¹, inv_X_mem_infinityValuationSubring j⟩} := by
  have hX0 : algebraMap Pol Fr (X j) ≠ 0 := algebraMap_ne_zero' (X_ne_zero j)
  refine isDiscreteValuationRing_of_zpow _ _ _ ?_ (inv_ne_zero hX0) fun x hx ↦ ?_
  · rw [inv_inv]
    exact X_notMem_infinityValuationSubring j
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hx
  have hdeg (c : Pol) (hc : c ≠ 0) (e : ℕ) :
      (c * X j ^ e).totalDegree = c.totalDegree + e := by
    rw [totalDegree_mul_of_isDomain hc (pow_ne_zero _ (X_ne_zero j)), totalDegree_X_pow]
  have hX' (e : ℕ) : (X j : Pol) ^ e ≠ 0 := pow_ne_zero _ (X_ne_zero j)
  -- `y = (a x_j ^ deg b) / (b x_j ^ deg a)`
  refine ⟨(b.totalDegree : ℤ) - a.totalDegree,
    algebraMap Pol Fr (a * X j ^ b.totalDegree) / algebraMap Pol Fr (b * X j ^ a.totalDegree),
    div_mem_infinityValuationSubring (mul_ne_zero hb0 (hX' _)) ?_, ?_, ?_⟩
  · rw [hdeg a ha0, hdeg b hb0, add_comm]
  · rw [inv_div]
    refine div_mem_infinityValuationSubring (mul_ne_zero ha0 (hX' _)) ?_
    rw [hdeg a ha0, hdeg b hb0, add_comm]
  · have hb' := algebraMap_ne_zero' (k := k) hb0
    rw [zpow_sub₀ (inv_ne_zero hX0), zpow_natCast, zpow_natCast, map_mul, map_mul, map_pow, map_pow,
      inv_pow, inv_pow]
    field_simp

end Rings

section Derivations

open KaehlerDifferential

variable (k : Type u) [Field k] (σ : Type u)

local notation "Pol" => MvPolynomial σ k
local notation "Fr" => FractionRing (MvPolynomial σ k)

variable (E : Type u) [Field E] [Algebra (FractionRing (MvPolynomial σ k)) E] [Algebra k E]
  [IsScalarTower k (FractionRing (MvPolynomial σ k)) E]
  [Algebra.FormallyEtale (FractionRing (MvPolynomial σ k)) E]

/-- The derivation `∂/∂x_j` of a finite separable extension `E` of `F = k(x_i : i ∈ σ)`. -/
noncomputable def extPderiv (j : σ) : Derivation k E E :=
  letI : Algebra Pol E := ((algebraMap Fr E).comp (algebraMap Pol Fr)).toAlgebra
  haveI : IsScalarTower Pol Fr E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k Pol E := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq k Fr E, IsScalarTower.algebraMap_eq k Pol Fr,
      ← RingHom.comp_assoc]
    rfl)
  haveI : Algebra.FormallyEtale Pol Fr :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors Pol)
  haveI : Algebra.FormallyEtale Pol E := Algebra.FormallyEtale.comp Pol Fr E
  ((ExposeII.basisKaehlerOfFormallyEtale (R := k) (S := E) σ).coord j).compDer (D k E)

variable {k σ E}

lemma extPderiv_X (j i : σ) :
    extPderiv k σ E j (algebraMap Fr E (algebraMap Pol Fr (X i))) = Finsupp.single i 1 j := by
  let _ : Algebra Pol E := ((algebraMap Fr E).comp (algebraMap Pol Fr)).toAlgebra
  have : IsScalarTower Pol Fr E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k Pol E := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq k Fr E, IsScalarTower.algebraMap_eq k Pol Fr,
      ← RingHom.comp_assoc]
    rfl)
  have : Algebra.FormallyEtale Pol Fr :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors Pol)
  have : Algebra.FormallyEtale Pol E := Algebra.FormallyEtale.comp Pol Fr E
  have h : D k E (algebraMap Fr E (algebraMap Pol Fr (X i))) =
      ExposeII.basisKaehlerOfFormallyEtale (R := k) (S := E) σ i := by
    rw [ExposeII.basisKaehlerOfFormallyEtale_apply]
    rfl
  change (ExposeII.basisKaehlerOfFormallyEtale (R := k) (S := E) σ).coord j
    (D k E (algebraMap Fr E (algebraMap Pol Fr (X i)))) = _
  rw [h, Module.Basis.coord_apply, Module.Basis.repr_self]

/-- `∂/∂x_j` on `E` extends `∂/∂x_j` on the polynomial ring. -/
lemma extPderiv_algebraMap (j : σ) (a : Pol) :
    extPderiv k σ E j (algebraMap Fr E (algebraMap Pol Fr a)) =
      algebraMap Fr E (algebraMap Pol Fr (pderiv j a)) := by
  classical
  induction a using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, map_zero, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k Pol Fr, ← IsScalarTower.algebraMap_apply k Fr E,
      Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Derivation.leibniz, hp, extPderiv_X, pderiv_mul, pderiv_X]
    simp only [smul_eq_mul, map_add, map_mul]
    by_cases hij : i = j
    · subst hij
      simp only [Finsupp.single_eq_same, Pi.single_eq_same, map_one]
      ring
    · rw [Finsupp.single_eq_of_ne' hij, Pi.single_eq_of_ne hij, map_zero, map_zero]
      ring

/-- `∂/∂x_j` on `E` extends `∂/∂x_j` on `F`. -/
lemma extPderiv_algebraMap_fr (j : σ) (x : Fr) :
    extPderiv k σ E j (algebraMap Fr E x) = algebraMap Fr E (pderivF k σ j x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) x
  have hb' : algebraMap Pol Fr b ≠ 0 := algebraMap_ne_zero' (nonZeroDivisors.ne_zero hb)
  have h : algebraMap Pol Fr a / algebraMap Pol Fr b * algebraMap Pol Fr b = algebraMap Pol Fr a :=
    div_mul_cancel₀ _ hb'
  set x := algebraMap Pol Fr a / algebraMap Pol Fr b
  have h1 := congrArg (fun y ↦ extPderiv k σ E j (algebraMap Fr E y)) h
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, extPderiv_algebraMap] at h1
  have h2 := congrArg (fun y ↦ algebraMap Fr E (pderivF k σ j y)) h
  simp only [Derivation.leibniz, smul_eq_mul, pderivF_algebraMap, map_add, map_mul] at h2
  have hbE : algebraMap Fr E (algebraMap Pol Fr b) ≠ 0 := by simpa using hb'
  apply mul_left_cancel₀ hbE
  linear_combination h1 - h2

end Derivations

end SGA.SGA1.ExposeXI
