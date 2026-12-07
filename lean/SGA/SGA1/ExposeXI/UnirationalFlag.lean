/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalResidue
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Places with a given centre (used for XI.1.4)

Let `M` be a finite extension of `K = k(x₀, …, x_n)`, and `R` the integral closure of
`k[x₀, …, x_n]` in `M`.

* `exists_valuationSubring_of_prime`: a prime of a subring of a field is the centre of a valuation
  ring;
* `exists_place_of_mem_prime`: if `y, s ∈ R`, `y s = x_n`, and `y` lies in a prime `𝔪` of `R`, there
  is a place of `M` over `x_n = 0` at which `y` is a non-unit, and whose centre on `R` lies in `𝔪`.
-/

universe u

open MvPolynomial WithZero IsDedekindDomain
open SGA.SGA1.ExposeXI.RegularForms

namespace SGA.SGA1.ExposeXI

/-- A prime `P` of a subring `R` of a field is the centre of a valuation ring. -/
theorem exists_valuationSubring_of_prime {M : Type*} [Field M] (R : Subring M) (P : Ideal R)
    [P.IsPrime] : ∃ V : ValuationSubring M, (∀ x ∈ R, x ∈ V) ∧
      ∀ x : R, x ∈ P ↔ (x : M) ∈ V.nonunits := by
  obtain ⟨V, hV⟩ := (LocalSubring.ofPrime R P).exists_le_valuationSubring
  have hR : ∀ x ∈ R, x ∈ V := fun x hx ↦ hV.1 (LocalSubring.le_ofPrime R P hx)
  refine ⟨V, hR, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    refine ⟨hR x x.2, (IsLocalRing.mem_maximalIdeal _).2 fun hu ↦ ?_⟩
    have h1 : IsUnit (algebraMap R (LocalSubring.ofPrime R P).toSubring x) :=
      hV.2.map_nonunit _ hu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ P x).1 h1 hx
  · by_contra hxP
    have hu : IsUnit (algebraMap R (LocalSubring.ofPrime R P).toSubring x) :=
      IsLocalization.map_units _ (⟨x, hxP⟩ : P.primeCompl)
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hu
    have hb' : (x : M) * (b : M) = 1 := congrArg Subtype.val hb
    have hbV : (b : M) ∈ V := hV.1 b.2
    rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal] at hx
    obtain ⟨hxV, hx⟩ := hx
    exact (IsLocalRing.mem_maximalIdeal _).1 hx
      (IsUnit.of_mul_eq_one (⟨b, hbV⟩ : V) (Subtype.ext hb'))

section Place

variable {k : Type u} [Field k] {n : ℕ}
  {M : Type u} [Field M] [Algebra (RatField k n) M]

/-- The structure of `k[x₀, …, x_n]`-algebra of an extension of `k(x₀, …, x_n)`. -/
@[reducible] noncomputable def polRingAlgebra (k : Type u) [Field k] (n : ℕ) (M : Type u) [Field M]
    [Algebra (RatField k n) M] : Algebra (PolRing k n) M :=
  ((algebraMap (RatField k n) M).comp (algebraMap (PolRing k n) (RatField k n))).toAlgebra

attribute [local instance 50] polRingAlgebra valuationSubringAlgebra

instance isScalarTower_polRing : IsScalarTower (PolRing k n) (RatField k n) M :=
  IsScalarTower.of_algebraMap_eq' rfl

variable [FiniteDimensional (RatField k n) M] [Algebra.IsSeparable (RatField k n) M]

/-- If `y, s` are integral over `k[x₀, …, x_n]`, `y s = x_n`, and `y` lies in a prime `𝔪` of the
integral closure `R`, there is a prime `𝔭 ⊆ 𝔪` of `R` with `y ∈ 𝔭` and `𝔭 ∩ k[x₀, …, x_n] = (x_n)`:
take `𝔭` minimal over `y`. -/
lemma exists_prime_le (y s : integralClosure (PolRing k n) M) (i : Fin (n + 1))
    (hys : y * s = algebraMap (PolRing k n) (integralClosure (PolRing k n) M) (X (ULift.up i)))
    (𝔪 : Ideal (integralClosure (PolRing k n) M)) [𝔪.IsPrime] (hm : y ∈ 𝔪) :
    ∃ 𝔭 : Ideal (integralClosure (PolRing k n) M), 𝔭.IsPrime ∧ 𝔭 ≤ 𝔪 ∧ y ∈ 𝔭 ∧
      𝔭.under (PolRing k n) = Ideal.span {X (ULift.up i)} := by
  have hN : IsNoetherianRing (integralClosure (PolRing k n) M) :=
    IsIntegralClosure.isNoetherianRing (PolRing k n) (RatField k n) M _
  have hinj : Function.Injective (algebraMap (PolRing k n) (integralClosure (PolRing k n) M)) := by
    have h1 : Function.Injective (algebraMap (PolRing k n) M) :=
      (algebraMap (RatField k n) M).injective.comp (IsFractionRing.injective _ _)
    rw [IsScalarTower.algebraMap_eq (PolRing k n) (integralClosure (PolRing k n) M) M,
      RingHom.coe_comp] at h1
    exact Function.Injective.of_comp h1
  have : FaithfulSMul (PolRing k n) (integralClosure (PolRing k n) M) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {y} ≤ 𝔪 by rwa [Ideal.span_singleton_le_iff_mem])
  have hp : 𝔭.IsPrime := h𝔭.1.1
  have hy𝔭 : y ∈ 𝔭 := h𝔭.1.2 (Ideal.mem_span_singleton_self y)
  have hht : 𝔭.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {y}) 𝔭 h𝔭
  refine ⟨𝔭, hp, hle, hy𝔭, ?_⟩
  have hXmem : (X (ULift.up i) : PolRing k n) ∈ 𝔭.under (PolRing k n) := by
    rw [Ideal.mem_comap, ← hys]
    exact 𝔭.mul_mem_right _ hy𝔭
  have hXprime : (Ideal.span {(X (ULift.up i) : PolRing k n)}).IsPrime :=
    (Ideal.span_singleton_prime (X_ne_zero _)).2 (prime_coord i)
  by_contra hne
  have hlt : Ideal.span {(X (ULift.up i) : PolRing k n)} < 𝔭.under (PolRing k n) :=
    lt_of_le_of_ne (by rwa [Ideal.span_singleton_le_iff_mem]) (Ne.symm hne)
  obtain ⟨Q, hQ, hQp, hQo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (q := 𝔭.under (PolRing k n))
    𝔭 hlt
  have hQ0 : ⊥ < Q := by
    refine bot_lt_iff_ne_bot.2 ?_
    rintro rfl
    have h1 : (X (ULift.up i) : PolRing k n) ∈
        (⊥ : Ideal (integralClosure (PolRing k n) M)).under (PolRing k n) := by
      rw [← hQo.over]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_comap, Ideal.mem_bot] at h1
    exact X_ne_zero _ (hinj (h1.trans (map_zero _).symm))
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hQ0
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hQ
  have h3 : (2 : ℕ∞) ≤ 𝔭.height := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ (⊥ : Ideal (integralClosure (PolRing k n) M)).height + 1 + 1 := by gcongr; exact zero_le
      _ ≤ Q.height + 1 := by gcongr
      _ ≤ 𝔭.height := h2
  exact absurd (h3.trans hht) (by decide)

/-- **Places with a given centre**: if `y, s` are integral over `k[x₀, …, x_n]`, `y s = x_i`, and
`y` lies in a prime `𝔪` of the integral closure `R`, there is a place of `M` over `x_i = 0` at which
`y` is a non-unit, and at which every element of `R` outside `𝔪` is a unit. -/
theorem exists_place_of_mem_prime (y s : integralClosure (PolRing k n) M) (hy : y ≠ 0)
    (i : Fin (n + 1))
    (hys : y * s = algebraMap (PolRing k n) (integralClosure (PolRing k n) M) (X (ULift.up i)))
    (𝔪 : Ideal (integralClosure (PolRing k n) M)) [𝔪.IsPrime] (hm : y ∈ 𝔪)
    [IsDiscreteValuationRing (primeValuationSubring (X (ULift.up i) : PolRing k n)
      (prime_coord i))] :
    ∃ v ∈ places (primeValuationSubring (X (ULift.up i) : PolRing k n) (prime_coord i)) M,
      v (y : M) < 1 ∧ ∀ x : integralClosure (PolRing k n) M, v (x : M) < 1 → x ∈ 𝔪 := by
  obtain ⟨𝔭, hp, hle, hy𝔭, hunder⟩ := exists_prime_le y s i hys 𝔪 hm
  have : IsIntegralClosure (integralClosure (PolRing k n) M) (PolRing k n) M := inferInstance
  -- a valuation ring with centre `𝔭`
  let R : Subring M := (integralClosure (PolRing k n) M).toSubring
  have hpR : (𝔭 : Ideal R).IsPrime := hp
  obtain ⟨V, hRV, hV⟩ := exists_valuationSubring_of_prime R 𝔭
  set A := primeValuationSubring (X (ULift.up i) : PolRing k n) (prime_coord i) with hA
  have hpolR (a : PolRing k n) : algebraMap (RatField k n) M (algebraMap _ _ a) ∈ R :=
    (algebraMap (PolRing k n) (integralClosure (PolRing k n) M) a).2
  have hpol𝔭 (a : PolRing k n) (ha : ¬ X (ULift.up i) ∣ a) :
      (⟨algebraMap (RatField k n) M (algebraMap _ _ a), hpolR a⟩ : R) ∉ 𝔭 := by
    intro h
    have h1 : a ∈ 𝔭.under (PolRing k n) := h
    rw [hunder, Ideal.mem_span_singleton] at h1
    exact ha h1
  -- `V` contains `A`
  have hAV (a : A) : algebraMap A M a ∈ V := by
    obtain ⟨p, q, hq, hpq⟩ := a.2
    have hqn := hpol𝔭 q hq
    rw [hV] at hqn
    have hqV : algebraMap (RatField k n) M (algebraMap _ _ q) ∈ V := hRV _ (hpolR q)
    have hqinv : (algebraMap (RatField k n) M (algebraMap _ _ q))⁻¹ ∈ V := by
      by_contra hni
      apply hqn
      rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
      refine ⟨hqV, (IsLocalRing.mem_maximalIdeal _).2 fun hu ↦ hni ?_⟩
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hu
      have hb' : algebraMap (RatField k n) M (algebraMap _ _ q) * (b : M) = 1 :=
        congrArg Subtype.val hb
      rw [← eq_inv_of_mul_eq_one_right hb']
      exact b.2
    have hq0 : algebraMap (RatField k n) M (algebraMap _ _ q) ≠ 0 := by
      have : q ≠ 0 := by rintro rfl; exact hq (dvd_zero _)
      simpa using algebraMap_ne_zero' (k := k) this
    have h1 : algebraMap A M a = algebraMap (RatField k n) M (algebraMap _ _ p) *
        (algebraMap (RatField k n) M (algebraMap _ _ q))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hq0, ← hpq, map_mul]
      rfl
    rw [h1]
    exact mul_mem (hRV _ (hpolR p)) hqinv
  -- `V` contains the integral closure `B` of `A`
  have hBV (b : integralClosure A M) : (b : M) ∈ V := by
    have hb : IsIntegral A (b : M) := b.2
    obtain ⟨f, hf, hfb⟩ := hb
    have hint : IsIntegral V (b : M) := by
      let φ : A →+* V := (algebraMap A M).codRestrict V.toSubring hAV
      refine ⟨f.map φ, hf.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hfb
    obtain ⟨c, hc⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := M)).1 hint
    rw [← hc]
    exact c.2
  let ψ : integralClosure A M →+* V :=
    (algebraMap (integralClosure A M) M).codRestrict V.toSubring hBV
  let 𝔫 : Ideal (integralClosure A M) := (IsLocalRing.maximalIdeal V).comap ψ
  have h𝔫 : 𝔫.IsPrime := Ideal.comap_isPrime _ _
  have hmemn (b : integralClosure A M) : b ∈ 𝔫 ↔ (b : M) ∈ V.nonunits := by
    rw [Ideal.mem_comap, ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    exact ⟨fun h ↦ ⟨hBV b, h⟩, fun ⟨_, h⟩ ↦ h⟩
  -- elements of `R` are in `B`
  have hRB (x : integralClosure (PolRing k n) M) : IsIntegral A (x : M) := by
    obtain ⟨f, hf, hfx⟩ := x.2
    let φ : PolRing k n →+* A := (algebraMap (PolRing k n) (RatField k n)).codRestrict
      A.toSubring (algebraMap_mem_primeValuationSubring _ _)
    refine ⟨f.map φ, hf.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hfx
  have hXn : (⟨y, hRB y⟩ : integralClosure A M) ∈ 𝔫 := by
    rw [hmemn]
    exact (hV y).1 hy𝔭
  have h𝔫0 : 𝔫 ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hXn
    have h1 : (y : M) = 0 := congrArg Subtype.val hXn
    exact hy (Subtype.ext h1)
  let w : HeightOneSpectrum (integralClosure A M) := ⟨𝔫, h𝔫, h𝔫0⟩
  have hw (x : integralClosure (PolRing k n) M) : w.valuation M (x : M) < 1 ↔ x ∈ 𝔭 := by
    have h1 := w.valuation_lt_one_iff_mem (K := M) ⟨x, hRB x⟩
    rw [show (x : M) = algebraMap (integralClosure A M) M ⟨x, hRB x⟩ from rfl, h1]
    change (⟨x, hRB x⟩ : integralClosure A M) ∈ 𝔫 ↔ _
    rw [hmemn]
    exact (hV x).symm
  exact ⟨w.valuation M, ⟨w, rfl⟩, (hw y).2 hy𝔭, fun x hx ↦ hle ((hw x).1 hx)⟩

end Place

end SGA.SGA1.ExposeXI
