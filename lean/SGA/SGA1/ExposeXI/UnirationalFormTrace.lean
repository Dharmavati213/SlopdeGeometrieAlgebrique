/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalPlaces
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.Algebra.BigOperators.Field

/-!
# Traces of forms over a rational function field (used for XI.1.4)

Let `K = k(x₀, …, x_n)` and `E ⊇ K` finite, `k` of characteristic `0`. A form on `E` of degree
`n + 1` is a multiple `z dx₀ ∧ … ∧ dx_n`, `z ∈ E`; we look at `Tr(z) ∈ K`.

* `places A E`: the places of `E` over a discrete valuation ring `A` of `K`, as valuations;
* `trace_mem_of_places`: if `z` is a non-unit at all places over `A`, then `Tr(z)` is a non-unit
  of `A`;
* `formDet`: the form `dz₁ ∧ … ∧ dz_n ∧ dθ/θ`, as a determinant;
* `valuation_formDet_prime`, `valuation_formDet_infinity`: it is regular at a place over `A_(π)`
  or over infinity, under the conditions of `valuation_mul_det_lt_one`;
* `valuation_logDet_le_one`: the form `dy₀/y₀ ∧ … ∧ dy_n/y_n` has at most a logarithmic pole at a
  place over `x_i = 0` or over infinity.
-/

universe u

open MvPolynomial WithZero IsDedekindDomain
open SGA.SGA1.ExposeXI.RegularForms

namespace SGA.SGA1.ExposeXI

section Places

variable {K : Type*} [Field K] (A : ValuationSubring K) [IsDiscreteValuationRing A]
  (E : Type*) [Field E] [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- The structure of `A`-algebra of `E`, for a subring `A` of `K` and `E ⊇ K`. -/
@[reducible] noncomputable def valuationSubringAlgebra : Algebra A E :=
  ((algebraMap K E).comp A.subtype).toAlgebra

attribute [local instance 50] valuationSubringAlgebra

instance isScalarTower_valuationSubring : IsScalarTower A K E :=
  IsScalarTower.of_algebraMap_eq' rfl

instance isDedekindDomain_integralClosure : IsDedekindDomain (integralClosure A E) :=
  integralClosure.isDedekindDomain A K E

instance isFractionRing_integralClosure : IsFractionRing (integralClosure A E) E :=
  integralClosure.isFractionRing_of_finite_extension K E

/-- The places of the finite extension `E` of `K` over a discrete valuation ring `A` of `K`, as
valuations with values in `ℤ`. -/
noncomputable def places : Set (Valuation E ℤᵐ⁰) :=
  Set.range fun w : HeightOneSpectrum (integralClosure A E) ↦ w.valuation E

variable {A E} {v : Valuation E ℤᵐ⁰}

lemma valuation_algebraMap_le_one_iff (hv : v ∈ places A E) {a : K} :
    v (algebraMap K E a) ≤ 1 ↔ a ∈ A := by
  obtain ⟨w, rfl⟩ := hv
  refine ⟨fun h ↦ ?_, fun h ↦ LogPlace.valuation_algebraMap_le_one (K := K) w (⟨a, h⟩ : A)⟩
  obtain ⟨a, rfl⟩ := LogPlace.exists_algebraMap_eq (A := A) w h
  exact a.2

lemma valuation_algebraMap_lt_one_iff (hv : v ∈ places A E) (a : A) :
    v (algebraMap K E a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal A := by
  obtain ⟨w, rfl⟩ := hv
  exact LogPlace.valuation_algebraMap_lt_one_iff (K := K) w a

lemma valuation_algebraMap_eq_one (hv : v ∈ places A E) {a : K} (ha : a ∈ A) (ha' : a⁻¹ ∈ A)
    (ha0 : a ≠ 0) : v (algebraMap K E a) = 1 := by
  refine le_antisymm ((valuation_algebraMap_le_one_iff hv).2 ha) ?_
  have h := (valuation_algebraMap_le_one_iff hv).2 ha'
  rw [map_inv₀, map_inv₀] at h
  have h0 : v (algebraMap K E a) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    simpa using ha0
  exact (inv_le_one₀ (zero_lt_iff.2 h0)).1 h

variable (hn : ∀ e : ℕ, e ≠ 0 → ((e : K)⁻¹) ∈ A)

omit [IsDiscreteValuationRing A] in
include hn in
lemma isUnit_natCast_of_inv_mem [CharZero K] {e : ℕ} (he : e ≠ 0) : IsUnit (e : A) := by
  refine IsUnit.of_mul_eq_one ⟨(e : K)⁻¹, hn e he⟩ (Subtype.ext ?_)
  have h0 : (e : K) ≠ 0 := by exact_mod_cast he
  have : (((e : A) : K)) = (e : K) := by simp
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, this]
  exact mul_inv_cancel₀ h0

include hn in
/-- A derivation of `E` which maps `A` into `A` and the uniformizer `ϖ` of `A` to a multiple of
`ϖ` is logarithmic at each place over `A`. -/
theorem valuation_derivation_le_of_mem_places [CharZero K] (hv : v ∈ places A E) {ϖ : A}
    (hϖ : IsLocalRing.maximalIdeal A = Ideal.span {ϖ})
    {k : Type*} [CommRing k] [Algebra k E] (D : Derivation k E E)
    (hDA : ∀ a : A, ∃ a' : A, D (algebraMap K E a) = algebraMap K E a')
    (hDϖ : ∃ a : A, D (algebraMap K E ϖ) = algebraMap K E (a * ϖ)) (x : E) : v (D x) ≤ v x := by
  obtain ⟨w, rfl⟩ := hv
  refine LogPlace.valuation_derivation_le (A := A) (K := K) w
    (fun e he ↦ isUnit_natCast_of_inv_mem hn he) (D.restrictScalars ℤ) (fun a ↦ ?_) x
  obtain ⟨a', ha'⟩ := hDA a
  refine ⟨a', ha', fun ha ↦ ?_⟩
  rw [hϖ, Ideal.mem_span_singleton'] at ha ⊢
  obtain ⟨b, rfl⟩ := ha
  obtain ⟨c, hc⟩ := hDϖ
  obtain ⟨b', hb'⟩ := hDA b
  refine ⟨b' + b * c, ?_⟩
  apply Subtype.ext
  apply (algebraMap K E).injective
  rw [← ha', MulMemClass.coe_mul, MulMemClass.coe_mul, map_mul, map_mul, Derivation.leibniz, hb',
    hc]
  simp only [smul_eq_mul, AddMemClass.coe_add, MulMemClass.coe_mul, map_add, map_mul]
  ring

include hn in
/-- A derivation which maps `A` into `ϖ A` maps the integers of each place to non-units. -/
theorem valuation_derivation_lt_one_of_mem_places [CharZero K] (hv : v ∈ places A E) {ϖ : A}
    (hϖ : IsLocalRing.maximalIdeal A = Ideal.span {ϖ})
    {k : Type*} [CommRing k] [Algebra k E] (D : Derivation k E E)
    (hDA : ∀ a : A, ∃ a' : A, D (algebraMap K E a) = algebraMap K E (a' * ϖ)) (x : E)
    (hx : v x ≤ 1) : v (D x) < 1 := by
  obtain ⟨w, rfl⟩ := hv
  refine LogPlace.valuation_derivation_lt_one (A := A) (K := K) w
    (fun e he ↦ isUnit_natCast_of_inv_mem hn he) (D.restrictScalars ℤ) (fun a ↦ ?_) x hx
  obtain ⟨a', ha'⟩ := hDA a
  exact ⟨a' * ϖ, by rw [hϖ]; exact Ideal.mem_span_singleton'.2 ⟨a', rfl⟩, ha'⟩

/-- If `z ∈ E` is a non-unit at all places over `A`, then `Tr(z)` is a multiple of `ϖ`. -/
theorem trace_mem_of_places {ϖ : A} (hϖ : IsLocalRing.maximalIdeal A = Ideal.span {ϖ}) {z : E}
    (hz : ∀ v ∈ places A E, v z < 1) :
    ∃ a : A, Algebra.trace K E z = ((a * ϖ : A) : K) := by
  obtain ⟨a, ha, h⟩ := LogPlace.exists_trace_eq (A := A) (K := K) (E := E)
    (B := integralClosure A E) (z := z) fun w ↦ hz _ ⟨w, rfl⟩
  rw [hϖ, Ideal.mem_span_singleton'] at ha
  obtain ⟨b, rfl⟩ := ha
  exact ⟨b, h⟩

end Places

/-- A linear combination of derivations, evaluated at a point. -/
lemma derivation_sum_smul_apply {k E ι : Type*} [CommRing k] [Field E] [Algebra k E]
    (t : Finset ι) (c : ι → E) (D : ι → Derivation k E E) (x : E) :
    (∑ l ∈ t, c l • D l) x = ∑ l ∈ t, c l * D l x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

section FormDet

variable {k E : Type*} [CommRing k] [Field E] [Algebra k E] {n : ℕ}

/-- The form `dz₁ ∧ … ∧ dz_n ∧ dθ/θ`, evaluated on the derivations `D₀, …, D_n`. -/
def formDet (D : Fin (n + 1) → Derivation k E E) (z : Fin n → E) (θ : E) : E :=
  (Matrix.of (Fin.snoc (α := fun _ ↦ Fin (n + 1) → E) (fun i j ↦ D j (z i))
      (fun j ↦ D j θ / θ)) : Matrix (Fin (n + 1)) (Fin (n + 1)) E).det

/-- The form `dy₀/y₀ ∧ … ∧ dy_n/y_n`, evaluated on the derivations `D₀, …, D_n`. -/
def logDet (D : Fin (n + 1) → Derivation k E E) (y : Fin (n + 1) → E) : E :=
  (Matrix.of fun i j ↦ D j (y i) / y i : Matrix (Fin (n + 1)) (Fin (n + 1)) E).det

/-- Change of derivations. -/
lemma formDet_eq_mul_det (D D' : Fin (n + 1) → Derivation k E E)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (hC : ∀ j x, D' j x = ∑ l, D l x * C l j)
    (z : Fin n → E) (θ : E) : formDet D' z θ = formDet D z θ * C.det := by
  rw [formDet, formDet, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  induction i using Fin.lastCases with
  | last =>
    simp only [Matrix.of_apply, Fin.snoc_last, hC, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  | cast i =>
    simp only [Matrix.of_apply, Fin.snoc_castSucc, hC]

/-- Change of derivations. -/
lemma logDet_eq_mul_det (D D' : Fin (n + 1) → Derivation k E E)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (hC : ∀ j x, D' j x = ∑ l, D l x * C l j)
    (y : Fin (n + 1) → E) : logDet D' y = logDet D y * C.det := by
  rw [logDet, logDet, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, hC, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- The determinant of the identity matrix with row `j₀` replaced by `r` is `r j₀`. -/
lemma det_updateRow_one (j₀ : Fin (n + 1)) (r : Fin (n + 1) → E) :
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) E).updateRow j₀ r).det = r j₀ := by
  have h := Matrix.cramer_transpose_apply (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) E) r j₀
  rw [← h, Matrix.transpose_one, Matrix.cramer_one]
  rfl

/-- The determinant of `c • 1` with column `j₀` replaced by `r` is `cⁿ r j₀`. -/
lemma det_updateCol_smul_one (j₀ : Fin (n + 1)) (c : E) (r : Fin (n + 1) → E) :
    ((c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) E)).updateCol j₀ r).det = c ^ n * r j₀ := by
  have h := Matrix.cramer_apply (c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) E)) r j₀
  rw [← h, Matrix.cramer_smul, Matrix.cramer_one]
  simp

end FormDet

section RationalFunctions

/-- The `n + 1` variables `x₀, …, x_n`, in the universe `u`. -/
abbrev RatVar (n : ℕ) : Type u := ULift.{u} (Fin (n + 1))

/-- The polynomial ring `k[x₀, …, x_n]`. -/
abbrev PolRing (k : Type u) [Field k] (n : ℕ) : Type u := MvPolynomial (RatVar.{u} n) k

/-- The field `k(x₀, …, x_n)`. -/
abbrev RatField (k : Type u) [Field k] (n : ℕ) : Type u := FractionRing (PolRing k n)

-- All the statements below are about a finite separable extension `E` of `k(x₀, …, x_n)`.
set_option linter.unusedSectionVars false

variable {k : Type u} [Field k] {n : ℕ}

local notation "Var" => RatVar n
local notation "Pol" => PolRing k n
local notation "Fr" => RatField k n

variable {E : Type u} [Field E] [Algebra (RatField k n) E] [Algebra k E]
  [IsScalarTower k (RatField k n) E]
  [FiniteDimensional (RatField k n) E]
  [Algebra.IsSeparable (RatField k n) E]

instance formallyEtale_of_isSeparable : Algebra.FormallyEtale Fr E :=
  Algebra.FormallyEtale.of_isSeparable Fr E

variable (k n E) in
/-- The derivations `∂/∂x_j` of `E`. -/
noncomputable abbrev partials (j : Fin (n + 1)) : Derivation k E E :=
  extPderiv k Var E (ULift.up j)

/-- The polynomial `c`, as an element of `E`. -/
noncomputable abbrev polToField (c : Pol) : E := algebraMap Fr E (algebraMap Pol Fr c)

lemma charZero_fractionRing [CharZero k] : CharZero Fr := by
  have := charZero_of_injective_algebraMap (algebraMap k Fr).injective
  exact this

lemma natCast_inv_mem (A : ValuationSubring Fr) (hA : ∀ c : k, algebraMap k Fr c ∈ A) (e : ℕ)
    (_ : e ≠ 0) : ((e : Fr)⁻¹) ∈ A := by
  have := hA ((e : k)⁻¹)
  rwa [map_inv₀, map_natCast] at this

lemma algebraMap_mem_prime (π : Pol) (hπ : Prime π) (c : k) :
    algebraMap k Fr c ∈ primeValuationSubring π hπ := by
  rw [IsScalarTower.algebraMap_apply k Pol Fr]
  exact algebraMap_mem_primeValuationSubring π hπ _

lemma algebraMap_mem_infinity (c : k) :
    algebraMap k Fr c ∈ infinityValuationSubring (k := k) (σ := Var) := by
  refine ⟨C c, 1, one_ne_zero, ?_, by simp⟩
  rw [map_one, mul_one, IsScalarTower.algebraMap_apply k Pol Fr, MvPolynomial.algebraMap_eq]

/-- Constants have value `1` at a place over a ring that contains them. -/
lemma valuation_constant {A : ValuationSubring Fr} [IsDiscreteValuationRing A]
    (hA : ∀ c : k, algebraMap k Fr c ∈ A) {v : Valuation E ℤᵐ⁰} (hv : v ∈ places A E) (c : k)
    (hc : c ≠ 0) : v (algebraMap k E c) = 1 := by
  rw [IsScalarTower.algebraMap_apply k Fr E]
  refine valuation_algebraMap_eq_one hv (hA c) ?_ (by simpa using hc)
  rw [← map_inv₀]
  exact hA _

section Prime

variable {π : PolRing k n} (hπ : Prime π) (j₀ : Fin (n + 1))

/-- The row that changes the basis `∂_j` to a basis logarithmic for `π`. -/
noncomputable def primeRow (π : PolRing k n) (j₀ : Fin (n + 1))
    (j : Fin (n + 1)) : Fr :=
  if j = j₀ then algebraMap Pol Fr π / algebraMap Pol Fr (pderiv (ULift.up j₀) π)
  else -(algebraMap Pol Fr (pderiv (ULift.up j) π) /
    algebraMap Pol Fr (pderiv (ULift.up j₀) π))

/-- The basis of derivations logarithmic for `π`. -/
noncomputable def primeDerivation (π : PolRing k n)
    (j₀ : Fin (n + 1)) (j : Fin (n + 1)) : Derivation k E E :=
  (if j = j₀ then 0 else partials k n E j) +
    (algebraMap Fr E (primeRow π j₀ j)) • partials k n E j₀

lemma primeDerivation_apply (j : Fin (n + 1)) (x : E) :
    primeDerivation (E := E) π j₀ j x = ∑ l, partials k n E l x *
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) E).updateRow j₀
        fun j ↦ algebraMap Fr E (primeRow π j₀ j)) l j := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Matrix.updateRow_self]
  have h : ∑ l ∈ Finset.univ.erase j₀, partials k n E l x *
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) E).updateRow j₀
        fun j ↦ algebraMap Fr E (primeRow π j₀ j)) l j =
      if j = j₀ then 0 else partials k n E j x := by
    have h1 : ∀ l ∈ Finset.univ.erase j₀, partials k n E l x *
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) E).updateRow j₀
          fun j ↦ algebraMap Fr E (primeRow π j₀ j)) l j =
        if j = l then partials k n E l x else 0 := by
      intro l hl
      rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hl), Matrix.one_apply]
      by_cases h : l = j
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
    by_cases h : j = j₀ <;> simp [h]
  rw [h, primeDerivation]
  by_cases h : j = j₀
  · subst h
    simp only [ite_true, zero_add, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero]
    rw [mul_comm]
  · simp only [ite_eq_right h, Derivation.coe_add, Pi.add_apply, Derivation.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [mul_comm, add_comm]

variable {j₀}
variable (hj₀ : ¬ π ∣ pderiv (ULift.up j₀) π)

include hj₀ in
lemma primeRow_mem (j : Fin (n + 1)) : primeRow π j₀ j ∈ primeValuationSubring π hπ := by
  unfold primeRow
  split_ifs with h
  · rw [div_eq_mul_inv]
    exact mul_mem (algebraMap_mem_primeValuationSubring π hπ _)
      (inv_mem_primeValuationSubring hπ hj₀)
  · rw [div_eq_mul_inv]
    exact neg_mem (mul_mem (algebraMap_mem_primeValuationSubring π hπ _)
      (inv_mem_primeValuationSubring hπ hj₀))

include hj₀ in
lemma primeDerivation_mem (j : Fin (n + 1)) (a : primeValuationSubring π hπ) :
    ∃ a' : primeValuationSubring π hπ,
      primeDerivation (E := E) π j₀ j (algebraMap Fr E a) = algebraMap Fr E a' := by
  have h1 (l : Fin (n + 1)) := pderivF_mem_primeValuationSubring (ULift.up l) π hπ a.2
  refine ⟨⟨(if j = j₀ then 0 else pderivF k Var (ULift.up j) a) +
    primeRow π j₀ j * pderivF k Var (ULift.up j₀) a, add_mem ?_ (mul_mem
      (primeRow_mem hπ hj₀ j) (h1 j₀))⟩, ?_⟩
  · split_ifs
    · exact zero_mem _
    · exact h1 j
  · rw [primeDerivation]
    by_cases h : j = j₀
    · simp only [h, ite_true, zero_add, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
        extPderiv_algebraMap_fr, map_mul]
    · simp only [ite_eq_right h, Derivation.coe_add, Pi.add_apply, Derivation.coe_smul,
        Pi.smul_apply, smul_eq_mul, extPderiv_algebraMap_fr, map_add, map_mul]

include hj₀ in
lemma primeDerivation_self_mem (a : primeValuationSubring π hπ) :
    ∃ a' : primeValuationSubring π hπ,
      primeDerivation (E := E) π j₀ j₀ (algebraMap Fr E a) =
        algebraMap Fr E ((a' * ⟨algebraMap Pol Fr π,
          algebraMap_mem_primeValuationSubring π hπ π⟩ : primeValuationSubring π hπ) : Fr) := by
  refine ⟨⟨(algebraMap Pol Fr (pderiv (ULift.up j₀) π))⁻¹ * pderivF k Var (ULift.up j₀) a,
    mul_mem (inv_mem_primeValuationSubring hπ hj₀)
      (pderivF_mem_primeValuationSubring (ULift.up j₀) π hπ a.2)⟩, ?_⟩
  simp only [primeDerivation, ite_true, zero_add, Derivation.coe_smul, Pi.smul_apply,
    extPderiv_algebraMap_fr, primeRow, smul_eq_mul, MulMemClass.coe_mul, map_mul, map_div₀,
    map_inv₀]
  ring

include hj₀ in
lemma primeDerivation_uniformizer (j : Fin (n + 1)) :
    ∃ a : primeValuationSubring π hπ,
      primeDerivation (E := E) π j₀ j (algebraMap Fr E (algebraMap Pol Fr π)) =
        algebraMap Fr E (a * algebraMap Pol Fr π) := by
  by_cases h : j = j₀
  · subst h
    obtain ⟨a, ha⟩ := primeDerivation_self_mem (E := E) hπ hj₀
      ⟨algebraMap Pol Fr π, algebraMap_mem_primeValuationSubring π hπ π⟩
    exact ⟨a, ha⟩
  · refine ⟨0, ?_⟩
    have h0 : algebraMap Fr E (algebraMap Pol Fr (pderiv (ULift.up j₀) π)) ≠ 0 := by
      have h1 : pderiv (ULift.up j₀) π ≠ 0 := by
        intro h0
        rw [h0] at hj₀
        exact hj₀ (dvd_zero π)
      simpa using algebraMap_ne_zero' (k := k) h1
    simp only [primeDerivation, ite_eq_right h, Derivation.coe_add, Pi.add_apply, Derivation.coe_smul,
      Pi.smul_apply, extPderiv_algebraMap, primeRow, smul_eq_mul, map_neg, map_div₀,
      ZeroMemClass.coe_zero, zero_mul, map_zero]
    field_simp
    ring

variable [CharZero k]

/-- **Forms at a place over `π`**: the form `h dz₁ ∧ … ∧ dz_n ∧ dθ/θ` is regular there if `h`,
`zᵢ`, `θ` are integers, and `θ` is a unit, or `h` is a non-unit, or the residues of the `zᵢ` are
algebraically dependent over `k`. -/
theorem valuation_formDet_prime
    [IsDiscreteValuationRing (primeValuationSubring π hπ)] {v : Valuation E ℤᵐ⁰}
    (hv : v ∈ places (primeValuationSubring π hπ) E) (hj₀ : ¬ π ∣ pderiv (ULift.up j₀) π)
    {h θ : E} {z : Fin n → E} (hh : v h ≤ 1) (hz : ∀ i, v (z i) ≤ 1) (hθ : v θ ≤ 1) (hθ0 : θ ≠ 0)
    (hcase : v θ = 1 ∨ v h < 1 ∨
      ∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ v (aeval z P) < 1) :
    v (algebraMap Fr E (primeRow π j₀ j₀) * (h * formDet (partials k n E) z θ)) < 1 := by
  have := charZero_fractionRing (k := k) (n := n)
  have hn := natCast_inv_mem _ (algebraMap_mem_prime (k := k) π hπ)
  have hmax := (isDiscreteValuationRing_primeValuationSubring π hπ).2
  have hD := valuation_mul_det_lt_one v
    (valuation_constant (algebraMap_mem_prime (k := k) π hπ) hv)
    (primeDerivation (E := E) π j₀)
    (fun j x ↦ valuation_derivation_le_of_mem_places hn hv hmax _
      (primeDerivation_mem hπ hj₀ j) (primeDerivation_uniformizer hπ hj₀ j) x) j₀
    (fun x hx ↦ valuation_derivation_lt_one_of_mem_places hn hv hmax _
      (primeDerivation_self_mem hπ hj₀) x hx) hh hz hθ hθ0 hcase
  have key := formDet_eq_mul_det (partials k n E) (primeDerivation (E := E) π j₀) _
    (primeDerivation_apply j₀) z θ
  rw [det_updateRow_one] at key
  change v (h * formDet (primeDerivation (E := E) π j₀) z θ) < 1 at hD
  rw [key] at hD
  convert hD using 2
  ring

include hj₀ in
/-- If `z` is the coefficient of a form which is regular at all places over `π`, then
`Tr(z) ∈ A_(π)`. -/
theorem trace_mem_prime [IsDiscreteValuationRing (primeValuationSubring π hπ)] {z : E}
    (hz : ∀ v ∈ places (primeValuationSubring π hπ) E,
      v (algebraMap Fr E (primeRow π j₀ j₀) * z) < 1) :
    Algebra.trace Fr E z ∈ primeValuationSubring π hπ := by
  obtain ⟨a, ha⟩ := trace_mem_of_places (isDiscreteValuationRing_primeValuationSubring π hπ).2 hz
  rw [← Algebra.smul_def, map_smul, smul_eq_mul] at ha
  simp only [primeRow, ite_true, MulMemClass.coe_mul] at ha
  have hπ0 := algebraMap_ne_zero' (k := k) hπ.ne_zero
  have h1 : pderiv (ULift.up j₀) π ≠ 0 := by
    intro h0
    rw [h0] at hj₀
    exact hj₀ (dvd_zero π)
  have h1' := algebraMap_ne_zero' (k := k) h1
  have h2 : Algebra.trace Fr E z = (a : Fr) * algebraMap Pol Fr (pderiv (ULift.up j₀) π) := by
    field_simp at ha
    linear_combination ha
  rw [h2]
  exact mul_mem a.2 (algebraMap_mem_primeValuationSubring π hπ _)

end Prime

section Infinity

variable (j₀ : Fin (n + 1))

/-- The Euler operator `∑ x_l ∂/∂x_l` on polynomials. -/
noncomputable def euler : PolRing k n →ₗ[k] PolRing k n :=
  ∑ l : Fin (n + 1), LinearMap.mulLeft k (X (ULift.up l)) ∘ₗ
    (pderiv (R := k) (ULift.up l)).toLinearMap

lemma euler_apply (a : PolRing k n) :
    euler a = ∑ l : Fin (n + 1), X (ULift.up l) * pderiv (ULift.up l) a := by
  simp [euler]

lemma euler_monomial (s : RatVar n →₀ ℕ) (r : k) :
    euler (monomial s r) = monomial s (((s.sum fun _ e ↦ e : ℕ) : k) * r) := by
  rw [euler_apply]
  simp only [X_mul_pderiv_monomial]
  rw [← Finset.sum_smul, nsmul_eq_mul, ← C_mul_monomial, map_natCast]
  congr 2
  rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
  exact Fintype.sum_equiv Equiv.ulift.symm _ _ fun _ ↦ rfl

/-- On polynomials of degree at most `d`, the operator `euler - d` lowers the degree. -/
lemma totalDegree_X_mul_euler_sub_le (j : Fin (n + 1)) {d : ℕ} {a : PolRing k n}
    (ha : a.totalDegree ≤ d) :
    (X (ULift.up j) * (euler a - C (d : k) * a)).totalDegree ≤ d := by
  classical
  let L : PolRing k n →ₗ[k] PolRing k n := euler - (d : k) • LinearMap.id
  have hL (b : PolRing k n) : L b = euler b - C (d : k) * b := by
    simp [L, smul_eq_C_mul]
  have hmono (s : RatVar n →₀ ℕ) (r : k) :
      L (monomial s r) = monomial s ((((s.sum fun _ e ↦ e : ℕ) : k) - d) * r) := by
    rw [hL, euler_monomial, C_mul_monomial, ← map_sub, ← sub_mul]
  have hlin : X (ULift.up j) * (euler a - C (d : k) * a) = ∑ s ∈ a.support,
      X (ULift.up j) * monomial s ((((s.sum fun _ e ↦ e : ℕ) : k) - d) * coeff s a) := by
    rw [← Finset.mul_sum, ← hL]
    congr 1
    conv_lhs => rw [a.as_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ hmono s _
  rw [hlin]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hsd : (s.sum fun _ e ↦ e) ≤ d := (le_totalDegree hs).trans ha
  rcases hsd.eq_or_lt with h | h
  · rw [h, sub_self, zero_mul, monomial_zero, mul_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h2 := totalDegree_monomial_le s ((((s.sum fun _ e ↦ e : ℕ) : k) - d) * coeff s a)
    simp only [Function.id_def] at h2
    omega

/-- The Euler operator maps the valuation ring at infinity into its maximal ideal. -/
lemma isSmallAtInfinity_euler {x : RatField k n}
    (hx : x ∈ infinityValuationSubring (k := k) (σ := RatVar n)) :
    IsSmallAtInfinity (ULift.up j₀)
      (∑ l : Fin (n + 1), algebraMap (PolRing k n) (RatField k n) (X (ULift.up l)) *
        pderivF k (RatVar n) (ULift.up l) x) := by
  obtain ⟨a, b, hb, hx, hab⟩ := hx
  refine ⟨X (ULift.up j₀) * (b * (euler a - C (b.totalDegree : k) * a) -
    a * (euler b - C (b.totalDegree : k) * b)), b * b, mul_ne_zero hb hb, ?_, ?_⟩
  · have h1 (l : Fin (n + 1)) := pderivF_mul_sq (ULift.up l) hx
    have h2 : (∑ l : Fin (n + 1), algebraMap (PolRing k n) (RatField k n) (X (ULift.up l)) *
        pderivF k (RatVar n) (ULift.up l) x) * algebraMap (PolRing k n) (RatField k n) (b * b) =
        algebraMap (PolRing k n) (RatField k n) (b * euler a - a * euler b) := by
      rw [Finset.sum_mul, euler_apply, euler_apply, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_assoc, h1 l, ← map_mul]
      congr 1
      ring
    rw [mul_right_comm, h2, ← map_mul]
    congr 1
    ring
  · rw [totalDegree_mul_of_isDomain hb hb]
    have e : X (ULift.up j₀) * (b * (euler a - C (b.totalDegree : k) * a) -
        a * (euler b - C (b.totalDegree : k) * b)) =
        b * (X (ULift.up j₀) * (euler a - C (b.totalDegree : k) * a)) -
        a * (X (ULift.up j₀) * (euler b - C (b.totalDegree : k) * b)) := by ring
    rw [e]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_X_mul_euler_sub_le j₀ hab
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_X_mul_euler_sub_le j₀ (le_refl b.totalDegree)
      omega

/-- The coordinate `x_j`, as an element of `E`. -/
noncomputable abbrev coordE (k : Type u) [Field k] {n : ℕ} (E : Type u) [Field E]
    [Algebra (RatField k n) E] (j : Fin (n + 1)) : E :=
  algebraMap (RatField k n) E (algebraMap (PolRing k n) (RatField k n) (X (ULift.up j)))

lemma coordE_ne_zero (j : Fin (n + 1)) : coordE k E j ≠ 0 := by
  simp

lemma partials_coordE (j l : Fin (n + 1)) :
    partials k n E j (coordE k E l) = if j = l then 1 else 0 := by
  rw [partials, coordE, extPderiv_X, Finsupp.single_apply]
  by_cases h : j = l
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨rfl⟩
    exact h rfl

/-- The matrix that changes the basis `∂_j` to a basis logarithmic at infinity. -/
noncomputable def infinityMatrix (k : Type u) [Field k] {n : ℕ} (E : Type u) [Field E]
    [Algebra (RatField k n) E] (j₀ : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  (coordE k E j₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) E)).updateCol j₀ (coordE k E)

/-- The basis of derivations logarithmic at infinity. -/
noncomputable def infinityDerivation (j₀ j : Fin (n + 1)) : Derivation k E E :=
  if j = j₀ then ∑ l, coordE k E l • partials k n E l else coordE k E j₀ • partials k n E j

lemma infinityDerivation_apply (j : Fin (n + 1)) (x : E) :
    infinityDerivation (k := k) (E := E) j₀ j x =
      ∑ l, partials k n E l x * infinityMatrix k E j₀ l j := by
  classical
  unfold infinityDerivation infinityMatrix
  by_cases h : j = j₀
  · subst h
    simp only [ite_true, Matrix.updateCol_self, derivation_sum_smul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  · simp only [ite_eq_right h, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [Matrix.updateCol_ne h, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        mul_comm]
    · intro l _ hl
      rw [Matrix.updateCol_ne h, Matrix.smul_apply, Matrix.one_apply_ne hl, smul_zero, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

lemma infinityDerivation_mem (j : Fin (n + 1))
    (a : infinityValuationSubring (k := k) (σ := RatVar n)) :
    ∃ a' : infinityValuationSubring (k := k) (σ := RatVar n),
      infinityDerivation (k := k) (E := E) j₀ j (algebraMap (RatField k n) E a) =
        algebraMap (RatField k n) E a' := by
  by_cases h : j = j₀
  · refine ⟨⟨_, mem_infinityValuationSubring_of_isSmallAtInfinity
      (isSmallAtInfinity_euler j₀ a.2)⟩, ?_⟩
    simp only [infinityDerivation, h, ite_true, derivation_sum_smul_apply,
      extPderiv_algebraMap_fr, map_sum, map_mul]
  · refine ⟨⟨_, isSmallAtInfinity_pderivF (ULift.up j) (ULift.up j₀) a.2⟩, ?_⟩
    simp only [infinityDerivation, ite_eq_right h, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
      extPderiv_algebraMap_fr, map_mul]
    rw [mul_comm]

/-- The uniformizer `1 / x_{j₀}` at infinity. -/
noncomputable def infinityUniformizer (k : Type u) [Field k] {n : ℕ} (j₀ : Fin (n + 1)) :
    infinityValuationSubring (k := k) (σ := RatVar n) :=
  ⟨(algebraMap (PolRing k n) (RatField k n) (X (ULift.up j₀)))⁻¹,
    inv_X_mem_infinityValuationSubring (ULift.up j₀)⟩

lemma infinityDerivation_self_mem (a : infinityValuationSubring (k := k) (σ := RatVar n)) :
    ∃ a' : infinityValuationSubring (k := k) (σ := RatVar n),
      infinityDerivation (k := k) (E := E) j₀ j₀ (algebraMap (RatField k n) E a) =
        algebraMap (RatField k n) E ((a' * infinityUniformizer k j₀ :
          infinityValuationSubring (k := k) (σ := RatVar n)) : RatField k n) := by
  refine ⟨⟨_, isSmallAtInfinity_euler j₀ a.2⟩, ?_⟩
  simp only [infinityDerivation, ite_true, derivation_sum_smul_apply, extPderiv_algebraMap_fr,
    MulMemClass.coe_mul, infinityUniformizer]
  rw [mul_assoc, mul_inv_cancel₀ (algebraMap_ne_zero' (X_ne_zero _)), mul_one, map_sum]
  simp only [map_mul]

lemma infinityDerivation_uniformizer (j : Fin (n + 1)) :
    ∃ a : infinityValuationSubring (k := k) (σ := RatVar n),
      infinityDerivation (k := k) (E := E) j₀ j
        (algebraMap (RatField k n) E (infinityUniformizer k j₀)) =
        algebraMap (RatField k n) E (a * infinityUniformizer k j₀) := by
  by_cases h : j = j₀
  · subst h
    exact infinityDerivation_self_mem j _
  · refine ⟨0, ?_⟩
    simp only [infinityDerivation, ite_eq_right h, Derivation.coe_smul, Pi.smul_apply,
      smul_eq_mul, infinityUniformizer, map_inv₀, Derivation.leibniz_inv, ZeroMemClass.coe_zero,
      zero_mul, map_zero]
    have h1 := partials_coordE (k := k) (E := E) j j₀
    rw [ite_eq_right h] at h1
    change -(coordE k E j₀)⁻¹ ^ 2 * (coordE k E j₀ * partials k n E j (coordE k E j₀)) = 0
    rw [h1, mul_zero, mul_zero]

lemma det_infinityMatrix : (infinityMatrix k E j₀).det = coordE k E j₀ ^ (n + 1) := by
  rw [infinityMatrix, det_updateCol_smul_one, pow_succ]

variable [CharZero k]

/-- **Forms at a place at infinity**: the analogue of `valuation_formDet_prime`. -/
theorem valuation_formDet_infinity
    [IsDiscreteValuationRing (infinityValuationSubring (k := k) (σ := RatVar n))]
    {v : Valuation E ℤᵐ⁰}
    (hv : v ∈ places (infinityValuationSubring (k := k) (σ := RatVar n)) E)
    {h θ : E} {z : Fin n → E} (hh : v h ≤ 1) (hz : ∀ i, v (z i) ≤ 1) (hθ : v θ ≤ 1) (hθ0 : θ ≠ 0)
    (hcase : v θ = 1 ∨ v h < 1 ∨
      ∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ v (aeval z P) < 1) :
    v (coordE k E j₀ ^ (n + 1) * (h * formDet (partials k n E) z θ)) < 1 := by
  have := charZero_fractionRing (k := k) (n := n)
  have hn := natCast_inv_mem _ (algebraMap_mem_infinity (k := k) (n := n))
  have hmax := (isDiscreteValuationRing_infinityValuationSubring (k := k)
    (ULift.up j₀ : RatVar n)).2
  have hD := valuation_mul_det_lt_one v
    (valuation_constant (algebraMap_mem_infinity (k := k)) hv)
    (infinityDerivation (k := k) (E := E) j₀)
    (fun j x ↦ valuation_derivation_le_of_mem_places hn hv hmax _
      (infinityDerivation_mem j₀ j) (infinityDerivation_uniformizer j₀ j) x) j₀
    (fun x hx ↦ valuation_derivation_lt_one_of_mem_places hn hv hmax _
      (infinityDerivation_self_mem j₀) x hx) hh hz hθ hθ0 hcase
  have key := formDet_eq_mul_det (partials k n E) (infinityDerivation (k := k) (E := E) j₀) _
    (infinityDerivation_apply j₀) z θ
  rw [det_infinityMatrix] at key
  change v (h * formDet (infinityDerivation (k := k) (E := E) j₀) z θ) < 1 at hD
  rw [key] at hD
  convert hD using 2
  ring

/-- If `z` is the coefficient of a form which is regular at all places at infinity, then
`Tr(z) x_{j₀}^{n + 1}` vanishes at infinity. -/
theorem trace_mem_infinity
    [IsDiscreteValuationRing (infinityValuationSubring (k := k) (σ := RatVar n))] {z : E}
    (hz : ∀ v ∈ places (infinityValuationSubring (k := k) (σ := RatVar n)) E,
      v (coordE k E j₀ ^ (n + 1) * z) < 1) :
    IsSmallAtInfinity (ULift.up j₀)
      (algebraMap (PolRing k n) (RatField k n) (X (ULift.up j₀)) ^ (n + 1) *
        Algebra.trace (RatField k n) E z) := by
  obtain ⟨a, ha⟩ := trace_mem_of_places (isDiscreteValuationRing_infinityValuationSubring (k := k)
    (ULift.up j₀ : RatVar n)).2 hz
  rw [← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul] at ha
  unfold IsSmallAtInfinity
  rw [ha]
  simp only [MulMemClass.coe_mul]
  rw [mul_assoc, inv_mul_cancel₀ (algebraMap_ne_zero' (X_ne_zero _)), mul_one]
  exact a.2

end Infinity

section Logarithmic

/-- The derivation `x_j ∂/∂x_j`. -/
noncomputable def logPartial (k : Type u) [Field k] (n : ℕ) (E : Type u) [Field E]
    [Algebra (RatField k n) E] [Algebra k E] [IsScalarTower k (RatField k n) E]
    [FiniteDimensional (RatField k n) E] [Algebra.IsSeparable (RatField k n) E]
    (j : Fin (n + 1)) : Derivation k E E :=
  coordE k E j • partials k n E j

lemma logPartial_apply (j : Fin (n + 1)) (x : E) :
    logPartial k n E j x = coordE k E j * partials k n E j x := rfl

lemma logPartial_coordE (j l : Fin (n + 1)) :
    logPartial k n E j (coordE k E l) = if j = l then coordE k E l else 0 := by
  rw [logPartial_apply, partials_coordE]
  by_cases h : j = l
  · simp [h]
  · simp [h]

lemma logPartial_inv_coordE (j l : Fin (n + 1)) :
    logPartial k n E j (coordE k E l)⁻¹ = if j = l then -(coordE k E l)⁻¹ else 0 := by
  have h0 := coordE_ne_zero (k := k) (E := E) l
  rw [Derivation.leibniz_inv, logPartial_coordE]
  by_cases h : j = l
  · simp only [h, ite_true, smul_eq_mul]
    field_simp
  · simp only [ite_eq_right h, smul_zero]

lemma logDet_logPartial (y : Fin (n + 1) → E) :
    logDet (logPartial k n E) y = logDet (partials k n E) y * ∏ j : Fin (n + 1), coordE k E j := by
  classical
  rw [logDet_eq_mul_det (partials k n E) (logPartial k n E) (Matrix.diagonal (coordE k (n := n) E))
    (fun j x ↦ ?_) y, Matrix.det_diagonal]
  rw [logPartial_apply, Finset.sum_eq_single j]
  · rw [Matrix.diagonal_apply_eq, mul_comm]
  · intro l _ hl
    rw [Matrix.diagonal_apply_ne _ hl, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

variable [CharZero k]

/-- The derivations `x_j ∂/∂x_j` are logarithmic at a place over `x_i = 0`. -/
theorem valuation_logPartial_prime (i : Fin (n + 1))
    (hX : Prime (X (ULift.up i) : PolRing k n))
    [IsDiscreteValuationRing (primeValuationSubring (X (ULift.up i) : PolRing k n) hX)]
    {v : Valuation E ℤᵐ⁰}
    (hv : v ∈ places (primeValuationSubring (X (ULift.up i) : PolRing k n) hX) E)
    (j : Fin (n + 1)) (x : E) : v (logPartial k n E j x) ≤ v x := by
  have := charZero_fractionRing (k := k) (n := n)
  have hn := natCast_inv_mem _ (algebraMap_mem_prime (k := k) _ hX)
  refine valuation_derivation_le_of_mem_places hn hv
    (isDiscreteValuationRing_primeValuationSubring _ hX).2 _ (fun a ↦ ?_) ?_ x
  · refine ⟨⟨_, mul_mem (algebraMap_mem_primeValuationSubring _ hX (X (ULift.up j)))
      (pderivF_mem_primeValuationSubring (ULift.up j) _ hX a.2)⟩, ?_⟩
    rw [logPartial_apply, extPderiv_algebraMap_fr, map_mul]
  · by_cases h : j = i
    · refine ⟨1, ?_⟩
      rw [OneMemClass.coe_one, one_mul]
      change logPartial k n E j (coordE k E i) = coordE k E i
      rw [logPartial_coordE, ite_eq_left h]
    · refine ⟨0, ?_⟩
      rw [ZeroMemClass.coe_zero, zero_mul, map_zero]
      change logPartial k n E j (coordE k E i) = 0
      rw [logPartial_coordE, ite_eq_right h]

/-- The derivations `x_j ∂/∂x_j` are logarithmic at a place at infinity. -/
theorem valuation_logPartial_infinity
    [IsDiscreteValuationRing (infinityValuationSubring (k := k) (σ := RatVar n))]
    {v : Valuation E ℤᵐ⁰}
    (hv : v ∈ places (infinityValuationSubring (k := k) (σ := RatVar n)) E)
    (j : Fin (n + 1)) (x : E) : v (logPartial k n E j x) ≤ v x := by
  have := charZero_fractionRing (k := k) (n := n)
  have hn := natCast_inv_mem _ (algebraMap_mem_infinity (k := k) (n := n))
  refine valuation_derivation_le_of_mem_places hn hv
    (isDiscreteValuationRing_infinityValuationSubring (k := k) (ULift.up 0 : RatVar n)).2 _
    (fun a ↦ ?_) ?_ x
  · refine ⟨⟨_, isSmallAtInfinity_pderivF (ULift.up j) (ULift.up j) a.2⟩, ?_⟩
    rw [logPartial_apply, extPderiv_algebraMap_fr, map_mul, mul_comm]
  · have h1 : algebraMap (RatField k n) E ((algebraMap (PolRing k n) (RatField k n)
        (X (ULift.up 0)))⁻¹) = (coordE k E 0)⁻¹ := map_inv₀ _ _
    by_cases h : j = 0
    · refine ⟨-1, ?_⟩
      rw [NegMemClass.coe_neg, OneMemClass.coe_one, neg_one_mul, map_neg]
      change logPartial k n E j (algebraMap (RatField k n) E ((algebraMap (PolRing k n)
        (RatField k n) (X (ULift.up 0)))⁻¹)) = -(algebraMap (RatField k n) E ((algebraMap
          (PolRing k n) (RatField k n) (X (ULift.up 0)))⁻¹))
      rw [h1, logPartial_inv_coordE, ite_eq_left h]
    · refine ⟨0, ?_⟩
      rw [ZeroMemClass.coe_zero, zero_mul, map_zero]
      change logPartial k n E j (algebraMap (RatField k n) E ((algebraMap (PolRing k n)
        (RatField k n) (X (ULift.up 0)))⁻¹)) = 0
      rw [h1, logPartial_inv_coordE, ite_eq_right h]

/-- **Logarithmic forms**: at a place where the derivations `x_j ∂/∂x_j` are logarithmic, the form
`dy₀/y₀ ∧ … ∧ dy_n/y_n` has at most a logarithmic pole. -/
theorem valuation_logDet_le_one {v : Valuation E ℤᵐ⁰}
    (h : ∀ j x, v (logPartial k n E j x) ≤ v x) (y : Fin (n + 1) → E) :
    v (logDet (partials k n E) y * ∏ j : Fin (n + 1), coordE k E j) ≤ 1 := by
  rw [← logDet_logPartial]
  refine valuation_det_le_one v _ fun i j ↦ ?_
  rw [Matrix.of_apply, map_div₀]
  exact div_le_one_of_le₀ (h j (y i)) zero_le

/-- The trace of an element which is an integer at all places over `A` lies in `A`. -/
theorem trace_mem_of_integral {K : Type*} [Field K] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] {ϖ : A} (hϖ : IsLocalRing.maximalIdeal A = Ideal.span {ϖ})
    {z : E} (hz : ∀ v ∈ places A E, v z ≤ 1) : Algebra.trace K E z ∈ A := by
  have hϖ0 : (ϖ : K) ≠ 0 := by
    intro h
    have : ϖ = 0 := Subtype.ext h
    rw [this, Ideal.span_singleton_zero] at hϖ
    exact IsDiscreteValuationRing.not_a_field A hϖ
  obtain ⟨a, ha⟩ := trace_mem_of_places hϖ (z := algebraMap K E ϖ * z) fun v hv ↦ by
    have h1 : v (algebraMap K E ϖ) < 1 := (valuation_algebraMap_lt_one_iff hv ϖ).2
      (hϖ ▸ Ideal.mem_span_singleton_self ϖ)
    rw [map_mul]
    calc _ ≤ v (algebraMap K E ϖ) * 1 := mul_le_mul' le_rfl (hz v hv)
      _ < 1 := by rwa [mul_one]
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, MulMemClass.coe_mul, mul_comm] at ha
  rw [mul_right_cancel₀ hϖ0 ha]
  exact a.2

end Logarithmic

end RationalFunctions

end SGA.SGA1.ExposeXI
