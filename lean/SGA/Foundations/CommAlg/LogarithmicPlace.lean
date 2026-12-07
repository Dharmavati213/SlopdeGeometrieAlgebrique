/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.LogarithmicDerivation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Trace.Quotient
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Places of a finite extension over a discrete valuation ring

Let `A` be a discrete valuation ring with residue field of characteristic `0`, `K` its field of
fractions, `E` a finite extension of `K` and `B` the integral closure of `A` in `E`. The places of
`E` over `A` are the maximal ideals of `B`.

* `LogPlace.valuation_derivation_le`: a derivation of `E` which maps `A` into `A` and the maximal
  ideal of `A` into itself is logarithmic at each place;
* `LogPlace.valuation_derivation_lt_one`: if it maps `A` into the maximal ideal, then it maps the
  integers of each place to non-units;
* `LogPlace.exists_trace_eq`: if `z ∈ E` is a non-unit at each place, then `Tr(z)` lies in the
  maximal ideal of `A`.
-/

open Polynomial WithZero IsDedekindDomain

namespace LogPlace

section

variable {A K E B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E] [Algebra A E]
  [IsScalarTower A K E] [CommRing B] [Algebra A B] [Algebra B E] [IsScalarTower A B E]
  [IsIntegralClosure B A E] [IsDedekindDomain B] [IsFractionRing B E]
  (w : HeightOneSpectrum B)

-- The whole tower `A, K, E, B` is the setting of every statement.
set_option linter.unusedSectionVars false
include A K E

/-- `A → B` is injective. -/
lemma algebraMap_injective : Function.Injective (algebraMap A B) := by
  have h : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
  rw [IsScalarTower.algebraMap_eq A B E] at h
  exact Function.Injective.of_comp h

/-- A place of `E` over `A` lies over the maximal ideal of `A`. -/
lemma comap_asIdeal : w.asIdeal.comap (algebraMap A B) = IsLocalRing.maximalIdeal A := by
  have : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A E
  have : IsDomain B := inferInstance
  have hmax : w.asIdeal.IsMaximal := w.isMaximal
  have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) w.asIdeal
  exact IsLocalRing.eq_maximalIdeal this

lemma algebraMap_mem_iff (a : A) :
    algebraMap A B a ∈ w.asIdeal ↔ a ∈ IsLocalRing.maximalIdeal A := by
  rw [← comap_asIdeal (K := K) (E := E) w, Ideal.mem_comap]

lemma valuation_algebraMap_le_one (a : A) : w.valuation E (algebraMap A E a) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply A B E]
  exact w.valuation_le_one _

lemma valuation_algebraMap_lt_one_iff (a : A) :
    w.valuation E (algebraMap A E a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal A := by
  rw [IsScalarTower.algebraMap_apply A B E, ← algebraMap_mem_iff (K := K) (E := E) w a]
  exact w.valuation_lt_one_iff_mem _

/-- A unit of `A` has value `1`. -/
lemma valuation_unit {a : A} (ha : IsUnit a) : w.valuation E (algebraMap A E a) = 1 := by
  refine le_antisymm (valuation_algebraMap_le_one (K := K) w a) (not_lt.1 fun h ↦ ?_)
  exact (IsLocalRing.mem_maximalIdeal a).1 ((valuation_algebraMap_lt_one_iff (K := K) w a).1 h) ha

/-- A value of `K` is at most `1` only for elements of `A`. -/
lemma exists_algebraMap_eq {a : K} (ha : w.valuation E (algebraMap K E a) ≤ 1) :
    ∃ a' : A, algebraMap A K a' = a := by
  rcases ValuationRing.isInteger_or_isInteger A a with h | h
  · exact h
  · obtain ⟨b, hb⟩ := h
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ⟨0, map_zero _⟩
    by_cases hbu : IsUnit b
    · obtain ⟨u, rfl⟩ := hbu
      refine ⟨↑u⁻¹, ?_⟩
      have h1 : algebraMap A K ↑u⁻¹ * algebraMap A K ↑u = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rw [hb] at h1
      field_simp at h1
      exact h1
    · exfalso
      have hlt : w.valuation E (algebraMap A E b) < 1 :=
        (valuation_algebraMap_lt_one_iff (K := K) w b).2 ((IsLocalRing.mem_maximalIdeal b).2 hbu)
      rw [IsScalarTower.algebraMap_apply A K E, hb, map_inv₀, map_inv₀] at hlt
      have hv0 : w.valuation E (algebraMap K E a) ≠ 0 := by
        rw [Valuation.ne_zero_iff]; simpa using ha0
      rw [inv_lt_one₀ (zero_lt_iff.2 hv0)] at hlt
      exact absurd ha (not_le.2 hlt)

/-- The residue field of `B` at `w` is algebraic over the one of `A`, hence separable in
characteristic `0`: each unit satisfies an equation over `A` with a simple root modulo `w`. -/
lemma exists_polynomial (hn : ∀ e : ℕ, e ≠ 0 → IsUnit (e : A)) {x : E}
    (hx : w.valuation E x = 1) :
    ∃ f : K[X], (∀ i, w.valuation E (algebraMap K E (f.coeff i)) ≤ 1) ∧
      w.valuation E (aeval x f) < 1 ∧ w.valuation E (aeval x (derivative f)) = 1 := by
  have hint : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A E
  obtain ⟨b, hb⟩ := w.exists_valuation_sub_lt_of_integer hx.le 1
  rw [Units.val_one] at hb
  -- the residue fields
  let P := IsLocalRing.maximalIdeal A
  let Q := w.asIdeal
  have : Q.IsMaximal := w.isMaximal
  have hQP : P = Q.comap (algebraMap A B) := (comap_asIdeal (K := K) (E := E) w).symm
  let _ : Field (A ⧸ P) := Ideal.Quotient.field P
  let _ : Field (B ⧸ Q) := Ideal.Quotient.field Q
  let φ : A ⧸ P →+* B ⧸ Q := Ideal.quotientMap Q (algebraMap A B) hQP.le
  let _ : Algebra (A ⧸ P) (B ⧸ Q) := φ.toAlgebra
  have hφ (a : A) : algebraMap (A ⧸ P) (B ⧸ Q) (Ideal.Quotient.mk P a) =
      Ideal.Quotient.mk Q (algebraMap A B a) := rfl
  have : CharZero (A ⧸ P) := by
    refine charZero_of_inj_zero fun e he ↦ ?_
    by_contra h0
    have h1 := (hn e h0).map (Ideal.Quotient.mk P)
    rw [map_natCast, he] at h1
    exact not_isUnit_zero h1
  -- the equation
  obtain ⟨g, hgm, hg⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  let c : B ⧸ Q := Ideal.Quotient.mk Q b
  have hc : IsIntegral (A ⧸ P) c := by
    refine ⟨g.map (Ideal.Quotient.mk P), hgm.map _, ?_⟩
    rw [eval₂_map]
    have : (algebraMap (A ⧸ P) (B ⧸ Q)).comp (Ideal.Quotient.mk P) =
        (Ideal.Quotient.mk Q).comp (algebraMap A B) := RingHom.ext hφ
    rw [this, ← hom_eval₂, hg, map_zero]
  obtain ⟨f₀, hf₀, -, -⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).2 fun i ↦ Ideal.Quotient.mk_surjective
      ((minpoly (A ⧸ P) c).coeff i)) (minpoly.monic hc)
  have hfb (g : A[X]) : Ideal.Quotient.mk Q (aeval b g) =
      aeval c (g.map (Ideal.Quotient.mk P)) := by
    rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
    rfl
  have h1 : aeval b f₀ ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hfb, hf₀, minpoly.aeval]
  have h2 : aeval b (derivative f₀) ∉ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hfb, ← derivative_map, hf₀]
    exact (minpoly.irreducible hc).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  -- transport to `x`
  have hvb : w.valuation E (algebraMap B E b) ≤ 1 := w.valuation_le_one b
  have hmap (g : A[X]) : aeval (algebraMap B E b) (g.map (algebraMap A K)) =
      algebraMap B E (aeval b g) := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply]
  have hdiff (g : A[X]) : w.valuation E (aeval x (g.map (algebraMap A K)) -
      algebraMap B E (aeval b g)) < 1 := by
    rw [← hmap, aeval_map_algebraMap, aeval_map_algebraMap, aeval_eq_sum_range,
      aeval_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ ↦ ?_
    rw [← smul_sub, Algebra.smul_def, map_mul, ← geom_sum₂_mul, map_mul]
    have e1 : w.valuation E (algebraMap A E (g.coeff i)) ≤ 1 := valuation_algebraMap_le_one (K := K) w _
    have e2 : w.valuation E (∑ j ∈ Finset.range i,
        x ^ j * algebraMap B E b ^ (i - 1 - j)) ≤ 1 := by
      refine Valuation.map_sum_le _ fun j _ ↦ ?_
      rw [map_mul, map_pow, map_pow, hx, one_pow, one_mul]
      exact pow_le_one' hvb _
    have e3 : w.valuation E (x - algebraMap B E b) < 1 := by rwa [Valuation.map_sub_swap]
    calc _ ≤ 1 * (1 * w.valuation E (x - algebraMap B E b)) :=
          mul_le_mul' e1 (mul_le_mul' e2 le_rfl)
      _ < 1 := by rwa [one_mul, one_mul]
  refine ⟨f₀.map (algebraMap A K), fun i ↦ ?_, ?_, ?_⟩
  · rw [coeff_map, ← IsScalarTower.algebraMap_apply]
    exact valuation_algebraMap_le_one (K := K) w _
  · have e : aeval x (f₀.map (algebraMap A K)) =
        (aeval x (f₀.map (algebraMap A K)) - algebraMap B E (aeval b f₀)) +
          algebraMap B E (aeval b f₀) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (hdiff f₀)
      ((w.valuation_lt_one_iff_mem _).2 h1))
  · rw [derivative_map]
    have e : aeval x ((derivative f₀).map (algebraMap A K)) =
        algebraMap B E (aeval b (derivative f₀)) +
        (aeval x ((derivative f₀).map (algebraMap A K)) -
          algebraMap B E (aeval b (derivative f₀))) := by ring
    have hu : w.valuation E (algebraMap B E (aeval b (derivative f₀))) = 1 :=
      w.valuation_eq_one_iff_notMem.2 h2
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hu]; exact hdiff _), hu]

/-- Some power of each value of `E` is a value of `K`. -/
lemma exists_pow_eq {x : E} (hx : x ≠ 0) :
    ∃ (e : ℕ) (a : K), e ≠ 0 ∧ a ≠ 0 ∧
      w.valuation E x ^ e = w.valuation E (algebraMap K E a) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπ0 : algebraMap A K π ≠ 0 := by
    simpa using hπ.ne_zero
  have hv1 : w.valuation E (algebraMap A E π) < 1 :=
    (valuation_algebraMap_lt_one_iff (K := K) w π).2 ((IsLocalRing.mem_maximalIdeal π).2
      hπ.not_isUnit)
  have hv0 : w.valuation E (algebraMap A E π) ≠ 0 := by
    rw [Valuation.ne_zero_iff, IsScalarTower.algebraMap_apply A K E]
    simpa using hπ0
  have hx0 : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  set i := log (w.valuation E (algebraMap A E π)) with hi
  set j := log (w.valuation E x) with hj
  have hi' : w.valuation E (algebraMap A E π) = exp i := (exp_log hv0).symm
  have hj' : w.valuation E x = exp j := (exp_log hx0).symm
  have hineg : i < 0 := by
    rw [hi', ← exp_zero, exp_lt_exp] at hv1
    exact hv1
  refine ⟨i.natAbs, algebraMap A K π ^ (-j), by omega, zpow_ne_zero _ hπ0, ?_⟩
  rw [map_zpow₀, map_zpow₀, ← IsScalarTower.algebraMap_apply, hi', hj', ← exp_nsmul, ← exp_zsmul]
  congr 1
  simp only [nsmul_eq_mul, smul_eq_mul]
  rw [Int.natCast_natAbs, abs_of_neg hineg]
  ring

variable [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- The pole order of a derivation which preserves `A` and its maximal ideal is bounded. -/
lemma exists_bound (D : Derivation ℤ E E)
    (hDA : ∀ a : A, ∃ a' : A, D (algebraMap A E a) = algebraMap A E a')
    (hDK : ∀ a : K, w.valuation E (D (algebraMap K E a)) ≤ w.valuation E (algebraMap K E a)) :
    ∃ N : ℕ, ∀ x, w.valuation E (D x) ≤ exp (N : ℤ) * w.valuation E x := by
  have hfin : Module.Finite A B := IsIntegralClosure.finite A K E B
  obtain ⟨S, hS⟩ := hfin
  -- a bound on `B`
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ b ∈ S, w.valuation E (D (algebraMap B E b)) ≤ exp (N₀ : ℤ) := by
    refine ⟨S.sup fun b ↦ (log (w.valuation E (D (algebraMap B E b)))).toNat, fun b hb ↦ ?_⟩
    rcases eq_or_ne (w.valuation E (D (algebraMap B E b))) 0 with h0 | h0
    · rw [h0]; exact zero_le
    · rw [← exp_log h0, exp_le_exp]
      refine (Int.self_le_toNat _).trans ?_
      exact_mod_cast Finset.le_sup (f := fun b ↦ (log (w.valuation E (D (algebraMap B E b)))).toNat)
        hb
  have h1N₀ : (1 : ℤᵐ⁰) ≤ exp (N₀ : ℤ) := by
    rw [← exp_zero, exp_le_exp]; positivity
  have hB (b : B) : w.valuation E (D (algebraMap B E b)) ≤ exp (N₀ : ℤ) := by
    have hb : b ∈ Submodule.span A (S : Set B) := hS ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb => exact hN₀ b hb
    | zero => simp
    | add b c _ _ hb hc =>
      rw [map_add, map_add]
      exact (Valuation.map_add _ _ _).trans (max_le hb hc)
    | smul a b _ hb =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B E, Derivation.leibniz]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_mul' (valuation_algebraMap_le_one (K := K) w a) hb).trans (one_mul _).le
      · obtain ⟨a', ha'⟩ := hDA a
        rw [smul_eq_mul, map_mul, ha']
        exact ((mul_le_mul' (w.valuation_le_one b) (valuation_algebraMap_le_one (K := K) w a')).trans
          (one_mul _).le).trans h1N₀
  -- a bound on the integers of `w`
  have hO (x : E) (hx : w.valuation E x ≤ 1) : w.valuation E (D x) ≤ exp (N₀ : ℤ) := by
    obtain ⟨b, ⟨s, hs⟩, hbs⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
    have hvs : w.valuation E (algebraMap B E s) = 1 := w.valuation_eq_one_iff_notMem.2 hs
    have h := congrArg D hbs
    rw [Derivation.leibniz] at h
    simp only [smul_eq_mul] at h
    have h2 : algebraMap B E s * D x = D (algebraMap B E b) - x * D (algebraMap B E s) := by
      rw [← h]; ring
    have h3 := congrArg (w.valuation E) h2
    rw [map_mul, hvs, one_mul] at h3
    rw [h3]
    refine (Valuation.map_sub _ _ _).trans (max_le (hB b) ?_)
    rw [map_mul]
    exact (mul_le_mul' hx (hB s)).trans (one_mul _).le
  -- the general case
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπ0 : algebraMap A E π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A K E]
    simpa using hπ.ne_zero
  have hv1 : w.valuation E (algebraMap A E π) < 1 :=
    (valuation_algebraMap_lt_one_iff (K := K) w π).2 ((IsLocalRing.mem_maximalIdeal π).2
      hπ.not_isUnit)
  set i := log (w.valuation E (algebraMap A E π)) with hi
  have hi' : w.valuation E (algebraMap A E π) = exp i :=
    (exp_log ((Valuation.ne_zero_iff _).2 hπ0)).symm
  have hineg : i < 0 := by
    rw [hi', ← exp_zero, exp_lt_exp] at hv1
    exact hv1
  refine ⟨N₀ + i.natAbs, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set j := log (w.valuation E x) with hj
  have hj' : w.valuation E x = exp j := (exp_log ((Valuation.ne_zero_iff _).2 hx)).symm
  -- `y = π ^ q x` with `- |i| ≤ v(y) ≤ 0`
  set q : ℤ := -(j / i) with hq
  have hdiv : i * (j / i) + j % i = j := Int.mul_ediv_add_emod j i
  have hmod0 : 0 ≤ j % i := Int.emod_nonneg _ hineg.ne
  have hmod1 : j % i < i.natAbs := by
    rw [Int.natCast_natAbs]; exact Int.emod_lt_abs _ hineg.ne
  set q' : ℤ := q + 1 with hq'
  set y : E := algebraMap A E π ^ q' * x with hy
  have hvy : w.valuation E y = exp (j % i + i) := by
    rw [hy, map_mul, map_zpow₀, hi', hj', ← exp_zsmul, ← exp_add]
    congr 1
    simp only [smul_eq_mul, hq', hq]
    linarith
  have habs : ((i.natAbs : ℕ) : ℤ) = -i := by rw [Int.natCast_natAbs, abs_of_neg hineg]
  have hy1 : w.valuation E y ≤ 1 := by
    rw [hvy, ← exp_zero, exp_le_exp]
    omega
  have hxy : x = algebraMap K E (algebraMap A K π ^ (-q')) * y := by
    rw [hy, map_zpow₀, ← IsScalarTower.algebraMap_apply, ← mul_assoc, ← zpow_add₀ hπ0,
      neg_add_cancel, zpow_zero, one_mul]
  set a : K := algebraMap A K π ^ (-q') with ha
  have hDx : w.valuation E (D x) ≤ max (w.valuation E (algebraMap K E a) * exp (N₀ : ℤ))
      (w.valuation E y * w.valuation E (algebraMap K E a)) := by
    rw [hxy, Derivation.leibniz]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [smul_eq_mul, map_mul]
      exact mul_le_mul' le_rfl (hO y hy1)
    · rw [smul_eq_mul, map_mul]
      exact mul_le_mul' le_rfl (hDK a)
  refine hDx.trans (max_le ?_ ?_)
  · rw [hxy, map_mul, hvy, mul_left_comm, ← exp_add]
    refine mul_le_mul' le_rfl ?_
    rw [exp_le_exp, Nat.cast_add, habs]
    omega
  · rw [mul_comm, ← map_mul, ← hxy]
    refine le_mul_of_one_le_left' ?_
    rw [← exp_zero, exp_le_exp]
    positivity

/-- **A derivation which preserves `A` and its maximal ideal is logarithmic at each place.** -/
theorem valuation_derivation_le (hn : ∀ e : ℕ, e ≠ 0 → IsUnit (e : A)) (D : Derivation ℤ E E)
    (hDA : ∀ a : A, ∃ a' : A, D (algebraMap A E a) = algebraMap A E a' ∧
      (a ∈ IsLocalRing.maximalIdeal A → a' ∈ IsLocalRing.maximalIdeal A)) (x : E) :
    w.valuation E (D x) ≤ w.valuation E x := by
  -- `D` is logarithmic on `K`
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπ0 : algebraMap A E π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A K E]
    simpa using hπ.ne_zero
  have hDπ : w.valuation E (D (algebraMap A E π)) ≤ w.valuation E (algebraMap A E π) := by
    obtain ⟨a', ha', h⟩ := hDA π
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1
      (hπ.maximalIdeal_eq ▸ h ((IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit))
    rw [ha', map_mul, map_mul]
    exact (mul_le_mul' (valuation_algebraMap_le_one (K := K) w c) le_rfl).trans (one_mul _).le
  have hlog (x y : E) (hx : w.valuation E (D x) ≤ w.valuation E x)
      (hy : w.valuation E (D y) ≤ w.valuation E y) :
      w.valuation E (D (x * y)) ≤ w.valuation E (x * y) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul]; exact mul_le_mul' le_rfl hy
    · rw [map_mul, map_mul, mul_comm]; exact mul_le_mul' hx le_rfl
  have hunit (u : Aˣ) : w.valuation E (D (algebraMap A E u)) ≤ w.valuation E (algebraMap A E u) := by
    rw [valuation_unit (K := K) w u.isUnit]
    obtain ⟨a', ha', -⟩ := hDA u
    rw [ha']
    exact valuation_algebraMap_le_one (K := K) w a'
  have hA (a : A) : w.valuation E (D (algebraMap A E a)) ≤ w.valuation E (algebraMap A E a) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    rw [map_mul, map_pow]
    refine hlog _ _ (hunit u) ?_
    clear ha
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; exact hlog _ _ ih hDπ
  have hinv (x : E) (hx : w.valuation E (D x) ≤ w.valuation E x) :
      w.valuation E (D x⁻¹) ≤ w.valuation E x⁻¹ := by
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    have hv0 : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).2 h0
    rw [Derivation.leibniz_inv, smul_eq_mul, map_mul, Valuation.map_neg, map_pow, map_inv₀]
    calc _ ≤ (w.valuation E x)⁻¹ ^ 2 * w.valuation E x := mul_le_mul' le_rfl hx
      _ = (w.valuation E x)⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hv0, mul_one]
  have hK (a : K) : w.valuation E (D (algebraMap K E a)) ≤ w.valuation E (algebraMap K E a) := by
    obtain ⟨n, d, -, rfl⟩ := IsFractionRing.div_surjective (A := A) a
    rw [map_div₀, div_eq_mul_inv, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    exact hlog _ _ (hA n) (hinv _ (hA d))
  refine Valuation.map_derivation_le_of_tame hK (fun x hx ↦ exists_polynomial (A := A) w hn hx)
    (fun x hx ↦ exists_pow_eq (A := A) w hx) (fun e he ↦ ?_)
    (exists_bound (K := K) w D (fun a ↦ (hDA a).imp fun _ h ↦ h.1) hK) x
  have := valuation_unit (K := K) (E := E) w (hn e he)
  rwa [map_natCast] at this

/-- **A derivation which maps `A` into its maximal ideal** maps the integers of each place to
non-units. -/
theorem valuation_derivation_lt_one (hn : ∀ e : ℕ, e ≠ 0 → IsUnit (e : A))
    (D : Derivation ℤ E E)
    (hDA : ∀ a : A, ∃ a' ∈ IsLocalRing.maximalIdeal A, D (algebraMap A E a) = algebraMap A E a')
    (x : E) (hx : w.valuation E x ≤ 1) : w.valuation E (D x) < 1 := by
  have hD := valuation_derivation_le (K := K) w hn D fun a ↦ by
    obtain ⟨a', ha', h⟩ := hDA a
    exact ⟨a', h, fun _ ↦ ha'⟩
  refine Valuation.map_derivation_lt_one_of_tame (K := K) hD (fun a ha ↦ ?_)
    (fun x hx ↦ exists_polynomial (A := A) w hn hx) x hx
  obtain ⟨a, rfl⟩ := exists_algebraMap_eq (A := A) w ha
  obtain ⟨a', ha', h⟩ := hDA a
  rw [← IsScalarTower.algebraMap_apply, h]
  exact (valuation_algebraMap_lt_one_iff (K := K) w a').2 ha'

/-- **Traces of non-units**: if `z ∈ E` is a non-unit at each place over `A`, then its trace lies
in the maximal ideal of `A`. -/
theorem exists_trace_eq {z : E} (hz : ∀ w : HeightOneSpectrum B, w.valuation E z < 1) :
    ∃ a ∈ IsLocalRing.maximalIdeal A, Algebra.trace K E z = algebraMap A K a := by
  have hint : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A E
  have hfin : Module.Finite A B := IsIntegralClosure.finite A K E B
  have : Module.IsTorsionFree A E := Module.IsTorsionFree.trans_faithfulSMul A K E
  have : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A E
  obtain ⟨b, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E z fun w ↦ (hz w).le
  refine ⟨Algebra.intTrace A B b, ?_, (Algebra.algebraMap_intTrace (K := K) (L := E) b).symm⟩
  let P := IsLocalRing.maximalIdeal A
  let _ : Field (A ⧸ P) := Ideal.Quotient.field P
  have key := Algebra.trace_quotient_eq_of_isDedekindDomain B P b
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← key]
  -- `b` is nilpotent modulo `P B`
  have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.map (algebraMap A B) P) b) := by
    suffices h : b ∈ (Ideal.map (algebraMap A B) P).radical by
      obtain ⟨n, hn⟩ := h
      exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hQ, hQp⟩
    have hQ0 : Q ≠ ⊥ := by
      rintro rfl
      obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
      have : algebraMap A B π ∈ (⊥ : Ideal B) := hQ (Ideal.mem_map_of_mem _
        ((IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit))
      rw [Ideal.mem_bot] at this
      exact hπ.ne_zero (algebraMap_injective (K := K) (E := E) (this.trans (map_zero _).symm))
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := E) ⟨Q, hQp, hQ0⟩ b).1 (hz ⟨Q, hQp, hQ0⟩)
  have h2 : IsNilpotent (Algebra.lmul (A ⧸ P) (B ⧸ Ideal.map (algebraMap A B) P)
      (Ideal.Quotient.mk _ b)) := hnil.map _
  exact (LinearMap.isNilpotent_trace_of_isNilpotent h2).eq_zero

end

end LogPlace
