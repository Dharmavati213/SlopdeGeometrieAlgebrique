/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import SGA.Foundations.CommAlg.Discriminant
import SGA.Foundations.CommAlg.Normal

/-!
# The trace form of a normal algebra that is étale in codimension one

Let `B` be a noetherian normal domain and `E` a finite normal domain over `B`, with separable fraction fields. Suppose that `E` is
étale over `B` at all prime ideals of height one of `B`. Then the trace form of `E` is perfect: the map `y ↦ Tr(y ·)` from
`E` to its dual is a bijection (`Algebra.bijective_intTrace_of_etale_codimOne`). The algebra `E` need not be flat over `B`.

"Étale at `P`" means here: there is an `f` outside `P` such that `E[1/f]` is étale over `B`.
-/

open Module

namespace Algebra

section Free

variable {R S K L : Type*} [CommRing R] [CommRing S] [IsDomain R] [Algebra R S] [Module.Free R S] [Module.Finite R S]
  [FormallyEtale R S] [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]

/-- Let `S` be a finite free étale algebra over a domain `R`. If `ℓ` is in the fraction field of `S` and the trace of `ℓ x` is in `R`
for all `x` in `S`, then `ℓ` is in `S`. -/
theorem exists_eq_of_forall_trace_mem [IsLocalization (algebraMapSubmonoid S (nonZeroDivisors R)) L] (ℓ : L)
    (h : ∀ x : S, ∃ r : R, algebraMap R K r = trace K L (ℓ * algebraMap S L x)) : ∃ s : S, algebraMap S L s = ℓ := by
  classical
  let b := Module.Free.chooseBasis R S
  have hb : IsUnit (discr R b) := isUnit_discr_of_formallyEtale b
  obtain ⟨⟨s, ⟨_, r, hr, rfl⟩⟩, hs⟩ := IsLocalization.surj (algebraMapSubmonoid S (nonZeroDivisors R)) ℓ
  replace hs : ℓ * algebraMap S L (algebraMap R S r) = algebraMap S L s := hs
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  choose t ht using fun i => h (b i)
  have hL : algebraMap S L (algebraMap R S r) = algebraMap K L (algebraMap R K r) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have htr : ∀ i, trace R S (s * b i) = r * t i := by
    intro i
    refine IsFractionRing.injective R K ?_
    have e1 := trace_localization R (nonZeroDivisors R) (Rₘ := K) (Sₘ := L) (s * b i)
    rw [← e1, map_mul (algebraMap S L), ← hs, map_mul (algebraMap R K), ht]
    have e2 : ℓ * algebraMap S L (algebraMap R S r) * algebraMap S L (b i) =
        algebraMap R K r • (ℓ * algebraMap S L (b i)) := by
      rw [Algebra.smul_def, ← hL]
      ring
    rw [e2, map_smul, smul_eq_mul]
  refine ⟨∑ i, t i • traceDualOfIsUnitDiscr b i, ?_⟩
  have hs' : s = algebraMap R S r * ∑ i, t i • traceDualOfIsUnitDiscr b i := by
    conv_lhs => rw [eq_sum_trace_mul_smul_traceDualOfIsUnitDiscr hb s]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [htr, mul_smul, Algebra.smul_def]
  have hne : algebraMap S L (algebraMap R S r) ≠ 0 := by
    rw [hL]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hr0)
  refine mul_left_cancel₀ hne ?_
  rw [← map_mul, ← hs', mul_comm]
  exact hs.symm

end Free

section

variable {B E : Type*} [CommRing B] [CommRing E] [Algebra B E]

/-- If `E[1/f]` is étale over `B`, with `f` outside `P`, then the localization of `E` at `P` is étale over that of `B`. -/
theorem formallyEtale_localization_of_away (P : Ideal B) [P.IsPrime] (f : B) (hf : f ∉ P)
    [FormallyEtale B (Localization.Away (algebraMap B E f))] :
    FormallyEtale (Localization.AtPrime P) (Localization (algebraMapSubmonoid E P.primeCompl)) := by
  let M := algebraMapSubmonoid E P.primeCompl
  let EP := Localization M
  have hle : Submonoid.powers (algebraMap B E f) ≤ M := by
    rintro _ ⟨n, rfl⟩
    exact ⟨f ^ n, P.primeCompl.pow_mem hf n, by simp⟩
  let φ : Localization.Away (algebraMap B E f) →+* EP :=
    IsLocalization.lift (M := Submonoid.powers (algebraMap B E f)) (g := algebraMap E EP) fun y =>
      IsLocalization.map_units EP (⟨y.1, hle y.2⟩ : M)
  let : Algebra (Localization.Away (algebraMap B E f)) EP := φ.toAlgebra
  have : IsScalarTower E (Localization.Away (algebraMap B E f)) EP :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  have : IsScalarTower B (Localization.Away (algebraMap B E f)) EP := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [IsScalarTower.algebraMap_apply B E (Localization.Away (algebraMap B E f)),
      ← IsScalarTower.algebraMap_apply E (Localization.Away (algebraMap B E f)) EP, ← IsScalarTower.algebraMap_apply B E EP]
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.Away (algebraMap B E f)) EP
    (Submonoid.powers (algebraMap B E f)) M hle
  have : FormallyEtale (Localization.Away (algebraMap B E f)) EP :=
    FormallyEtale.of_isLocalization (M.map (algebraMap E (Localization.Away (algebraMap B E f))))
  have : FormallyEtale B EP := FormallyEtale.comp B (Localization.Away (algebraMap B E f)) EP
  exact FormallyEtale.localization_base P.primeCompl

variable [IsDomain B] [IsDomain E] [IsNoetherianRing B] [Module.Finite B E] [Module.IsTorsionFree B E]
  {K L : Type*} [Field K] [Field L] [Algebra B K] [IsFractionRing B K] [Algebra E L] [IsFractionRing E L]
  [Algebra K L] [Algebra B L] [IsScalarTower B K L] [IsScalarTower B E L]

omit [IsNoetherianRing B] in
/-- The same at a prime ideal `P` whose local ring is a discrete valuation ring: some multiple `g ℓ`, with `g` outside `P`, is in
`E`. -/
theorem exists_mul_eq_of_forall_trace_mem (P : Ideal B) [P.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime P)] (f : B)
    (hf : f ∉ P) [FormallyEtale B (Localization.Away (algebraMap B E f))] (ℓ : L)
    (h : ∀ x : E, ∃ r : B, algebraMap B K r = trace K L (ℓ * algebraMap E L x)) :
    ∃ g ∉ P, ∃ e : E, algebraMap E L e = algebraMap B L g * ℓ := by
  let M := P.primeCompl
  let BP := Localization.AtPrime P
  let N := algebraMapSubmonoid E M
  let EP := Localization N
  have hinjBE : Function.Injective (algebraMap B E) := FaithfulSMul.algebraMap_injective B E
  have hM : M ≤ nonZeroDivisors B := P.primeCompl_le_nonZeroDivisors
  have hN : N ≤ nonZeroDivisors E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact (map_ne_zero_iff _ hinjBE).2 (nonZeroDivisors.ne_zero (hM hx))
  -- The maps to the fraction fields.
  let : Algebra BP K := (IsLocalization.lift (M := M) (S := BP) (g := algebraMap B K) fun y =>
    IsLocalization.map_units K (⟨y.1, hM y.2⟩ : nonZeroDivisors B)).toAlgebra
  have : IsScalarTower B BP K := IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  let : Algebra EP L := (IsLocalization.lift (M := N) (S := EP) (g := algebraMap E L) fun y =>
    IsLocalization.map_units L (⟨y.1, hN y.2⟩ : nonZeroDivisors E)).toAlgebra
  have : IsScalarTower E EP L := IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  let : Algebra BP L := ((algebraMap K L).comp (algebraMap BP K)).toAlgebra
  have : IsScalarTower BP K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B EP L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply B E EP, ← IsScalarTower.algebraMap_apply E EP L,
      ← IsScalarTower.algebraMap_apply B E L]
  have : IsScalarTower B BP L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply BP K L, ← IsScalarTower.algebraMap_apply B BP K,
      ← IsScalarTower.algebraMap_apply B K L]
  have : IsScalarTower BP EP L := by
    refine IsScalarTower.of_algebraMap_eq' (IsLocalization.ringHom_ext M (RingHom.ext fun x => ?_))
    change algebraMap BP L (algebraMap B BP x) = algebraMap EP L (algebraMap BP EP (algebraMap B BP x))
    rw [← IsScalarTower.algebraMap_apply B BP L, ← IsScalarTower.algebraMap_apply B BP EP,
      ← IsScalarTower.algebraMap_apply B EP L]
  have hdom : IsDomain EP := IsLocalization.isDomain_localization hN
  have : IsFractionRing BP K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M BP K
  have : IsFractionRing EP L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization N EP L
  have : Module.Finite BP EP := Module.Finite.of_isLocalization B E M
  have hinj : Function.Injective (algebraMap BP EP) := by
    have h1 : Function.Injective (algebraMap BP L) := by
      rw [IsScalarTower.algebraMap_eq BP K L]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective BP K)
    rw [IsScalarTower.algebraMap_eq BP EP L, RingHom.coe_comp] at h1
    exact h1.of_comp
  have : FaithfulSMul BP EP := (faithfulSMul_iff_algebraMap_injective BP EP).2 hinj
  have : Module.IsTorsionFree BP EP := inferInstance
  have : Module.Free BP EP := inferInstance
  have : FormallyEtale BP EP := formallyEtale_localization_of_away P f hf
  have : Algebra.IsAlgebraic BP EP := inferInstance
  have : IsLocalization (algebraMapSubmonoid EP (nonZeroDivisors BP)) L := inferInstance
  -- Apply the free case.
  obtain ⟨s, hs⟩ := exists_eq_of_forall_trace_mem (R := BP) (S := EP) (K := K) (L := L) ℓ (by
    intro x
    obtain ⟨⟨e, ⟨_, g, hg, rfl⟩⟩, he⟩ := IsLocalization.surj N x
    obtain ⟨r, hr⟩ := h e
    have hgu : algebraMap B K g ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B K)).2 (nonZeroDivisors.ne_zero (hM hg))
    refine ⟨IsLocalization.mk' BP r (⟨g, hg⟩ : M), ?_⟩
    have e1 : algebraMap EP L x * algebraMap K L (algebraMap B K g) = algebraMap E L e := by
      have := congrArg (algebraMap EP L) he
      rw [map_mul, ← IsScalarTower.algebraMap_apply E EP L, ← IsScalarTower.algebraMap_apply E EP L,
        ← IsScalarTower.algebraMap_apply B E L] at this
      rw [← IsScalarTower.algebraMap_apply B K L]
      exact this
    have e2 : trace K L (ℓ * algebraMap E L e) = algebraMap B K g * trace K L (ℓ * algebraMap EP L x) := by
      rw [← e1, ← smul_eq_mul (algebraMap B K g), ← map_smul, Algebra.smul_def]
      congr 1
      ring
    refine mul_left_cancel₀ hgu ?_
    have e3 := congrArg (algebraMap BP K) (IsLocalization.mk'_spec' BP r (⟨g, hg⟩ : M))
    rw [map_mul, ← IsScalarTower.algebraMap_apply B BP K, ← IsScalarTower.algebraMap_apply B BP K] at e3
    rw [← e2, ← hr]
    exact e3)
  obtain ⟨⟨e, ⟨_, g, hg, rfl⟩⟩, he⟩ := IsLocalization.surj N s
  refine ⟨g, hg, e, ?_⟩
  have := congrArg (algebraMap EP L) he
  rw [map_mul, ← IsScalarTower.algebraMap_apply E EP L, ← IsScalarTower.algebraMap_apply E EP L,
    ← IsScalarTower.algebraMap_apply B E L, hs] at this
  rw [← this, mul_comm]

/-- An element of the fraction field of a noetherian normal domain `B` that is in the local rings at all primes of height one
is in `B`. -/
theorem exists_eq_of_forall_height_one [IsIntegrallyClosed B] (c : K)
    (h : ∀ (P : Ideal B) [P.IsPrime], P.height = 1 → IsDiscreteValuationRing (Localization.AtPrime P) →
      ∃ s ∉ P, ∃ r : B, algebraMap B K r = algebraMap B K s * c) :
    ∃ r : B, algebraMap B K r = c := by
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := B) c
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv
  have hvK : algebraMap B K v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B K)).2 hv0
  have hu : u ∈ Ideal.span {v} := by
    refine mem_span_singleton_of_forall_associatedPrimes fun P hP => ?_
    have := hP.isPrime
    obtain ⟨s, hs, r, hr⟩ := h P (IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes hv0 hP)
      (IsIntegrallyClosed.isDiscreteValuationRing_localization hv0 P hP)
    refine ⟨s, hs, Ideal.mem_span_singleton.2 ⟨r, IsFractionRing.injective B K ?_⟩⟩
    rw [map_mul, map_mul, hr]
    field_simp
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 hu
  exact ⟨w, by rw [map_mul, mul_div_cancel_left₀ _ hvK]⟩

variable [IsIntegrallyClosed B] [IsIntegrallyClosed E]

variable (K) in
include K in
omit [Module.IsTorsionFree B E] in
/-- An element of the fraction field of `E` that is in `E` near all primes of height one of `B` is in `E`. -/
theorem exists_eq_of_forall_height_one_finite (ℓ : L)
    (h : ∀ (P : Ideal B) [P.IsPrime], P.height = 1 → IsDiscreteValuationRing (Localization.AtPrime P) →
      ∃ g ∉ P, ∃ e : E, algebraMap E L e = algebraMap B L g * ℓ) :
    ∃ e : E, algebraMap E L e = ℓ := by
  have hinjKL : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have hintE : ∀ e : E, IsIntegral B (algebraMap E L e) := fun e =>
    (Algebra.IsIntegral.isIntegral (R := B) e).map (IsScalarTower.toAlgHom B E L)
  have hBL : Function.Injective (algebraMap B L) := by
    rw [IsScalarTower.algebraMap_eq B K L]
    exact hinjKL.comp (IsFractionRing.injective B K)
  -- `ℓ` is algebraic over `K`
  have hint : IsIntegral B ℓ := by
    by_cases hK : IsIntegral K ℓ
    · -- the coefficients of the minimal polynomial are in `B`
      have hco : ∀ i, ∃ r : B, algebraMap B K r = (minpoly K ℓ).coeff i := by
        intro i
        refine exists_eq_of_forall_height_one _ fun P hP hP1 hdvr => ?_
        obtain ⟨g, hg, e, he⟩ := h P hP1 hdvr
        let M := P.primeCompl
        let BP := Localization.AtPrime P
        have hM : M ≤ nonZeroDivisors B := P.primeCompl_le_nonZeroDivisors
        let : Algebra BP K := (IsLocalization.lift (M := M) (S := BP) (g := algebraMap B K) fun y =>
          IsLocalization.map_units K (⟨y.1, hM y.2⟩ : nonZeroDivisors B)).toAlgebra
        have : IsScalarTower B BP K := IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
        let : Algebra BP L := ((algebraMap K L).comp (algebraMap BP K)).toAlgebra
        have : IsScalarTower BP K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
        have : IsScalarTower B BP L := IsScalarTower.of_algebraMap_eq fun x => by
          rw [IsScalarTower.algebraMap_apply BP K L, ← IsScalarTower.algebraMap_apply B BP K,
            ← IsScalarTower.algebraMap_apply B K L]
        have : IsFractionRing BP K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M BP K
        have : IsIntegrallyClosed BP := isIntegrallyClosed_of_isLocalization BP M hM
        have hℓ : IsIntegral BP ℓ := by
          have h1 : IsIntegral BP (algebraMap E L e) := (hintE e).tower_top
          have h2 : ℓ = algebraMap BP L (IsLocalization.mk' BP 1 (⟨g, hg⟩ : M)) * algebraMap E L e := by
            rw [he, ← mul_assoc, IsScalarTower.algebraMap_apply B BP L, ← map_mul, mul_comm (IsLocalization.mk' BP 1 _),
              IsLocalization.mk'_spec' BP 1 (⟨g, hg⟩ : M)]
            simp
          rw [h2]
          exact (isIntegral_algebraMap).mul h1
        rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hℓ, Polynomial.coeff_map]
        obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj M ((minpoly BP ℓ).coeff i)
        refine ⟨s, s.2, r, ?_⟩
        have := congrArg (algebraMap BP K) hrs
        rw [map_mul, ← IsScalarTower.algebraMap_apply B BP K, ← IsScalarTower.algebraMap_apply B BP K] at this
        rw [← this, mul_comm]
      choose r hr using hco
      have hlift : minpoly K ℓ ∈ Polynomial.lifts (algebraMap B K) :=
        (Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨r i, hr i⟩
      obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (minpoly.monic hK)
      refine ⟨q, hqm, ?_⟩
      have h1 : Polynomial.aeval ℓ (minpoly K ℓ) = 0 := minpoly.aeval K ℓ
      rw [← hq, Polynomial.aeval_map_algebraMap] at h1
      exact h1
    · -- this case does not occur
      exfalso
      refine hK ?_
      obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors E) ℓ
      have hy : algebraMap E L y ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective E L)).2 (nonZeroDivisors.ne_zero y.2)
      have h1 : ℓ = algebraMap E L x * (algebraMap E L y)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hy]
        exact hxy
      rw [h1]
      exact ((hintE x).tower_top).mul ((hintE y).tower_top (A := K)).inv
  obtain ⟨e, he⟩ := (IsIntegrallyClosed.isIntegral_iff (R := E) (K := L)).1 hint.tower_top
  exact ⟨e, he⟩

variable (K L) in
/-- Let `B` be a noetherian normal domain, and `E` a finite normal domain over `B` with separable fraction fields, étale over `B` at
all primes of height one of `B`. Then the trace form of `E` is perfect: `y ↦ Tr(y ·)` is a bijection from `E` to its dual. -/
theorem bijective_intTrace_of_etale_codimOne [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (h : ∀ P : Ideal B, P.IsPrime → P.height = 1 → ∃ f ∉ P, FormallyEtale B (Localization.Away (algebraMap B E f))) :
    Function.Bijective fun y : E => (intTrace B E).comp (LinearMap.mulLeft B y) := by
  have htr : ∀ x : E, algebraMap B K (intTrace B E x) = trace K L (algebraMap E L x) := algebraMap_intTrace
  have : FaithfulSMul B E := inferInstance
  have : Algebra.IsAlgebraic B E := inferInstance
  have hloc : IsLocalization (algebraMapSubmonoid E (nonZeroDivisors B)) L := inferInstance
  constructor
  · -- injective: the trace form of `L/K` is nondegenerate
    intro y z hyz
    have h1 : ∀ x : L, trace K L ((algebraMap E L y - algebraMap E L z) * x) = 0 := by
      intro x
      obtain ⟨⟨e, ⟨_, r, hr, rfl⟩⟩, he⟩ := IsLocalization.surj (algebraMapSubmonoid E (nonZeroDivisors B)) x
      replace he : x * algebraMap E L (algebraMap B E r) = algebraMap E L e := he
      have hrK : algebraMap B K r ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective B K)).2 (nonZeroDivisors.ne_zero hr)
      refine (mul_eq_zero.1 (?_ : algebraMap B K r * _ = 0)).resolve_left hrK
      rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply B K L,
        IsScalarTower.algebraMap_apply B E L]
      have h2 : algebraMap E L (algebraMap B E r) * ((algebraMap E L y - algebraMap E L z) * x) =
          algebraMap E L (y * e) - algebraMap E L (z * e) := by
        rw [map_mul, map_mul, ← he]
        ring
      rw [h2, map_sub, ← htr, ← htr, sub_eq_zero]
      exact congrArg (algebraMap B K) (LinearMap.congr_fun hyz e)
    have h3 := (traceForm_nondegenerate K L).1 (algebraMap E L y - algebraMap E L z) fun x => h1 x
    exact IsFractionRing.injective E L (sub_eq_zero.1 h3)
  · intro φ
    classical
    -- an element `ℓ` of `L` with `Tr(ℓ x) = φ x`
    obtain ⟨ι, b, hb⟩ := FiniteDimensional.exists_is_basis_integral B K L
    have hbE : ∀ i, ∃ e : E, algebraMap E L e = b i := fun i =>
      (IsIntegrallyClosed.isIntegral_iff (R := E) (K := L)).1 (hb i).tower_top
    choose e he using hbE
    let b' := (traceForm K L).dualBasis (traceForm_nondegenerate K L) b
    let ℓ : L := ∑ i, algebraMap B K (φ (e i)) • b' i
    have hℓb : ∀ i, trace K L (ℓ * b i) = algebraMap B K (φ (e i)) := by
      intro i
      have h1 : ∀ j, trace K L (b' j * b i) = if j = i then 1 else 0 := fun j => by
        have := LinearMap.BilinForm.apply_dualBasis_left (B := traceForm K L) (traceForm_nondegenerate K L) b j i
        rw [traceForm_apply] at this
        rw [this]
        simp only [eq_comm]
      simp only [ℓ, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, h1, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hℓ : ∀ x : E, algebraMap B K (φ x) = trace K L (ℓ * algebraMap E L x) := by
      intro x
      -- a common denominator of the coordinates of `x`
      obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors B)
        (Finset.univ.image fun i => b.repr (algebraMap E L x) i)
      have hd' : ∀ i, ∃ c : B, algebraMap B K c = algebraMap B K d * b.repr (algebraMap E L x) i := fun i => by
        obtain ⟨c, hc⟩ := hd _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        exact ⟨c, by rw [hc, Algebra.smul_def]⟩
      choose c hc using hd'
      have hdK : algebraMap B K d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective B K)).2 (nonZeroDivisors.ne_zero d.2)
      have hx : algebraMap B K d • algebraMap E L x = ∑ i, algebraMap B K (c i) • b i := by
        conv_lhs => rw [← b.sum_repr (algebraMap E L x), Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hc, mul_smul]
      have hxE : (d : B) • x = ∑ i, c i • e i := by
        refine IsFractionRing.injective E L ?_
        rw [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply B E L,
          IsScalarTower.algebraMap_apply B K L, ← Algebra.smul_def, hx]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def (c i), map_mul, ← IsScalarTower.algebraMap_apply B E L, he, Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply B K L]
      refine mul_left_cancel₀ hdK ?_
      rw [← map_mul, ← smul_eq_mul (d : B), ← map_smul, hxE, map_sum, map_sum, ← smul_eq_mul (algebraMap B K d),
        ← map_smul, ← mul_smul_comm, hx, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, map_mul, mul_smul_comm, map_smul, hℓb, smul_eq_mul]
    obtain ⟨y, hy⟩ := exists_eq_of_forall_height_one_finite (B := B) (E := E) K ℓ fun P hP hP1 hdvr => by
      obtain ⟨f, hf, hfe⟩ := h P hP hP1
      exact exists_mul_eq_of_forall_trace_mem (K := K) P f hf ℓ fun x => ⟨φ x, hℓ x⟩
    refine ⟨y, LinearMap.ext fun x => IsFractionRing.injective B K ?_⟩
    change algebraMap B K (intTrace B E (y * x)) = algebraMap B K (φ x)
    rw [htr, map_mul, hy, hℓ]

end

end Algebra
