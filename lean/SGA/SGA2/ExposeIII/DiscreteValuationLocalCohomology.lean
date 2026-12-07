/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.AffineLocalCohomologySheaf
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import StacksFrontier.Algebra.Homology.RightDerivedDelta

/-!
# SGA 2, end of III.3: local cohomology of a discrete valuation ring

Let `A` be a discrete valuation ring with maximal ideal `𝔪` and fraction field `K`.

* `nonempty_localCohomologyOneIso`: `H¹_𝔪(A) ≅ K/A`;
* `not_finite_localCohomologyOne`: this module is not of finite type.

Proof: `0 → A → K → K/A → 0` is exact, `K` is injective and has no torsion, and all of `K/A` is torsion.
-/

noncomputable section

universe u

open CategoryTheory Limits IsLocalRing SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeIII

set_option backward.isDefEq.respectTransparency false

variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]

/-- The fraction field of a principal ideal domain is an injective module. -/
theorem injective_fractionField : Injective (ModuleCat.of A K) := by
  have hB : Module.Baer A K := by
    intro I g
    obtain ⟨r, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
    by_cases hr : r = 0
    · refine ⟨0, fun x hx => ?_⟩
      have hx0 : x = 0 := by
        rw [hr, Ideal.submodule_span_eq, Ideal.span_singleton_eq_bot.mpr rfl] at hx
        simpa using hx
      subst hx0
      exact (map_zero _).trans (map_zero g).symm
    · let m : Ideal.span {r} := ⟨r, Ideal.mem_span_singleton_self r⟩
      have hrK : algebraMap A K r ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hr
      refine ⟨LinearMap.toSpanSingleton A K ((algebraMap A K r)⁻¹ * g m), fun x hx => ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      have hx' : (⟨a * r, hx⟩ : Ideal.span {r}) = a • m := rfl
      rw [hx', map_smul, LinearMap.toSpanSingleton_apply, Algebra.smul_def, Algebra.smul_def,
        map_mul]
      field_simp
  have : Module.Injective A K := hB.injective
  exact Module.injective_object_of_injective_module A K

/-- The submodule `A` of `K`. -/
abbrev baseSubmodule : Submodule A K := LinearMap.range (Algebra.linearMap A K)

/-- The exact sequence `0 → A → K → K/A → 0`. -/
def fractionSequence : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (X₁ := ModuleCat.of A A) (X₂ := ModuleCat.of A K)
    (X₃ := ModuleCat.of A (K ⧸ baseSubmodule A K))
    (ModuleCat.ofHom (Algebra.linearMap A K)) (ModuleCat.ofHom (baseSubmodule A K).mkQ) (by
      ext
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩)

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem fractionSequence_shortExact : (fractionSequence A K).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero (baseSubmodule A K)).mp hx
    exact ⟨a, ha⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr (IsFractionRing.injective A K)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)

/-- Every element of `K` is sent into `A` by a power of `𝔪`. -/
theorem exists_pow_smul_mem (x : K) :
    ∃ n : ℕ, ∀ a ∈ maximalIdeal A ^ n, a • x ∈ baseSubmodule A K := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
  refine ⟨n, fun c hc => ?_⟩
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hc
  obtain ⟨d, rfl⟩ := hc
  refine ⟨d * ↑u⁻¹ * a, ?_⟩
  have hbK : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb0
  change algebraMap A K (d * ↑u⁻¹ * a) = (d * ϖ ^ n) • (algebraMap A K a / algebraMap A K b)
  rw [Algebra.smul_def, ← mul_div_assoc, eq_div_iff hbK, ← map_mul, ← map_mul]
  congr 1
  rw [hu]
  have hu' : (↑u⁻¹ : A) * ↑u = 1 := Units.inv_mul u
  linear_combination (d * a * ϖ ^ n) * hu'

/-- `Γ_𝔪(K/A) = K/A`. -/
theorem powerTorsion_fractionQuotient :
    ExposeII.powerTorsion (maximalIdeal A) (K ⧸ baseSubmodule A K) = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨n, hn⟩ := exists_pow_smul_mem A K x
  exact (ExposeII.mem_powerTorsion_iff _ _ _).mpr
    ⟨n, fun a ha => (Submodule.Quotient.mk_eq_zero _).mpr (hn a ha)⟩

/-- `Γ_𝔪(K) = 0`. -/
theorem subsingleton_powerTorsion_fractionField :
    Subsingleton (ExposeII.powerTorsion (maximalIdeal A) K) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : ExposeII.powerTorsion (maximalIdeal A) K, z = 0 := by
    rintro ⟨z, hz⟩
    obtain ⟨n, hn⟩ := (ExposeII.mem_powerTorsion_iff _ _ _).mp hz
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
    have h : (ϖ ^ n) • z = 0 := hn _ (Ideal.pow_mem_pow (hϖ.maximalIdeal_eq ▸
      Ideal.mem_span_singleton_self ϖ) n)
    rw [Algebra.smul_def] at h
    refine Subtype.ext ((mul_eq_zero.mp h).resolve_left ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (pow_ne_zero n hϖ.ne_zero)
  rw [key x, key y]

/-- `K/A` is not of finite type. -/
theorem not_finite_fractionQuotient : ¬ Module.Finite A (K ⧸ baseSubmodule A K) := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose x hx using fun y : K ⧸ baseSubmodule A K => Submodule.mkQ_surjective (baseSubmodule A K) y
  choose k hk using fun y : K ⧸ baseSubmodule A K => exists_pow_smul_mem A K (x y)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  let N := s.sup k
  have hϖN : ϖ ^ N ∈ maximalIdeal A ^ N :=
    Ideal.pow_mem_pow (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ) N
  -- `ϖ ^ N` kills `K/A`
  have hkill : ∀ y : K ⧸ baseSubmodule A K, (ϖ ^ N) • y = 0 := by
    intro y
    have hy : y ∈ Submodule.span A (s : Set (K ⧸ baseSubmodule A K)) := hs ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rw [← hx z]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (hk z _ (Ideal.pow_le_pow_right (Finset.le_sup hz) hϖN))
    | zero => exact smul_zero _
    | add z w _ _ hz hw => rw [smul_add, hz, hw, add_zero]
    | smul a z _ hz => rw [smul_comm, hz, smul_zero]
  have hϖK : algebraMap A K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hϖ.ne_zero
  have h := hkill ((baseSubmodule A K).mkQ ((algebraMap A K ϖ)⁻¹ ^ (N + 1)))
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero (baseSubmodule A K)).mp h
  have ha' : algebraMap A K a = (algebraMap A K ϖ)⁻¹ := by
    refine (show algebraMap A K a = (ϖ ^ N) • (algebraMap A K ϖ)⁻¹ ^ (N + 1) from ha).trans ?_
    rw [Algebra.smul_def, map_pow, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hϖK, one_pow,
      one_mul]
  refine hϖ.not_isUnit (IsUnit.of_mul_eq_one a ?_)
  apply IsFractionRing.injective A K
  rw [map_mul, ha', mul_inv_cancel₀ hϖK, map_one]

/-- `Γ_I` is left exact, over a noetherian ring. -/
private theorem preservesFiniteLimits_powerTorsion {R : CommRingCat.{u}} [IsNoetherianRing R]
    (I : Ideal R) : PreservesFiniteLimits (ExposeII.powerTorsionFunctor I) := by
  have h1 : PreservesFiniteLimits (AlgebraicGeometry.tilde.functor R ⋙
      schemeGammaZFunctor (ExposeII.affineSupportClosed I)) :=
    comp_preservesFiniteLimits _ _
  let e : AlgebraicGeometry.tilde.functor R ⋙ schemeGammaZFunctor (ExposeII.affineSupportClosed I) ≅
      ExposeII.powerTorsionFunctor I ⋙ AlgebraicGeometry.tilde.functor R :=
    (affineSupportedModuleSheafFunctorIsoTorsion I (IsNoetherian.noetherian I)).symm
  have h2 : PreservesFiniteLimits (ExposeII.powerTorsionFunctor I ⋙
      AlgebraicGeometry.tilde.functor R) := preservesFiniteLimits_of_natIso e
  exact preservesFiniteLimits_of_reflects_of_preserves (ExposeII.powerTorsionFunctor I)
    (AlgebraicGeometry.tilde.functor R)

/-- End of III.3: `H¹_𝔪(A) ≅ K/A`, for a discrete valuation ring `A` with maximal ideal `𝔪` and fraction
field `K`. Here `H¹_𝔪` is the first derived functor of `Γ_𝔪`. -/
theorem nonempty_localCohomologyOneIso :
    Nonempty ((torsionCohomology (R := CommRingCat.of A) (maximalIdeal A) 1).obj (ModuleCat.of A A) ≅
      ModuleCat.of A (K ⧸ baseSubmodule A K)) := by
  let T : ModuleCat.{u} A ⥤ ModuleCat.{u} A :=
    ExposeII.powerTorsionFunctor (R := CommRingCat.of A) (maximalIdeal A)
  have hTa : T.Additive :=
    { map_add := fun {_ _ f g} => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext rfl) }
  have hNoeth : IsNoetherianRing (CommRingCat.of A) := inferInstanceAs (IsNoetherianRing A)
  have hT : PreservesFiniteLimits T :=
    preservesFiniteLimits_powerTorsion (R := CommRingCat.of A) (maximalIdeal A)
  obtain ⟨δ, -, hex⟩ := Stacks.Cohomology.RightDerivedDelta.exists_delta_exact_composableArrows₅
    (fractionSequence_shortExact A K) T
  have hE := hex 0
  have hK := injective_fractionField A K
  -- `R⁰T(K) = 0`
  have h₀ : IsZero ((T.rightDerived 0).obj (fractionSequence A K).X₂) := by
    refine IsZero.of_iso ?_ (T.rightDerivedZeroIsoSelf.app (ModuleCat.of A K))
    have := subsingleton_powerTorsion_fractionField A K
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of A (ExposeII.powerTorsion (maximalIdeal A) K))
  -- `R¹T(K) = 0`
  have h₁ : IsZero ((T.rightDerived 1).obj (fractionSequence A K).X₂) :=
    T.isZero_rightDerived_obj_injective_succ 0 (ModuleCat.of A K)
  have hmono : Mono (δ 0) := (hE.exact 1).mono_g (h₀.eq_of_src _ _)
  have hepi : Epi (δ 0) := (hE.exact 2).epi_f (h₁.eq_of_tgt _ _)
  have hiso : IsIso (δ 0) := isIso_of_mono_of_epi _
  let e : ModuleCat.of A (ExposeII.powerTorsion (maximalIdeal A) (K ⧸ baseSubmodule A K)) ≅
      ModuleCat.of A (K ⧸ baseSubmodule A K) :=
    (LinearEquiv.ofTop _ (powerTorsion_fractionQuotient A K)).toModuleIso
  exact ⟨(asIso (δ 0)).symm ≪≫
    T.rightDerivedZeroIsoSelf.app (ModuleCat.of A (K ⧸ baseSubmodule A K)) ≪≫ e⟩

/-- End of III.3: if `A` is a discrete valuation ring, `H¹_𝔪(A)` is not of finite type. -/
theorem not_finite_localCohomologyOne :
    ¬ Module.Finite A ((torsionCohomology (R := CommRingCat.of A) (maximalIdeal A) 1).obj
      (ModuleCat.of A A)) := by
  intro h
  obtain ⟨e⟩ := nonempty_localCohomologyOneIso A (FractionRing A)
  exact not_finite_fractionQuotient A (FractionRing A) (Module.Finite.equiv e.toLinearEquiv)

end SGA.SGA2.ExposeIII
