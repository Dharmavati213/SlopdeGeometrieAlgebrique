/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.RingTheory.WeaklyEtale.Descent
import StacksFrontier.RingTheory.WeaklyEtale.Flat

/-!
# Weakly étale local algebras over a discrete valuation ring

* `Algebra.WeaklyEtale.ideal_eq_bot_of_flat`: let `D` be local and weakly étale over `C`. An ideal
  `J ≠ D` with `D/J` flat over `C` is zero.
* `Algebra.WeaklyEtale.map_maximalIdeal`: a weakly étale local homomorphism of local rings `C → D` has
  `𝔪_C D = 𝔪_D`.
* `Algebra.WeaklyEtale.exists_isDiscreteValuationRing`: if moreover `C` is a discrete valuation ring,
  then so is `D`, with the same uniformizer. `D` is not assumed noetherian.
* `Algebra.WeaklyEtale.exists_isDiscreteValuationRing_of_comap`: the same for `D` weakly étale over a
  ring `P`, when `𝔪_D` lies over a principal prime `(x)` with `P_(x)` a discrete valuation ring.
* `Algebra.WeaklyEtale.comap_eq_of_minimal`: a prime of `D`, minimal over `x ∈ C`, lies over `(x)` if
  `(x)` is prime.
-/

universe u v

open IsLocalRing
open scoped TensorProduct

namespace Algebra.WeaklyEtale

/-- Let `D` be a local ring which is weakly étale over `C`. An ideal `J ≠ D` such that `D/J` is flat
over `C` is zero. -/
theorem ideal_eq_bot_of_flat {C D : Type*} [CommRing C] [CommRing D] [IsLocalRing D] [Algebra C D]
    [Algebra.WeaklyEtale C D] (J : Ideal D) (hJ : J ≠ ⊤) [Module.Flat C (D ⧸ J)] : J = ⊥ := by
  have : Nontrivial (D ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : IsLocalRing (D ⧸ J) := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap D (D ⧸ J)) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : Module.Flat D (D ⧸ J) :=
    flat_of_flat_of_mul_flat C D (Algebra.WeaklyEtale.flat_lmul' C D) (D ⧸ J) inferInstance
  have : Module.FaithfullyFlat D (D ⧸ J) := .of_flat_of_isLocalHom
  have hinj : Function.Injective (algebraMap D (D ⧸ J)) := FaithfulSMul.algebraMap_injective _ _
  rw [← Ideal.mk_ker (I := J)]
  exact (RingHom.injective_iff_ker_eq_bot _).mp hinj

/-- A weakly étale local homomorphism of local rings `C → D` has `𝔪_C D = 𝔪_D`. -/
theorem map_maximalIdeal {C D : Type*} [CommRing C] [IsLocalRing C] [CommRing D] [IsLocalRing D]
    [Algebra C D] [IsLocalHom (algebraMap C D)] [Algebra.WeaklyEtale C D] :
    (maximalIdeal C).map (algebraMap C D) = maximalIdeal D := by
  let k := ResidueField C
  let I := (maximalIdeal C).map (algebraMap C D)
  let E := k ⊗[C] D
  let π : D →ₐ[C] E := Algebra.TensorProduct.includeRight
  have hπ : Function.Surjective π := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul a d =>
      obtain ⟨c, rfl⟩ := residue_surjective a
      refine ⟨c • d, ?_⟩
      change (1 : k) ⊗ₜ[C] (c • d) = _
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
  have hker : RingHom.ker π ≤ I := by
    let f : k →ₐ[C] D ⧸ I := Ideal.Quotient.liftₐ (maximalIdeal C) (Algebra.ofId C (D ⧸ I)) fun c hc ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hc)
    let l : E →ₐ[C] D ⧸ I := Algebra.TensorProduct.lift f (Ideal.Quotient.mkₐ C I)
      fun _ _ ↦ .all _ _
    intro d hd
    have h₁ : l (π d) = Ideal.Quotient.mk I d := by
      change Algebra.TensorProduct.lift f (Ideal.Quotient.mkₐ C I) _ ((1 : k) ⊗ₜ[C] d) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    have hd' : π d = 0 := hd
    rw [hd', map_zero] at h₁
    exact Ideal.Quotient.eq_zero_iff_mem.mp h₁.symm
  have hlC : IsLocalHom (algebraMap C D) := inferInstance
  have hle : I ≤ maximalIdeal D := ((local_hom_TFAE (algebraMap C D)).out 1 3).mp hlC
  have hnt : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h₁ : (1 : D) ∈ RingHom.ker π := Subsingleton.elim (α := E) _ _
    exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal D).ne_top (hle (hker h₁))
  have : IsLocalRing E := .of_surjective' π.toRingHom hπ
  have : Algebra.WeaklyEtale k E := inferInstance
  have : Module.Flat k (E ⧸ maximalIdeal E) :=
    have : Module.Free k (E ⧸ maximalIdeal E) := Module.Free.of_divisionRing _ _
    Module.Flat.of_free
  have hbot : maximalIdeal E = ⊥ :=
    ideal_eq_bot_of_flat (C := k) (maximalIdeal E) (maximalIdeal.isMaximal E).ne_top
  have hloc : IsLocalHom π.toRingHom := .of_surjective π.toRingHom hπ
  have hcomap : (maximalIdeal E).comap π.toRingHom = maximalIdeal D :=
    ((local_hom_TFAE π.toRingHom).out 1 5).mp hloc
  refine le_antisymm hle ?_
  rw [← hcomap, hbot]
  exact hker

/-- A local ring `D` which is weakly étale over a discrete valuation ring `C`, with `C → D` local, is
a discrete valuation ring with the same uniformizer. -/
theorem exists_isDiscreteValuationRing {C D : Type*} [CommRing C] [IsDomain C]
    [IsDiscreteValuationRing C] [CommRing D] [IsLocalRing D] [Algebra C D]
    [IsLocalHom (algebraMap C D)] [Algebra.WeaklyEtale C D] :
    ∃ _ : IsDomain D, IsDiscreteValuationRing D ∧
      (maximalIdeal C).map (algebraMap C D) = maximalIdeal D := by
  have hm := map_maximalIdeal (C := C) (D := D)
  have hff : Module.FaithfullyFlat C D := .of_flat_of_isLocalHom
  have hinj : Function.Injective (algebraMap C D) := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible C
  let ϖ : D := algebraMap C D π
  have hϖm : maximalIdeal D = Ideal.span {ϖ} := by
    rw [← hm, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have hreg (x : D) (h : ϖ * x = 0) : x = 0 := by
    have h₁ : IsSMulRegular D π := Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hπ.ne_zero)
    refine h₁ ?_
    change π • x = π • 0
    rw [smul_zero, Algebra.smul_def]
    exact h
  -- torsion-free quotients are flat
  have hflat (J : Ideal D) (hJ : ∀ x, ϖ * x ∈ J → x ∈ J) : Module.Flat C (D ⧸ J) := by
    have : Module.IsTorsionFree C (D ⧸ J) := by
      refine Module.IsTorsionFree.of_smul_eq_zero fun c z hz ↦ ?_
      by_contra hcon
      push Not at hcon
      obtain ⟨hc, hz0⟩ := hcon
      obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hπ
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine hz0 (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
      have h₁ : algebraMap C D (v * π ^ n) * x ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← hz, Algebra.smul_def, map_mul]
        rfl
      rw [map_mul, map_pow, mul_assoc] at h₁
      have h₂ : ϖ ^ n * x ∈ J :=
        (Ideal.unit_mul_mem_iff_mem J (v.isUnit.map (algebraMap C D))).mp h₁
      clear h₁ hc hz
      induction n with
      | zero => simpa using h₂
      | succ n ih =>
        rw [pow_succ', mul_assoc] at h₂
        exact ih (hJ _ h₂)
    infer_instance
  -- `⋂ (ϖⁿ) = 0`
  have hinf : ∀ x : D, (∀ n : ℕ, x ∈ Ideal.span {ϖ ^ n}) → x = 0 := by
    let N : Ideal D := ⨅ n : ℕ, Ideal.span {ϖ ^ n}
    have hN (x : D) : x ∈ N ↔ ∀ n : ℕ, x ∈ Ideal.span {ϖ ^ n} := Submodule.mem_iInf _
    have hNtop : N ≠ ⊤ := by
      refine ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top ((iInf_le _ 1).trans ?_)
      rw [hϖm, pow_one]
    have : Module.Flat C (D ⧸ N) := hflat N fun x hx ↦ by
      rw [hN] at hx ⊢
      intro n
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hx (n + 1))
      refine Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩
      have : ϖ * (y * ϖ ^ n - x) = 0 := by
        rw [mul_sub, ← hy]
        ring
      exact sub_eq_zero.mp (hreg _ this)
    have hbot := ideal_eq_bot_of_flat (C := C) N hNtop
    intro x hx
    rwa [← hN, hbot, Ideal.mem_bot] at hx
  -- every nonzero element is a unit times a power of `ϖ`
  have hunit (x : D) (hx : x ≠ 0) : ∃ (n : ℕ) (v : Dˣ), x = v * ϖ ^ n := by
    classical
    have hex : ∃ n : ℕ, x ∉ Ideal.span {ϖ ^ n} := by
      by_contra h
      push Not at h
      exact hx (hinf x h)
    obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
      have := Nat.find_spec hex
      rw [h0, pow_zero, Ideal.span_singleton_one] at this
      exact this trivial
    have h₁ : x ∈ Ideal.span {ϖ ^ n} := not_not.mp (Nat.find_min hex (by omega))
    have h₂ : x ∉ Ideal.span {ϖ ^ (n + 1)} := hn ▸ Nat.find_spec hex
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h₁
    have hyu : IsUnit y := by
      by_contra hcon
      have hy' : y ∈ maximalIdeal D := hcon
      rw [hϖm] at hy'
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hy'
      exact h₂ (Ideal.mem_span_singleton'.mpr ⟨z, by rw [← hy, pow_succ']; ring⟩)
    exact ⟨n, hyu.unit, hy.symm⟩
  have hpow (n : ℕ) (x : D) (h : ϖ ^ n * x = 0) : x = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ', mul_assoc] at h
      exact ih (hreg _ h)
  have hdom : IsDomain D := by
    have : NoZeroDivisors D := ⟨fun {x y} hxy ↦ by
      by_contra hcon
      push Not at hcon
      obtain ⟨n, v, hv⟩ := hunit x hcon.1
      refine hcon.2 (hpow n y ?_)
      rw [hv, mul_assoc] at hxy
      exact (Units.mul_right_eq_zero v).mp hxy⟩
    exact NoZeroDivisors.to_isDomain D
  refine ⟨hdom, ?_, hm⟩
  have hϖ0 : ϖ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hπ.ne_zero
  have hprime : Prime ϖ := by
    rw [← Ideal.span_singleton_prime hϖ0, ← hϖm]
    exact (maximalIdeal.isMaximal D).isPrime
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨ϖ, hprime.irreducible, fun {x} hx ↦ ?_⟩
  obtain ⟨n, v, hv⟩ := hunit x hx
  exact ⟨n, v, by rw [hv, mul_comm]⟩

/-- Let `(x)` be a prime of `P` such that `P_(x)` is a discrete valuation ring, and `D` a local ring
weakly étale over `P`, with `𝔪_D` over `(x)`. Then `D` is a discrete valuation ring with uniformizer
`x`. -/
theorem exists_isDiscreteValuationRing_of_comap {P : Type u} {D : Type v} [CommRing P] [IsDomain P]
    {x : P} [(Ideal.span {x}).IsPrime] [IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {x}))]
    [CommRing D] [IsLocalRing D] [Algebra P D] [Algebra.WeaklyEtale P D]
    (h : (maximalIdeal D).comap (algebraMap P D) = Ideal.span {x}) :
    ∃ _ : IsDomain D, IsDiscreteValuationRing D ∧ maximalIdeal D = Ideal.span {algebraMap P D x} := by
  let C := Localization.AtPrime (Ideal.span {x})
  have hu (y : (Ideal.span {x}).primeCompl) : IsUnit (algebraMap P D y) := by
    by_contra hy
    have h₁ : (y : P) ∈ (maximalIdeal D).comap (algebraMap P D) := hy
    rw [h] at h₁
    exact y.2 h₁
  let l : C →+* D := IsLocalization.lift (M := (Ideal.span {x}).primeCompl) hu
  let _ : Algebra C D := l.toAlgebra
  have hl (z : P) : algebraMap C D (algebraMap P C z) = algebraMap P D z := IsLocalization.lift_eq _ _
  have hst : IsScalarTower P C D := .of_algebraMap_eq fun z ↦ (hl z).symm
  have hloc : IsLocalHom (algebraMap C D) := by
    refine ⟨fun z hz ↦ ?_⟩
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (Ideal.span {x}).primeCompl z
    rw [IsLocalization.AtPrime.isUnit_mk'_iff C (Ideal.span {x})]
    intro ha
    have h₁ : algebraMap C D (IsLocalization.mk' C a b) * algebraMap P D b = algebraMap P D a := by
      rw [← hl, ← hl, ← map_mul, IsLocalization.mk'_spec]
    have h₂ : IsUnit (algebraMap P D a) := h₁ ▸ hz.mul (hu b)
    rw [← h] at ha
    exact ha h₂
  have hPC : Algebra.WeaklyEtale P C :=
    (weaklyEtale_of_isLocalization_etale_filteredColimit.{u, u, u} P).1 C (Ideal.span {x}).primeCompl
  have hCD : Algebra.WeaklyEtale C D := weaklyEtale_of_comp P C D hPC inferInstance
  obtain ⟨h₁, h₂, h₃⟩ := exists_isDiscreteValuationRing (C := C) (D := D)
  refine ⟨h₁, h₂, ?_⟩
  rw [← h₃, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton,
    Ideal.map_span, Set.image_singleton, hl]

/-- Let `D` be flat over `C` and `x ∈ C` with `(x)` prime. A prime of `D` which is minimal over the
image of `x` lies over `(x)`. -/
theorem comap_eq_of_minimal {C D : Type*} [CommRing C] [CommRing D] [Algebra C D] [Module.Flat C D]
    {x : C} [(Ideal.span {x}).IsPrime] (y : Ideal D) [y.IsPrime] (hx : algebraMap C D x ∈ y)
    (hmin : ∀ z : Ideal D, z.IsPrime → algebraMap C D x ∈ z → z ≤ y → z = y) :
    y.comap (algebraMap C D) = Ideal.span {x} := by
  have hle : Ideal.span {x} ≤ y.comap (algebraMap C D) :=
    (Ideal.span_singleton_le_iff_mem _).mpr hx
  have hgd : Algebra.HasGoingDown C D := inferInstance
  have hlo : y.LiesOver (y.comap (algebraMap C D)) := ⟨rfl⟩
  obtain ⟨z, hzy, hz, hzx⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {x})
    (q := y.comap (algebraMap C D)) y hle
  have hzx' : algebraMap C D x ∈ z := by
    have : x ∈ z.under C := by
      rw [← Ideal.over_def z (Ideal.span {x})]
      exact Ideal.mem_span_singleton_self x
    exact this
  rw [← hmin z hz hzx' hzy]
  exact (Ideal.over_def z (Ideal.span {x})).symm

end Algebra.WeaklyEtale
