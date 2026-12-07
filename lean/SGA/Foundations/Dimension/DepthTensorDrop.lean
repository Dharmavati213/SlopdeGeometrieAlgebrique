/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.RingTheory.Depth.Nakayama
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionTwist

/-!
# Depth goes down by one modulo a nonzerodivisor, in tensor form

Let `R` be a noetherian local ring with maximal ideal `𝔪`.

* `IsLocalRing.exists_smul_eq_zero_of_not_one_le_depth`: a finite module of depth `0` has a nonzero
  element killed by `𝔪`.
* `Module.isSMulRegular_of_injective_rTensor`, `Module.depth_tensorProduct_cokernel_add_one`: let
  `g : A → B` be a map of free modules of rank one, `r ∈ R` its matrix and `C = coker g`. If
  `g ⊗ T` is injective, `r` is `T`-regular; and if `r ∈ 𝔪` is `T`-regular, then
  `depth (C ⊗ T) + 1 = depth T`.
-/

open IsLocalRing TensorProduct

open scoped Pointwise

namespace IsLocalRing

/-- A finite module of depth `0` over a noetherian local ring has a nonzero element killed by the
maximal ideal. -/
theorem exists_smul_eq_zero_of_not_one_le_depth {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : ¬ 1 ≤ Module.depth R (maximalIdeal R) M) :
    ∃ y : M, y ≠ 0 ∧ ∀ r ∈ maximalIdeal R, r • y = 0 := by
  rw [Module.one_le_depth_iff_exists_isSMulRegular] at h
  push Not at h
  have hsub : (maximalIdeal R : Set R) ⊆ ⋃ p ∈ associatedPrimes R M, p := by
    rw [biUnion_associatedPrimes_eq_compl_regular R M]
    exact fun r hr ↦ h r hr
  obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite R M)
    (f := id) ⊥ ⊥ fun p hp _ _ ↦ hp.isPrime).mp hsub
  obtain ⟨hpp, y, hy⟩ := isAssociatedPrime_iff.mp hp
  refine ⟨y, ?_, fun r hr ↦ ?_⟩
  · rintro rfl
    refine hpp.ne_top (hy.trans ?_)
    simp [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton]
  · have hrp : r ∈ p := hle hr
    rw [hy, Submodule.mem_colon_singleton] at hrp
    simpa using hrp

end IsLocalRing

namespace Module

variable {R A B C T : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup T] [Module R T]

/-- Let `g : A → B` be a map of free modules of rank one with matrix `r`. If `g ⊗ T` is injective,
`r` is a nonzerodivisor on `T`. -/
theorem isSMulRegular_of_injective_rTensor (a : R ≃ₗ[R] A) (b : R ≃ₗ[R] B) (g : A →ₗ[R] B) (r : R)
    (hr : g (a 1) = b r) (h : Function.Injective (g.rTensor T)) : IsSMulRegular T r := by
  intro t t' htt
  have key (t : T) : g.rTensor T (a 1 ⊗ₜ t) = b 1 ⊗ₜ (r • t) := by
    rw [LinearMap.rTensor_tmul, hr, ← TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one]
  have h1 : (a 1 ⊗ₜ t : A ⊗[R] T) = a 1 ⊗ₜ t' := h (by rw [key, key]; exact congrArg _ htt)
  have h2 := congrArg ((TensorProduct.lid R T).toLinearMap ∘ₗ a.symm.toLinearMap.rTensor T) h1
  simpa using h2

/-- Let `g : A → B` be a map of free modules of rank one with matrix `r ∈ I`, `r` regular on `T`,
and `C = coker g`. Then `depth (C ⊗ T) + 1 = depth T`. -/
theorem depth_tensorProduct_cokernel_add_one [IsNoetherianRing R] [Module.Finite R T] (I : Ideal R)
    (a : R ≃ₗ[R] A) (b : R ≃ₗ[R] B) (g : A →ₗ[R] B) (π : B →ₗ[R] C)
    (hπ : Function.Surjective π) (hgπ : Function.Exact g π) (r : R) (hr : g (a 1) = b r)
    (hrI : r ∈ I) (hreg : IsSMulRegular T r) :
    Module.depth R I (C ⊗[R] T) + 1 = Module.depth R I T := by
  let e : T ≃ₗ[R] B ⊗[R] T := (TensorProduct.lid R T).symm.trans (b.rTensor T)
  have he (t : T) : e t = b 1 ⊗ₜ t := by simp [e]
  let φ : T →ₗ[R] C ⊗[R] T := (π.rTensor T) ∘ₗ e.toLinearMap
  have hφ : Function.Surjective φ := (LinearMap.rTensor_surjective T hπ).comp e.surjective
  have hker : LinearMap.ker φ = r • (⊤ : Submodule R T) := by
    ext t
    have hex := rTensor_exact T hgπ hπ (e t)
    rw [LinearMap.mem_ker, show φ t = π.rTensor T (e t) from rfl, hex]
    have key (t : T) : g.rTensor T (a 1 ⊗ₜ t) = e (r • t) := by
      rw [LinearMap.rTensor_tmul, hr, he, ← TensorProduct.smul_tmul, ← map_smul, smul_eq_mul,
        mul_one]
    let e' : T ≃ₗ[R] A ⊗[R] T := (TensorProduct.lid R T).symm.trans (a.rTensor T)
    have he' (t : T) : e' t = a 1 ⊗ₜ t := by simp [e']
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨t', rfl⟩ := e'.surjective z
      rw [he', key] at hz
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨t', trivial, e.injective hz⟩
    · intro ht
      obtain ⟨t', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ht
      exact ⟨a 1 ⊗ₜ t', key t'⟩
  have e2 : QuotSMulTop r T ≃ₗ[R] C ⊗[R] T :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)
  rw [← Module.depth_eq_depth_of_linearEquiv I e2]
  exact (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append I T).1 r hrI hreg

end Module
