/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.RingHom.Flat

/-!
# Flat base change and colon ideals

A prerequisite of `PicardLifting.lean` (SGA 1 III.7.1): for a flat `R`-algebra `B`, an ideal `J`
of `R` and `a : R`, an element `x` of `B` with `a x ∈ J B` lies in `(J : a) B`. This is the
flatness argument behind SGA's remark that for `X` flat over `S` one has
`𝓘ⁿ⁺¹ 𝒪_X / 𝓘ⁿ⁺² 𝒪_X = 𝒪_{X₀} ⊗ gr^{n+1}_𝓘(𝒪_S)`.
-/

open TensorProduct

namespace SGA.SGA1.ExposeIII

/-- Flat base change commutes with colon ideals `(J : a)`: if `B` is a flat `R`-algebra and
`a • x ∈ J B`, then `x ∈ (J : a) B`. -/
theorem mem_map_colon_of_smul_mem_map {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Flat R B] (J : Ideal R) (a : R) {x : B} (hx : a • x ∈ J.map (algebraMap R B)) :
    x ∈ (Submodule.colon J {a}).map (algebraMap R B) := by
  set K : Ideal R := Submodule.colon J {a}
  have hmem : ∀ (I : Ideal R) (y : B), y ∈ I.map (algebraMap R B) ↔ y ∈ (I • ⊤ : Submodule R B) :=
    fun I y ↦ by rw [Ideal.smul_top_eq_map]; rfl
  -- multiplication by `a` is an injective map `R ⧸ K → R ⧸ J`
  have hK : K ≤ Submodule.comap (LinearMap.mulRight R a) J := fun r hr ↦ by
    simpa [K, Submodule.mem_colon_singleton] using hr
  let ψ : R ⧸ K →ₗ[R] R ⧸ J := Submodule.mapQ K J (LinearMap.mulRight R a) hK
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨r, hr, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    simpa [K, Submodule.mem_colon_singleton] using hr
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := B) ψ hψ
  -- `x ⊗ 1` is killed by `B ⊗ ψ`
  have h0 : (a • x) ⊗ₜ[R] (1 : R ⧸ J) = 0 := by
    have := (tensorQuotEquivQuotSMul B J).symm.map_zero
    rwa [← (Submodule.Quotient.mk_eq_zero _).mpr ((hmem J _).mp hx),
      tensorQuotEquivQuotSMul_symm_mk] at this
  have h1 : ψ.lTensor B (x ⊗ₜ[R] (1 : R ⧸ K)) = 0 := by
    have : ψ (1 : R ⧸ K) = a • (1 : R ⧸ J) := by
      have h := Submodule.mapQ_apply K J (LinearMap.mulRight R a) (h := hK) (1 : R)
      rw [LinearMap.mulRight_apply, one_mul] at h
      refine h.trans ?_
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [LinearMap.lTensor_tmul, this, ← TensorProduct.smul_tmul]
    exact h0
  have h2 : x ⊗ₜ[R] (1 : R ⧸ K) = 0 := hinj (h1.trans (map_zero _).symm)
  have h3 : (Submodule.Quotient.mk x : B ⧸ (K • ⊤ : Submodule R B)) = 0 := by
    have := congrArg (tensorQuotEquivQuotSMul B K) h2
    rw [map_zero] at this
    rw [← this]
    simpa using (tensorQuotEquivQuotSMul_tmul_mk (M := B) K x 1).symm
  exact (hmem K x).mpr ((Submodule.Quotient.mk_eq_zero _).mp h3)

/-- If `φ : R →+* B` is flat and the ideal `K` contains the colon ideal `(J : a)`, then
`φ a * x ∈ J B` implies `x ∈ K B`. -/
theorem mem_map_of_mul_mem_map_of_flat {R B : Type*} [CommRing R] [CommRing B]
    {φ : R →+* B} (hφ : φ.Flat) (J K : Ideal R) (a : R) (hK : ∀ r, r * a ∈ J → r ∈ K) {x : B}
    (hx : φ a * x ∈ J.map φ) : x ∈ K.map φ := by
  algebraize [φ]
  have := mem_map_colon_of_smul_mem_map (B := B) J a (x := x)
    (by rwa [Algebra.smul_def])
  exact Ideal.map_mono (fun r hr ↦ hK r (by simpa [Submodule.mem_colon_singleton] using hr)) this

end SGA.SGA1.ExposeIII
