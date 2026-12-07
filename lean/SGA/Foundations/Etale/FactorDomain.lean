/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Unramified.Field

/-!
# Field factors of the generic fibre of a finite étale algebra

Let `D` be an integrally closed domain with fraction field `K` and `B` a finite étale
`D`-algebra. A field factor `F` of `K ⊗_D B`, i.e. a surjection `π : K ⊗_D B → F` of `K`-algebras
onto a field, is the fraction field of the image `B₁` of `B` in `F`, and `B₁` is a finite étale
`D`-algebra (`Algebra.Etale.finite_etale_isFractionRing_range_of_surjective`).

The proof: `K ⊗_D B` is finite étale over the field `K`, hence reduced artinian, hence
semisimple, so `ker π` is the annihilator of an idempotent `ε`
(`IsSemisimpleRing.exists_isIdempotentElem_mem_iff_mul_eq_zero`). The idempotent `ε` is integral
over `B`; since smooth base change commutes with integral closure
(`TensorProduct.toIntegralClosure_bijective_of_smooth`) and `D` is integrally closed in `K`, it
is `1 ⊗ e` for an idempotent `e` of `B` (`IsIntegrallyClosed.exists_tmul_one_eq_of_isIntegral`).
Then `B → B₁` is the localization of `B` at `e` (the factor `B ⧸ (1 - e)`), which is étale.

This is the commutative algebra behind SGA 1 XIII.5.2 in mixed characteristic.

## References

* [Stacks Project, Tag 03GE](https://stacks.math.columbia.edu/tag/03GE) (integral closure
  commutes with smooth base change)
-/

universe u

open scoped TensorProduct

namespace IsSemisimpleRing

/-- In a semisimple commutative ring every ideal is the annihilator of an idempotent. -/
theorem exists_isIdempotentElem_mem_iff_mul_eq_zero {R : Type*} [CommRing R]
    [IsSemisimpleRing R] (I : Ideal R) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x, x ∈ I ↔ e * x = 0 := by
  obtain ⟨f, hf, rfl⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  refine ⟨1 - f, hf.one_sub, fun x ↦ ?_⟩
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    rw [mul_comm a f, ← mul_assoc, sub_mul, one_mul, hf.eq, sub_self, zero_mul]
  · intro h
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact ⟨x, by rw [mul_comm]; exact h.symm⟩

end IsSemisimpleRing

namespace IsIntegrallyClosed

/-- Let `D` be an integrally closed domain with fraction field `K` and `B` a smooth `D`-algebra.
Every element of `B ⊗[D] K` that is integral over `B` is of the form `b ⊗ 1` with `b ∈ B`: this is
`TensorProduct.toIntegralClosure_bijective_of_smooth` together with `integralClosure D K = D`. -/
theorem exists_tmul_one_eq_of_isIntegral {D K B : Type*} [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [Field K] [Algebra D K] [IsFractionRing D K] [CommRing B] [Algebra D B]
    [Algebra.Smooth D B] {x : B ⊗[D] K} (hx : IsIntegral B x) :
    ∃ b : B, b ⊗ₜ[D] (1 : K) = x := by
  obtain ⟨y, hy⟩ :=
    (TensorProduct.toIntegralClosure_bijective_of_smooth (R := D) (S := B) (B := K)).2 ⟨x, hx⟩
  rw [show x = (TensorProduct.toIntegralClosure D B K y : B ⊗[D] K) by rw [hy]]
  clear hy hx x
  induction y with
  | zero => exact ⟨0, by simp⟩
  | add y z hy hz =>
    obtain ⟨b, hb⟩ := hy
    obtain ⟨c, hc⟩ := hz
    exact ⟨b + c, by rw [map_add, Subalgebra.coe_add, ← hb, ← hc, TensorProduct.add_tmul]⟩
  | tmul b k =>
    obtain ⟨d, hd⟩ := (IsIntegrallyClosed.isIntegral_iff (R := D) (K := K)).1 k.2
    refine ⟨d • b, ?_⟩
    simp [TensorProduct.toIntegralClosure, ← hd, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]

end IsIntegrallyClosed

namespace Algebra.Etale

/-- A field factor `F` of `K ⊗_D B`, where `B` is finite étale over an integrally closed domain
`D` with fraction field `K`, is the fraction field of the image `B₁` of `B` in `F`, and `B₁` is a
finite étale `D`-algebra: the image of `B` is the factor `B ⧸ (1 - e)` cut out by an idempotent
`e` of `B`. -/
theorem finite_etale_isFractionRing_range_of_surjective
    {D : Type u} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    {K : Type u} [Field K] [Algebra D K] [IsFractionRing D K]
    {B : Type u} [CommRing B] [Algebra D B] [Module.Finite D B] [Algebra.Etale D B]
    {F : Type u} [Field F] [Algebra K F] [Algebra D F] [IsScalarTower D K F]
    (π : K ⊗[D] B →ₐ[K] F) (hπ : Function.Surjective π) :
    Module.Finite D ((π.restrictScalars D).comp Algebra.TensorProduct.includeRight).range ∧
      Algebra.Etale D ((π.restrictScalars D).comp Algebra.TensorProduct.includeRight).range ∧
      IsFractionRing ((π.restrictScalars D).comp Algebra.TensorProduct.includeRight).range F := by
  set φ : B →ₐ[D] F := (π.restrictScalars D).comp Algebra.TensorProduct.includeRight
  -- The kernel of `π` is the annihilator of an idempotent `ε` of `K ⊗[D] B`.
  have : IsArtinianRing (K ⊗[D] B) := IsArtinianRing.of_finite K _
  have : IsReduced (K ⊗[D] B) := Algebra.FormallyUnramified.isReduced_of_field K _
  have : IsSemisimpleRing (K ⊗[D] B) := IsArtinianRing.isSemisimpleRing_of_isReduced _
  obtain ⟨ε, hε, hεker⟩ :=
    IsSemisimpleRing.exists_isIdempotentElem_mem_iff_mul_eq_zero (RingHom.ker π)
  -- The idempotent `ε` comes from an idempotent `e` of `B`.
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[D] K ⊗[D] B) :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective D K)
  obtain ⟨e, he⟩ : ∃ e : B, (1 : K) ⊗ₜ[D] e = ε := by
    have hε' : IsIdempotentElem (Algebra.TensorProduct.comm D K B ε) := hε.map _
    have hint : IsIntegral B (Algebra.TensorProduct.comm D K B ε) :=
      ⟨_, Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), by
        simp [Polynomial.eval₂_mul, mul_sub, hε'.eq]⟩
    obtain ⟨e, he⟩ := IsIntegrallyClosed.exists_tmul_one_eq_of_isIntegral (K := K) hint
    refine ⟨e, ?_⟩
    rw [← (Algebra.TensorProduct.comm D K B).symm_apply_apply ε, ← he]
    rfl
  have he_idem : IsIdempotentElem e := hinj <| by
    change (1 : K) ⊗ₜ[D] (e * e) = 1 ⊗ₜ[D] e
    rw [he, ← hε.eq, ← he, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hkey : ∀ x y, φ x = φ y ↔ e * x = e * y := by
    intro x y
    rw [← sub_eq_zero, ← map_sub, ← sub_eq_zero (a := e * x), ← mul_sub]
    change π (1 ⊗ₜ (x - y)) = 0 ↔ _
    rw [← RingHom.mem_ker, hεker, ← he, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      ← Algebra.TensorProduct.includeRight_apply, map_eq_zero_iff _ hinj]
  refine ⟨Module.Finite.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective,
    ?_, ?_⟩
  · -- `B₁` is the localization of `B` at `e`.
    let : Algebra B φ.range := (φ.rangeRestrict : B →+* φ.range).toAlgebra
    have : IsScalarTower D B φ.range :=
      IsScalarTower.of_algebraMap_eq fun d ↦ (φ.rangeRestrict.commutes d).symm
    have : IsLocalization.Away e φ.range :=
      IsLocalization.away_of_isIdempotentElem_of_mul he_idem
        (fun x y ↦ Subtype.ext_iff.trans (hkey x y)) φ.rangeRestrict_surjective
    have : Algebra.Etale B φ.range := Algebra.Etale.of_isLocalizationAway e
    exact Algebra.Etale.comp D B φ.range
  · -- Every element of `F` is `φ b / d` with `b ∈ B` and `0 ≠ d ∈ D`.
    have hD : ∀ d : D, d ≠ 0 → algebraMap D F d ≠ 0 := fun d hd ↦ by
      rw [IsScalarTower.algebraMap_apply D K F, map_ne_zero_iff _ (algebraMap K F).injective]
      exact (map_ne_zero_iff _ (IsFractionRing.injective D K)).2 hd
    have : FaithfulSMul φ.range F :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
    refine IsFractionRing.of_field φ.range F fun z ↦ ?_
    obtain ⟨t, rfl⟩ := hπ z
    obtain ⟨b, d, hd, h⟩ : ∃ (b : B) (d : D), d ≠ 0 ∧ π t * algebraMap D F d = φ b := by
      induction t with
      | zero => exact ⟨0, 1, one_ne_zero, by simp⟩
      | add t s ht hs =>
        obtain ⟨b, d, hd, h⟩ := ht
        obtain ⟨c, d', hd', h'⟩ := hs
        refine ⟨d' • b + d • c, d * d', mul_ne_zero hd hd', ?_⟩
        rw [map_add, map_add, map_smul, map_smul, ← h, ← h', Algebra.smul_def, Algebra.smul_def,
          map_mul]
        ring
      | tmul k b =>
        obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors D) k
        refine ⟨a • b, s, nonZeroDivisors.ne_zero s.2, ?_⟩
        rw [← (π.restrictScalars D).commutes, AlgHom.coe_restrictScalars', ← map_mul]
        change _ = π (1 ⊗ₜ (a • b))
        congr 1
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          IsScalarTower.algebraMap_apply D K K, Algebra.algebraMap_self, RingHom.id_apply, hs,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    refine ⟨⟨φ b, b, rfl⟩, algebraMap D φ.range d, ?_⟩
    change π t = φ b / algebraMap D F d
    rw [eq_div_iff (hD d hd), h]

end Algebra.Etale
