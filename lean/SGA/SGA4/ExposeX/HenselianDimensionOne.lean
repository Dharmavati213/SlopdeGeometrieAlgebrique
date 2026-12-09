/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.HenselianFractionField
import SGA.SGA4.ExposeX.FiniteExtensionDimension
import SGA.Foundations.CommAlg.KrullAkizuki
import StacksFrontier.RingTheory.Henselian.IntegralDomain

/-!
# SGA 4 X 2.3, the equality, when `cd_ℓ k` is finite

Let `A` be a noetherian henselian local ring of dimension at most one, with residue field `k`, and
`ℓ` a prime invertible in `A`. For a prime `P ≠ 𝔪` of `A`, `cd_ℓ κ(P) ≤ cd_ℓ k + 1` is
`etaleCohomologicalDimensionAt_residueField_le`. Here: if `cd_ℓ k` is finite, then
`cd_ℓ κ(P) = cd_ℓ k + 1` (`SGA.SGA4.ExposeX.etaleCohomologicalDimensionAt_residueField_eq`).

Proof, as in SGA: let `R` be the integral closure of `A ⧸ P` in `K = κ(P)`. It is noetherian of
dimension one (Krull–Akizuki, `KrullAkizuki.isNoetherianRing`), local and henselian (an integral
domain over a henselian local ring, Stacks 092X), and normal, so a discrete valuation ring. Its
residue field `k'` is finite over `k` (Krull–Akizuki again: `R / aR` has finite length for
`0 ≠ a ∈ 𝔪`). So `cd_ℓ K = cd_ℓ k' + 1` (X 2.2 (i),
`etaleCohomologicalDimensionAt_fractionField_eq`) and `cd_ℓ k' = cd_ℓ k` (X 2.1 for a finite
extension, `etaleCohomologicalDimensionAt_spec_eq_of_finiteDimensional`).

SGA states the equality when `ℓ ≠ 2` or `k` is not orderable; that condition is what makes
`cd_ℓ k' = cd_ℓ k` when `cd_ℓ k` may be infinite. Here `cd_ℓ k` is finite, and no condition on `ℓ`
or `k` is needed.
-/

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing

namespace SGA.SGA4.ExposeX

variable (A : Type u) [CommRing A] [HenselianLocalRing A] [IsNoetherianRing A]

/-- SGA 4 X 2.3, the equality, for one prime. Let `A` be a noetherian henselian local ring of
dimension at most one, with residue field `k`, `ℓ` a prime invertible in `A`, and `P ≠ 𝔪` a prime of
`A`. If `cd_ℓ k` is finite, then `cd_ℓ κ(P) = cd_ℓ k + 1`.

How this differs from SGA: SGA asks `ℓ ≠ 2` or `k` not orderable, and allows `cd_ℓ k = ∞`; here
`cd_ℓ k` is finite, and there is no condition on `ℓ` or `k`. SGA states it for the ring of rational
functions `R(A)`, the product of the `κ(P)` over the minimal primes `P` of the reduced ring. -/
theorem etaleCohomologicalDimensionAt_residueField_eq {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓA : IsUnit (ℓ : A)) (P : Ideal A) [P.IsPrime] (hP : P ≠ maximalIdeal A)
    (hdim : ringKrullDim A ≤ 1)
    (hk : etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) ≠ ⊤) :
    etaleCohomologicalDimensionAt ℓ (Spec (.of P.ResidueField)) =
      etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) + 1 := by
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 hk
  -- `B = A ⧸ P`: a noetherian domain of dimension `≤ 1`, not a field
  let B := A ⧸ P
  have : Ring.KrullDimLE 1 B :=
    Ring.krullDimLE_iff.2 ((ringKrullDim_quotient_le P).trans hdim)
  have hPmax : ¬ P.IsMaximal := fun h ↦ hP (IsLocalRing.eq_maximalIdeal h)
  have hBfield : ¬ IsField B := fun h ↦
    hPmax ((Ideal.Quotient.maximal_ideal_iff_isField_quotient P).2 h)
  let K := P.ResidueField
  -- `R`: the integral closure of `B` in `K`
  let R := integralClosure B K
  have hR : Function.Injective (algebraMap R K) := Subtype.val_injective
  have : IsNoetherianRing R := KrullAkizuki.isNoetherianRing B hR
  have hRdim : Ring.KrullDimLE 1 R := KrullAkizuki.krullDimLE_one B hR
  have : IsFractionRing R K := integralClosure.isFractionRing_of_finite_extension K K
  have : IsIntegrallyClosed R := integralClosure.isIntegrallyClosedOfFiniteExtension K (L := K)
  have : Algebra.IsIntegral A R := Algebra.IsIntegral.trans B
  -- `R` is henselian local, and `A → R` is local (Stacks 092X)
  obtain ⟨hhens, hlocal, -⟩ := RingHom.exists_henselianLocalRing_of_isIntegral_of_isDomain
    (algebraMap A R) (algebraMap_isIntegral_iff.2 inferInstance)
  -- `R` is a discrete valuation ring
  have hBR : Function.Injective (algebraMap B R) := by
    have h := IsFractionRing.injective B K
    rw [IsScalarTower.algebraMap_eq B R K, RingHom.coe_comp] at h
    exact h.of_comp
  have hRfield : ¬ IsField R := fun h ↦ hBfield (isField_of_isIntegral_of_isField hBR h)
  have : Ring.DimensionLEOne R :=
    ⟨fun hP0 hPp ↦ Ring.krullDimLE_one_iff_of_noZeroDivisors.1 hRdim _ hP0 hPp⟩
  have : IsDedekindDomain R :=
    (isDedekindDomain_iff R K).2 ⟨inferInstance, inferInstance, inferInstance,
      fun hx ↦ (isIntegrallyClosed_iff K).1 inferInstance hx⟩
  have hdvr : IsDiscreteValuationRing R :=
    ((IsDiscreteValuationRing.TFAE R hRfield).out 1 3 :
      IsDiscreteValuationRing R ↔ IsDedekindDomain R).2 inferInstance
  -- the residue field of `R` is finite over `k`
  have hfin : Module.Finite (ResidueField A) (ResidueField R) := by
    obtain ⟨a, ha𝔪, haP⟩ : ∃ a ∈ maximalIdeal A, a ∉ P := by
      by_contra! h
      exact hP (le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) h)
    have hb : Ideal.Quotient.mk P a ≠ 0 := fun h ↦ haP (Ideal.Quotient.eq_zero_iff_mem.1 h)
    have hlen := KrullAkizuki.isFiniteLength_quotient_span_algebraMap (K := K) hR hb
    rw [isFiniteLength_iff_isNoetherian_isArtinian] at hlen
    have hle : Ideal.span {algebraMap B R (Ideal.Quotient.mk P a)} ≤ maximalIdeal R := by
      rw [Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply A B R]
      exact map_nonunit (algebraMap A R) a ha𝔪
    let f : (R ⧸ Ideal.span {algebraMap B R (Ideal.Quotient.mk P a)}) →ₗ[B] ResidueField R :=
      (Ideal.Quotient.factorₐ B hle).toLinearMap
    have hf : Function.Surjective f := Ideal.Quotient.factor_surjective hle
    have : Module.Finite B (ResidueField R) :=
      Module.Finite.of_surjective (hM := @Module.IsNoetherian.finite B _ _ _ _ hlen.1) f hf
    have : Module.Finite A (ResidueField R) := Module.Finite.trans B (ResidueField R)
    exact Module.Finite.of_restrictScalars_finite A (ResidueField A) (ResidueField R)
  have hcR : etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField R))) = c :=
    etaleCohomologicalDimensionAt_spec_eq_of_finiteDimensional (ResidueField A) (ResidueField R)
      hc.symm
  have hℓR : IsUnit (ℓ : R) := by simpa using hℓA.map (algebraMap A R)
  rw [etaleCohomologicalDimensionAt_fractionField_eq R K hℓ hℓR
    (by rw [hcR]; exact ENat.natCast_ne_top c), hcR, hc]

end SGA.SGA4.ExposeX
