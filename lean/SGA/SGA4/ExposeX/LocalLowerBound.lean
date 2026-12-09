/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.StrictLocalizationDimension
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.NormalLocalExactSequence
import StacksFrontier.RingTheory.Henselian.HenselizationMinimalPrimes
import StacksFrontier.RingTheory.Henselian.PermanenceOfProperties.NormalityAndDimension

/-!
# SGA 4 X 2.5 for a noetherian local ring: `cd_ℓ R(A) ≥ dim A`

Let `A` be a noetherian local ring and `ℓ` a prime invertible in `A`. Then some minimal prime `P`
of `A` has `cd_ℓ κ(P) ≥ dim A`, so `cd_ℓ R(A) ≥ dim A`
(`SGA.SGA4.ExposeX.le_etaleCohomologicalDimensionAt_rationalFunctionRing_of_isLocalRing`).

This is SGA's argument for 2.5: pass to the strict henselization. Take `P` minimal with
`dim A/P = dim A`, and `Bˢʰ` a strict henselization of `B = A/P`. It is noetherian (Stacks 06LJ) of
the same dimension (06LK), so by the strictly local case
(`exists_mem_minimalPrimes_le_etaleCohomologicalDimensionAt`) a minimal prime `P'` of `Bˢʰ` has
`cd_ℓ κ(P') ≥ dim A`. Since `Bˢʰ` is flat over `B`, `B` injects into `Bˢʰ/P'`, and `Bˢʰ` is algebraic
over `B` (it is ind-étale), so `κ(P')` is algebraic over `Frac B = κ(P)` and `cd_ℓ κ(P') ≤ cd_ℓ κ(P)`.

SGA states 2.4 with `cd_ℓ k + dim A` and the hypothesis "`ℓ ≠ 2` or no residue field orderable";
this is the case `cd_ℓ k` replaced by `0`, which needs neither.
-/

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing

namespace SGA.SGA4.ExposeX

/-- **SGA 4 X 2.5 for a noetherian local ring, at a minimal prime.** Let `A` be a noetherian local
ring and `ℓ` a prime invertible in `A`. Some minimal prime `P` of `A` has `cd_ℓ κ(P) ≥ dim A`. -/
theorem exists_mem_minimalPrimes_le_etaleCohomologicalDimensionAt_of_isLocalRing (A : Type u)
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓA : IsUnit (ℓ : A)) :
    ∃ (P : Ideal A) (_ : P.IsPrime), P ∈ minimalPrimes A ∧ ringKrullDim A ≤
      (etaleCohomologicalDimensionAt ℓ (Spec (.of P.ResidueField)) : WithBot ℕ∞) := by
  obtain ⟨P, hPmin, hdimP⟩ := SGA.SGA2.ExposeIII.exists_minimalPrime_ringKrullDim_eq (R := A)
  have : P.IsPrime := hPmin.1.1
  refine ⟨P, this, hPmin, ?_⟩
  -- `B = A ⧸ P` and a strict henselization `Bsh`
  let B := A ⧸ P
  have : IsLocalRing B := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hℓB : IsUnit (ℓ : B) := by simpa using hℓA.map (Ideal.Quotient.mk P)
  let κ := SeparableClosure (ResidueField B)
  let T := IsLocalRing.henselizationTower B κ
  let Bsh := T.strictHenselization
  have : IsNoetherianRing Bsh := IsLocalRing.isNoetherianRing_of_isHenselization (A := B) κ
  have hdim : ringKrullDim B = ringKrullDim Bsh := by
    obtain ⟨h1, h2⟩ := ringKrullDim_eq_henselization_eq_strictHenselization B T.henselization Bsh κ
    exact h1.trans h2
  have : Module.FaithfullyFlat B Bsh := IsLocalRing.IsHenselization.faithfullyFlat (L := κ)
  have hℓBsh : IsUnit (ℓ : Bsh) := by simpa using hℓB.map (algebraMap B Bsh)
  -- the strictly local case
  obtain ⟨P', _, hP'min, hle⟩ :=
    exists_mem_minimalPrimes_le_etaleCohomologicalDimensionAt Bsh hℓ hℓBsh
  -- `κ(P')` is algebraic over `Frac B`
  have : Algebra.IsAlgebraic B Bsh :=
    AlgebraicGeometry.isAlgebraic_of_isHenselization B Bsh κ (FractionRing B)
  have : Algebra.IsAlgebraic B (Bsh ⧸ P') := ⟨fun y ↦ by
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (Algebra.IsAlgebraic.isAlgebraic h).algHom (IsScalarTower.toAlgHom B Bsh (Bsh ⧸ P'))⟩
  have hinj : Function.Injective (algebraMap B (Bsh ⧸ P')) := by
    refine (injective_iff_map_eq_zero _).2 fun b hb ↦ by_contra fun hb0 ↦ ?_
    have hreg : IsSMulRegular Bsh (algebraMap B Bsh b) :=
      IsSMulRegular.of_flat (IsSMulRegular.of_right_eq_zero_of_smul fun y hy ↦
        (mul_eq_zero.mp hy).resolve_left hb0)
    have hmem : algebraMap B Bsh b ∈ P' := by
      rw [IsScalarTower.algebraMap_apply B Bsh (Bsh ⧸ P')] at hb
      exact Ideal.Quotient.eq_zero_iff_mem.1 hb
    refine Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP'min) hmem
      (mem_nonZeroDivisors_iff_right.2 fun z hz ↦ hreg ?_)
    simpa [smul_eq_mul, mul_comm] using hz
  have h2 := etaleCohomologicalDimensionAt_residueField_bot_le_of_isAlgebraic (A := B)
    (S := Bsh ⧸ P') hinj ℓ
  let e1 : P'.ResidueField ≃+* (⊥ : Ideal (Bsh ⧸ P')).ResidueField :=
    (IsLocalization.algEquiv (nonZeroDivisors (Bsh ⧸ P')) P'.ResidueField
      (⊥ : Ideal (Bsh ⧸ P')).ResidueField).toRingEquiv
  let e2 : (⊥ : Ideal B).ResidueField ≃+* P.ResidueField :=
    (IsLocalization.algEquiv (nonZeroDivisors B) (⊥ : Ideal B).ResidueField
      P.ResidueField).toRingEquiv
  have h1 := etaleCohomologicalDimensionAt_eq_of_iso (ℓ := ℓ)
    (Scheme.Spec.mapIso e1.toCommRingCatIso.op)
  have h3 := etaleCohomologicalDimensionAt_eq_of_iso (ℓ := ℓ)
    (Scheme.Spec.mapIso e2.toCommRingCatIso.op)
  rw [← hdimP, hdim]
  refine hle.trans (WithBot.coe_le_coe.2 ?_)
  calc etaleCohomologicalDimensionAt ℓ (Spec (.of P'.ResidueField))
      = etaleCohomologicalDimensionAt ℓ (Spec (.of (⊥ : Ideal (Bsh ⧸ P')).ResidueField)) := h1.symm
    _ ≤ etaleCohomologicalDimensionAt ℓ (Spec (.of (⊥ : Ideal B).ResidueField)) := h2
    _ = etaleCohomologicalDimensionAt ℓ (Spec (.of P.ResidueField)) := h3.symm

/-- **SGA 4 X 2.5 for a noetherian local ring.** Let `A` be a noetherian local ring and `ℓ` a prime
invertible in `A`. Then `cd_ℓ R(A) ≥ dim A`. -/
theorem le_etaleCohomologicalDimensionAt_rationalFunctionRing_of_isLocalRing (A : Type u)
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓA : IsUnit (ℓ : A)) :
    ringKrullDim A ≤
      (etaleCohomologicalDimensionAt ℓ (Spec (.of (RationalFunctionRing A))) : WithBot ℕ∞) := by
  obtain ⟨P, _, hPmin, hle⟩ :=
    exists_mem_minimalPrimes_le_etaleCohomologicalDimensionAt_of_isLocalRing A hℓ hℓA
  refine hle.trans (WithBot.coe_le_coe.2 ?_)
  refine (etaleCohomologicalDimensionAt_localization_minimalPrime A ⟨P, hPmin⟩ ℓ).symm.le.trans ?_
  let π : RationalFunctionRing A →+* Localization.AtPrime P :=
    Pi.evalRingHom (fun p : minimalPrimes A ↦ Localization.AtPrime p.1) ⟨P, hPmin⟩
  have hπ : Function.Surjective π := fun y ↦
    ⟨fun p ↦ if h : p = ⟨P, hPmin⟩ then h ▸ y else 0, by simp [π]⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom π)) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  exact etaleCohomologicalDimensionAt_le_of_isIntegralHom (Spec.map (CommRingCat.ofHom π))

end SGA.SGA4.ExposeX
