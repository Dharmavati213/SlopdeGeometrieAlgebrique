/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIX.RegularQuotient
import StacksFrontier.AlgebraicGeometry.FormalGeometry.FormalSectionsGlobalAlgebraization
import StacksFrontier.AlgebraicGeometry.FormalGeometry.PuncturedSpectrumFormalSections
import StacksFrontier.AlgebraicGeometry.FormalGeometry.PrincipalFormalLocusDimensionCriterion
import StacksFrontier.AlgebraicGeometry.FormalSectionsAlgebraization.DegreeZeroAdicLimit
import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzZeroSchemeImprovementHypotheses

/-!
# SGA 2, Exposé IX, 1.5: formal sections on a punctured spectrum

SGA 2 IX.1.5: let `A` be a noetherian local ring, separated and complete for the `t`-adic
topology and a quotient of a regular ring, `X = Spec A ∖ {𝔪}`, `F` a coherent `𝒪_X`-module, `t`
`F`-regular, with `depth F_x ≥ 2` for every `x ∈ X` with `dim A/𝔭_x = 1`. Then
`Γ(X, F) → Γ(X̂, F̂)` is an isomorphism, `X̂` the completion of `X` along `X ∩ V(t)`.

`isIso_globalToFormalSections_of_le_depth` proves it (without the regularity of `t`) from
[Stacks, Tag 0EIG], `Γ(X̂, F̂)` being `lim_n Γ(X, F/tⁿF)`
(`Stacks.Algebraization.FormalSectionsII.globalToFormalSections`, whose `n`-th component is
reduction modulo `tⁿ`). The hypotheses of 0EIG are obtained as follows:

* `A` has a dualizing complex ([Stacks, Tag 0FIX] (1), `exists_isDualizingComplex_of_surjective`);
* condition (2) of 0EIG, a bound `dim A/𝔭 > cd(A, (t)) + 1` at the associated points of `F`: by
  SGA 2 VIII.2.3, (ii) ⇒ (i)
  (`SGA.SGA2.ExposeVIII.lt_depth_add_codimInClosure_of_le_depth_of_opens`) the depth hypothesis
  gives `depth F_x + dim A/𝔭_x > 2` on `X`, and `depth F_x = 0` at an associated point, while
  `cd(A, (t)) ≤ 1`;
* condition (3), `depth F_x ≥ 2` where `{x}‾` meets `V(t)` only at `𝔪`: such `x` have
  `dim A/𝔭_x = 1` (Krull's principal ideal theorem,
  `Stacks.Algebraization.ringKrullDim_quotient_le_one_of_forall_prime_eq`).

The general comparison theorem IX.1.1–1.4 is stated in `SGA.SGA2.ExposeIX.FormalFunctions`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open Stacks.Algebraization Stacks.LocalCohomology

namespace SGA.SGA2.ExposeIX

section Local

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- **SGA 2 IX.1.5.** Let `A` be a noetherian local ring, complete and separated for the
`t`-adic topology and a quotient of a regular ring, `X = Spec A ∖ {𝔪}` its punctured spectrum
and `F` a coherent `𝒪_X`-module with `depth F_x ≥ 2` at every `x ∈ X` with `dim A/𝔭_x = 1`.
Then `Γ(X, F) → Γ(X̂, F̂) = lim_n Γ(X, F/tⁿF)` is bijective, `X̂` the completion of `X` along
`X ∩ V(t)` ([Stacks, Tag 0EIG], `FormalSectionsII.globalToFormalSections`).

Compared with SGA: SGA also assumes `t` `F`-regular and `t ∈ 𝔪`; the first is not needed, the
second follows from completeness. -/
theorem isIso_globalToFormalSections_of_le_depth (t : A) [IsAdicComplete (Ideal.span {t}) A]
    (hreg : ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularRing R) (π : R →+* A),
      Function.Surjective π)
    (F : (complementZeroLocus A (maximalIdeal A)).toScheme.Modules)
    [SheafOfModules.IsCoherent F]
    (hdepth : ∀ x : (complementZeroLocus A (maximalIdeal A)).toScheme,
      ringKrullDim (A ⧸ (x.1 : PrimeSpectrum A).asIdeal) = 1 →
        (2 : ℕ∞) ≤ Module.depth ((complementZeroLocus A (maximalIdeal A)).toScheme.presheaf.stalk x)
          (maximalIdeal ((complementZeroLocus A (maximalIdeal A)).toScheme.presheaf.stalk x))
          (F.presheaf.stalk x)) :
    IsIso (FormalSectionsII.globalToFormalSections A (Ideal.span {t}) (maximalIdeal A) F) := by
  obtain ⟨R, _, _, π, hπ⟩ := hreg
  let U := complementZeroLocus A (maximalIdeal A)
  have hU : ∀ z : Spec (.of A),
      z ∈ (U : Set (Spec (.of A)))ᶜ ↔ (z : PrimeSpectrum A).asIdeal = maximalIdeal A := fun z ↦ by
    change ¬¬ ((maximalIdeal A : Set A) ⊆ (z : PrimeSpectrum A).asIdeal) ↔ _
    rw [not_not, SetLike.coe_subset_coe]
    exact ⟨fun h ↦
      (le_antisymm h (IsLocalRing.le_maximalIdeal (PrimeSpectrum.isPrime z).ne_top)).symm,
      fun h ↦ h.symm.le⟩
  have hc : ∀ y : U.toScheme, (codimInClosure (U : Set (Spec (.of A)))ᶜ (U.ι y) : WithBot ℕ∞) =
      ringKrullDim (A ⧸ (y.1 : PrimeSpectrum A).asIdeal) :=
    fun y ↦ codimInClosure_eq_ringKrullDim A hU (U.ι y)
  have hlt := SGA.SGA2.ExposeVIII.lt_depth_add_codimInClosure_of_le_depth_of_opens U F 2
    fun y hy ↦ hdepth y (by rw [← hc y, hy]; rfl)
  have ht : Ideal.span {t} ≤ maximalIdeal A := le_maximalIdeal_of_isAdicComplete A _ ‹_›
  refine FormalSectionsII.isIso_globalToFormalSections_of_depthTwoOffFormalLocus A _ _ F ht ‹_›
    (exists_isDualizingComplex_of_surjective π hπ) ?_ ?_
  · -- condition (2): the associated points have `dim A/𝔭 ≥ 3`
    refine associatedPointsClosureDimensionBound_maximalIdeal A _ F fun x hx ↦ ?_
    have h0 := Stacks.Divisors.depth_stalk_eq_zero_of_isAssociatedPoint F x hx
    have h2 := hlt x
    rw [h0, zero_add] at h2
    have h3 : ((3 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ (x.1 : PrimeSpectrum A).asIdeal) := by
      have h3' : ((3 : ℕ) : ℕ∞) ≤ codimInClosure (U : Set (Spec (.of A)))ᶜ (U.ι x) :=
        le_trans (by norm_num) (Order.add_one_le_of_lt h2)
      rw [← hc x, ← WithBot.coe_natCast]
      exact WithBot.coe_le_coe.2 h3'
    have hcd := cohomologicalDimension_span_singleton_le_one A t
    calc WithBotTop.coe (cohomologicalDimension A (Ideal.span {t}) _ + 1)
        ≤ WithBotTop.coe (2 : ℤ) := WithBotTop.coe_le_coe.2 (by omega)
      _ < WithBotTop.coe (((3 : ℕ) : ℤ)) := WithBotTop.coe_lt_coe.2 (by norm_num)
      _ = krullDimToEInt ((3 : ℕ) : WithBot ℕ∞) := (krullDimToEInt_natCast 3).symm
      _ ≤ krullDimToEInt (ringKrullDim (A ⧸ (x.1 : PrimeSpectrum A).asIdeal)) :=
        krullDimToEInt_mono h3
  · -- condition (3): a point whose closure meets `V(t)` only at `𝔪` has `dim A/𝔭 = 1`
    intro x hx
    have := (x.1 : PrimeSpectrum A).isPrime
    refine hdepth x (le_antisymm ?_ ?_)
    · refine ringKrullDim_quotient_le_one_of_forall_prime_eq _
        (ht (Ideal.mem_span_singleton_self t)) fun Q hQ hxQ htQ ↦ ?_
      have hQ' : (⟨Q, hQ⟩ : PrimeSpectrum A) ∈
          PrimeSpectrum.zeroLocus (maximalIdeal A : Set A) := by
        refine hx ⟨?_, ?_⟩
        · exact specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes _ _).mp hxQ)
        · rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_le,
            Set.singleton_subset_iff]
          exact htQ
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at hQ'
      exact (le_antisymm hQ' (IsLocalRing.le_maximalIdeal hQ.ne_top)).symm
    · rw [← hc x]
      exact_mod_cast one_le_codimInClosure (Y := (U : Set (Spec (.of A)))ᶜ) (y := U.ι x)
        fun h ↦ h x.2

end Local

end SGA.SGA2.ExposeIX
