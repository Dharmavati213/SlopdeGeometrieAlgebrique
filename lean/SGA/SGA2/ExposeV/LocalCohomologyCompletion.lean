/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIII.DiscreteValuationLocalCohomology
import StacksFrontier.RingTheory.LocalCohomology.LocalDualityTransfer.LocalizationCompletionDescent

/-!
# SGA 2, proof of V.3.1: local cohomology and completion

Let `A` be a noetherian local ring with maximal ideal `𝔪` and completion `Â`. The proof of V.3.1 uses the formula
`Ĥⁱ(M) = Hⁱ(M̂)`.

* `localCohomologyCompletionIso`: `Hⁱ_𝔪(M) ≅ Hⁱ_𝔪̂(Â ⊗ M)`. So SGA's formula is true if the hat on the left only means
  "seen as a module over `Â`".
* `subsingleton_adicCompletion_localCohomologyOne`, `nontrivial_localCohomologyOne`: the hat on the left cannot be the
  completion. For a discrete valuation ring `A`, the completion of `H¹_𝔪(A) = K/A` is zero, but `H¹` is not zero.
-/

noncomputable section

universe u

open CategoryTheory IsLocalRing SGA.SGA2.ExposeVI SGA.SGA2.ExposeIII

namespace SGA.SGA2.ExposeV

set_option backward.isDefEq.respectTransparency false

/-- V.3.1, proof, `Ĥⁱ(M) = Hⁱ(M̂)`: for a noetherian local ring `A`, `Hⁱ_𝔪(M) ≅ Hⁱ_𝔪̂(Â ⊗ M)` as `A`-modules, naturally in
`M`. If `M` is of finite type, `Â ⊗ M` is its completion. The local cohomology is the one of Stacks: it is computed in
the derived category, and the degree is an integer. (Stacks 0EFR.) -/
def localCohomologyCompletionIso (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (i : ℤ) :
    Stacks.LocalCohomology.localCohomologyModuleFunctor.{u, u} A i ≅
      ModuleCat.extendScalars.{u, u, u} (algebraMap A (AdicCompletion (maximalIdeal A) A)) ⋙
        Stacks.LocalCohomology.localCohomologyModuleFunctor.{u, u}
            (AdicCompletion (maximalIdeal A) A) i ⋙
          ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion (maximalIdeal A) A)) :=
  Stacks.LocalCohomology.localCohomologyModuleCompletionIso A i

section DiscreteValuationRing

/-- If `𝔪 M = M`, the completion of `M` is zero. -/
theorem subsingleton_adicCompletion_of_smul_top {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {I : Ideal A} (h : I • (⊤ : Submodule A M) = ⊤) : Subsingleton (AdicCompletion I M) := by
  have hn (n : ℕ) : (I ^ n • ⊤ : Submodule A M) = ⊤ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← smul_eq_mul, Submodule.smul_assoc, h, ih]
  refine ⟨fun x y => AdicCompletion.ext fun n => ?_⟩
  have : Subsingleton (M ⧸ (I ^ n • ⊤ : Submodule A M)) := Submodule.Quotient.subsingleton_iff.mpr (hn n)
  exact Subsingleton.elim _ _

variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

/-- `𝔪 (K/A) = K/A` for a discrete valuation ring. -/
theorem smul_top_fractionQuotient (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] :
    maximalIdeal A • (⊤ : Submodule A (K ⧸ baseSubmodule A K)) = ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hϖK : algebraMap A K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hϖ.ne_zero
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  have hx : x = ϖ • ((algebraMap A K ϖ)⁻¹ * x) := by
    rw [Algebra.smul_def, mul_inv_cancel_left₀ hϖK]
  rw [hx, map_smul]
  exact Submodule.smul_mem_smul (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ)
    Submodule.mem_top

/-- The completion of `H¹_𝔪(A)` is zero, for a discrete valuation ring `A`. So `Ĥ¹(A)` in the proof of V.3.1 is not a
completion, because `H¹(Â)` is not zero (`nontrivial_localCohomologyOne`). -/
theorem subsingleton_adicCompletion_localCohomologyOne :
    Subsingleton (AdicCompletion (maximalIdeal A)
      ((torsionCohomology (R := CommRingCat.of A) (maximalIdeal A) 1).obj (ModuleCat.of A A))) := by
  let K := FractionRing A
  obtain ⟨e⟩ := nonempty_localCohomologyOneIso A K
  refine subsingleton_adicCompletion_of_smul_top ?_
  have h := smul_top_fractionQuotient A K
  let l : (K ⧸ baseSubmodule A K) ≃ₗ[A] _ := e.symm.toLinearEquiv
  have := congrArg (Submodule.map l.toLinearMap) h
  rw [Submodule.map_smul''] at this
  rwa [Submodule.map_top, LinearEquiv.range] at this

/-- `H¹_𝔪(A)` is not zero, for a discrete valuation ring `A`. -/
theorem nontrivial_localCohomologyOne :
    Nontrivial ((torsionCohomology (R := CommRingCat.of A) (maximalIdeal A) 1).obj
      (ModuleCat.of A A)) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact not_finite_localCohomologyOne A inferInstance

end DiscreteValuationRing

end SGA.SGA2.ExposeV
