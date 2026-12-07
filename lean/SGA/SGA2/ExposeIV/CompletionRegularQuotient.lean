/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIV.CompletionDualizingTransfer
import SGA.SGA2.ExposeIV.SupportedDualizingTransfers
import SGA.SGA2.ExposeIV.RegularLocalCohomologyDuality
import StacksFrontier.RingTheory.CompleteLocalRing.MinimalRegularPresentation

/-!
# SGA 2, IV.4.8: reduction of dualizing modules to regular local rings

Let `R` be a noetherian local ring with completion `Â`. By Cohen's structure theorem (Stacks 032A)
`Â` is a quotient of a regular local ring `S` (`exists_regularLocal_surjective_completion`). If `D`
is a dualizing module for `S`, then `Hom_S(Â, D)`, seen as an `R`-module, is a dualizing module for
`R` (`supportedDualizing_of_regular_surjection`, from IV.4.3 and IV.4.6). One may take for `D` the
local cohomology module `Hⁿ_𝔪(S)`, `n = dim S` (`exists_dualizing_of_regular_presentation`). -/

noncomputable section

universe u

open CategoryTheory IsLocalRing ModuleCat

namespace SGA.SGA2.ExposeIV

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- **IV.4.8, Cohen's theorem**: the completion of a noetherian local ring is a quotient of a
regular local ring. -/
theorem exists_regularLocal_surjective_completion :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsRegularLocalRing S)
      (φ : S →+* AdicCompletion (maximalIdeal R) R), Function.Surjective φ := by
  have : IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal R) R))
      (AdicCompletion (maximalIdeal R) R) := inferInstance
  obtain ⟨S, i₁, i₂, φ, hφ, -⟩ :=
    IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq
      (AdicCompletion (maximalIdeal R) R)
  exact ⟨S, i₁, i₂, φ, hφ⟩

variable {R}

/-- **IV.4.8, the reduction**: let `S → Â` be a surjection from a noetherian local ring onto the
completion of `R`, and `D` a dualizing module for `S`. Then `Hom_S(Â, D)`, seen as an `R`-module, is
dualizing for `R`. -/
theorem supportedDualizing_of_regular_surjection {S : Type u} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] (φ : S →+* AdicCompletion (maximalIdeal R) R)
    (hφ : Function.Surjective φ) {D : ModuleCat.{u} S} (hD : SupportedDualizingModule D) :
    SupportedDualizingModule
      ((restrictScalars (algebraMap R (AdicCompletion (maximalIdeal R) R))).obj
        ((coextendScalars φ).obj D)) := by
  let : Algebra S (AdicCompletion (maximalIdeal R) R) := φ.toAlgebra
  have : Module.Finite S (AdicCompletion (maximalIdeal R) R) :=
    Module.Finite.of_surjective (Algebra.linearMap S _) hφ
  exact (completion_supportedDualizingModule_iff _).mp hD.finite_coinduction

variable (R) in
/-- **IV.4.8**: for a noetherian local ring `R` there are a regular local ring `S`, of dimension `n`
say, and a surjection `S → Â`, such that `Hom_S(Â, Hⁿ_𝔪(S))`, seen as an `R`-module, is dualizing
for `R`. SGA states the reduction as a remark, without naming this module. -/
theorem exists_dualizing_of_regular_presentation :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsRegularLocalRing S)
      (φ : S →+* AdicCompletion (maximalIdeal R) R) (n : ℕ), Function.Surjective φ ∧
        ringKrullDim S = n ∧
        SupportedDualizingModule
          ((restrictScalars (algebraMap R (AdicCompletion (maximalIdeal R) R))).obj
            ((coextendScalars φ).obj
              ((_root_.localCohomology (maximalIdeal S) n).obj (ModuleCat.of S S)))) := by
  obtain ⟨S, i₁, i₂, φ, hφ⟩ := exists_regularLocal_surjective_completion R
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim S = n :=
    ⟨_, IsRegularLocalRing.spanFinrank_maximalIdeal.symm⟩
  exact ⟨S, i₁, i₂, φ, n, hφ, hn, supportedDualizing_of_regular_surjection φ hφ
    (regularLocal_localCohomology_dualizing n hn)⟩

end SGA.SGA2.ExposeIV
