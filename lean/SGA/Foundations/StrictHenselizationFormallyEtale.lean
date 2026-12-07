/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Henselization

/-!
# The strict henselization is formally étale

`IsLocalRing.StrictHenselization R K` is the colimit of the local rings of the pointed standard
étale neighbourhoods of a `K`-point of `Spec R`. Each of these is a localization of an étale
`R`-algebra, hence formally étale over `R`, and a filtered colimit of formally étale algebras is
formally étale (Stacks, Tag 00U2 (4) and 04GN).

## Main results

* `IsLocalRing.StrictHenselization.formallyEtale`: `R → StrictHenselization R K` is formally
  étale.
-/

universe u

open IsLocalRing

namespace IsLocalRing.StrictHenselization

variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]

/-- The local ring of a pointed étale neighbourhood is formally étale over `R`. -/
instance formallyEtale_stalk (N : EtaleNbhd R K) : Algebra.FormallyEtale R N.Stalk :=
  have : Algebra.FormallyEtale N.pair.Ring N.Stalk := .of_isLocalization N.prime.primeCompl
  .comp R N.pair.Ring N.Stalk

/-- The strict henselization is formally étale over `R` (Stacks 00U2 (4)): it is a filtered
colimit of localizations of étale `R`-algebras. -/
instance formallyEtale : Algebra.FormallyEtale R (StrictHenselization R K) := by
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro B _ _ I hI
  have hc (N : EtaleNbhd R K) := Algebra.FormallyEtale.comp_bijective R N.Stalk I hI
  refine ⟨fun f g hfg ↦ ?_, fun g ↦ ?_⟩
  · refine algHom_ext fun N ↦ (hc N).injective ?_
    rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
    exact congrArg (fun φ ↦ φ.comp (of N)) hfg
  · choose l hl using fun N ↦ (hc N).surjective (g.comp (of N))
    have hlt (N N' : EtaleNbhd R K) (h : N ≤ N') :
        (l N').comp (EtaleNbhd.transition N N' h) = l N := (hc N).injective (by
      rw [← AlgHom.comp_assoc, hl N', AlgHom.comp_assoc, of_comp_transition, hl N])
    refine ⟨lift l fun N N' h x ↦ congrArg (fun φ : N.Stalk →ₐ[R] B ↦ φ x) (hlt N N' h), ?_⟩
    refine algHom_ext fun N ↦ ?_
    rw [AlgHom.comp_assoc, ← hl N]
    rfl

end IsLocalRing.StrictHenselization
