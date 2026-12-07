/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Examples.ProjectivityNotLocalOnBaseUnconditional

/-!
# SGA 1, VIII.5.10: projectivity is not local on the base

SGA 1, VIII.5.10 recalls Hironaka's example: a proper morphism `f : X ⟶ Y`, with `Y` covered by two
open sets over which `f` is projective, that is not projective. So "projective" does not descend
along the faithfully flat morphism `Y₁ ⨿ Y₂ ⟶ Y`, and VIII.5.8 needs a descent datum on the ample
sheaf.

The example is in the Stacks library (Tag 08J1): `Y` is projective space of dimension 3 over any
field, and `X` is made from two conics in `Y` that meet in two points, by blowing them up in one
order near the first point and in the other order near the second point.

* `hironaka_example`: VIII.5.10.
* `not_isLocalAtTarget_fpqc_isProjective`: projectivity is not local on the base for the fpqc
  topology.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Examples.HironakaConicIdealSheaf Stacks.Examples.HironakaThreefold
open Stacks.Examples.HironakaNotProjective

namespace SGA.SGA1.ExposeVIII

/-- VIII.5.10, Hironaka's example: over every field `k` there are a proper morphism `f : X ⟶ Y`, with
`Y` the projective space of dimension 3 over `k`, and two open sets `Y₁`, `Y₂` that cover `Y`, such
that `f` is projective over `Y₁` and over `Y₂`, but `f` is not projective.

Differences from SGA: SGA also says that `X` is nonsingular. See `hironaka_example_smooth`.
"Projective" means: a closed subscheme of the projective bundle of a quasi-coherent module of finite
type (as in EGA II 5.5.2). -/
theorem hironaka_example (k : Type u) [Field k] :
    ∃ (X : Scheme.{u}) (f : X ⟶ projectiveThreeSpace k)
      (Y₁ Y₂ : (projectiveThreeSpace k).Opens), Y₁ ⊔ Y₂ = ⊤ ∧ IsProper f ∧
      IsProjective (pullback.snd f Y₁.ι) ∧ IsProjective (pullback.snd f Y₂.ι) ∧
        ¬ IsProjective f := by
  refine ⟨_, hironakaMorphism k, opensAwayQ k, opensAwayP k, opensAwayQ_sup_opensAwayP k,
    isProper_hironakaMorphism k, ?_, ?_, not_isProjective_hironakaMorphism_of_modelFacts k
      (Stacks.Examples.HironakaLocalModel.modelFacts k)⟩
  · have h := IsProjective.comp_iso (isPullback_awayQ k).flip.isoPullback.symm
      (isProjective_towerAwayQ k)
    rwa [Iso.symm_hom, IsPullback.isoPullback_inv_snd] at h
  · have h := IsProjective.comp_iso (isPullback_awayP k).flip.isoPullback.symm
      (isProjective_towerAwayP k)
    rwa [Iso.symm_hom, IsPullback.isoPullback_inv_snd] at h

/-- VIII.5.10: being projective is not local on the base for the fpqc topology. -/
theorem not_isLocalAtTarget_fpqc_isProjective :
    ¬ (Stacks.Examples.ProjectivityNotLocalOnBase.projectiveProperty.{u}).IsLocalAtTarget
      Scheme.fpqcPrecoverage :=
  Stacks.Examples.ProjectivityNotLocalOnBase.not_isZariskiLocalAtTarget_and_not_isLocalAtTarget_fpqc.2.1

end SGA.SGA1.ExposeVIII
