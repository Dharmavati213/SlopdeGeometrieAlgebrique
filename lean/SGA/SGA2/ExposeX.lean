/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeX.FormalCompletion
import SGA.SGA2.ExposeX.LefschetzCondition
import SGA.SGA2.ExposeX.Purity
import SGA.SGA2.ExposeX.LefschetzTheorem
import SGA.SGA2.ExposeX.PuncturedSpectrumDepth
import SGA.SGA2.ExposeX.LocalLefschetz
import SGA.SGA2.ExposeX.ProjectiveLefschetz
import SGA.SGA2.ExposeX.ProfiniteLimit
import SGA.SGA2.ExposeX.PureDescent
import SGA.SGA2.ExposeX.PurityHypersurface
import SGA.SGA2.ExposeX.PurePairLocal
import SGA.SGA2.ExposeX.LocallyFreeHartogs
import SGA.SGA2.ExposeX.PurityCompleteIntersection
import SGA.SGA2.ExposeX.LefLocallyNoetherian

/-!
# SGA 2, Exposé X: Lefschetz theorems for the fundamental group

Unlike Exposés I–VII, this exposé follows the SGA 1 conventions (`lean/SGA/SGA1/CONVENTIONS.md`)
and is built on `SGA.Foundations`, SGA 1 and the Stacks Project in Lean, not on the older SGA 2
cohomology files; see `notes/topics/sga2-plan.md`. `X` is noetherian throughout (SGA: locally
noetherian).

* `FormalCompletion`: X.1.1, finite étale coverings of the formal completion `X̂` along `Y`,
  represented by the tower `Yₙ = V(ℐⁿ⁺¹)`, are those of `Y`
  (`isEquivalence_formalFiniteEtale_toZero`);
* `LefschetzCondition`: the conditions `Lef(X, Y)` and `Leff(X, Y)` (X.2.1), X.2.3–X.2.5, and the
  surjectivity of `π₁(Y) → π₁(X)` in X.2.6 (Stacks 0EKP, 0EL8, 0EK1);
* `Purity`: pure pairs and pure local rings (X.3.1, X.3.2), X.3.4, X.3.7 and X.3.8;
* `LefschetzTheorem`: X.3.10, `π₁(Y) ≅ π₁(X)` under `Leff` and purity, with SGA's hypotheses
  (regular, or complete intersection in the Stacks sense, Tag 09Q3) (Stacks 0EK1, 0EY7, 0BQA);
* `LocalLefschetz`, `ProjectiveLefschetz`, `PuncturedSpectrumDepth`: X.2.1
  (`localLefschetzStatement`) and X.2.2 (`projectiveLefschetzStatement`), SGA's depth hypotheses
  being turned into the Stacks library's (Stacks 0EKV, 0BLV, 0EL2, 0EL7, 0E9I, 0EFD);
* `ProfiniteLimit`: the second half of X.2.6 (`profiniteLimitStatement`);
* `PureDescent`: X.3.6 (`pureDescentStatement`), X.3.7 in general (`surjective_map_of_bijective`,
  `connectedSpace_iff_of_bijective`), X.3.5 (ii) ⇔ (iii)
  (`forall_bijective_iff_forall_two_le_depth`, Stacks 0EY0, 0E9I);
* `PurityHypersurface`: X.3.9 (`purityHypersurfaceStatement`);
* `PurePairLocal`: X.3.3 for noetherian `X` (`isPurePair_iff_forall_isPure`), "⇒" for locally
  noetherian `X` (`isPure_stalk_of_isPurePair`).

Stated only (`…Statement`): X.3.3 "⇐" for locally noetherian `X`, and X.3.5 (i). See
`docs/formalization.md`.
-/
