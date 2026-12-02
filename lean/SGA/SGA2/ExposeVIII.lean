/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.FinitenessTheorem
import SGA.SGA2.ExposeVIII.ImmediateGeneralization
import SGA.SGA2.ExposeVIII.Applications
import SGA.SGA2.ExposeVIII.ProperFiniteness

/-!
# SGA 2, Exposé VIII: the finiteness theorem

Like Exposés X and XI, this exposé follows the SGA 1 conventions and is built on `SGA.Foundations`
and the Stacks Project in Lean, not on the files of Exposés I–VII.

* `FinitenessTheorem`: VIII.2.3 (`finiteness_tfae`), for `X` locally immersible in a regular
  scheme: depth `+ c(x) > n` off `Y` ⇔ depth `≥ n` at the points with `c(x) = 1` ⇔ `ℋⁱ_Y(F)`
  coherent for `i ≤ n` ⇔ `Rⁱj_*(F|_U)` coherent for `i < n` (Stacks 0BJY, 0FCC, 0A45); the
  equivalence of the two depth conditions on every locally noetherian scheme
  (`forall_lt_depth_add_codimInClosure_iff`), which turns SGA's depth hypotheses into the Stacks
  library's (`lt_depth_add_codimInClosure_of_le_depth`); the statements VIII.2.1, VIII.2.2, VIII.2.4
  and the half a) ⇒ c) of VIII.2.2;
* `ImmediateGeneralization`: VIII.2.5 (`exists_ringKrullDim_pointClosureStalk_eq_one`, Stacks 02IM);
* `ProperFiniteness`: VIII.3.1 (`properFinitenessStatement`), by a truncated Leray argument;
* `Applications`: the statement of VIII.3.1, with its degree-0 case
  (`isCoherent_pushforward_comp_of_le_depth`), and VIII.3.2 stated.

The dictionaries are in `SGA.Foundations`: `Dimension/LocallyImmersibleRegular`,
`Dimension/CodimDepth` (SGA's `c(x)`), `Cohomology/LocalCohomologySheaf` (`ℋⁱ_Z` of an
`X.Modules`), `CommAlg/DepthStacks` (the three notions of depth agree).
-/
