/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.FinitenessTheorem
import SGA.SGA2.ExposeVIII.ImmediateGeneralization
import SGA.SGA2.ExposeVIII.Applications
import SGA.SGA2.ExposeVIII.ProperFiniteness
import SGA.SGA2.ExposeVIII.LocalDualityBridge
import SGA.SGA2.ExposeVIII.RegularChart
import SGA.SGA2.ExposeVIII.ExtVanishing
import SGA.SGA2.ExposeVIII.SupportedExtFinite
import SGA.SGA2.ExposeVIII.DualFiniteness
import SGA.SGA2.ExposeVIII.ChartFiniteness
import SGA.SGA2.ExposeVIII.CodimOne
import SGA.SGA2.ExposeVIII.ProjectiveDimension
import SGA.SGA2.ExposeVIII.CohenMacaulay
import SGA.SGA2.ExposeVIII.SingleDegree
import SGA.SGA2.ExposeVIII.InjectiveResolutions
import SGA.SGA2.ExposeVIII.DualNumberCounterexample
import SGA.SGA2.ExposeVIII.BidualitySpectralSequence
import SGA.SGA2.ExposeVIII.BidualityLemma
import SGA.SGA2.ExposeVIII.BidualityResolution
import SGA.SGA2.ExposeVIII.BidualityLocalCohomology

/-!
# SGA 2, Exposé VIII: the finiteness theorem

Like Exposés X and XI, this exposé follows the SGA 1 conventions and is built on `SGA.Foundations`
and the Stacks Project in Lean. The one file that uses Exposés I–VII is `LocalDualityBridge`.

* `FinitenessTheorem`: VIII.2.3 (`finiteness_tfae`), for `X` locally immersible in a regular
  scheme: depth `+ c(x) > n` off `Y` ⇔ depth `≥ n` at the points with `c(x) = 1` ⇔ `ℋⁱ_Y(F)`
  coherent for `i ≤ n` ⇔ `Rⁱj_*(F|_U)` coherent for `i < n` (Stacks 0BJY, 0FCC, 0A45); the
  equivalence of the two depth conditions on every locally noetherian scheme
  (`forall_lt_depth_add_codimInClosure_iff`), which turns SGA's depth hypotheses into the Stacks
  library's (`lt_depth_add_codimInClosure_of_le_depth`);
* `SingleDegree`, `CodimOne`: VIII.2.1 (`finitenessTheoremStatement`) and VIII.2.2
  (`finitenessTheoremCodimOneStatement`), through local duality and truncations of `RHom`;
* `ProjectiveDimension`: VIII.2.4; `CohenMacaulay`: VIII.3.2;
* `ImmediateGeneralization`: VIII.2.5 (`exists_ringKrullDim_pointClosureStalk_eq_one`, Stacks 02IM);
* `ProperFiniteness`: VIII.3.1 (`properFinitenessStatement`), by a truncated Leray argument;
* `Applications`: the statements of VIII.3.1 and VIII.3.2, with the degree-0 case of VIII.3.1
  (`isCoherent_pushforward_comp_of_le_depth`).

The dictionaries are in `SGA.Foundations`: `Dimension/LocallyImmersibleRegular`,
`Dimension/CodimDepth` (SGA's `c(x)`), `Cohomology/LocalCohomologySheaf` (`ℋⁱ_Z` of an
`X.Modules`), `CommAlg/DepthStacks` (the three notions of depth agree).
-/
