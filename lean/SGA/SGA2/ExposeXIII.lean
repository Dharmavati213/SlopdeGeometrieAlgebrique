/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIII.Cofiniteness
import SGA.SGA2.ExposeXIII.Connectedness
import SGA.SGA2.ExposeXIII.FundamentalGroup
import SGA.SGA2.ExposeXIII.ComponentDimension
import SGA.SGA2.ExposeXIII.AuslanderVanishing
import SGA.SGA2.ExposeXIII.Conjectures
import SGA.SGA2.ExposeXIII.NormalSection
import SGA.SGA2.ExposeXIII.LocalProblems
import SGA.SGA2.ExposeXIII.LocalCohomologyTwoGenerators
import SGA.SGA2.ExposeXIII.CofinitenessCounterexample
import SGA.SGA2.ExposeXIII.AffineDuality

/-!
# SGA 2, Exposé XIII: problems and conjectures

On the same footing as Exposés VIII–XII.

* `Cofiniteness`: XIII.1.1 for `J = 𝔪` (`finite_hom_localCohomologyModule_maximalIdeal`, Stacks
  0DX0, 08Z8; `A` need not be complete); the general conjecture, false by Hartshorne's
  counterexample, is recorded as `CofinitenessStatement`;
* `Connectedness`: XIII.2.1, the `b_{k-m}` condition and the connectedness of `Y'` (Varbaro's
  theorem, Stacks 0ECR, 0DX9); the `a_{k-m}` half stated;
* `FundamentalGroup`: XIII.2.4 stated.
-/
