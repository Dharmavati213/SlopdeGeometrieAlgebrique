/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXI.ElementaryFibrations
import SGA.SGA4.ExposeXI.AffinePoints
import SGA.SGA4.ExposeXI.AnalyticSections
import SGA.SGA4.ExposeXI.Comparison
import SGA.SGA4.ExposeXI.ComparisonLocallyConstant
import SGA.SGA4.ExposeXI.ComparisonTheorem
import SGA.SGA4.ExposeXI.ConstantSections
import SGA.SGA4.ExposeXI.CurveFibration
import SGA.SGA4.ExposeXI.Effaceable
import SGA.SGA4.ExposeXI.GoodCoordinates
import SGA.SGA4.ExposeXI.GrauertRemmert
import SGA.SGA4.ExposeXI.KillingClasses
import SGA.SGA4.ExposeXI.RiemannCovering
import SGA.SGA4.ExposeXI.FullyFaithful
import SGA.SGA4.ExposeXI.LocallyConstantSheaves

/-!
# SGA 4, Exposé XI: comparison with classical cohomology

* `ElementaryFibrations`: XI 3.1, 3.2 (elementary fibrations, good neighbourhoods) and XI 3.3
  (`exists_isGoodNeighbourhood`: good neighbourhoods exist).
* `ComparisonTheorem`, `Comparison`, `ComparisonLocallyConstant` and the files they import: XI 4.4 (ii),
  (iii) and 4.5, the comparison of étale and classical cohomology for smooth schemes over `ℂ` and
  locally constant sheaves with finite stalks; XI 4.3 in part.

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale`; see `notes/topics/sga4-plan.md`. The docstrings say how
each statement differs from SGA's.
-/
