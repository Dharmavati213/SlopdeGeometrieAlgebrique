/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVII.Cohomology
import SGA.SGA4.ExposeVII.AffineVanishing
import SGA.SGA4.ExposeVII.HigherDirectImageLimits
import SGA.SGA4.ExposeVII.RestrictedSite
import SGA.SGA4.ExposeVII.DirectImageLimits
import SGA.SGA4.ExposeVII.DirectImageCohomology
import SGA.SGA4.ExposeVII.RepresentedSheaves
import SGA.SGA4.ExposeVII.EtaleSiteColimit

/-!
# SGA 4, Exposé VII: the étale site and topology of schemes

* `Cohomology`: VII 3.3 (cohomology of quasi-compact quasi-separated schemes commutes with filtered
  colimits of sheaves), VII 4.1 (ii), 4.3, and passage to the limit in the scheme (VII 5.7, 5.8).

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale` (`AbelianSheaves`, `BoundedSite`, `CoefficientUniverse`,
`CohomologicalDimension`, `CompactSupport`); see `notes/topics/sga4-plan.md` and the SGA 4
section of `lean/SGA/SGA1/CONVENTIONS.md`.
-/
