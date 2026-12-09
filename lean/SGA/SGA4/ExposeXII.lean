/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXII.ProperBaseChange
import SGA.SGA4.ExposeXII.SetsAndGroups
import SGA.SGA4.ExposeXII.TorsorsAlongMorphism
import SGA.SGA4.ExposeXII.FiniteEtaleLifts
import SGA.SGA4.ExposeXII.TorsorsProperMorphism
import SGA.SGA4.ExposeXII.HenselianBase
import SGA.SGA4.ExposeXII.ConnectedComponents
import SGA.SGA4.ExposeXII.FundamentalGroup
import SGA.SGA4.ExposeXII.HenselianTorsion
import SGA.SGA4.ExposeXII.SeparablyClosedExtension
import SGA.SGA4.ExposeXII.QuotientSequence
import SGA.SGA4.ExposeXII.LeraySequence
import SGA.SGA4.ExposeXII.VanishingAtPoint
import SGA.SGA4.ExposeXII.DeltaFunctorComparison
import SGA.SGA4.ExposeXII.GodementEmbedding
import SGA.SGA4.ExposeXII.ProperBaseChangeGroupSheaf
import SGA.SGA4.ExposeXII.ConnectedComponentsCriterion
import SGA.SGA4.ExposeXII.PTorsionVanishing
import SGA.SGA4.ExposeXII.BaseChangeComposition

/-!
# SGA 4, Exposé XII: the proper base change theorem

* `ProperBaseChange`: XII 5.1 (i), 5.1 (iii) in derived form and per degree, 5.2 (iii), the
  `ℓ`-part of 5.3 bis, 5.4 (iii) for fibres of dimension `≤ 1`.

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale` (`AbelianSheaves`, `BoundedSite`, `CoefficientUniverse`,
`CohomologicalDimension`, `CompactSupport`); see `notes/topics/sga4-plan.md` and the SGA 4
section of `lean/SGA/SGA1/CONVENTIONS.md`.
-/
