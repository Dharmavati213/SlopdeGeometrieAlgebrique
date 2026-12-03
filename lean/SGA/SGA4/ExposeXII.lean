/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXII.ProperBaseChange
import SGA.SGA4.ExposeXII.SetsAndGroups

/-!
# SGA 4, Exposé XII: the proper base change theorem

* `ProperBaseChange`: XII 5.1 (i), 5.1 (iii) in derived form and per degree, 5.2 (iii), the
  `ℓ`-part of 5.3 bis, 5.4 (iii) for fibres of dimension `≤ 1`.

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale` (`AbelianSheaves`, `BoundedSite`, `CoefficientUniverse`,
`CohomologicalDimension`, `CompactSupport`); see `notes/topics/sga4-plan.md` and the SGA 4
section of `lean/SGA/SGA1/CONVENTIONS.md`.
-/
