/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.CohomologicalDimension
import SGA.SGA4.ExposeX.FieldExtensions
import SGA.SGA4.ExposeX.FiniteTypeBound
import SGA.SGA4.ExposeX.UpperBound
import SGA.SGA4.ExposeX.UpperBoundGabber
import SGA.SGA4.ExposeX.TorsionSheavesDefinition
import SGA.SGA4.ExposeX.HenselianUpperBound
import SGA.SGA4.ExposeX.StrictLocalizationOverField
import SGA.SGA4.ExposeX.CharacteristicPFields
import SGA.SGA4.ExposeX.HenselianCompletion
import SGA.SGA4.ExposeX.BoundByPointFunction
import SGA.SGA4.ExposeX.CohomologyBoundByPoints
import SGA.SGA4.ExposeX.CodimensionBound
import SGA.SGA4.ExposeX.StrictLocalizationOfClosure
import SGA.SGA4.ExposeX.BoundByRationalFunctions
import SGA.SGA4.ExposeX.ReducedClosure
import SGA.SGA4.ExposeX.CharacteristicPDimension
import SGA.SGA4.ExposeX.CharacteristicPDimensionSepClosed
import SGA.SGA4.ExposeX.FiniteExtensionDimension
import SGA.SGA4.ExposeX.LerayTwoDegrees
import SGA.SGA4.ExposeX.HenselianLowerBoundReduction

/-!
# SGA 4, Exposé X: cohomological dimension of schemes

* `CohomologicalDimension`: X 4.3 over a separably closed field, for `X` separated
  (`cd_ℓ X ≤ 2 dim X`).

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale` (`AbelianSheaves`, `BoundedSite`, `CoefficientUniverse`,
`CohomologicalDimension`, `CompactSupport`); see `notes/topics/sga4-plan.md` and the SGA 4
section of `lean/SGA/SGA1/CONVENTIONS.md`.
-/
