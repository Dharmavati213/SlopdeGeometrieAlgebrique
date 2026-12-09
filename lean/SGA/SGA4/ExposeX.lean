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
import SGA.SGA4.ExposeX.HenselianLowerBoundClosedPoint
import SGA.SGA4.ExposeX.HenselianLowerBoundKummer
import SGA.SGA4.ExposeX.HenselianResidueLift
import SGA.SGA4.ExposeX.HenselianFractionField
import SGA.SGA4.ExposeX.HenselianDimensionOne
import SGA.SGA4.ExposeX.RationalFunctionDimension
import SGA.SGA4.ExposeX.StrictlyLocalLowerBound
import SGA.SGA4.ExposeX.StrictLocalizationDimension
import SGA.SGA4.ExposeX.LocalLowerBound
import SGA.SGA4.ExposeX.SchemeLowerBound

/-!
# SGA 4, Exposé X: cohomological dimension of schemes

* `CohomologicalDimension`: X 4.3 over a separably closed field, for `X` separated
  (`cd_ℓ X ≤ 2 dim X`).
* `HenselianFractionField`: X 2.2 (i) when `cd_ℓ k` is finite: for a henselian discrete valuation
  ring with fraction field `K`, residue field `k` and `ℓ` a prime invertible in it,
  `cd_ℓ K = cd_ℓ k + 1`.
* `HenselianDimensionOne`: the equality in X 2.3 when `cd_ℓ k` is finite:
  `cd_ℓ κ(P) = cd_ℓ k + 1` for a prime `P ≠ 𝔪` of a noetherian henselian local ring of dimension one.
* `RationalFunctionDimension`: the equality in X 2.1 when `cd_ℓ k` is finite and `ℓ ≠ char k`:
  `cd_ℓ k' = cd_ℓ k + tr.deg(k'/k)` for `k'/k` finitely generated.
* `StrictlyLocalLowerBound`, `StrictLocalizationDimension`: X 2.5 for strictly local rings
  (`cd_ℓ κ(P) ≥ dim A/P`, so `cd_ℓ R(A) ≥ dim A`) and X 3.2 over a field (`cd_ℓ R(A) = dim A`).
* `LocalLowerBound`, `SchemeLowerBound`: X 2.5 for a noetherian local ring, `cd_ℓ R(A) ≥ dim A`, and
  for a locally noetherian scheme, pointwise: a generic point `y ⤳ x` with `cd_ℓ κ(y) ≥ dim 𝒪_{X,x}`.

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale` (`AbelianSheaves`, `BoundedSite`, `CoefficientUniverse`,
`CohomologicalDimension`, `CompactSupport`); see `notes/topics/sga4-plan.md` and the SGA 4
section of `lean/SGA/SGA1/CONVENTIONS.md`.
-/
