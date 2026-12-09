/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.UpperShriek
import SGA.SGA4.ExposeXVIII.PoincareDuality
import SGA.SGA4.ExposeXVIII.UpperShriekFunctoriality
import SGA.SGA4.ExposeXVIII.UpperShriekOpenImmersion
import SGA.SGA4.ExposeXVIII.CohenMacaulayMorphisms
import SGA.SGA4.ExposeXVIII.ConnectedNeighbourhood
import SGA.SGA4.ExposeXVIII.TopDegree
import SGA.SGA4.ExposeXVIII.KummerEffacement
import SGA.SGA4.ExposeXVIII.TorsionSheavesAsLimits
import SGA.SGA4.ExposeXVIII.LinkingParameters
import SGA.SGA4.ExposeXVIII.UpperShriekQuasiFinite
import SGA.SGA4.ExposeXVIII.TraceSmoothCurve
import SGA.SGA4.ExposeXVIII.LinkingMaps
import SGA.SGA4.ExposeXVIII.UpperShriekChangeOfRings
import SGA.SGA4.ExposeXVIII.ConstructibleDuality
import SGA.SGA4.ExposeXVIII.DualityAndAdjoint
import SGA.SGA4.ExposeXVIII.AffineEtaleGenerators
import SGA.SGA4.ExposeXVIII.PoincareDualityField
import SGA.SGA4.ExposeXVIII.OrderOfExtensions
import SGA.SGA4.ExposeXVIII.PoincareDualityComponents
import SGA.SGA4.ExposeXVIII.PoincareDualitySepClosed
import SGA.SGA4.ExposeXVIII.PoincareDualityTorsion
import SGA.SGA4.ExposeXVIII.TopDegreeEtaleFamily
import SGA.SGA4.ExposeXVIII.TraceChoice
import SGA.SGA4.ExposeXVIII.UpperShriekUnitClass
import SGA.SGA4.ExposeXVIII.TraceOfTensor
import SGA.SGA4.ExposeXVIII.LowerShriekExtVanishing
import SGA.SGA4.ExposeXVIII.LowerShriekCompact
import SGA.SGA4.ExposeXVIII.PoincareDualityComplexes
import SGA.SGA4.ExposeXVIII.ArrowSite
import SGA.SGA4.ExposeXVIII.EtaleLowerShriek
import SGA.SGA4.ExposeXVIII.TorsorsOnAffineSpace
import SGA.SGA4.ExposeXVIII.ConnectedNeighbourhoodGeneral
import SGA.SGA4.ExposeXVIII.CohenMacaulayLocusPresentation
import SGA.SGA4.ExposeXVIII.CohenMacaulayLocusAnyBase
import SGA.SGA4.ExposeXVIII.ArrowSiteCoefficients
import SGA.SGA4.ExposeXVIII.ArrowUpperShriekDerived
import SGA.SGA4.ExposeXVIII.UpperShriekStalk

/-!
# SGA 4, Exposé XVIII: the functor Rf^!

* `PoincareDuality`: XVIII 3.2.6 for `X` proper and connected and `n = ℓ` prime, over an
  algebraically closed field;
* `UpperShriekFunctoriality`, `UpperShriekOpenImmersion`: parts of XVIII 3.1.8, 3.1.12–3.1.14;
* `UpperShriek`: XVIII 3.1.4 (`Rf^!`), 3.1.7 (i) with an unspecified bound, 3.1.10.

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale`; see `notes/topics/sga4-plan.md`. The docstrings say how
each statement differs from SGA's.
-/
