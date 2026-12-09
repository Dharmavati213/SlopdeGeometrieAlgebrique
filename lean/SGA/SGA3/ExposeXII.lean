/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.SubgroupTypes
import SGA.SGA3.ExposeXII.Subtori
import SGA.SGA3.ExposeXII.ReductiveRank
import SGA.SGA3.ExposeXII.MaximalTori
import SGA.SGA3.ExposeXII.MaximalToriScheme
import SGA.SGA3.ExposeXII.LargestTori
import SGA.SGA3.ExposeXII.SubgroupCentralizers
import SGA.SGA3.ExposeXII.NilpotentRank
import SGA.SGA3.ExposeXII.SubgroupTransfer
import SGA.SGA3.ExposeXII.CartanSubgroups
import SGA.SGA3.ExposeXII.WeylSubquotient
import SGA.SGA3.ExposeXII.BaseChange
import SGA.SGA3.ExposeXII.WeylOrder
import SGA.SGA3.ExposeXII.ReductiveCentre
import SGA.SGA3.ExposeXII.LinearPoints
import SGA.SGA3.ExposeXII.BorelConjugacy
import SGA.SGA3.ExposeXII.WithoutBorelHypothesis
import SGA.SGA3.ExposeXII.CentralTori
import SGA.SGA3.ExposeXII.SolvableGroups
import SGA.SGA3.ExposeXII.MatrixTori
import SGA.SGA3.ExposeXII.NilpotentGroups
import SGA.SGA3.ExposeXII.ConnectedCentralizers
import SGA.SGA3.ExposeXII.CentralMultSubgroups
import SGA.SGA3.ExposeXII.CentralTorusWeights
import SGA.SGA3.ExposeXII.MaximalTorusContainsCentre
import SGA.SGA3.ExposeXII.ConjugationWeights
import SGA.SGA3.ExposeXII.ReductiveCentreField
import SGA.SGA3.ExposeXII.ConnectedFibres
import SGA.SGA3.ExposeXII.CentralNearPoint
import SGA.SGA3.ExposeXII.ReductiveCentreLocal
import SGA.SGA3.ExposeXII.ReductiveCentreExistence
import SGA.SGA3.ExposeXII.ReductiveRankZero
import SGA.SGA3.ExposeXII.RootsReductiveCentre
import SGA.SGA3.ExposeXII.ReductiveCentreAnyField
import SGA.SGA3.ExposeXII.IntersectionMaximalTori
import SGA.SGA3.ExposeXII.NoncentralTorus
import SGA.SGA3.ExposeXII.NilpotentCartanSubgroups
import SGA.SGA3.ExposeXII.UnipotentRank
import SGA.SGA3.ExposeXII.NilpotentLieAlgebras
import SGA.SGA3.ExposeXII.NilpotentLieUnipotent
import SGA.SGA3.ExposeXII.AdjointTorusKernel

/-!
# SGA 3, Exposé XII: maximal tori, Weyl group, Cartan subgroups, reductive centre of smooth affine groups

Borel's theorem on the conjugacy of maximal tori over an algebraically closed field is `maximalToriConjugateStatement`
(`BorelConjugacy`). Several files come before it and have it as a hypothesis; `WithoutBorelHypothesis` restates their main
results without it.

* `SubgroupTypes`: SGA 3, Exposé XII, preliminaries: the type of a subgroup of multiplicative type
* `Subtori`: SGA 3, Exposé XII, preliminaries: subtori and their ranks
* `ReductiveRank`: SGA 3, Exposé XII, 1.0, 1.5 and 1.7 a): the reductive rank
* `MaximalTori`: SGA 3, Exposé XII, 1.0–1.4: maximal tori
* `MaximalToriScheme`: SGA 3, Exposé XII, 1.7 b), c) and 1.10: maximal tori exist locally, are conjugate locally, and form a scheme
* `LargestTori`: SGA 3, Exposé XII, 1.12–1.15: groups with only one maximal torus
* `SubgroupCentralizers`: SGA 3, Exposé XII, preliminaries: centralizers of subgroups of multiplicative type, and their dimensions
* `NilpotentRank`: SGA 3, Exposé XII, 1.7 a), d), 1.8 and 1.9: the nilpotent rank
* `SubgroupTransfer`: SGA 3, Exposé XII, preliminaries and 1.17: subgroups of a subgroup
* `CartanSubgroups`: SGA 3, Exposé XII, 3.1, 3.2 and 3.4: Cartan subgroups
* `WeylSubquotient`: SGA 3, Exposé XII, 2.3: the group `N / C` of a smaller torus
* `BaseChange`: SGA 3, Exposé XII, 1.4, 1.5 and 3.3: base change, and the scheme of the Cartan subgroups
* `WeylOrder`: SGA 3, Exposé XII, 2.1 a): the order of the Weyl group
* `ReductiveCentre`: SGA 3, Exposé XII, 4.1–4.3: the reductive centre

Partial: see `notes/topics/sga3-open-items.md`; the docstrings say how each statement differs from SGA.
-/
