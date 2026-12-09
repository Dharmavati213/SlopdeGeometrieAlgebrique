/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.ReductiveGroups
import SGA.SGA3.ExposeXIX.SolvableRadical
import SGA.SGA3.ExposeXIX.ReductiveQuotient
import SGA.SGA3.ExposeXIX.Radical
import SGA.SGA3.ExposeXIX.CartanSubgroups
import SGA.SGA3.ExposeXIX.QuotientsReductive
import SGA.SGA3.ExposeXIX.SemisimpleCentre
import SGA.SGA3.ExposeXIX.NormalSubgroupRadical
import SGA.SGA3.ExposeXIX.FieldExtension
import SGA.SGA3.ExposeXIX.GeometricFibres
import SGA.SGA3.ExposeXIX.SemisimpleFieldExtension
import SGA.SGA3.ExposeXIX.SemisimpleBase
import SGA.SGA3.ExposeXIX.CharactersAndTori
import SGA.SGA3.ExposeXIX.ImageOfTori
import SGA.SGA3.ExposeXIX.ReductiveRankFormula
import SGA.SGA3.ExposeXIX.CentralizerReductive
import SGA.SGA3.ExposeXIX.ReductiveCentralizers
import SGA.SGA3.ExposeXIX.SemisimpleRank
import SGA.SGA3.ExposeXIX.TorusInvariants
import SGA.SGA3.ExposeXIX.CentralizerUnipotentRadical
import SGA.SGA3.ExposeXIX.TorusDimension
import SGA.SGA3.ExposeXIX.TorusFibres
import SGA.SGA3.ExposeXIX.InvariantsBaseChange
import SGA.SGA3.ExposeXIX.TorusCentralizerBase
import SGA.SGA3.ExposeXIX.WeightSubfunctor
import SGA.SGA3.ExposeXIX.ClosedImmersionFibres
import SGA.SGA3.ExposeXIX.MaximalTorusCentralizer
import SGA.SGA3.ExposeXIX.RootSpaces
import SGA.SGA3.ExposeXIX.RootDecomposition
import SGA.SGA3.ExposeXIX.RootSpaceDimension
import SGA.SGA3.ExposeXIX.RootSpaceZero
import SGA.SGA3.ExposeXIX.SemisimpleRankOne
import SGA.SGA3.ExposeXIX.WeightRestriction
import SGA.SGA3.ExposeXIX.RootCentralizers
import SGA.SGA3.ExposeXIX.RootCentralizerRank
import SGA.SGA3.ExposeXIX.CentreRoots
import SGA.SGA3.ExposeXIX.TrivialLieAlgebra
import SGA.SGA3.ExposeXIX.TorusTypeDimension
import SGA.SGA3.ExposeXIX.SmoothConnectedFibres
import SGA.SGA3.ExposeXIX.TorusCentralizerFibres
import SGA.SGA3.ExposeXIX.RootWeightsLie

/-!
# SGA 3, Exposé XIX: reductive groups — generalities

* `ReductiveGroups`: SGA 3, Exposé XIX, 1.2, 1.6, 1.7 and 2.7: the unipotent radical and reductive groups
* `SolvableRadical`: SGA 3, Exposé XIX, 1.5, 1.6 and 1.8: solvable normal subgroups of reductive groups, semisimple groups
* `ReductiveQuotient`: SGA 3, Exposé XIX, 1.8: the quotient by the unipotent radical is reductive

Partial: see `notes/topics/sga3-open-items.md`; the docstrings say how each statement differs from SGA.
-/
