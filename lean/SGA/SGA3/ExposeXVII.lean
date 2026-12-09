/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.SubgroupsOfAdditiveGroup
import SGA.SGA3.ExposeXVII.UnipotentSeries
import SGA.SGA3.ExposeXVII.UnipotentExtensions
import SGA.SGA3.ExposeXVII.KummerHomomorphisms
import SGA.SGA3.ExposeXVII.UnipotentFibres
import SGA.SGA3.ExposeXVII.UnipotentFibresAnyBase
import SGA.SGA3.ExposeXVII.UnipotentRepresentations
import SGA.SGA3.ExposeXVII.UnipotentMatrices
import SGA.SGA3.ExposeXVII.UnipotentCriterion
import SGA.SGA3.ExposeXVII.UnipotentGroups
import SGA.SGA3.ExposeXVII.CommutativeGroups
import SGA.SGA3.ExposeXVII.CommutativeGroupsProduct
import SGA.SGA3.ExposeXVII.UnipotentToMultiplicative
import SGA.SGA3.ExposeXVII.NilpotentPoints
import SGA.SGA3.ExposeXVII.UnipotentRankZero
import SGA.SGA3.ExposeXVII.LocallyFiniteComodules
import SGA.SGA3.ExposeXVII.UnipotentInvariants
import SGA.SGA3.ExposeXVII.UnipotentLiePAlgebras
import SGA.SGA3.ExposeXVII.DiagonalizableRootsOfUnity
import SGA.SGA3.ExposeXVII.AbelianLiePAlgebraDecomposition
import SGA.SGA3.ExposeXVII.SquareZeroCharacters
import SGA.SGA3.ExposeXVII.MultiplicativeLieAlgebra
import SGA.SGA3.ExposeXVII.AdditiveLieAlgebra
import SGA.SGA3.ExposeXVII.AlphaMuHom
import SGA.SGA3.ExposeXVII.AlphaMuAutomorphism
import SGA.SGA3.ExposeXVII.MultiplicativeSubgroups
import SGA.SGA3.ExposeXVII.MuPHomomorphisms
import SGA.SGA3.ExposeXVII.UnipotentLifting
import SGA.SGA3.ExposeXVII.FrobeniusTwist
import SGA.SGA3.ExposeXVII.ComoduleInvariants
import SGA.SGA3.ExposeXVII.FormsOfAdditiveGroup
import SGA.SGA3.ExposeXVII.ConstantPGroups
import SGA.SGA3.ExposeXVII.MultiplicativeHomCriterion
import SGA.SGA3.ExposeXVII.UnipotentRankZeroField
import SGA.SGA3.ExposeXVII.UnipotentKummer
import SGA.SGA3.ExposeXVII.NilpotentLie
import SGA.SGA3.ExposeXVII.AdditiveSubgroupExtensions
import SGA.SGA3.ExposeXVII.AdditiveSubgroupSplitting
import SGA.SGA3.ExposeXVII.CharacterImages

/-!
# SGA 3, Exposé XVII: unipotent groups

* `SubgroupsOfAdditiveGroup`: SGA 3, Exposé XVII, 1.5: the subgroups of the additive group over a field
* `FormsOfAdditiveGroup`: SGA 3, Exposé XVII, 2.3 bis: forms of the additive group split by a
  Galois extension
* `ConstantPGroups`: SGA 3, Exposé XVII, 4.4.1: finite constant groups that are unipotent

Partial: see `notes/topics/sga3-open-items.md`; the docstrings say how each statement differs from SGA.
-/
