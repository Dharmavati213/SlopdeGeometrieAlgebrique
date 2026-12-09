/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.Preliminaries
import SGA.SGA3.ExposeXI.HenselianSections
import SGA.SGA3.ExposeXI.PointwiseCriteria
import SGA.SGA3.ExposeXI.Centralizers
import SGA.SGA3.ExposeXI.FormallySmooth
import SGA.SGA3.ExposeXI.FormallySmoothMorphisms
import SGA.SGA3.ExposeXI.HomLifting
import SGA.SGA3.ExposeXI.OpenImmersions
import SGA.SGA3.ExposeXI.SubgroupFunctor
import SGA.SGA3.ExposeXI.OpenCharts
import SGA.SGA3.ExposeXI.FibreCriterion
import SGA.SGA3.ExposeXI.NearCentralizers
import SGA.SGA3.ExposeXI.GroupAlgebraHoms
import SGA.SGA3.ExposeXI.TorsionHoms
import SGA.SGA3.ExposeXI.HomCharts
import SGA.SGA3.ExposeXI.CompleteLifting
import SGA.SGA3.ExposeXI.LocalCharts
import SGA.SGA3.ExposeXI.HomScheme
import SGA.SGA3.ExposeXI.HomSchemeBase
import SGA.SGA3.ExposeXI.CentralizerQuotient
import SGA.SGA3.ExposeXI.RigiditySmooth
import SGA.SGA3.ExposeXI.HomSchemeAnyBase
import SGA.SGA3.ExposeXI.LimitModels
import SGA.SGA3.ExposeXI.KernelAnyBase
import SGA.SGA3.ExposeXI.QuasiAffineDescent
import SGA.SGA3.ExposeXI.HomSchemeQuasiAffine
import SGA.SGA3.ExposeXI.HomSchemeGeneral
import SGA.SGA3.ExposeXI.HomSchemeCorollaries
import SGA.SGA3.ExposeXI.FiniteHomScheme
import SGA.SGA3.ExposeXI.ClosedConditionDescent
import SGA.SGA3.ExposeXI.SubgroupSheaf
import SGA.SGA3.ExposeXI.SubgroupGluing
import SGA.SGA3.ExposeXI.FiniteQuotientChart
import SGA.SGA3.ExposeXI.SubgroupCharts
import SGA.SGA3.ExposeXI.SubgroupPairs
import SGA.SGA3.ExposeXI.SubgroupQuotient
import SGA.SGA3.ExposeXI.SubgroupScheme
import SGA.SGA3.ExposeXI.SubgroupSchemeSpec
import SGA.SGA3.ExposeXI.SubgroupSchemeBase
import SGA.SGA3.ExposeXI.SubgroupSchemeMain
import SGA.SGA3.ExposeXI.SubgroupConjugation
import SGA.SGA3.ExposeXI.SubgroupNormalizer
import SGA.SGA3.ExposeXI.WeylGroup
import SGA.SGA3.ExposeXI.SmoothMono
import SGA.SGA3.ExposeXI.SubgroupOrbits
import SGA.SGA3.ExposeXI.SubgroupTorsion
import SGA.SGA3.ExposeXI.WeylCount
import SGA.SGA3.ExposeXI.FiniteSubgroupsCounterexample
import SGA.SGA3.ExposeXI.AdicLimits
import SGA.SGA3.ExposeXI.FiniteSubgroupScheme
import SGA.SGA3.ExposeXI.CentralDescent
import SGA.SGA3.ExposeXI.SubgroupRigidity
import SGA.SGA3.ExposeXI.SubgroupRigidityLocus
import SGA.SGA3.ExposeXI.CentralizerQuasiAffine

/-!
# SGA 3, Exposé XI: representability criteria

Parts of XI §1 and 3.2.

See `notes/topics/sga3-open-items.md`; the docstrings say how each statement differs from SGA 3.
-/
