/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVI.Finiteness
import SGA.SGA4.ExposeVI.QuasiCompactObjects
import SGA.SGA4.ExposeVI.FiniteCoverings
import SGA.SGA4.ExposeVI.LocallyCoherent
import SGA.SGA4.ExposeVI.QuasiCompactArrows
import SGA.SGA4.ExposeVI.QuasiCompactInTopos
import SGA.SGA4.ExposeVI.CoherentInTopos
import SGA.SGA4.ExposeVI.AlgebraicTopoi
import SGA.SGA4.ExposeVI.SitesOfCoherentTopoi
import SGA.SGA4.ExposeVI.CoherentMorphisms
import SGA.SGA4.ExposeVI.NoetherianTopoi
import SGA.SGA4.ExposeVI.FilteredColimits
import SGA.SGA4.ExposeVI.CoherentSiteMorphisms
import SGA.SGA4.ExposeVI.CoherentIndObjects
import SGA.SGA4.ExposeVI.CohomologyFilteredColimits
import SGA.SGA4.ExposeVI.CohomologyOfCoherentObjects
import SGA.SGA4.ExposeVI.FibredCategoryColimits
import SGA.SGA4.ExposeVI.FibredCategoryColimitsBaseChange
import SGA.SGA4.ExposeVI.CartesianSections
import SGA.SGA4.ExposeVI.TotalSite
import SGA.SGA4.ExposeVI.LimitSite
import SGA.SGA4.ExposeVI.LimitSiteCoherent
import SGA.SGA4.ExposeVI.LimitIsomorphisms
import SGA.SGA4.ExposeVI.SectionsOfFibredTopos
import SGA.SGA4.ExposeVI.LimitSheaves
import SGA.SGA4.ExposeVI.LimitGlobalSections
import SGA.SGA4.ExposeVI.LimitAcyclic
import SGA.SGA4.ExposeVI.ComparisonOfExt
import SGA.SGA4.ExposeVI.FibreCohomology
import SGA.SGA4.ExposeVI.LimitAbelianSections
import SGA.SGA4.ExposeVI.LimitCohomology
import SGA.SGA4.ExposeVI.LimitInverseImages
import SGA.SGA4.ExposeVI.QuasiCompactExamples
import SGA.SGA4.ExposeVI.ClassifyingTopos
import SGA.SGA4.ExposeVI.PerfectTopoi
import SGA.SGA4.ExposeVI.SitesOfAlgebraicTopoi
import SGA.SGA4.ExposeVI.TopologicalSpaces
import SGA.SGA4.ExposeVI.EtaleSpaces
import SGA.SGA4.ExposeVI.InducedCoherentMorphisms
import SGA.SGA4.ExposeVI.FinitePresentationHom

/-!
# SGA 4, Exposé VI: finiteness conditions, limits of sites

* `Finiteness`: VI (Stacks 090H, 0738, 0GN3, 09YL, 09YP) and Deligne's theorem in site form (Stacks
  00YQ, 0DW0); the topos form (VI 9.0) stated (`DeligneStatement`). Coherent objects and topoi are
  defined; their theory (VI 1–3) is not formalized.
-/
