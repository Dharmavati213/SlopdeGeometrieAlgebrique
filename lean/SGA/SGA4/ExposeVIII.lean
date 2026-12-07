/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVIII.TopologicalInvariance
import SGA.SGA4.ExposeVIII.GaloisCohomology
import SGA.SGA4.ExposeVIII.StrictlyLocal
import SGA.SGA4.ExposeVIII.StrictLocalization
import SGA.SGA4.ExposeVIII.FiniteMorphisms
import SGA.SGA4.ExposeVIII.ClosedImmersions
import SGA.SGA4.ExposeVIII.StrictlyLocalSections
import SGA.SGA4.ExposeVIII.HenselianRestriction
import SGA.SGA4.ExposeVIII.Immersions
import SGA.SGA4.ExposeVIII.OpenSubsets
import SGA.SGA4.ExposeVIII.SheafDescent
import SGA.SGA4.ExposeVIII.SupportedSheaves
import SGA.SGA4.ExposeVIII.Supports
import SGA.SGA4.ExposeVIII.FiniteDescent
import SGA.SGA4.ExposeVIII.UniversallySubmersiveDescent
import SGA.SGA4.ExposeVIII.StrictLocalizationComparison
import SGA.SGA4.ExposeVIII.SpecializationArrows
import SGA.SGA4.ExposeVIII.SubsheafDescent
import SGA.SGA4.ExposeVIII.InverseImageDataExists
import SGA.SGA4.ExposeVIII.ConservativePoints
import SGA.SGA4.ExposeVIII.StalkGaloisAction
import SGA.SGA4.ExposeVIII.StrictlyLocalStalk
import SGA.SGA4.ExposeVIII.CategoryOfGeometricPoints
import SGA.SGA4.ExposeVIII.IsomorphicStrictLocalizations
import SGA.SGA4.ExposeVIII.PointsWithFiniteClosure

/-!
# SGA 4, Exposé VIII: the étale cohomology of fields, strictly local schemes, finite morphisms

* `TopologicalInvariance`: VIII 1.1, 1.2 (integral radicial surjective morphisms);
* `GaloisCohomology`: VIII 2.2, 2.3 (per degree), 2.4 (étale cohomology of a field is Galois
  cohomology);
* `StrictlyLocal`, `StrictLocalization`: VIII 4.7, 4.8 (stalks as sections over strict
  localizations), 5.2 in SGA's form;
* `FiniteMorphisms`: VIII 5.5, 5.6 (finite direct images are exact; stalks);
* `ClosedImmersions`: VIII 6.3 (sheaves supported on a closed subscheme).

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale` (`AbelianSheaves`, `BoundedSite`, `CoefficientUniverse`,
`CohomologicalDimension`, `CompactSupport`); see `notes/topics/sga4-plan.md` and the SGA 4
section of `lean/SGA/SGA1/CONVENTIONS.md`.
-/
