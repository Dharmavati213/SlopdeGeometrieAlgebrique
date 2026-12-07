/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.Constructible
import SGA.SGA4.ExposeIX.KummerTheory
import SGA.SGA4.ExposeIX.TraceMethod
import SGA.SGA4.ExposeIX.Stratification
import SGA.SGA4.ExposeIX.LimitsConstructible
import SGA.SGA4.ExposeIX.CurveRootsOfUnity
import SGA.SGA4.ExposeIX.ConstructibleModules
import SGA.SGA4.ExposeIX.ConstructibleSets
import SGA.SGA4.ExposeIX.ConstructibleSetsFunctoriality
import SGA.SGA4.ExposeIX.NoetherianSets
import SGA.SGA4.ExposeIX.TorsionSheaves
import SGA.SGA4.ExposeIX.Presentations
import SGA.SGA4.ExposeIX.SpecializationMaps
import SGA.SGA4.ExposeIX.FiniteEmbedding
import SGA.SGA4.ExposeIX.ConstantSheafFirstCohomology
import SGA.SGA4.ExposeIX.UnibranchFirstCohomology
import SGA.SGA4.ExposeIX.GeometricallyUnibranch
import SGA.SGA4.ExposeIX.TorsionSheavesOnSites
import SGA.SGA4.ExposeIX.IndLGroupSheaves
import SGA.SGA4.ExposeIX.NoetherianSheaves
import SGA.SGA4.ExposeIX.LocallyNoetherianCriterion
import SGA.SGA4.ExposeIX.LocallyConstantMorphisms
import SGA.SGA4.ExposeIX.TopDegreeReduction
import SGA.SGA4.ExposeIX.ConstructibleLocal

/-!
# SGA 4, Exposé IX: constructible sheaves; cohomology of curves

* `Constructible`: constructible sheaves of `Λ`-modules (parts of IX 2.3–2.14);
* `Stratification`, `LimitsConstructible`: IX 2.4 (i) and 2.7.4 for modules;
* `CurveRootsOfUnity`: parts of IX 4.5–4.7 (curves over an algebraically closed field);
* `KummerTheory`: IX 3.2, 3.3, 3.5 (Kummer and Artin–Schreier theory);
* `TraceMethod`: IX 5.2, 5.7.

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale`; see `notes/topics/sga4-plan.md`. The docstrings say how
each statement differs from SGA's.
-/
