/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXIV.AffineLefschetz
import SGA.SGA4.ExposeXIV.Finiteness
import SGA.SGA4.ExposeXIV.FiniteCohomology
import SGA.SGA4.ExposeXIV.ConstructibleDirectImage
import SGA.SGA4.ExposeXIV.HyperplaneSections
import SGA.SGA4.ExposeXIV.NotConstructible
import SGA.SGA4.ExposeXIV.ProperConstantDirectImage
import SGA.SGA4.ExposeXIV.ConstructibleDirectImageQcqs
import SGA.SGA4.ExposeXIV.ConstructibleDirectImageAnyBase
import SGA.SGA4.ExposeXIV.ConstructibleModulesAnyBase

/-!
# SGA 4, Exposé XIV: finiteness and the affine Lefschetz theorem

* `AffineLefschetz`: XIV 3.1 (`R^q f_*` of an affine morphism over a field) and XIV 3.2 (Artin
  vanishing, `cd X ≤ dim X` for `X` affine of finite type over a separably closed field), also over
  an arbitrary field (Stacks 0F0V, 0F0X);
* `Finiteness`, `FiniteCohomology`: XIV 1.1 for sheaves of modules, and XIV 1.2.

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale` (`AbelianSheaves`, `BoundedSite`, `CoefficientUniverse`,
`CohomologicalDimension`, `CompactSupport`); see `notes/topics/sga4-plan.md` and the SGA 4
section of `lean/SGA/SGA1/CONVENTIONS.md`.
-/
