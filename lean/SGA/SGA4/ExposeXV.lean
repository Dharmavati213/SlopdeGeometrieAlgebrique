/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXV.LocalAcyclicity
import SGA.SGA4.ExposeXV.QuasiFinite
import SGA.SGA4.ExposeXV.SplitAlongHypersurface
import SGA.SGA4.ExposeXV.FlatMorphisms
import SGA.SGA4.ExposeXV.LocalAsphericity
import SGA.SGA4.ExposeXV.AsphericalMorphisms
import SGA.SGA4.ExposeXV.AffineSpace
import SGA.SGA4.ExposeXV.AsphericalComposition
import SGA.SGA4.ExposeXV.HenselizedPolynomials
import SGA.SGA4.ExposeXV.UniversallyOpenMorphisms
import SGA.SGA4.ExposeXV.UniversallyOpenConverse

/-!
# SGA 4, Exposé XV: acyclic morphisms

* `LocalAcyclicity`: XV 2.1 and XV 4.1 for abelian coefficients (XV 2.1 in the Stacks library's
  derived form, not shown equivalent to SGA's definition).

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale`; see `notes/topics/sga4-plan.md`. The docstrings say how
each statement differs from SGA's.
-/
