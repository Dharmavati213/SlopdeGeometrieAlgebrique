/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVI.SmoothBaseChange
import SGA.SGA4.ExposeXVI.ProperSmoothAndPurity
import SGA.SGA4.ExposeXVI.ConnectedBase
import SGA.SGA4.ExposeXVI.FieldExtensionSections
import SGA.SGA4.ExposeXVI.FibrewiseDenseOpen
import SGA.SGA4.ExposeXVI.FibrewiseDenseClopen
import SGA.SGA4.ExposeXVI.ProperLocallyAcyclicGroups
import SGA.SGA4.ExposeXVI.ProperSmoothGroups

/-!
# SGA 4, Exposé XVI: the smooth base change theorem and applications

* `SmoothBaseChange`: XVI 1.2 for abelian sheaves in every degree (Stacks 0EYU), XVI 1.6, and XVI
  2.3 for smooth proper morphisms;
* `ProperSmoothAndPurity`: XVI 2.2 for modules, and XVI 3.7 over an algebraically closed field with
  `ℤ/ℓ` coefficients.

Built on mathlib's small étale site with the Stacks Project in Lean's abelian layer, through the
dictionaries in `SGA.Foundations.Etale`; see `notes/topics/sga4-plan.md`. The docstrings say how
each statement differs from SGA's.
-/
