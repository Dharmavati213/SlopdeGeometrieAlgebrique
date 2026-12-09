/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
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
import SGA.SGA4.ExposeXVI.AsphericalLimits
import SGA.SGA4.ExposeXVI.CurveScalarExtension
import SGA.SGA4.ExposeXVI.UnionSmoothConnected
import SGA.SGA4.ExposeXVI.FieldExtensionLocal
import SGA.SGA4.ExposeXVI.FieldProductAspherical
import SGA.SGA4.ExposeXVI.FieldExtensionGroups
import SGA.SGA4.ExposeXVI.FieldProductGeneral
import SGA.SGA4.ExposeXVI.FieldExtensionCohomology
import SGA.SGA4.ExposeXVI.MilnorFibresAllPoints
import SGA.SGA4.ExposeXVI.SmoothBaseChangeGroups
import SGA.SGA4.ExposeXVI.SmoothBaseChangeNear
import SGA.SGA4.ExposeXVI.FieldExtensionAspherical
import SGA.SGA4.ExposeXVI.CoveringsDenseOpen
import SGA.SGA4.ExposeXVI.RelativePurity
import SGA.SGA4.ExposeXVI.RelativePuritySections
import SGA.SGA4.ExposeXVI.RelativePurityTorsors
import SGA.SGA4.ExposeXVI.SmoothBaseChangeSheaf
import SGA.SGA4.ExposeXVI.FieldInvarianceAnyScheme
import SGA.SGA4.ExposeXVI.FieldInvarianceSheaves
import SGA.SGA4.ExposeXVI.AbhyankarCoverDense
import SGA.SGA4.ExposeXVI.AbhyankarCoverSmooth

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
