/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.CoveringAlgebra
import SGA.SGA1.ExposeXII.GAGACartanSerre
import SGA.Foundations.Analytic.LocalHomeomorphSpace
import SGA.Foundations.Analytic.RiemannSurfacePunctures

/-!
# SGA 1, Exposé XII, 5.1: the analytic structure of a finite covering of `X^an`

SGA 1 XII.5.1 identifies the finite étale coverings of the analytic space `X^an` with the finite
topological coverings of `X(ℂ)`: "the analytic structure lifts uniquely along a local
homeomorphism". For a separated `ℂ`-scheme `X` locally of finite type and a finite covering
`E → X(ℂ)`:

* `AnalyticGluing.coveringAnalyticSpace E = (E, p⁻¹ 𝒪_{X^an})`
  (`LocallyRingedSpace.ofLocalHomeomorph`), with `coveringAnalyticMap E` to `X^an`;
* it is a complex analytic space (`isAnalyticSpaceOver_coveringAnalyticSpace`), and
  `coveringAnalyticMap E` is finite (`isFiniteMap_coveringAnalyticMap`) and a local isomorphism
  (`isLocalIsomorphism_coveringAnalyticMap`): a finite étale analytic space over `X^an`;
* uniqueness: every local isomorphism `q : Y → X^an` is isomorphic over `X^an` to
  `LocallyRingedSpace.ofLocalHomeomorph q.base`
  (`LocallyRingedSpace.ofLocalHomeomorphIsoOfIsLocalIsomorphism`);
* the direct image of its structure sheaf is the algebra `coveringAlgebra E` used for XII.5.1
  (sections: `LocallyRingedSpace.coveringSectionsEquiv`).

Not proved: that for `X' → X` finite étale, `X'^an → X^an` is a local isomorphism (XII.3.1 (iii)
with "étale" as local isomorphism), which is what identifies `coveringAnalyticSpace (X'(ℂ))`
with `X'^an` (the last clause of XII.4.6 in the étale case).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] (E : TopCat.FiniteCovering (TopCat.of (SchemePoints ℂ X)))

/-- XII.5.1: a finite covering `E` of `X(ℂ)` with its analytic structure `p⁻¹ 𝒪_{X^an}` lifted
from `X^an` along the covering map. -/
def coveringAnalyticSpace : LocallyRingedSpace.{0} := ofLocalHomeomorph (coveringMap E)

/-- XII.5.1: the projection of `coveringAnalyticSpace E` to `X^an`. -/
def coveringAnalyticMap : coveringAnalyticSpace E ⟶ analyticSpace X :=
  toBaseOfLocalHomeomorph (coveringMap E)

/-- XII.5.1: the projection `E → X^an` is a local isomorphism of locally ringed spaces. -/
theorem isLocalIsomorphism_coveringAnalyticMap : IsLocalIsomorphism (coveringAnalyticMap E) :=
  isLocalIsomorphism_toBaseOfLocalHomeomorph (isCoveringMap_coveringMap E).isLocalHomeomorph

/-- XII.5.1: the projection `E → X^an` is finite (proper with finite fibres). -/
theorem isFiniteMap_coveringAnalyticMap : IsFiniteMap (coveringAnalyticMap E) :=
  isFiniteMap_toBaseOfLocalHomeomorph
    ((isCoveringMap_coveringMap E).isProperMap_of_finite (finite_coveringMap_preimage E))
    (finite_coveringMap_preimage E)

/-- XII.5.1: `E`, with the structure sheaf lifted from `X^an`, is a complex analytic space. -/
theorem isAnalyticSpaceOver_coveringAnalyticSpace :
    IsAnalyticSpaceOver ℂ (coveringAnalyticSpace E)
      (coveringAnalyticMap E ≫ structureMorphism X) :=
  isAnalyticSpaceOver_ofLocalHomeomorph isAnalyticSpaceOver_analyticSpace
    (isCoveringMap_coveringMap E).isLocalHomeomorph

end AnalyticGluing

end SGA.SGA1.ExposeXII
