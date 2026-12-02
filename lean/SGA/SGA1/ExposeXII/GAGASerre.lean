/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProjectiveSpaceProof
import SGA.SGA1.ExposeXII.GAGAClosedImmersion
import SGA.SGA1.ExposeXII.GAGAHomProjective
import SGA.SGA1.ExposeXII.GAGAProjectiveChart

/-!
# SGA 1, Exposé XII, 4.3 and 4.4 for projective schemes (Serre's GAGA)

Serre's GAGA (GAGA, no. 12, théorèmes 1 and 2) for `X` projective over `ℂ`, assembled from:

* the Čech–Laurent comparison for the twisting sheaves `𝒪(d)` on `ℙⁿ`, Theorem B for the
  analytifications of coherent sheaves on the standard charts, and Serre's descending induction
  (`SGA.SGA1.ExposeXII.GAGAProjectiveSpaceProof`): XII.4.3 for coherent sheaves on `ℙⁿ`;
* the transfer along a closed immersion `X → ℙⁿ` (`GAGAClosedImmersion`): XII.4.3 for
  H-projective `X` (`ProjectiveCohomologyComparisonStatement`);
* `ℋom(F, G)^an ≅ ℋom(F^an, G^an)` and XII.4.3 in degree `0` (`GAGAHom`, `GAGAHomProjective`):
  full faithfulness of `F ↦ F^an` on coherent sheaves on H-projective `X` (part of XII.4.4).

The analytic input is the chart data of `(ℙⁿ)^an` (`ProjectiveSpaceChartData n`: holomorphic
functions on `φ⁻¹(D₊(x_I))` as homogeneous holomorphic functions on cones, Theorem B for `𝒪`
there), constructed in `SGA.SGA1.ExposeXII.GAGAProjectiveChart` (`projectiveSpaceChartData`).

## Main results

* `projectiveSpaceTwistComparisonStatement`, `projectiveSpaceAnalyticLerayStatement`: XII.4.3 for
  `𝒪(d)` on `ℙⁿ`, and Theorem B for `F^an` on the standard charts of `ℙⁿ`, `F` coherent.
* `projectiveCohomologyComparisonStatement`: XII.4.3 for projective `X`.
* `bijective_analytification_map_of_isHProjective`: `Hom(F, G) → Hom(F^an, G^an)` is bijective
  for coherent `F`, `G` on projective `X` (XII.4.4, full faithfulness, projective case).
* `projectiveCohomologyComparison_of_chartData`, `bijective_analytification_map_of_chartData`:
  the same from the chart data, which is how they are proved.

Not covered: XII.4.3 for proper non-projective `X` (needs Chow's lemma and the relative projective
case over an analytic base), XII.4.5 and XII.4.6. The essential surjectivity in XII.4.4 for
H-projective `X` is reduced to the Cartan–Serre finiteness theorem in degree one in
`GAGASerreEssSurj` (`projectiveCoherentEquivalence_of_cartanSerreFinitenessOne`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA1.ExposeXII

open AnalyticGluing LocallyRingedSpace.Modules

/-- XII.4.3 for projective `X` (Serre, GAGA, no. 12, théorème 1), given the analytic chart data
of every `(ℙⁿ)^an`: for `X` H-projective over `ℂ` and `F` coherent,
`Hᵖ(X, F) → Hᵖ(X^an, F^an)` is bijective for every `p`. -/
theorem projectiveCohomologyComparison_of_chartData (D : ∀ n, ProjectiveSpaceChartData n) :
    ProjectiveCohomologyComparisonStatement :=
  projectiveCohomologyComparison_of_projectiveSpace fun _ F _ p ↦
    bijective_pullbackCohomologyMap_projectiveSpace_of_chartData D F p

/-- XII.4.4, full faithfulness, for projective `X` (Serre, GAGA, no. 12, théorème 2), given the
analytic chart data of every `(ℙⁿ)^an`: for `X` H-projective over `ℂ` and coherent `F`, `G`, the
map `Hom(F, G) → Hom(F^an, G^an)` is bijective. -/
theorem bijective_analytification_map_of_chartData (D : ∀ n, ProjectiveSpaceChartData n)
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))]
    (F G : X.Modules) [F.IsCoherent] [G.IsCoherent] :
    Function.Bijective ((analytification X).map : (F ⟶ G) → _) :=
  bijective_analytification_map_of_projective' (projectiveCohomologyComparison_of_chartData D)
    X F G

/-- XII.4.3 for the twisting sheaves on `ℙⁿ` (Serre, GAGA, no. 12): for every `n`, `d` and `p`,
`Hᵖ(ℙⁿ, 𝒪(d)) → Hᵖ((ℙⁿ)^an, 𝒪(d)^an)` is bijective. -/
theorem projectiveSpaceTwistComparisonStatement : ProjectiveSpaceTwistComparisonStatement :=
  projectiveSpaceTwistComparison_of_chartData projectiveSpaceChartData

/-- Theorem B for the analytifications of coherent sheaves on the standard charts of `ℙⁿ`: `F^an`
is Leray-acyclic for the cover `φ⁻¹(D₊(xᵢ))` of `(ℙⁿ)^an`, for every coherent `F` on `ℙⁿ`. -/
theorem projectiveSpaceAnalyticLerayStatement : ProjectiveSpaceAnalyticLerayStatement :=
  projectiveSpaceAnalyticLeray_of_chartData' projectiveSpaceChartData

/-- **XII.4.3 for projective `X`** (Serre, GAGA, no. 12, théorème 1): for a `ℂ`-scheme `X`
H-projective over `ℂ` and a coherent `𝒪_X`-module `F`, the canonical map
`Hᵖ(X, F) → Hᵖ(X^an, F^an)` is bijective for every `p`. -/
theorem projectiveCohomologyComparisonStatement : ProjectiveCohomologyComparisonStatement :=
  projectiveCohomologyComparison_of_chartData projectiveSpaceChartData

/-- **XII.4.4, full faithfulness, for projective `X`** (Serre, GAGA, no. 12, théorème 2): for a
`ℂ`-scheme `X` H-projective over `ℂ` and coherent `𝒪_X`-modules `F`, `G`, the map
`Hom(F, G) → Hom(F^an, G^an)`, `u ↦ u^an`, is bijective. (SGA states XII.4.4 for proper `X`, with
essential surjectivity; neither is proved here.) -/
theorem bijective_analytification_map_of_isHProjective (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsHProjective (X ↘ Spec (.of ℂ))] (F G : X.Modules) [F.IsCoherent] [G.IsCoherent] :
    Function.Bijective ((analytification X).map : (F ⟶ G) → _) :=
  bijective_analytification_map_of_chartData projectiveSpaceChartData X F G

end SGA.SGA1.ExposeXII
