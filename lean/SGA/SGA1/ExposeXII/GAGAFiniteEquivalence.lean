/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAFiniteEssSurj
import SGA.Foundations.Analytic.FiniteMapGrauert

/-!
# SGA 1, Exposé XII, 4.6 for H-projective `X`

For `X` H-projective over `ℂ`, the functor `X' ↦ X'^an` is an equivalence from finite `X`-schemes to
Hausdorff analytic spaces finite over `X^an`
(`finiteAnalyticEquivalenceAt_false_of_isHProjective`, the finite, ramified case). With the étale
case (`finiteAnalyticEquivalenceAt_true_of_isHProjective`), this is XII.4.6 for H-projective `X`
(`finiteAnalyticEquivalenceAt_of_isHProjective`). SGA states it for every proper `X`; this is not
proved here.

The new input is Grauert's finite mapping theorem for structure sheaves: `p_* 𝒪_Y` is coherent for
`p : Y → X^an` finite (`AnalyticGeometry.isFinitePresentation_pushforward_unit`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

open AnalyticGluing

/-- XII.4.6, finite case, essential surjectivity for one space (`X` H-projective over `ℂ`; SGA: `X`
proper): every Hausdorff analytic space `Y` finite over `X^an` is `X'^an` over `X^an` for a finite
`X`-scheme `X'`. -/
theorem AnalyticGluing.exists_iso_analyticSpace_of_isFiniteMap (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))] {Y : LocallyRingedSpace.{0}}
    [T2Space Y] (p : Y ⟶ analyticSpace X)
    (hY : IsAnalyticSpaceOver ℂ Y (p ≫ structureMorphism X)) (hp : IsFiniteMap p) :
    ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of ℂ)))
      (_ : LocallyOfFiniteType (X' ↘ Spec (.of ℂ))) (_ : IsSeparated (X' ↘ Spec (.of ℂ)))
      (f' : X' ⟶ X) (_ : f'.IsOver (Spec (.of ℂ))) (e : Y ≅ analyticSpace X'),
      IsFinite f' ∧ e.hom ≫ analyticMap f' = p :=
  have : T2Space Y.toPresheafedSpace := ‹T2Space Y›
  exists_iso_analyticSpace_of_isFinitePresentation X p hY hp
    (isFinitePresentation_pushforward_unit isAnalyticSpaceOver_analyticSpace hY hp)

/-- **XII.4.6, finite (ramified) case, for `X` H-projective over `ℂ`** (SGA: `X` proper): the
functor `X' ↦ X'^an` is an equivalence from finite `X`-schemes to Hausdorff analytic spaces finite
over `X^an`. -/
theorem finiteAnalyticEquivalenceAt_false_of_isHProjective (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))] :
    FiniteAnalyticEquivalenceAt X false :=
  (finiteAnalyticEquivalenceAt_false_iff_of_isHProjective X).mpr fun _ p hY _ hp ↦
    exists_iso_analyticSpace_of_isFiniteMap X p hY hp

/-- **XII.4.6 for `X` H-projective over `ℂ`** (SGA: `X` proper), the finite case (`etale = false`)
and the finite étale case (`etale = true`). -/
theorem finiteAnalyticEquivalenceAt_of_isHProjective (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))]
    (etale : Bool) : FiniteAnalyticEquivalenceAt X etale := by
  cases etale
  · exact finiteAnalyticEquivalenceAt_false_of_isHProjective X
  · exact finiteAnalyticEquivalenceAt_true_of_isHProjective X

end SGA.SGA1.ExposeXII
