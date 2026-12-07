/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGACartanSerre
import SGA.SGA1.ExposeXII.MorphismComparisonPoints
import SGA.Foundations.Analytic.FiniteMapHomExt

/-!
# SGA 1, Exposé XII, 4.6: morphisms into `X''^an` over `X^an` are determined on direct images

For a finite morphism `f'' : X'' → X` of separated `ℂ`-schemes locally of finite type, `f''^an` is
a finite map (`AnalyticGluing.isFiniteMap_analyticMap`) and `X''^an` is Hausdorff
(`AnalyticGluing.t2Space_analyticSpace`). Hence a morphism `h : Y → X''^an` over `X^an` is
determined by the morphism of `𝒪_{X^an}`-algebras `(f''^an)_* 𝒪_{X''^an} → q_* 𝒪_Y` it induces
(`AnalyticGluing.eq_of_pushforward_analyticMap`, from
`AlgebraicGeometry.LocallyRingedSpace.hom_ext_of_pushforward`).

In SGA's proof of XII.4.6 (finite case, full faithfulness) this is the step identifying a given
`X^an`-morphism `h : X'^an → X''^an` with `g^an`, once `g : X' → X''` has been obtained by GAGA
from the algebra map `(f''_* 𝒪_{X''})^an ≅ (f''^an)_* 𝒪 → (f'^an)_* 𝒪 ≅ (f'_* 𝒪_{X'})^an`
induced by `h`. The comparison of direct images with analytification is not formalized yet.
-/

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

variable {X X'' : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [X''.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (X'' ↘ Spec (.of ℂ))] [IsSeparated (X'' ↘ Spec (.of ℂ))]
  (f'' : X'' ⟶ X) [f''.IsOver (Spec (.of ℂ))]

/-- Ingredient of XII.4.6 (finite case): for `f'' : X'' → X` finite, two morphisms
`h₁, h₂ : Y → X''^an` over `X^an` (with structure morphism `q : Y → X^an`) which induce the same
morphism `(f''^an)_* 𝒪_{X''^an} → q_* 𝒪_Y` (tested on germs: for every open `W ⊆ X^an` and section
`s` of `𝒪_{X''^an}` over `(f''^an)⁻¹(W)`, the germs of `h₁^* s` and `h₂^* s` agree at every point
of `Y`) are equal. -/
theorem eq_of_pushforward_analyticMap [IsFinite f''] {Y : LocallyRingedSpace.{0}}
    {q : Y ⟶ analyticSpace X} {h₁ h₂ : Y ⟶ analyticSpace X''}
    (e₁ : h₁ ≫ analyticMap f'' = q) (e₂ : h₂ ≫ analyticMap f'' = q)
    (H : ∀ (W : Opens (analyticSpace X))
      (s : (analyticSpace X'').presheaf.obj (op ((Opens.map (analyticMap f'').base).obj W)))
      (y : Y) (hy₁ : h₁.base y ∈ (Opens.map (analyticMap f'').base).obj W)
      (hy₂ : h₂.base y ∈ (Opens.map (analyticMap f'').base).obj W),
      (h₁.stalkMap y).hom ((analyticSpace X'').presheaf.germ _ _ hy₁ s) =
        (h₂.stalkMap y).hom ((analyticSpace X'').presheaf.germ _ _ hy₂ s)) :
    h₁ = h₂ :=
  have : T2Space (analyticSpace X'').toPresheafedSpace := t2Space_analyticSpace
  LocallyRingedSpace.hom_ext_of_pushforward (isFiniteMap_analyticMap f'').1.isClosedMap
    (isFiniteMap_analyticMap f'').2 e₁ e₂ H

end AnalyticGluing

end SGA.SGA1.ExposeXII
