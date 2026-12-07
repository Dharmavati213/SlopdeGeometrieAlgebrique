/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RiemannHigherNormal
import SGA.SGA1.ExposeXII.GAGAFiniteEtale

/-!
# SGA 1, Exposé XII, 5.1, with finite étale coverings of the analytic space

For a separated scheme `X` locally of finite type over `ℂ`, `X' ↦ X'^an` is an equivalence between the finite
étale coverings of `X` and the finite étale coverings of the analytic space `X^an`:
`AnalyticGluing.analyticRiemannExistence`. This is XII.5.1 as SGA states it. It follows from the topological
form `schemeRiemannExistenceStatement`, because a finite étale covering of `X^an` is a finite topological
covering with the analytic structure of `X^an`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

/-- **XII.5.1** (Riemann existence theorem), with finite étale coverings of the analytic space `X^an`, for `X`
separated and locally of finite type over `ℂ`:

* if `f' : X' → X` is finite étale, then `f'^an : X'^an → X^an` is finite and a local isomorphism;
* for `X'`, `X''` finite étale over `X`, `g ↦ g^an` is a bijection from the `X`-morphisms `X' → X''` to the
  `X^an`-morphisms `X'^an → X''^an`;
* every Hausdorff space `Y` with a finite morphism `p : Y → X^an` which is a local isomorphism is isomorphic
  over `X^an` to `X'^an`, for some `X'` finite étale over `X`.

Differences from SGA: `X` is separated, because `X^an` is built here for separated `X` only; "finite" means
proper with finite fibres and "étale" means local isomorphism; the equivalence is written out as full
faithfulness and essential surjectivity; universe `0`. -/
theorem analyticRiemannExistence (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))] :
    (∀ (X' : Scheme.{0}) [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
      [IsSeparated (X' ↘ Spec (.of ℂ))] (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))] [IsFinite f']
      [Etale f'], IsFiniteMap (analyticMap f') ∧ IsLocalIsomorphism (analyticMap f')) ∧
    (∀ (X' X'' : Scheme.{0}) [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
      [IsSeparated (X' ↘ Spec (.of ℂ))] [X''.Over (Spec (.of ℂ))]
      [LocallyOfFiniteType (X'' ↘ Spec (.of ℂ))] [IsSeparated (X'' ↘ Spec (.of ℂ))]
      (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))] (f'' : X'' ⟶ X) [f''.IsOver (Spec (.of ℂ))]
      [IsFinite f''] [Etale f''], Function.Bijective (analyticMapOver f' f'')) ∧
    ∀ (Y : LocallyRingedSpace.{0}) [T2Space Y] (p : Y ⟶ analyticSpace X), IsFiniteMap p →
      IsLocalIsomorphism p →
      ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of ℂ)))
        (_ : LocallyOfFiniteType (X' ↘ Spec (.of ℂ))) (_ : IsSeparated (X' ↘ Spec (.of ℂ)))
        (f' : X' ⟶ X) (_ : f'.IsOver (Spec (.of ℂ))) (e : Y ≅ analyticSpace X'),
        (IsFinite f' ∧ Etale f') ∧ e.hom ≫ analyticMap f' = p := by
  have := schemeRiemannExistenceStatement X
  exact ⟨fun X' _ _ _ f' _ _ _ ↦
      ⟨isFiniteMap_analyticMap f', isLocalIsomorphism_analyticMap_of_etale f'⟩,
    fun X' X'' _ _ _ _ _ _ f' _ f'' _ _ _ ↦ bijective_analyticMapOver_of_etale f' f'',
    fun Y _ p hp hl ↦ exists_iso_analyticSpace_of_isLocalIsomorphism p hp hl⟩

end AnalyticGluing

end SGA.SGA1.ExposeXII
