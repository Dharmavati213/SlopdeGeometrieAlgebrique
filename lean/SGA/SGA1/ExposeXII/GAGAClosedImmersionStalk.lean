/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.AnalyticGluingMap
import SGA.Foundations.Analytic.PresentationSurjective

/-!
# SGA 1, Exposé XII, 3.2: `f^an` is surjective on stalks for a closed immersion `f`

For a closed immersion `f : X → Y` of separated `ℂ`-schemes locally of finite type, the stalk maps
`𝒪_{Y^an, f^an(x)} → 𝒪_{X^an, x}` of `f^an = analyticMap f` are surjective
(`surjective_stalkMap_analyticMap_of_isClosedImmersion`): this is the part of "`f^an` is a closed
immersion of analytic spaces" ([SGA 1, XII.3.2]; [Serre, *GAGA*, §2]) concerning structure sheaves.

Proof: for an affine open `V ∋ f(x)` of `Y`, `U = f⁻¹(V)` is affine and `Γ(Y, V) → Γ(X, U)` is
surjective; on the chart `U^an`, `f^an` is `U^an → V^an ⊆ Y^an` (`ι_analyticMap`), and the
analytification of a surjection of finitely presented algebras is surjective on stalks
(`AnalyticGeometry.surjective_stalkMap_analytificationMap`); the charts are open immersions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry Topology

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open AffineAnalytification LocallyRingedSpaceComparison SchemePoints

attribute [local instance] sectionsAlgebra finitePresentation_sections

/-- A composite of morphisms of locally ringed spaces with surjective stalk maps has surjective
stalk maps. -/
lemma surjective_stalkMap_comp {A B C : LocallyRingedSpace.{0}} (φ : A ⟶ B) (ψ : B ⟶ C) (a : A)
    (hφ : Function.Surjective (φ.stalkMap a).hom)
    (hψ : Function.Surjective (ψ.stalkMap (φ.base a)).hom) :
    Function.Surjective ((φ ≫ ψ).stalkMap a).hom := by
  have key : ((φ ≫ ψ).stalkMap a).hom = (φ.stalkMap a).hom.comp (ψ.stalkMap (φ.base a)).hom := by
    rw [LocallyRingedSpace.stalkMap_comp]
    rfl
  rw [key]
  exact hφ.comp hψ

/-- If `ι` is an open immersion and `ι ≫ ψ` has a surjective stalk map at `a`, then `ψ` has a
surjective stalk map at `ι(a)`. -/
lemma surjective_stalkMap_of_isOpenImmersion_comp {A B C : LocallyRingedSpace.{0}} (ι : A ⟶ B)
    [LocallyRingedSpace.IsOpenImmersion ι] (ψ : B ⟶ C) (a : A)
    (h : Function.Surjective ((ι ≫ ψ).stalkMap a).hom) :
    Function.Surjective (ψ.stalkMap (ι.base a)).hom := by
  intro t
  obtain ⟨w, hw⟩ := h ((ι.stalkMap a).hom t)
  refine ⟨w, (bijective_stalkMap_of_isOpenImmersion ι a).injective ?_⟩
  rw [← hw, LocallyRingedSpace.stalkMap_comp]
  rfl

section Chart

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] (f : X ⟶ Y)
  [f.IsOver (Spec (.of ℂ))]

/-- For affine opens `U ⊆ f⁻¹(V)` with `Γ(Y, V) → Γ(X, U)` surjective, the stalk maps of the chart
morphism `U^an → V^an` are surjective. -/
theorem surjective_stalkMap_chartHom {U : X.affineOpens} {V : Y.affineOpens}
    (e : (U : X.Opens) ≤ f ⁻¹ᵁ V) (he : Function.Surjective (f.appLE V U e).hom)
    (y : chart X U) : Function.Surjective ((chartHom f e).stalkMap y).hom := by
  have hsurj : Function.Surjective (presentedHom (appLEAlgHom (K := ℂ) f e)) :=
    (presentationEquiv ℂ Γ(X, U)).symm.surjective.comp
      (he.comp (presentationEquiv ℂ Γ(Y, V)).surjective)
  exact surjective_stalkMap_analytificationMap _ hsurj y

end Chart

/-- **XII.3.2** (structure sheaves): for a closed immersion `f : X → Y` of separated `ℂ`-schemes
locally of finite type, the stalk maps `𝒪_{Y^an, f^an(x)} → 𝒪_{X^an, x}` of `f^an` are surjective.

Differences from SGA: `X` and `Y` are assumed separated (as in the construction of `X^an`); only
the surjectivity of the stalk maps is stated here, not that `f^an` is a closed embedding on
points. -/
theorem surjective_stalkMap_analyticMap_of_isClosedImmersion
    {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
    [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))] [IsClosedImmersion f] (x : analyticSpace X) :
    Function.Surjective ((analyticMap f).stalkMap x).hom := by
  -- an affine open `V` of `Y` containing the image of the closed point under `x`
  obtain ⟨_, ⟨V, hV, rfl⟩, hpV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f ((toScheme X).base x))) isOpen_univ
  let V' : Y.affineOpens := ⟨V, hV⟩
  let U : X.affineOpens := ⟨f ⁻¹ᵁ V, hV.preimage f⟩
  have e : (U : X.Opens) ≤ f ⁻¹ᵁ V' := le_rfl
  -- `x` lies on the chart `U^an`
  have hp : (toScheme X).base x ∈ closedPoints X :=
    (range_toScheme_base (X := X)) ▸ Set.mem_range_self x
  obtain ⟨x', hx'⟩ := closedPoints_inter_subset_range_chartToScheme_base U ⟨hp, hpV⟩
  have hxx' : (ι U).base x' = x := injective_toScheme_base (by
    rw [← comp_base_apply', ι_toScheme]
    exact hx')
  rw [← hxx']
  refine surjective_stalkMap_of_isOpenImmersion_comp (ι U) (analyticMap f) x' ?_
  rw [ι_analyticMap f e]
  -- `Γ(Y, V) → Γ(X, f⁻¹(V))` is surjective
  have happ : f.appLE (V' : Y.Opens) (U : X.Opens) e = f.app V := f.appLE_eq_app
  have he : Function.Surjective (f.appLE (V' : Y.Opens) (U : X.Opens) e).hom := by
    rw [happ]
    exact f.app_surjective V hV
  exact surjective_stalkMap_comp _ _ x' (surjective_stalkMap_chartHom f e he x')
    (bijective_stalkMap_of_isOpenImmersion (ι V') _).surjective

end AnalyticGluing

end SGA.SGA1.ExposeXII
