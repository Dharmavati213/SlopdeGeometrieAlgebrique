/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAValues

/-!
# SGA 1, Exposé XII, 1.1: values of analytic functions are continuous; values of germs

For a separated `ℂ`-scheme `X` locally of finite type and a section `s` of `𝒪_{X^an}` over an open
`W`, the function `x ↦ s(x)` on `W` is continuous (`AnalyticGluing.continuous_value`): in a chart
it is the value of an analytic function on an open subset of `ℂᵐ`. Values are compatible with
restriction, so they factor through the stalks: `AnalyticGluing.stalkValue x : 𝒪_{X^an,x} → ℂ`
(`stalkValue_germ`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry AnalyticGeometry Topology Filter
  CategoryTheory.Limits

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open AffineAnalytification SchemePoints

attribute [local instance] sectionsAlgebra finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]

/-- The values of a section of `𝒪_{U^an}` over `W` form a continuous function on `W`: near each
point, the section is the class of a single analytic function `g`, and its values are those of
`g`. -/
lemma continuous_chartValue {U : X.affineOpens} {W : Opens (chart X U)}
    (t : (chart X U).presheaf.obj (op W)) : Continuous fun y : W ↦ chartValue t y.1 y.2 := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨V, hyV, iVW, g, hg, htg⟩ := t.2 y
  have hV : {z : W | z.1 ∈ V} ∈ 𝓝 y :=
    (V.isOpen.preimage continuous_subtype_val).mem_nhds hyV
  have hcont : ContinuousAt (fun z : W ↦ g z.1.1) y := by
    have h₁ : ContinuousAt g y.1.1 := (hg ⟨y.1, hyV⟩).continuousAt
    exact ContinuousAt.comp (f := fun z : W ↦ z.1.1) h₁
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  refine hcont.congr (eventuallyEq_of_mem hV fun z hz ↦ ?_)
  have h := htg ⟨z.1, hz⟩
  change g _ = (polynomialModel (presentationPolys ℂ Γ(X, U))).evalFiber z.1 (t.1 ⟨z.1, z.2⟩)
  change t.1 ⟨z.1, z.2⟩ = _ at h
  rw [h, LocalModelData.evalFiber_classOf]

variable [IsSeparated (X ↘ Spec (.of ℂ))]

/-- XII.1.1: the values of a section of `𝒪_{X^an}` over `W` form a continuous function on `W`. -/
theorem continuous_value {W : Opens (analyticSpace X).carrier}
    (s : (analyticSpace X).presheaf.obj (op W)) : Continuous fun x : W ↦ value s x.1 x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, hx⟩
  obtain ⟨U, y, rfl⟩ := ι_jointly_surjective x
  have he := (isOpenEmbedding_ι_base U).restrictPreimage (W : Set (analyticSpace X).carrier)
  have hc : (fun x : W ↦ value s x.1 x.2) ∘ (W : Set (analyticSpace X).carrier).restrictPreimage
      (ι U).base = fun z : (Opens.map (ι U).base).obj W ↦
        chartValue ((ι U).c.app (op W) s) z.1 z.2 := by
    funext z
    exact value_ι s U z.1 z.2
  refine (he.continuousAt_iff (g := fun x : W ↦ value s x.1 x.2)
    (x := (⟨y, hx⟩ : (ι U).base ⁻¹' (W : Set (analyticSpace X).carrier)))).mp ?_
  rw [hc]
  exact (continuous_chartValue _).continuousAt

/-- The cocone on the neighbourhood diagram of `x` given by the values at `x`. -/
def valueCocone (x : analyticSpace X) :
    Cocone ((OpenNhds.inclusion x).op ⋙ (analyticSpace X).presheaf) where
  pt := CommRingCat.of ℂ
  ι :=
    { app W := CommRingCat.ofHom (valueHom W.unop.1 x W.unop.2)
      naturality W W' i := by
        ext s
        exact value_res (leOfHom i.unop) s x W'.unop.2 }

/-- The value at `x` of a germ of analytic function at `x`. -/
def stalkValue (x : analyticSpace X) : (analyticSpace X).presheaf.stalk x →+* ℂ :=
  (colimit.desc ((OpenNhds.inclusion x).op ⋙ (analyticSpace X).presheaf) (valueCocone x)).hom

@[simp] lemma stalkValue_germ {W : Opens (analyticSpace X).carrier} (x : analyticSpace X)
    (hx : x ∈ W) (s : (analyticSpace X).presheaf.obj (op W)) :
    stalkValue x ((analyticSpace X).presheaf.germ W x hx s) = value s x hx := by
  change (colimit.ι ((OpenNhds.inclusion x).op ⋙ (analyticSpace X).presheaf) (op ⟨W, hx⟩) ≫
    colimit.desc _ (valueCocone x)) s = _
  rw [colimit.ι_desc]
  rfl

end AnalyticGluing

end SGA.SGA1.ExposeXII
