/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.AnalyticAffine

/-!
# SGA 1, Exposé XII, 1.1: local models whose zero set is the whole space

A local model `Z(f) ⊆ U ⊆ E` (`AnalyticGeometry.LocalModelData`) whose zero set is all of `E`
(for instance a local model with no equations and `U = E`) is the normed space `E` with its sheaf
of analytic functions (`AnalyticGeometry.modelSpace`): its sections are families of classes in
`𝒪_{E,x}/(f)`, and evaluating these classes gives the analytic functions
(`AffineAnalytification.modelSpaceSectionEquiv`). We prove this up to a continuous linear
equivalence `L : E' ≃L[𝕜] E` (`AffineAnalytification.modelSpaceIso`), on sections given by
evaluation of classes (`modelSpaceIso_hom_c_app_apply`).

This is used in `GAGAAffineSpace.lean` to show that the analytic space of affine space is `𝕜^τ`
(`AffineAnalytification.affineSpaceIso`), the input for the charts `φ⁻¹(D₊(xᵢ)) ≅ ℂⁿ` of `(ℙⁿ)^an`
in Serre's GAGA (XII.4.3 on `ℙⁿ`, `GAGAProjectiveChart.lean`).
-/

noncomputable section

open CategoryTheory Topology TopologicalSpace Opposite Filter AnalyticGeometry AlgebraicGeometry

namespace SGA.SGA1.ExposeXII

namespace AffineAnalytification

/-! ### Local models whose zero set is the whole space -/

section ModelSpace

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E E' : Type}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  (D : LocalModelData 𝕜 E) (hD : ∀ x, x ∈ D.zeroSet) (L : E' ≃L[𝕜] E)

/-- For a local model `D` on `E` whose zero set is `E`, a continuous linear equivalence
`L : E' ≃ E` is a homeomorphism of `E'` onto the underlying space of `D`. -/
def modelSpaceHomeomorph : E' ≃ₜ D.zeroSet where
  toFun z := ⟨L z, hD _⟩
  invFun x := L.symm x
  left_inv z := L.symm_apply_apply z
  right_inv _ := Subtype.ext (L.apply_symm_apply _)
  continuous_toFun := L.continuous.subtype_mk _
  continuous_invFun := L.symm.continuous.comp continuous_subtype_val

omit [CompleteSpace 𝕜] in
@[simp] lemma coe_modelSpaceHomeomorph (z : E') :
    (modelSpaceHomeomorph D hD L z : E) = L z := rfl

omit [CompleteSpace 𝕜] in
@[simp] lemma modelSpaceHomeomorph_symm_apply (x : D.zeroSet) :
    (modelSpaceHomeomorph D hD L).symm x = L.symm x := rfl

/-- The homeomorphism `modelSpaceHomeomorph`, as an isomorphism of topological spaces. -/
def modelSpaceBase : TopCat.of E' ≅ TopCat.of D.zeroSet :=
  TopCat.isoOfHomeo (modelSpaceHomeomorph D hD L)

omit [CompleteSpace 𝕜] in
@[simp] lemma modelSpaceBase_hom_apply (z : E') :
    (modelSpaceBase D hD L).hom z = modelSpaceHomeomorph D hD L z := rfl

/-- The function `z ↦ s(L z)(L z)` attached to a section `s` of a local model `D` whose zero set
is the whole space is analytic. -/
lemma isAnalyticOn_evalFiber (W : Opens (TopCat.of D.zeroSet)) (s : D.presheaf.obj (op W)) :
    IsAnalyticOn 𝕜 (fun z : ((Opens.map (modelSpaceBase D hD L).hom).obj W : Opens E') ↦
      D.evalFiber _ (s.1 ⟨modelSpaceHomeomorph D hD L z, z.2⟩)) := by
  refine isAnalyticOn_of_forall (Opens.isOpen _) _ fun x ↦ ?_
  obtain ⟨V, hxV, i, g, hg, hsg⟩ := s.2 ⟨modelSpaceHomeomorph D hD L x, x.2⟩
  refine ⟨g ∘ L, AnalyticAt.comp (g := g) (f := ⇑L) (hg ⟨_, hxV⟩)
    ((L : E' →L[𝕜] E).analyticAt _), ?_⟩
  have hV : IsOpen {y : E' | modelSpaceHomeomorph D hD L y ∈ V} :=
    V.2.preimage (modelSpaceHomeomorph D hD L).continuous
  filter_upwards [hV.mem_nhds hxV] with y hyV hy
  have h := hsg ⟨modelSpaceHomeomorph D hD L y, hyV⟩
  change s.1 ⟨modelSpaceHomeomorph D hD L y, hy⟩ = _ at h
  rw [h, LocalModelData.evalFiber_classOf]
  rfl

/-- Sections of a local model `D` whose zero set is the whole space `E`, as analytic functions:
`s ↦ (z ↦ s(L z)(L z))`, for a continuous linear equivalence `L : E' ≃ E`. -/
def modelSpaceSectionHom (W : Opens (TopCat.of D.zeroSet)) :
    D.presheaf.obj (op W) →+*
      analyticSections 𝕜 ((Opens.map (modelSpaceBase D hD L).hom).obj W : Opens E') where
  toFun s := ⟨fun z ↦ D.evalFiber _ (s.1 ⟨modelSpaceHomeomorph D hD L z, z.2⟩),
    isAnalyticOn_evalFiber D hD L W s⟩
  map_one' := Subtype.ext <| funext fun _ ↦ map_one (D.evalFiber _)
  map_mul' _ _ := Subtype.ext <| funext fun _ ↦ map_mul (D.evalFiber _) _ _
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero (D.evalFiber _)
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add (D.evalFiber _) _ _

@[simp] lemma modelSpaceSectionHom_apply (W : Opens (TopCat.of D.zeroSet))
    (s : D.presheaf.obj (op W)) (z : (Opens.map (modelSpaceBase D hD L).hom).obj W) :
    (modelSpaceSectionHom D hD L W s).1 z =
      D.evalFiber _ (s.1 ⟨modelSpaceHomeomorph D hD L z, z.2⟩) := rfl

lemma injective_modelSpaceSectionHom (W : Opens (TopCat.of D.zeroSet)) :
    Function.Injective (modelSpaceSectionHom D hD L W) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply Subtype.ext
  funext y
  obtain ⟨V, hyV, i, g, hg, hsg⟩ := s.2 y
  -- `g` vanishes at the points of `V`
  have key : ∀ z : E', modelSpaceHomeomorph D hD L z ∈ V → g (L z) = 0 := by
    intro z hz
    have hzW : modelSpaceHomeomorph D hD L z ∈ W := leOfHom i hz
    have h₁ : D.evalFiber _ (s.1 ⟨modelSpaceHomeomorph D hD L z, hzW⟩) = 0 :=
      congrFun (congrArg Subtype.val hs) ⟨z, hzW⟩
    have h₂ := hsg ⟨modelSpaceHomeomorph D hD L z, hz⟩
    change s.1 ⟨modelSpaceHomeomorph D hD L z, hzW⟩ = _ at h₂
    rwa [h₂, LocalModelData.evalFiber_classOf] at h₁
  have hV : IsOpen {x : E | modelSpaceHomeomorph D hD L (L.symm x) ∈ V} :=
    V.2.preimage ((modelSpaceHomeomorph D hD L).continuous.comp L.symm.continuous)
  have hyV' : ((y : D.zeroSet) : E) ∈ {x : E | modelSpaceHomeomorph D hD L (L.symm x) ∈ V} := by
    change modelSpaceHomeomorph D hD L ((modelSpaceHomeomorph D hD L).symm y.1) ∈ V
    rwa [Homeomorph.apply_symm_apply]
  have hev : g =ᶠ[𝓝 ((y : D.zeroSet) : E)] fun _ ↦ 0 := by
    filter_upwards [hV.mem_nhds hyV'] with x hx
    have := key (L.symm x) hx
    rwa [L.apply_symm_apply] at this
  have h := hsg ⟨y.1, hyV⟩
  change s.1 y = _ at h
  rw [h, D.classOf_congr _ hev, LocalModelData.classOf_zero]
  rfl

lemma surjective_modelSpaceSectionHom (W : Opens (TopCat.of D.zeroSet)) :
    Function.Surjective (modelSpaceSectionHom D hD L W) := by
  intro f
  have hmem (y : D.zeroSet) (hy : y ∈ W) :
      L.symm (y : E) ∈ (Opens.map (modelSpaceBase D hD L).hom).obj W := by
    change modelSpaceHomeomorph D hD L ((modelSpaceHomeomorph D hD L).symm y) ∈ W
    rwa [Homeomorph.apply_symm_apply]
  refine ⟨D.classSectionOn (extendByZero f.1 ∘ L.symm) W fun y hy ↦
    AnalyticAt.comp (g := extendByZero f.1) (f := ⇑L.symm) (f.2 ⟨L.symm (y : E), hmem y hy⟩)
      ((L.symm : E →L[𝕜] E').analyticAt _), ?_⟩
  apply Subtype.ext
  funext z
  change D.evalFiber _ (D.classOf _ (extendByZero f.1 ∘ L.symm) _) = _
  rw [LocalModelData.evalFiber_classOf]
  change extendByZero f.1 (L.symm (L z)) = _
  rw [L.symm_apply_apply, extendByZero_coe]

/-- Sections of a local model whose zero set is the whole space are the analytic functions. -/
def modelSpaceSectionEquiv (W : Opens (TopCat.of D.zeroSet)) :
    D.presheaf.obj (op W) ≃+*
      analyticSections 𝕜 ((Opens.map (modelSpaceBase D hD L).hom).obj W : Opens E') :=
  RingEquiv.ofBijective (modelSpaceSectionHom D hD L W)
    ⟨injective_modelSpaceSectionHom D hD L W, surjective_modelSpaceSectionHom D hD L W⟩

/-- The structure sheaf of a local model whose zero set is the whole space is the sheaf of
analytic functions. -/
def modelSpacePresheafIso :
    D.presheaf ≅ (modelSpaceBase D hD L).hom _* analyticPresheaf 𝕜 E' :=
  NatIso.ofComponents (fun W ↦ (modelSpaceSectionEquiv D hD L W.unop).toCommRingCatIso)
    fun _ ↦ rfl

/-- A local model `D ⊆ E` whose zero set is all of `E` (e.g. with no equations) is the space
`E` with its sheaf of analytic functions; more generally `E'` with its sheaf of analytic
functions, for a continuous linear equivalence `L : E' ≃ E`. -/
def modelSpaceIso : modelSpace 𝕜 E' ≅ D.toLocallyRingedSpace :=
  LocallyRingedSpace.isoOfSheafedSpaceIso (SheafedSpace.isoMk
    (PresheafedSpace.isoOfComponents (X := (modelSpace 𝕜 E').toPresheafedSpace)
      (Y := D.toLocallyRingedSpace.toPresheafedSpace) (modelSpaceBase D hD L)
      (modelSpacePresheafIso D hD L).symm))

@[simp] lemma modelSpaceIso_hom_base_apply (z : E') :
    (modelSpaceIso D hD L).hom.base z = modelSpaceHomeomorph D hD L z := rfl

/-- On sections, `modelSpaceIso` is the evaluation of classes. -/
lemma modelSpaceIso_hom_c_app_apply (W : Opens (TopCat.of D.zeroSet))
    (s : D.presheaf.obj (op W)) (z : E') (hz : modelSpaceHomeomorph D hD L z ∈ W) :
    ((modelSpaceIso D hD L).hom.c.app (op W) s).1 ⟨z, hz⟩ =
      D.evalFiber _ (s.1 ⟨modelSpaceHomeomorph D hD L z, hz⟩) := rfl

end ModelSpace

end AffineAnalytification

end SGA.SGA1.ExposeXII
