/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapStalk
import Mathlib.Geometry.RingedSpace.LocallyRingedSpace

/-!
# Morphisms into a finite space over `X` are determined on direct images

Let `q₂ : Y₂ → X` be a morphism of locally ringed spaces whose underlying map is closed with finite
fibres, `Y₂` Hausdorff (e.g. a finite map of analytic spaces), and `h₁, h₂ : Y₁ → Y₂` two morphisms
over `X` (`hᵢ ≫ q₂ = q₁`). If `h₁` and `h₂` induce the same morphism of `𝒪_X`-algebras
`q₂_* 𝒪_{Y₂} → q₁_* 𝒪_{Y₁}` (sections of `𝒪_{Y₂}` over `q₂⁻¹(W)` have the same pullbacks, tested
on germs), then `h₁ = h₂` (`LocallyRingedSpace.hom_ext_of_pushforward`).

The proof uses the stalk formula `(q₂_* 𝒪_{Y₂})_x ≅ ∏_{q₂(z) = x} 𝒪_{Y₂,z}`
(`TopCat.Presheaf.bijective_stalkPushforwardToPi`): an idempotent section of `q₂_* 𝒪_{Y₂}` equal
to `1` near `h₁(y)` and to `0` near `h₂(y)` separates distinct points of a fibre, because the
local ring `𝒪_{Y₁,y}` is nonzero; then every germ of `𝒪_{Y₂}` at `h₁(y) = h₂(y)` is the germ of a
section of `q₂_* 𝒪_{Y₂}`, so the stalk maps agree.

This is the uniqueness half of the universal property of the analytic spectrum of a finite
`𝒪_X`-algebra (Cartan, Séminaire 1960/61, exp. 19 §5; Grauert–Remmert, *Coherent analytic
sheaves*, 2.3): a morphism between finite analytic spaces over `X` is determined by the morphism
of direct image algebras. It is used in SGA 1 XII.4.6 to identify a morphism `X'^an → X''^an`
over `X^an` with `g^an` once both induce the same map `q''_* 𝒪 → q'_* 𝒪`.
-/

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y₁ Y₂ : LocallyRingedSpace.{u}} {q₁ : Y₁ ⟶ X} {q₂ : Y₂ ⟶ X}

/-- A point over `q₁(y)` lies in `q₂⁻¹(W)` for every `W ∋ q₁(y)`. -/
private lemma mem_map_obj_of_comp_eq {h : Y₁ ⟶ Y₂} (e : h ≫ q₂ = q₁) {W : Opens X} {y : Y₁}
    (hy : q₁.base y ∈ W) : h.base y ∈ (Opens.map q₂.base).obj W := by
  change (h ≫ q₂).base y ∈ W
  rw [e]
  exact hy

private lemma base_comp_apply (h : Y₁ ⟶ Y₂) (y : Y₁) :
    q₂.base (h.base y) = (h ≫ q₂).base y :=
  rfl

/-- **Morphisms into a finite space over `X` are determined by the induced map on direct images
of the structure sheaves.** Let `q₂ : Y₂ → X` be closed with finite fibres, `Y₂` Hausdorff, and
`h₁, h₂ : Y₁ → Y₂` morphisms over `X`. If for every open `W ⊆ X`, every section `s` of `𝒪_{Y₂}`
over `q₂⁻¹(W)` and every `y ∈ Y₁` over `W`, the germs at `y` of `h₁^* s` and `h₂^* s` agree, then
`h₁ = h₂`. -/
theorem hom_ext_of_pushforward [T2Space Y₂.toPresheafedSpace] (hq₂ : IsClosedMap q₂.base)
    (hfin : ∀ x, (q₂.base ⁻¹' {x}).Finite) {h₁ h₂ : Y₁ ⟶ Y₂} (e₁ : h₁ ≫ q₂ = q₁)
    (e₂ : h₂ ≫ q₂ = q₁)
    (H : ∀ (W : Opens X) (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W))) (y : Y₁)
      (hy₁ : h₁.base y ∈ (Opens.map q₂.base).obj W) (hy₂ : h₂.base y ∈ (Opens.map q₂.base).obj W),
      (h₁.stalkMap y).hom (Y₂.presheaf.germ _ _ hy₁ s) =
        (h₂.stalkMap y).hom (Y₂.presheaf.germ _ _ hy₂ s)) :
    h₁ = h₂ := by
  classical
  -- The fibre points `h₁(y)` and `h₂(y)` lie over `q₁(y)`.
  have hfib₁ (y : Y₁) : h₁.base y ∈ q₂.base ⁻¹' {q₁.base y} := by
    change q₂.base (h₁.base y) = q₁.base y
    rw [base_comp_apply, e₁]
  have hfib₂ (y : Y₁) : h₂.base y ∈ q₂.base ⁻¹' {q₁.base y} := by
    change q₂.base (h₂.base y) = q₁.base y
    rw [base_comp_apply, e₂]
  -- Every family of germs at the points of a fibre comes from one section of `q₂_* 𝒪_{Y₂}`.
  have hsurj (x : X) (g : ∀ z : q₂.base ⁻¹' {x}, Y₂.presheaf.stalk z.1) :
      ∃ (W : Opens X) (_ : x ∈ W) (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W))),
        ∀ (z : q₂.base ⁻¹' {x}) (hz : z.1 ∈ (Opens.map q₂.base).obj W),
          Y₂.presheaf.germ _ z.1 hz s = g z := by
    obtain ⟨t, ht⟩ := TopCat.Presheaf.surjective_stalkPushforwardToPi q₂.base Y₂.presheaf x hq₂
      (hfin x) Y₂.IsSheaf g
    obtain ⟨W, hxW, s, rfl⟩ := (q₂.base _* Y₂.presheaf).exists_germ_eq t
    refine ⟨W, hxW, s, fun z hz ↦ ?_⟩
    have := congrFun ht z
    rw [TopCat.Presheaf.stalkPushforwardToPi_germ'] at this
    exact this
  -- Step 1: the underlying maps agree.
  have hbase (y : Y₁) : h₁.base y = h₂.base y := by
    by_contra hne
    obtain ⟨W, hxW, s, hs⟩ := hsurj (q₁.base y) fun z ↦ if z.1 = h₁.base y then 1 else 0
    have hy₁ : h₁.base y ∈ (Opens.map q₂.base).obj W := mem_map_obj_of_comp_eq e₁ hxW
    have hy₂ : h₂.base y ∈ (Opens.map q₂.base).obj W := mem_map_obj_of_comp_eq e₂ hxW
    have h1 := hs ⟨_, hfib₁ y⟩ hy₁
    have h0 := hs ⟨_, hfib₂ y⟩ hy₂
    rw [ite_eq_left rfl] at h1
    rw [ite_eq_right (Ne.symm hne)] at h0
    have key := H W s y hy₁ hy₂
    rw [h1, h0, map_one, map_zero] at key
    exact one_ne_zero key
  have hb : h₁.base = h₂.base := ConcreteCategory.hom_ext _ _ hbase
  -- Step 2: the stalk maps agree, hence so do the morphisms.
  obtain ⟨⟨b₁, c₁⟩, l₁⟩ := h₁
  obtain ⟨⟨b₂, c₂⟩, l₂⟩ := h₂
  change b₁ = b₂ at hb
  subst hb
  set h₁ : Y₁ ⟶ Y₂ := ⟨⟨b₁, c₁⟩, l₁⟩
  set h₂ : Y₁ ⟶ Y₂ := ⟨⟨b₁, c₂⟩, l₂⟩
  have hst (y : Y₁) (u : Y₂.presheaf.stalk (b₁ y)) :
      (h₁.stalkMap y).hom u = (h₂.stalkMap y).hom u := by
    obtain ⟨W, hxW, s, hs⟩ := hsurj (q₁.base y) fun z ↦
      if hz : z.1 = b₁ y then hz ▸ u else 0
    have hy₁ : b₁ y ∈ (Opens.map q₂.base).obj W := mem_map_obj_of_comp_eq e₁ hxW
    have hu := hs ⟨_, hfib₁ y⟩ hy₁
    rw [dite_eq_left rfl] at hu
    have key := H W s y hy₁ hy₁
    rw [hu] at key
    exact key
  refine LocallyRingedSpace.Hom.ext' (PresheafedSpace.Hom.ext _ _ rfl ?_)
  simp only [eqToHom_refl, Functor.whiskerRight_id']
  ext W s
  refine TopCat.Presheaf.section_ext Y₁.sheaf _ _ _ fun y hy ↦ ?_
  have f₁ := PresheafedSpace.stalkMap_germ_apply h₁.toHom W y hy s
  have f₂ := PresheafedSpace.stalkMap_germ_apply h₂.toHom W y hy s
  exact f₁.symm.trans ((hst y _).trans f₂)

end AlgebraicGeometry.LocallyRingedSpace
