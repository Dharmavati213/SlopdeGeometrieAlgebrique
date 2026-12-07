/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Normalization
import SGA.Foundations.Etale.LocallyConstantFunctions
import StacksFrontier.AlgebraicGeometry.Limits.SigmaIntegralHom

/-!
# Direct image of a finite constant group to a normalization

Let `f : T ⟶ S` be quasi-compact and quasi-separated, and `N` the normalization of `S` in `T`.

* `isIso_fromNormalization_toNormalization`: `N` is its own normalization in `T`.
* `nonempty_constantGroup_toNormalization`: the direct image on `N` of the constant group with finite value `C` on `T` is constant with
  value `C`.

Proof of the second point: a locally constant function on `T ×_N W`, with `W` étale over `N`, is a map to `C × W`, which is finite over
`W`. As `W` is its own normalization in `T ×_N W`, the map factors through `W`.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {T S : Scheme.{u}}

/-- The normalization `N` of `S` in `T` is its own normalization in `T`. -/
instance isIso_fromNormalization_toNormalization (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f] :
    IsIso f.toNormalization.fromNormalization := by
  let t := f.toNormalization
  have H : f = t.toNormalization ≫ t.fromNormalization ≫ f.fromNormalization := by
    rw [Hom.toNormalization_fromNormalization_assoc, Hom.toNormalization_fromNormalization]
  let d := f.normalizationDesc t.toNormalization (t.fromNormalization ≫ f.fromNormalization) H
  have hd₁ : f.toNormalization ≫ d = t.toNormalization := f.toNormalization_normalizationDesc _ _ H
  have hd₂ : d ≫ t.fromNormalization ≫ f.fromNormalization = f.fromNormalization := f.normalizationDesc_comp _ _ H
  have h₁ : d ≫ t.fromNormalization = 𝟙 _ := by
    refine Hom.normalization.hom_ext f _ _ f.fromNormalization ?_ (by rw [Category.assoc, hd₂]) (Category.id_comp _)
    rw [reassoc_of% hd₁, Hom.toNormalization_fromNormalization, Category.comp_id]
  have h₂ : t.fromNormalization ≫ d = 𝟙 _ := by
    refine Hom.normalization.hom_ext t _ _ t.fromNormalization ?_ (by rw [Category.assoc, h₁, Category.comp_id]) (Category.id_comp _)
    rw [Hom.toNormalization_fromNormalization_assoc, Category.comp_id]
    exact hd₁
  exact ⟨d, h₂, h₁⟩

section Constant

variable {N : Scheme.{u}} (t : T ⟶ N) [QuasiCompact t] [QuasiSeparated t] [IsIso t.fromNormalization]

/-- For `W` étale over `N`, the scheme `W` is its own normalization in `T ×_N W`. -/
lemma isIso_fromNormalization_pullback_snd {W : Scheme.{u}} (g : W ⟶ N) [Etale g] : IsIso (pullback.snd t g).fromNormalization := by
  have h₁ : IsIso (pullback.snd t.fromNormalization g) := inferInstance
  rw [← t.normalizationPullback_snd g]
  infer_instance

/-- A map from `T ×_N W` to a scheme integral over `N`, with `W` étale over `N`, factors through `W`. -/
lemma exists_factor_of_isIntegralHom {W : Scheme.{u}} (g : W ⟶ N) [Etale g] {Z : Scheme.{u}} (z : Z ⟶ N) [IsIntegralHom z]
    (a : pullback t g ⟶ Z) (ha : a ≫ z = pullback.snd t g ≫ g) : ∃ b : W ⟶ Z, b ≫ z = g ∧ pullback.snd t g ≫ b = a := by
  have h := isIso_fromNormalization_pullback_snd t g
  let q := pullback.snd t g
  let a' : pullback t g ⟶ pullback z g := pullback.lift a q ha
  have H : q = a' ≫ pullback.snd z g := (pullback.lift_snd _ _ _).symm
  let d := q.normalizationDesc a' (pullback.snd z g) H
  have hd₁ : q.toNormalization ≫ d = a' := q.toNormalization_normalizationDesc _ _ H
  have hd₂ : d ≫ pullback.snd z g = q.fromNormalization := q.normalizationDesc_comp _ _ H
  refine ⟨inv q.fromNormalization ≫ d ≫ pullback.fst z g, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hd₂, IsIso.inv_hom_id_assoc]
  · have h₂ : q ≫ inv q.fromNormalization = q.toNormalization := by
      rw [IsIso.comp_inv_eq, Hom.toNormalization_fromNormalization]
    rw [reassoc_of% h₂, reassoc_of% hd₁]
    exact pullback.lift_fst _ _ _

/-- Two copies of `X` in the constant scheme with a common point are the same. -/
lemma eq_of_constantSchemeι_apply_eq {X : Scheme.{u}} {E : Type u} {e e' : E} {x x' : X}
    (h : constantSchemeι X E e x = constantSchemeι X E e' x') : e = e' := by
  by_contra hne
  obtain ⟨z, -, -⟩ := Pullback.exists_preimage_pullback (f := constantSchemeι X E e) (g := constantSchemeι X E e') x x' h
  exact (isEmpty_of_commSq_sigmaι_of_ne (g := fun _ : E ↦ X)
    (a := pullback.fst (constantSchemeι X E e) (constantSchemeι X E e'))
    (b := pullback.snd (constantSchemeι X E e) (constantSchemeι X E e')) ⟨pullback.condition⟩ hne).false z

/-- The map of constant schemes. -/
def constantSchemeMap (t : T ⟶ N) (E : Type u) : constantScheme T E ⟶ constantScheme N E := Sigma.desc fun e ↦ t ≫ constantSchemeι N E e

lemma constantSchemeι_map (t : T ⟶ N) (E : Type u) (e : E) :
    constantSchemeι T E e ≫ constantSchemeMap t E = t ≫ constantSchemeι N E e := Sigma.ι_desc _ _

lemma constantSchemeMap_hom (t : T ⟶ N) (E : Type u) :
    constantSchemeMap t E ≫ constantSchemeHom N E = constantSchemeHom T E ≫ t := by
  refine Sigma.hom_ext _ _ fun e ↦ ?_
  change constantSchemeι T E e ≫ _ = constantSchemeι T E e ≫ _
  rw [← Category.assoc, constantSchemeι_map, Category.assoc, constantSchemeι_hom, Category.comp_id, ← Category.assoc,
    constantSchemeι_hom, Category.id_comp]

/-- A locally constant function with finitely many values on `T ×_N W` is, near each point of `W`, constant over `W`. -/
lemma exists_nbhd_of_locallyConstant {C : Type u} [Finite C] {W : N.Etale} (F : ((Etale.pullback t).obj W).left → C)
    (hF : IsLocallyConstant F) (w : W.left) :
    ∃ (V : N.Etale) (a : V ⟶ W) (c : C), w ∈ Set.range a.left ∧ ∀ v, F (((Etale.pullback t).map a).left v) = c := by
  have hfin : IsIntegralHom (constantSchemeHom N C) := isIntegralHom_sigmaDesc_of_finite _
  let Wl : Scheme.{u} := W.left
  let g : Wl ⟶ N := W.hom
  have hW : Etale g := W.prop
  let κ := constantSchemeValue T C
  obtain ⟨s₀, hs₀⟩ := κ.exists_val_eq F hF
  let s : (Etale.pullback t).obj W ⟶ Etale.constant T C := s₀
  have hsw : s.left ≫ constantSchemeHom T C = pullback.snd g t := MorphismProperty.Over.w s
  -- the map to the constant scheme over `N`
  let sl : pullback g t ⟶ constantScheme T C := s.left
  let a : pullback t g ⟶ constantScheme N C := (pullbackSymmetry t g).hom ≫ sl ≫ constantSchemeMap t C
  have ha : a ≫ constantSchemeHom N C = pullback.snd t g ≫ g := by
    have h₁ : sl ≫ constantSchemeHom T C = pullback.snd g t := hsw
    rw [Category.assoc, Category.assoc, constantSchemeMap_hom, reassoc_of% h₁, ← pullback.condition, pullbackSymmetry_hom_comp_fst_assoc]
  obtain ⟨b, hb₁, hb₂⟩ := exists_factor_of_isIntegralHom t g (constantSchemeHom N C) a ha
  obtain ⟨c, y, hy⟩ := constantSchemeι_surjective N C (b w)
  obtain ⟨z, hz, -⟩ := Pullback.exists_preimage_pullback (f := b) (g := constantSchemeι N C c) w y hy.symm
  let V : N.Etale := Etale.mk (pullback.fst b (constantSchemeι N C c) ≫ g)
  let β : V ⟶ W := MorphismProperty.Over.homMk (pullback.fst b (constantSchemeι N C c)) rfl
  refine ⟨V, β, c, ⟨z, hz⟩, fun v ↦ ?_⟩
  let v' : ↥(pullback g t) := ((Etale.pullback t).map β).left v
  change F v' = c
  -- the image of `v'` in the constant scheme
  obtain ⟨V₂, a₂, ⟨v₂, hv₂⟩, h₂⟩ := κ.val_spec s₀ v'
  have h₃ : a₂.left ≫ s.left = V₂.hom ≫ constantSchemeι T C (κ.val s₀ v') :=
    congrArg (fun r : V₂ ⟶ Etale.constant T C ↦ r.left) h₂
  have h₄ : sl v' = constantSchemeι T C (κ.val s₀ v') (V₂.hom v₂) := by
    refine (congrArg sl hv₂).symm.trans ?_
    exact (Scheme.Hom.comp_apply a₂.left s.left v₂).symm.trans (congr($h₃ v₂).trans (Scheme.Hom.comp_apply _ _ _))
  have h₅ : constantSchemeMap t C (sl v') = constantSchemeι N C (κ.val s₀ v') (t (V₂.hom v₂)) := by
    rw [h₄, ← Scheme.Hom.comp_apply, constantSchemeι_map, Scheme.Hom.comp_apply]
  have h₆ : pullback.fst g t ≫ b = sl ≫ constantSchemeMap t C := by
    have h₇ : pullback.fst g t = (pullbackSymmetry t g).inv ≫ pullback.snd t g := (pullbackSymmetry_inv_comp_snd t g).symm
    rw [h₇, Category.assoc, hb₂, Iso.inv_hom_id_assoc]
  have h₈ : b (pullback.fst g t v') = constantSchemeι N C (κ.val s₀ v') (t (V₂.hom v₂)) := by
    rw [← h₅]
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($h₆ v').trans (Scheme.Hom.comp_apply _ _ _))
  have h₉ : ((Etale.pullback t).map β).left ≫ pullback.fst g t = pullback.fst V.hom t ≫ pullback.fst b (constantSchemeι N C c) :=
    pullback.lift_fst _ _ _
  have h₁₀ : pullback.fst g t v' = pullback.fst b (constantSchemeι N C c) (pullback.fst V.hom t v) :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($h₉ v).trans (Scheme.Hom.comp_apply _ _ _))
  rw [h₁₀, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply] at h₈
  rw [← hs₀]
  exact (eq_of_constantSchemeι_apply_eq h₈).symm

/-- The direct image on `N` of the constant group on `T` is constant, if `N` is its own normalization in `T`. -/
theorem nonempty_constantGroup_of_isIso_fromNormalization (C : Type u) [Group C] [Finite C] :
    Nonempty (ConstantGroup ((Etale.pullback t).op ⋙ locConstGroup T C) C) := by
  have hdom : IsDominant t := by
    rw [← t.toNormalization_fromNormalization]
    infer_instance
  refine ⟨{ γ := fun W ↦ (locConstConstantGroup T C).γ ((Etale.pullback t).obj W), map_γ := fun {W W'} a c ↦ rfl,
            exists_local := fun W F w ↦ ?_, eq_one := fun W w c h ↦ ?_ }⟩
  · let F' : LocallyConstant ((Etale.pullback t).obj W).left C := F
    obtain ⟨V, a, c, hw, hc⟩ := exists_nbhd_of_locallyConstant t F' F'.isLocallyConstant w
    exact ⟨V, a, c, hw, LocallyConstant.ext hc⟩
  · have hW : Etale W.hom := W.prop
    obtain ⟨_, ⟨w', hw'⟩, ⟨x, hx⟩⟩ := hdom.denseRange.inter_open_nonempty _ W.hom.isOpenMap.isOpen_range ⟨_, w, rfl⟩
    obtain ⟨z, -, -⟩ := Pullback.exists_preimage_pullback (f := W.hom) (g := t) w' x (hw'.trans hx.symm)
    exact (locConstConstantGroup T C).eq_one ((Etale.pullback t).obj W) z c h

end Constant

end AlgebraicGeometry.Scheme
