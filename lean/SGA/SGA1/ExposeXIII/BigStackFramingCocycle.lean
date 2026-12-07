/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackFraming

/-!
# SGA 1, Exposé XIII, 1.4: the cocycle of an object with local maps to a framed object

Let `x` be a framed object over an étale `X`-scheme. Let `t` be an object over an `X`-scheme `X'`, with maps `φ i` from parts `N i` of `t` to `x`.

Two maps `φ, φ'` from a part of `t` to `x` go, locally, through one object `v` over an étale `X`-scheme, by two maps `α, β : v ⟶ x`. The two framings of `v`
given by `α` and `β` have a difference. Its image in the inverse image of the group `framingGroup` only depends on `φ` and `φ'`.

* `framingValue`: this image.
* `framingValue_unique`: it only depends on `φ` and `φ'`.
* `exists_framingCocycle`: so the maps `φ i` give a cocycle.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local existsUnique_section_of_cover)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X} (hp : p.IsFiberedInGroupoids)

section Local

variable {t : 𝓕} {N M : (p.obj t).left.Etale}

/-- A local property of a part of `t`, which passes to smaller objects, holds on smaller parts of `t`. -/
lemma exists_res_of_etaleLocally {P : ∀ s : 𝓕, (s ⟶ res hp t N) → Prop} (h : EtaleLocally p (res hp t N) P)
    (hP : ∀ (s s' : 𝓕) (ρ : s ⟶ res hp t N) (κ : s' ⟶ s), P s ρ → P s' (κ ≫ ρ)) (y : N.left) :
    ∃ (M : (p.obj t).left.Etale) (b : M ⟶ N) (m : M.left), b.left m = y ∧ P (res hp t M) (resMap hp t b) := by
  obtain ⟨s, ρ, hρ, ⟨q, hq⟩, hs⟩ := h ((inv (resLeft hp t N)) y)
  have hN : Etale N.hom := N.prop
  let M : (p.obj t).left.Etale := Scheme.Etale.mk (((p.map ρ).left ≫ resLeft hp t N) ≫ N.hom)
  let b : M ⟶ N := MorphismProperty.Over.homMk ((p.map ρ).left ≫ resLeft hp t N) rfl
  let c : p.obj (res hp t M) ⟶ p.obj s := Over.homMk (resLeft hp t M) (by
    have h₁ : (p.obj s).hom = M.hom ≫ (p.obj t).hom := by
      change _ = (((p.map ρ).left ≫ resLeft hp t N) ≫ N.hom) ≫ (p.obj t).hom
      rw [Category.assoc, Category.assoc, resLeft_hom, Over.w]
    rw [h₁, resLeft_hom])
  have hc : c ≫ p.map ρ = p.map (resMap hp t b) := by
    refine Over.OverMorphism.ext ((cancel_mono (resLeft hp t N)).1 ?_)
    rw [resMap_left, Over.comp_left, Category.assoc]
    rfl
  obtain ⟨κ, ⟨-, hκ⟩, -⟩ := hp.unique_lift ρ (resMap hp t b) c hc
  refine ⟨M, b, q, ?_, ?_⟩
  · change ((p.map ρ).left ≫ resLeft hp t N) q = y
    rw [Scheme.Hom.comp_apply, hq, resLeft_inv_apply]
  · rw [← hκ]
    exact hP _ _ _ _ hs

include hp in
/-- Two arrows from `t` to objects over étale `X`-schemes, which agree after two pairs of arrows, go locally through one object. -/
lemma etaleLocally_common₂ (Hf : IsFaithfulUnder (𝟙 X) p) (Hg : IsFullUnder (𝟙 X) p) {t : 𝓕} {r r' z z' : EtObj p}
    (j : r.obj ⟶ z.obj) (j' : r'.obj ⟶ z.obj) (k : r.obj ⟶ z'.obj) (k' : r'.obj ⟶ z'.obj) (ω : t ⟶ r.obj) (ω' : t ⟶ r'.obj)
    (h : ω ≫ j = ω' ≫ j') (h' : ω ≫ k = ω' ≫ k') :
    EtaleLocally p t fun t' ρ ↦ ∃ (q : EtObj p) (a : q.obj ⟶ r.obj) (b : q.obj ⟶ r'.obj) (c : t' ⟶ q.obj),
      c ≫ a = ρ ≫ ω ∧ c ≫ b = ρ ≫ ω' ∧ a ≫ j = b ≫ j' ∧ a ≫ k = b ≫ k' := by
  refine (Decoration.etaleLocally_common hp Hf Hg j j' ω ω' h).trans ?_
  rintro s ρ - ⟨q, a, b, c, h₁, h₂, h₃⟩
  refine (Hf.of_ne hp (a ≫ k) (b ≫ k') q.etale z'.etale c (etaleOverBaseChange_id _) (by
    rw [reassoc_of% h₁, reassoc_of% h₂, h'])).mono ?_
  rintro s' ρ' ⟨q', i, c', hq', h₄, h₅⟩
  exact ⟨⟨q', hq'⟩, i ≫ a, i ≫ b, c', by rw [reassoc_of% h₅, h₁, Category.assoc], by rw [reassoc_of% h₅, h₂, Category.assoc],
    by rw [Category.assoc, h₃, Category.assoc], by rw [Category.assoc, h₄, Category.assoc]⟩

lemma arrowMap_comp {v z : EtObj p} (τ : res hp t N ⟶ v.obj) (a : v.obj ⟶ z.obj) : arrowMap hp (z := z) (τ ≫ a) = arrowMap hp τ ≫ (EtObj.mapU a).left := by
  rw [arrowMap, arrowMap, p.map_comp, Over.comp_left, Category.assoc]
  rfl

end Local

variable {hp} {l : 𝓕} {x : EtObj p} (σ₀ : Framing hp l x)

/-- The difference of the two framings of `v` given by two maps to the framed object `x`. -/
def transition {v : EtObj p} (α β : v.obj ⟶ x.obj) : VertEnd hp (framingObj hp l v.U) := framingDiff (σ₀.pull α) (σ₀.pull β)

lemma Framing.pull_pull {z z' z'' : EtObj p} (a : z'.obj ⟶ z.obj) (b : z''.obj ⟶ z'.obj) (ω : Framing hp l z) : (ω.pull a).pull b = ω.pull (b ≫ a) :=
  (framing hp l).pull_pull a b ω

lemma transition_comp {v q : EtObj p} (α β : v.obj ⟶ x.obj) (a : q.obj ⟶ v.obj) :
    transition σ₀ (a ≫ α) (a ≫ β) = VertEnd.pull (framingMap hp l (EtObj.mapU a)) (transition σ₀ α β) := by
  rw [transition, transition, ← framingDiff_pull, Framing.pull_pull, Framing.pull_pull]

lemma transition_mul {v : EtObj p} (α β γ : v.obj ⟶ x.obj) : transition σ₀ α β * transition σ₀ β γ = transition σ₀ α γ := framingDiff_mul _ _ _

variable {t : 𝓕} {B' : (p.obj t).left.Etaleᵒᵖ ⥤ GrpCat.{u}} (Ψ : SectionMap (p.obj t).hom (framingGroup hp l ⋙ forget GrpCat) (B' ⋙ forget GrpCat))

section Value

variable {N M : (p.obj t).left.Etale} {v q : EtObj p}

/-- The image of the transition in the inverse image of the group. -/
def framingValue (α β : v.obj ⟶ x.obj) (τ : res hp t N ⟶ v.obj) : B'.obj (op N) :=
  Ψ.gapp (G := framingGroup hp l) (W := v.U) (arrowMap hp τ) (arrowMap_hom hp τ) (transition σ₀ α β)

lemma map_framingValue (α β : v.obj ⟶ x.obj) (τ : res hp t N ⟶ v.obj) (b : M ⟶ N) :
    B'.map b.op (framingValue σ₀ Ψ α β τ) = framingValue σ₀ Ψ α β (resMap hp t b ≫ τ) :=
  Ψ.map_app (arrowMap hp τ) (arrowMap_hom hp τ) b _ (arrowMap_hom hp (resMap hp t b ≫ τ)) (arrowMap_resMap hp b τ).symm _

lemma framingValue_comp (α β : v.obj ⟶ x.obj) (a : q.obj ⟶ v.obj) (c : res hp t N ⟶ q.obj) :
    framingValue σ₀ Ψ (a ≫ α) (a ≫ β) c = framingValue σ₀ Ψ α β (c ≫ a) := by
  rw [framingValue, transition_comp]
  exact Ψ.app_map (arrowMap hp c) (arrowMap_hom hp c) (EtObj.mapU a) _ (arrowMap_hom hp (c ≫ a)) (arrowMap_comp hp c a).symm _

variable (Hf : IsFaithfulUnder (𝟙 X) p) (Hg : IsFullUnder (𝟙 X) p) (hB' : Presieve.IsSheaf (p.obj t).left.smallEtaleTopology (B' ⋙ forget GrpCat))

include Hf Hg hB' in
/-- The value only depends on the two maps from the part of `t` to `x`. -/
lemma framingValue_unique {α β : v.obj ⟶ x.obj} {τ : res hp t N ⟶ v.obj} {α' β' : q.obj ⟶ x.obj} {τ' : res hp t N ⟶ q.obj} (h₁ : τ ≫ α = τ' ≫ α')
    (h₂ : τ ≫ β = τ' ≫ β') : framingValue σ₀ Ψ α β τ = framingValue σ₀ Ψ α' β' τ' := by
  refine section_eq_of_local (PresheafOfGroups.toSheaf B' hB') fun y ↦ ?_
  obtain ⟨M, b, m, hm, r, a, a', c, e₁, e₂, e₃, e₄⟩ := exists_res_of_etaleLocally hp (etaleLocally_common₂ hp Hf Hg α α' β β' τ τ' h₁ h₂)
    (fun s s' ρ κ ⟨r, a, a', c, e₁, e₂, e₃, e₄⟩ ↦ ⟨r, a, a', κ ≫ c, by rw [Category.assoc, e₁, Category.assoc], by rw [Category.assoc, e₂, Category.assoc], e₃, e₄⟩) y
  refine ⟨M, b, m, hm, ?_⟩
  change B'.map b.op (framingValue σ₀ Ψ α β τ) = B'.map b.op (framingValue σ₀ Ψ α' β' τ')
  rw [map_framingValue, map_framingValue, ← e₁, ← e₂, ← framingValue_comp, ← framingValue_comp, e₃, e₄]

include Hg in
/-- Two maps from a part of `t` to `x` go locally through one object. -/
lemma exists_transition (φ φ' : res hp t N ⟶ x.obj) (y : N.left) : ∃ (M : (p.obj t).left.Etale) (b : M ⟶ N) (m : M.left) (v : EtObj p) (α β : v.obj ⟶ x.obj)
    (τ : res hp t M ⟶ v.obj), b.left m = y ∧ τ ≫ α = resMap hp t b ≫ φ ∧ τ ≫ β = resMap hp t b ≫ φ' := by
  obtain ⟨M, b, m, hm, v, α, β, τ, hv, h₁, h₂⟩ := exists_res_of_etaleLocally hp (Hg x.etale x.etale φ φ' (etaleOverBaseChange_id _))
    (fun s s' ρ κ ⟨v, α, β, τ, hv, h₁, h₂⟩ ↦ ⟨v, α, β, κ ≫ τ, hv, by rw [Category.assoc, h₁, Category.assoc], by rw [Category.assoc, h₂, Category.assoc]⟩) y
  exact ⟨M, b, m, ⟨v, hv⟩, α, β, τ, hm, h₁, h₂⟩

include Hf Hg hB' in
/-- The difference of two maps from a part of `t` to `x`. -/
lemma existsUnique_framingValue (φ φ' : res hp t N ⟶ x.obj) : ∃! k : B'.obj (op N), ∀ (M : (p.obj t).left.Etale) (b : M ⟶ N) (v : EtObj p)
    (α β : v.obj ⟶ x.obj) (τ : res hp t M ⟶ v.obj), τ ≫ α = resMap hp t b ≫ φ → τ ≫ β = resMap hp t b ≫ φ' →
      B'.map b.op k = framingValue σ₀ Ψ α β τ := by
  let S := PresheafOfGroups.toSheaf B' hB'
  choose M b m v α β τ hm h₁ h₂ using exists_transition Hg φ φ'
  -- the comparison of two values on a common refinement
  have hcomp {M₁ M₂ M₃ : (p.obj t).left.Etale} {b₁ : M₁ ⟶ N} {b₂ : M₂ ⟶ N} {v₁ v₂ : EtObj p} {α₁ β₁ : v₁.obj ⟶ x.obj} {α₂ β₂ : v₂.obj ⟶ x.obj}
      {τ₁ : res hp t M₁ ⟶ v₁.obj} {τ₂ : res hp t M₂ ⟶ v₂.obj} (e₁ : τ₁ ≫ α₁ = resMap hp t b₁ ≫ φ) (e₁' : τ₁ ≫ β₁ = resMap hp t b₁ ≫ φ')
      (e₂ : τ₂ ≫ α₂ = resMap hp t b₂ ≫ φ) (e₂' : τ₂ ≫ β₂ = resMap hp t b₂ ≫ φ') (c₁ : M₃ ⟶ M₁) (c₂ : M₃ ⟶ M₂) (hc : c₁ ≫ b₁ = c₂ ≫ b₂) :
      B'.map c₁.op (framingValue σ₀ Ψ α₁ β₁ τ₁) = B'.map c₂.op (framingValue σ₀ Ψ α₂ β₂ τ₂) := by
    rw [map_framingValue, map_framingValue]
    refine framingValue_unique σ₀ Ψ Hf Hg hB' ?_ ?_
    · rw [Category.assoc, e₁, Category.assoc, e₂, ← Category.assoc, ← Category.assoc, resMap_comp, resMap_comp, hc]
    · rw [Category.assoc, e₁', Category.assoc, e₂', ← Category.assoc, ← Category.assoc, resMap_comp, resMap_comp, hc]
  obtain ⟨k, hk, hku⟩ := existsUnique_section_of_cover S N M b (fun y ↦ ⟨y, m y, hm y⟩) (fun y ↦ framingValue σ₀ Ψ (α y) (β y) (τ y))
    fun y y' Z c₁ c₂ hc ↦ hcomp (h₁ y) (h₂ y) (h₁ y') (h₂ y') c₁ c₂ hc
  refine ⟨k, fun M₁ b₁ v₁ α₁ β₁ τ₁ e₁ e₂ ↦ section_eq_of_local S fun z ↦ ?_, fun k' hk' ↦ hku k' fun y ↦ hk' _ _ _ _ _ _ (h₁ y) (h₂ y)⟩
  obtain ⟨q, hq₁, hq₂⟩ := Scheme.Etale.exists_over_point (a := b (b₁.left z)) (b := b₁) (m _) z (hm _)
  refine ⟨_, Scheme.Etale.overSnd (b (b₁.left z)) b₁, q, hq₂, ?_⟩
  have hc := Scheme.Etale.over_condition (b (b₁.left z)) b₁
  refine Eq.trans ?_ (hcomp (h₁ (b₁.left z)) (h₂ (b₁.left z)) e₁ e₂ (Scheme.Etale.overFst (b (b₁.left z)) b₁) (Scheme.Etale.overSnd (b (b₁.left z)) b₁) hc)
  have e₃ : B'.map (b (b₁.left z)).op k = framingValue σ₀ Ψ (α (b₁.left z)) (β (b₁.left z)) (τ (b₁.left z)) := hk (b₁.left z)
  rw [← e₃]
  change B'.map _ (B'.map _ k) = _
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hc]

include Hf Hg hB' in
/-- Maps from parts of `t` to the framed object `x` give a cocycle. -/
theorem exists_framingCocycle (hΨ : SectionMap.IsGroupMap (G := framingGroup hp l) (G' := B') Ψ) {I : Type u} (N : I → (p.obj t).left.Etale)
    (φ : ∀ i, res hp t (N i) ⟶ x.obj) : ∃ γ : PresheafOfGroups.OneCocycle B' N, ∀ (i j : I) (M : (p.obj t).left.Etale) (a : M ⟶ N i) (b : M ⟶ N j)
      (v : EtObj p) (α β : v.obj ⟶ x.obj) (τ : res hp t M ⟶ v.obj), τ ≫ α = resMap hp t a ≫ φ i → τ ≫ β = resMap hp t b ≫ φ j →
        γ.ev i j a b = framingValue σ₀ Ψ α β τ := by
  let S := PresheafOfGroups.toSheaf B' hB'
  choose δ hδ hδu using fun (M : (p.obj t).left.Etale) (ψ ψ' : res hp t M ⟶ x.obj) ↦ existsUnique_framingValue σ₀ Ψ Hf Hg hB' ψ ψ'
  have hval {M : (p.obj t).left.Etale} (ψ ψ' : res hp t M ⟶ x.obj) (v : EtObj p) (α β : v.obj ⟶ x.obj) (τ : res hp t M ⟶ v.obj) (h₁ : τ ≫ α = ψ)
      (h₂ : τ ≫ β = ψ') : δ M ψ ψ' = framingValue σ₀ Ψ α β τ := by
    have e := hδ M ψ ψ' M (𝟙 M) v α β τ (by rw [resMap_id, Category.id_comp, h₁]) (by rw [resMap_id, Category.id_comp, h₂])
    rwa [op_id, Functor.map_id_apply] at e
  have hmap {M M' : (p.obj t).left.Etale} (ψ ψ' : res hp t M ⟶ x.obj) (b : M' ⟶ M) : B'.map b.op (δ M ψ ψ') = δ M' (resMap hp t b ≫ ψ) (resMap hp t b ≫ ψ') := by
    refine hδu M' _ _ _ fun M₁ b₁ v α β τ h₁ h₂ ↦ ?_
    rw [← Functor.map_comp_apply, ← op_comp]
    refine hδ M ψ ψ' M₁ (b₁ ≫ b) v α β τ ?_ ?_
    · rw [h₁, ← Category.assoc, resMap_comp]
    · rw [h₂, ← Category.assoc, resMap_comp]
  refine ⟨{ ev := fun i j M a b ↦ δ M (resMap hp t a ≫ φ i) (resMap hp t b ≫ φ j)
            ev_precomp := fun i j M M' c a b ↦ ?_
            ev_trans := fun i j k M a b c ↦ ?_ }, fun i j M a b v α β τ h₁ h₂ ↦ hval _ _ v α β τ h₁ h₂⟩
  · rw [hmap, ← Category.assoc, ← Category.assoc, resMap_comp, resMap_comp]
  · refine section_eq_of_local S (V := M) fun y ↦ ?_
    obtain ⟨M₁, b₁, m₁, v₁, α₁, β₁, τ₁, hm₁, e₁, e₁'⟩ := exists_transition Hg (resMap hp t a ≫ φ i) (resMap hp t b ≫ φ j) y
    obtain ⟨M₂, b₂, m₂, v₂, α₂, β₂, τ₂, hm₂, e₂, e₂'⟩ := exists_transition Hg (resMap hp t b₁ ≫ resMap hp t b ≫ φ j) (resMap hp t b₁ ≫ resMap hp t c ≫ φ k) m₁
    obtain ⟨M₃, b₃, m₃, hm₃, q, d₁, d₂, ω, e₃, e₄, e₅⟩ := exists_res_of_etaleLocally hp
      (Decoration.etaleLocally_common hp Hf Hg β₁ α₂ (resMap hp t b₂ ≫ τ₁) τ₂ (by rw [Category.assoc, e₁', e₂]))
      (fun s s' ρ κ ⟨r, d, d', c, e₁, e₂, e₃⟩ ↦ ⟨r, d, d', κ ≫ c, by rw [Category.assoc, e₁, Category.assoc], by rw [Category.assoc, e₂, Category.assoc], e₃⟩) m₂
    refine ⟨M₃, b₃ ≫ b₂ ≫ b₁, m₃, ?_, ?_⟩
    · change (b₃.left ≫ b₂.left ≫ b₁.left) m₃ = y
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hm₃, hm₂, hm₁]
    · change B'.map (b₃ ≫ b₂ ≫ b₁).op (δ M _ _ * δ M _ _) = B'.map (b₃ ≫ b₂ ≫ b₁).op (δ M _ _)
      have hb : resMap hp t (b₃ ≫ b₂ ≫ b₁) = resMap hp t b₃ ≫ resMap hp t b₂ ≫ resMap hp t b₁ := by rw [resMap_comp, resMap_comp]
      rw [map_mul, hmap, hmap, hmap]
      have f₁ : ω ≫ d₁ ≫ α₁ = resMap hp t (b₃ ≫ b₂ ≫ b₁) ≫ resMap hp t a ≫ φ i := by
        rw [reassoc_of% e₃, e₁, hb]
        simp only [Category.assoc]
      have f₂ : ω ≫ d₁ ≫ β₁ = resMap hp t (b₃ ≫ b₂ ≫ b₁) ≫ resMap hp t b ≫ φ j := by
        rw [reassoc_of% e₃, e₁', hb]
        simp only [Category.assoc]
      have f₃ : ω ≫ d₂ ≫ β₂ = resMap hp t (b₃ ≫ b₂ ≫ b₁) ≫ resMap hp t c ≫ φ k := by
        rw [reassoc_of% e₄, e₂', hb]
        simp only [Category.assoc]
      rw [hval _ _ q (d₁ ≫ α₁) (d₁ ≫ β₁) ω f₁ f₂, hval _ _ q (d₁ ≫ β₁) (d₂ ≫ β₂) ω f₂ f₃, hval _ _ q (d₁ ≫ α₁) (d₂ ≫ β₂) ω f₁ f₃]
      refine (hΨ (W := q.U) (arrowMap hp ω) (arrowMap_hom hp ω) (transition σ₀ (d₁ ≫ α₁) (d₁ ≫ β₁)) (transition σ₀ (d₁ ≫ β₁) (d₂ ≫ β₂))).symm.trans ?_
      exact congrArg (Ψ.gapp (G := framingGroup hp l) (W := q.U) (arrowMap hp ω) (arrowMap_hom hp ω)) (transition_mul σ₀ _ _ _)

end Value

end SGA.SGA1.ExposeXIII.BigStack
