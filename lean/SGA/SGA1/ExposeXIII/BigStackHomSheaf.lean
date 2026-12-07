/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorHomLift
import SGA.SGA1.ExposeXIII.BigStackExactDiagrams

/-!
# SGA 1, Exposé XIII, 1.4: the sheaf of arrows between two objects of a stack

Let `p : 𝓕 ⥤ Over X` be a category fibred in groupoids whose arrows can be glued for the étale topology (`IsEtalePrestack`).

* `res x U`: the restriction of an object `x` to a scheme `U` étale over the base of `x`.
* `homSheaf x y b`: for a map `b` from the base of `x` to the base of `y`, the sheaf of the arrows from `x` to `y` over `b`.
* `homSectionMap`, `isInverseImage_homSectionMap`: if `𝓕` comes from the étale site of `X`, the formation of this sheaf commutes with inverse images.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X S : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] (p : 𝓕 ⥤ Over X)

/-- The arrows of `𝓕` can be glued for the étale topology: `𝓕` is a prestack. -/
structure IsEtalePrestack : Prop where
  ext ⦃x y : 𝓕⦄ (a b : x ⟶ y) (h : p.map a = p.map b) (hl : EtaleLocally p x fun _ ρ ↦ ρ ≫ a = ρ ≫ b) : a = b
  glue ⦃x y : 𝓕⦄ (b : p.obj x ⟶ p.obj y) (P : ∀ t : 𝓕, (t ⟶ x) → Prop) (α : ∀ (t : 𝓕) (ρ : t ⟶ x), P t ρ → (t ⟶ y)) (hP : EtaleLocally p x P)
    (hb : ∀ (t : 𝓕) (ρ : t ⟶ x) (h : P t ρ), p.map (α t ρ h) = p.map ρ ≫ b)
    (hc : ∀ (t t' : 𝓕) (ρ : t ⟶ x) (ρ' : t' ⟶ x) (h : P t ρ) (h' : P t' ρ') (s : 𝓕) (k : s ⟶ t) (k' : s ⟶ t'), k ≫ ρ = k' ≫ ρ' →
      k ≫ α t ρ h = k' ≫ α t' ρ' h') :
    ∃ β : x ⟶ y, p.map β = b ∧ ∀ (t : 𝓕) (ρ : t ⟶ x) (h : P t ρ), ρ ≫ β = α t ρ h

variable {p} (hp : p.IsFiberedInGroupoids)

section Restriction

/-- A scheme étale over the base of `x`, as an `X`-scheme. -/
abbrev resBase (x : 𝓕) (U : (p.obj x).left.Etale) : Over X := Over.mk (U.hom ≫ (p.obj x).hom)

/-- The map to the base of `x`. -/
abbrev resBaseHom (x : 𝓕) (U : (p.obj x).left.Etale) : resBase x U ⟶ p.obj x := Over.homMk U.hom rfl

/-- The restriction of an object to an étale scheme. -/
def res (x : 𝓕) (U : (p.obj x).left.Etale) : 𝓕 := (exists_lift hp (resBaseHom x U)).choose

/-- The base of the restriction. -/
def resIso (x : 𝓕) (U : (p.obj x).left.Etale) : p.obj (res hp x U) ≅ resBase x U := (exists_lift hp (resBaseHom x U)).choose_spec.choose

/-- The arrow from the restriction. -/
def resHom (x : 𝓕) (U : (p.obj x).left.Etale) : res hp x U ⟶ x := (exists_lift hp (resBaseHom x U)).choose_spec.choose_spec.choose

lemma map_resHom (x : 𝓕) (U : (p.obj x).left.Etale) : p.map (resHom hp x U) = (resIso hp x U).hom ≫ resBaseHom x U :=
  (exists_lift hp (resBaseHom x U)).choose_spec.choose_spec.choose_spec

/-- The map from the base of the restriction to the étale scheme. -/
def resLeft (x : 𝓕) (U : (p.obj x).left.Etale) : (p.obj (res hp x U)).left ⟶ U.left := (resIso hp x U).hom.left

instance (x : 𝓕) (U : (p.obj x).left.Etale) : IsIso (resLeft hp x U) := isIso_left (resIso hp x U)

lemma map_resHom_left (x : 𝓕) (U : (p.obj x).left.Etale) : (p.map (resHom hp x U)).left = resLeft hp x U ≫ U.hom := by
  rw [map_resHom, Over.comp_left]
  rfl

instance (x : 𝓕) (U : (p.obj x).left.Etale) : Etale (p.map (resHom hp x U)).left := by
  have hU : Etale U.hom := U.prop
  rw [map_resHom_left]
  infer_instance

variable {z : 𝓕} {x : 𝓕} (ζ : z ⟶ x) {U : (p.obj x).left.Etale} (k : (p.obj z).left ⟶ U.left) (hk : k ≫ U.hom = (p.map ζ).left)

include hk in
lemma exists_toRes : ∃ κ : z ⟶ res hp x U, (p.map κ).left ≫ resLeft hp x U = k ∧ κ ≫ resHom hp x U = ζ := by
  let c : p.obj z ⟶ resBase x U := Over.homMk k (by
    change k ≫ U.hom ≫ (p.obj x).hom = (p.obj z).hom
    rw [reassoc_of% hk, Over.w])
  have hc : (c ≫ (resIso hp x U).inv) ≫ p.map (resHom hp x U) = p.map ζ := by
    rw [map_resHom, Category.assoc, Iso.inv_hom_id_assoc]
    exact Over.OverMorphism.ext hk
  obtain ⟨κ, ⟨hκ, hκ'⟩, -⟩ := hp.unique_lift (resHom hp x U) ζ (c ≫ (resIso hp x U).inv) hc
  refine ⟨κ, ?_, hκ'⟩
  have h₁ : p.map κ ≫ (resIso hp x U).hom = c := by rw [hκ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun r ↦ r.left) h₁

/-- An arrow whose base goes through the étale scheme, as an arrow to the restriction. -/
def toRes : z ⟶ res hp x U := (exists_toRes hp ζ k hk).choose

lemma toRes_left : (p.map (toRes hp ζ k hk)).left ≫ resLeft hp x U = k := (exists_toRes hp ζ k hk).choose_spec.1

lemma toRes_hom : toRes hp ζ k hk ≫ resHom hp x U = ζ := (exists_toRes hp ζ k hk).choose_spec.2

include hp in
/-- Two arrows with the same base map which agree after an arrow are equal. -/
lemma hom_ext_res {z x : 𝓕} {U : (p.obj x).left.Etale} {a b : z ⟶ res hp x U} (h₁ : (p.map a).left ≫ resLeft hp x U = (p.map b).left ≫ resLeft hp x U)
    (h₂ : a ≫ resHom hp x U = b ≫ resHom hp x U) : a = b :=
  hom_ext_of_groupoid hp (resHom hp x U) (Over.OverMorphism.ext ((cancel_mono _).1 h₁)) h₂

/-- The restriction to a smaller étale scheme. -/
def resMap (x : 𝓕) {U V : (p.obj x).left.Etale} (a : V ⟶ U) : res hp x V ⟶ res hp x U :=
  toRes hp (resHom hp x V) (resLeft hp x V ≫ a.left) (by
    have h₁ : a.left ≫ U.hom = V.hom := MorphismProperty.Over.w a
    rw [Category.assoc, h₁, map_resHom_left])

variable (x) {V W : (p.obj x).left.Etale}

lemma resMap_left (a : V ⟶ U) : (p.map (resMap hp x a)).left ≫ resLeft hp x U = resLeft hp x V ≫ a.left := toRes_left hp _ _ _

lemma resMap_hom (a : V ⟶ U) : resMap hp x a ≫ resHom hp x U = resHom hp x V := toRes_hom hp _ _ _

lemma resMap_id : resMap hp x (𝟙 U) = 𝟙 _ := by
  refine hom_ext_res hp ?_ ?_
  · rw [resMap_left, p.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [resMap_hom, Category.id_comp]

lemma resMap_comp (a : V ⟶ U) (b : W ⟶ V) : resMap hp x b ≫ resMap hp x a = resMap hp x (b ≫ a) := by
  refine hom_ext_res hp ?_ ?_
  · rw [p.map_comp, Over.comp_left, Category.assoc, resMap_left, reassoc_of% resMap_left hp x b, resMap_left]
    rfl
  · rw [Category.assoc, resMap_hom, resMap_hom, resMap_hom]

lemma etale_resMap (a : V ⟶ U) : Etale (p.map (resMap hp x a)).left := by
  have ha : Etale a.left := Scheme.etale_etaleHom_left a
  have h₁ : (p.map (resMap hp x a)).left = resLeft hp x V ≫ a.left ≫ inv (resLeft hp x U) := by
    rw [← Category.assoc, IsIso.eq_comp_inv, resMap_left]
  rw [h₁]
  infer_instance

lemma resLeft_inv_apply (u : U.left) : resLeft hp x U ((inv (resLeft hp x U)) u) = u := by
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

end Restriction

section Sheaf

variable {x y : 𝓕} (b : p.obj x ⟶ p.obj y)

/-- The presheaf of the arrows from `x` to `y` over a map of the bases. -/
def homPresheafOver : (p.obj x).left.Etaleᵒᵖ ⥤ Type u where
  obj U := {φ : res hp x U.unop ⟶ y // p.map φ = p.map (resHom hp x U.unop) ≫ b}
  map a := ↾fun φ ↦ ⟨resMap hp x a.unop ≫ φ.1, by rw [p.map_comp, φ.2, ← Category.assoc, ← p.map_comp, resMap_hom]⟩
  map_id U := by
    ext φ
    change resMap hp x (𝟙 _) ≫ φ.1 = φ.1
    rw [resMap_id, Category.id_comp]
  map_comp a a' := by
    ext φ
    change resMap hp x (a'.unop ≫ a.unop) ≫ φ.1 = resMap hp x a'.unop ≫ resMap hp x a.unop ≫ φ.1
    rw [← resMap_comp, Category.assoc]

lemma homPresheafOver_map {U V : (p.obj x).left.Etale} (a : V ⟶ U) (φ : (homPresheafOver hp b).obj (op U)) :
    ((homPresheafOver hp b).map a.op φ).1 = resMap hp x a ≫ φ.1 := rfl

/-- The arrows over a map of the bases are a sheaf. -/
theorem isSheaf_homPresheafOver (H : IsEtalePrestack p) : Presieve.IsSheaf (p.obj x).left.smallEtaleTopology (homPresheafOver hp b) := by
  intro U R hR ψ hψ
  have hcov : ∀ y : (p.obj (res hp x U)).left, ∃ (V : (p.obj x).left.Etale) (g : V ⟶ U) (_ : R g) (v : (p.obj (res hp x V)).left),
      (p.map (resMap hp x g)).left v = y := fun y ↦ by
    obtain ⟨V, g, v, hg, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR (resLeft hp x U y)
    refine ⟨V, g, hg, (inv (resLeft hp x V)) v, ?_⟩
    apply (resLeft hp x U).injective
    rw [← Scheme.Hom.comp_apply, resMap_left, Scheme.Hom.comp_apply, resLeft_inv_apply, hv]
  -- the local arrows
  let P (t : 𝓕) (ρ : t ⟶ res hp x U) : Prop := ∃ (V : (p.obj x).left.Etale) (g : V ⟶ U) (_ : R g) (k : t ⟶ res hp x V), k ≫ resMap hp x g = ρ
  have key {V V' : (p.obj x).left.Etale} (g : V ⟶ U) (g' : V' ⟶ U) (hg : R g) (hg' : R g') {s : 𝓕} (k : s ⟶ res hp x V) (k' : s ⟶ res hp x V')
      (h : k ≫ resMap hp x g = k' ≫ resMap hp x g') : k ≫ (ψ g hg).1 = k' ≫ (ψ g' hg').1 := by
    have h₁ : k ≫ resHom hp x V = k' ≫ resHom hp x V' := by
      rw [← resMap_hom hp x g, ← resMap_hom hp x g', reassoc_of% h]
    have h₂ : ((p.map k).left ≫ resLeft hp x V) ≫ g.left = ((p.map k').left ≫ resLeft hp x V') ≫ g'.left := by
      have h₃ := congrArg (fun r ↦ (p.map r).left ≫ resLeft hp x U) h
      simp only [p.map_comp, Over.comp_left, Category.assoc, resMap_left] at h₃
      rw [Category.assoc, Category.assoc, h₃]
    let Z := Scheme.Etale.fibreProdOver g g'
    let l : (p.obj s).left ⟶ Z.left := pullback.lift _ _ h₂
    have hl₁ : l ≫ (Scheme.Etale.overFst g g').left = (p.map k).left ≫ resLeft hp x V := pullback.lift_fst _ _ _
    have hl₂ : l ≫ (Scheme.Etale.overSnd g g').left = (p.map k').left ≫ resLeft hp x V' := pullback.lift_snd _ _ _
    have hl : l ≫ Z.hom = (p.map (k ≫ resHom hp x V)).left := by
      have h₃ : (Scheme.Etale.overFst g g').left ≫ V.hom = Z.hom := MorphismProperty.Over.w _
      rw [← h₃, reassoc_of% hl₁, p.map_comp, Over.comp_left, map_resHom_left]
    let μ := toRes hp (k ≫ resHom hp x V) l hl
    have hμ₁ : μ ≫ resMap hp x (Scheme.Etale.overFst g g') = k := by
      refine hom_ext_res hp ?_ ?_
      · rw [p.map_comp, Over.comp_left, Category.assoc, resMap_left, reassoc_of% toRes_left hp _ l hl, hl₁]
      · rw [Category.assoc, resMap_hom, toRes_hom]
    have hμ₂ : μ ≫ resMap hp x (Scheme.Etale.overSnd g g') = k' := by
      refine hom_ext_res hp ?_ ?_
      · rw [p.map_comp, Over.comp_left, Category.assoc, resMap_left, reassoc_of% toRes_left hp _ l hl, hl₂]
      · rw [Category.assoc, resMap_hom, toRes_hom, h₁]
    have h₃ := congrArg Subtype.val (hψ (Scheme.Etale.overFst g g') (Scheme.Etale.overSnd g g') hg hg' (Scheme.Etale.over_condition g g'))
    rw [homPresheafOver_map, homPresheafOver_map] at h₃
    rw [← hμ₁, ← hμ₂, Category.assoc, Category.assoc, h₃]
  obtain ⟨β, hβ, hβ'⟩ := H.glue (p.map (resHom hp x U) ≫ b) P (fun t ρ h ↦ h.choose_spec.choose_spec.choose_spec.choose ≫ (ψ _ h.choose_spec.choose_spec.choose).1)
    (fun y ↦ by
      obtain ⟨V, g, hg, v, hv⟩ := hcov y
      exact ⟨_, resMap hp x g, etale_resMap hp x g, ⟨v, hv⟩, V, g, hg, 𝟙 _, Category.id_comp _⟩)
    (fun t ρ h ↦ by
      have h₁ := h.choose_spec.choose_spec.choose_spec.choose_spec
      rw [p.map_comp, (ψ _ h.choose_spec.choose_spec.choose).2, ← Category.assoc, ← p.map_comp, ← resMap_hom hp x h.choose_spec.choose, reassoc_of% h₁,
        p.map_comp, Category.assoc])
    (fun t t' ρ ρ' h h' s k k' hkk' ↦ by
      rw [← Category.assoc, ← Category.assoc]
      refine key _ _ _ _ _ _ ?_
      rw [Category.assoc, Category.assoc, h.choose_spec.choose_spec.choose_spec.choose_spec, h'.choose_spec.choose_spec.choose_spec.choose_spec, hkk'])
  refine ⟨⟨β, hβ⟩, fun V g hg ↦ Subtype.ext ?_, fun ψ' hψ' ↦ Subtype.ext (H.ext _ _ (ψ'.2.trans hβ.symm) fun y ↦ ?_)⟩
  · have h : P _ (resMap hp x g) := ⟨V, g, hg, 𝟙 _, Category.id_comp _⟩
    rw [homPresheafOver_map]
    refine (hβ' _ _ h).trans ?_
    refine (key _ _ h.choose_spec.choose_spec.choose hg _ (𝟙 _) ?_).trans (Category.id_comp _)
    rw [Category.id_comp]
    exact h.choose_spec.choose_spec.choose_spec.choose_spec
  · obtain ⟨V, g, hg, v, hv⟩ := hcov y
    refine ⟨_, resMap hp x g, etale_resMap hp x g, ⟨v, hv⟩, ?_⟩
    have h : P _ (resMap hp x g) := ⟨V, g, hg, 𝟙 _, Category.id_comp _⟩
    have h₁ := congrArg Subtype.val (hψ' g hg)
    rw [homPresheafOver_map] at h₁
    refine h₁.trans ?_
    refine Eq.trans ?_ (hβ' _ _ h).symm
    refine ((key _ _ h.choose_spec.choose_spec.choose hg _ (𝟙 _) ?_).trans (Category.id_comp _)).symm
    rw [Category.id_comp]
    exact h.choose_spec.choose_spec.choose_spec.choose_spec

/-- The sheaf of the arrows from `x` to `y` over a map of the bases. -/
def homSheaf (H : IsEtalePrestack p) : Sheaf (p.obj x).left.smallEtaleTopology (Type u) :=
  ⟨homPresheafOver hp b, (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_homPresheafOver hp b H)⟩

end Sheaf

section InverseImage

variable {x y t : 𝓕} (b : p.obj x ⟶ p.obj y) (τ : t ⟶ x)

lemma homSectionMap_cond {W : (p.obj x).left.Etale} {V : (p.obj t).left.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ (p.map τ).left) :
    (resLeft hp t V ≫ k) ≫ W.hom = (p.map (resHom hp t V ≫ τ)).left := by
  rw [p.map_comp, Over.comp_left, map_resHom_left, Category.assoc, Category.assoc, hk]

/-- The arrow between the restrictions of `t` and `x`, for an arrow `τ : t ⟶ x`. -/
def resOver {W : (p.obj x).left.Etale} {V : (p.obj t).left.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ (p.map τ).left) :
    res hp t V ⟶ res hp x W := toRes hp (resHom hp t V ≫ τ) (resLeft hp t V ≫ k) (homSectionMap_cond hp τ k hk)

lemma resOver_left {W : (p.obj x).left.Etale} {V : (p.obj t).left.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ (p.map τ).left) :
    (p.map (resOver hp τ k hk)).left ≫ resLeft hp x W = resLeft hp t V ≫ k := toRes_left hp _ _ _

lemma resOver_hom {W : (p.obj x).left.Etale} {V : (p.obj t).left.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ (p.map τ).left) :
    resOver hp τ k hk ≫ resHom hp x W = resHom hp t V ≫ τ := toRes_hom hp _ _ _

/-- The inverse image of the arrows from `x` to `y`, for an arrow `τ : t ⟶ x`. -/
def homSectionMap : SectionMap (p.map τ).left (homPresheafOver hp b) (homPresheafOver hp (p.map τ ≫ b)) where
  app {W V} k hk φ := ⟨resOver hp τ k hk ≫ φ.1, by
    rw [p.map_comp, φ.2, ← Category.assoc, ← p.map_comp, resOver_hom, p.map_comp, Category.assoc]⟩
  map_app {W V V'} k hk a k' hk' h φ := by
    refine Subtype.ext ?_
    change resMap hp t a ≫ resOver hp τ k hk ≫ φ.1 = resOver hp τ k' hk' ≫ φ.1
    rw [← Category.assoc]
    congr 1
    refine hom_ext_res hp ?_ ?_
    · rw [p.map_comp, Over.comp_left, Category.assoc, resOver_left, reassoc_of% resMap_left hp t a, resOver_left, h]
    · rw [Category.assoc, resOver_hom, reassoc_of% resMap_hom hp t a, resOver_hom]
  app_map {W W' V} k hk a k' hk' h φ := by
    refine Subtype.ext ?_
    change resOver hp τ k hk ≫ resMap hp x a ≫ φ.1 = resOver hp τ k' hk' ≫ φ.1
    rw [← Category.assoc]
    congr 1
    refine hom_ext_res hp ?_ ?_
    · rw [p.map_comp, Over.comp_left, Category.assoc, resMap_left, reassoc_of% resOver_left hp τ k hk, resOver_left, h]
    · rw [Category.assoc, resMap_hom, resOver_hom, resOver_hom]

lemma homSectionMap_app {W : (p.obj x).left.Etale} {V : (p.obj t).left.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ (p.map τ).left)
    (φ : (homPresheafOver hp b).obj (op W)) : ((homSectionMap hp b τ).app k hk φ).1 = resOver hp τ k hk ≫ φ.1 := rfl

/-- If `𝓕` comes from the étale site of `X`, the formation of the sheaf of arrows between two objects over étale `X`-schemes commutes with inverse images. -/
theorem isInverseImage_homSectionMap (s : X ⟶ S) (Hf : IsFaithfulUnder s p) (Hg : IsFullUnder s p) (m : p.obj x ≅ p.obj y) (hx : Etale (p.obj x).hom)
    (hy : Etale (p.obj y).hom) (ht : EtaleOverBaseChange s (p.obj t)) : (homSectionMap hp m.hom τ).IsInverseImage where
  exists_local V ψ v := by
    obtain ⟨ψ, hψ⟩ := ψ
    have hres : EtaleOverBaseChange s (p.obj (res hp t V)) := ht.of_etale (p.map (resHom hp t V))
    have hm : p.map (resHom hp t V ≫ τ) ≫ m.hom = p.map ψ := by rw [hψ, p.map_comp, Category.assoc]
    obtain ⟨t', ρ, hρ, ⟨y', hy'⟩, z, i, j, ω, hz, h₁, h₂, h₃⟩ := IsFullUnder.vertical hp Hg m hx hy (resHom hp t V ≫ τ) ψ hres hm
      ((inv (resLeft hp t V)) v)
    have hV : Etale V.hom := V.prop
    let V' : (p.obj t).left.Etale := Scheme.Etale.mk (((p.map ρ).left ≫ resLeft hp t V) ≫ V.hom)
    let a : V' ⟶ V := MorphismProperty.Over.homMk ((p.map ρ).left ≫ resLeft hp t V) rfl
    have hi : Etale (p.map i).left := by
      have h₄ : Etale ((p.map i).left ≫ (p.obj x).hom) := by rw [Over.w]; exact hz
      exact Etale.of_comp _ (p.obj x).hom
    let W : (p.obj x).left.Etale := Scheme.Etale.mk (p.map i).left
    have hk : (p.map ω).left ≫ W.hom = V'.hom ≫ (p.map τ).left := by
      change (p.map ω).left ≫ (p.map i).left = (((p.map ρ).left ≫ resLeft hp t V) ≫ V.hom) ≫ (p.map τ).left
      rw [← Over.comp_left, ← p.map_comp, h₁, p.map_comp, p.map_comp, Over.comp_left, Over.comp_left, map_resHom_left]
      simp only [Category.assoc]
    -- the arrow from the restriction of `x` to `z`
    let c : p.obj (res hp x W) ⟶ p.obj z := Over.homMk (resLeft hp x W) (by
      rw [← Over.w (p.map i), ← Over.w (p.map (resHom hp x W)), map_resHom_left, Category.assoc]
      rfl)
    obtain ⟨μ, ⟨hμ, hμ'⟩, -⟩ := hp.unique_lift i (resHom hp x W) c (Over.OverMorphism.ext (map_resHom_left hp x W).symm)
    -- the arrow from the restriction of `t` to `t'`
    have hVt : (p.obj t').hom = V'.hom ≫ (p.obj t).hom := by
      rw [← Over.w (p.map (ρ ≫ resHom hp t V)), p.map_comp, Over.comp_left, map_resHom_left]
      change _ = (((p.map ρ).left ≫ resLeft hp t V) ≫ V.hom) ≫ (p.obj t).hom
      simp only [Category.assoc]
    let d : p.obj (res hp t V') ⟶ p.obj t' := Over.homMk (resLeft hp t V') (by
      rw [hVt, ← Over.w (p.map (resHom hp t V')), map_resHom_left, Category.assoc])
    have hd : d ≫ p.map ρ = p.map (resMap hp t a) := by
      refine Over.OverMorphism.ext ((cancel_mono (resLeft hp t V)).1 ?_)
      rw [resMap_left, Over.comp_left, Category.assoc]
      rfl
    obtain ⟨ν, ⟨hν, hν'⟩, -⟩ := hp.unique_lift ρ (resMap hp t a) d hd
    refine ⟨V', a, W, (p.map ω).left, hk, ⟨μ ≫ j, ?_⟩, ⟨y', ?_⟩, Subtype.ext ?_⟩
    · rw [p.map_comp, ← h₃, ← Category.assoc, ← p.map_comp, hμ']
    · change ((p.map ρ).left ≫ resLeft hp t V) y' = v
      rw [Scheme.Hom.comp_apply, hy', resLeft_inv_apply]
    · change resMap hp t a ≫ ψ = resOver hp τ (p.map ω).left hk ≫ μ ≫ j
      have h₄ : resOver hp τ (p.map ω).left hk ≫ μ = ν ≫ ω := by
        refine hom_ext_of_groupoid hp i (Over.OverMorphism.ext ?_) ?_
        · rw [p.map_comp, p.map_comp, hμ, hν, Over.comp_left, Over.comp_left]
          exact resOver_left hp τ _ hk
        · rw [Category.assoc, Category.assoc, hμ', resOver_hom, h₁, reassoc_of% hν', reassoc_of% resMap_hom hp t a]
      rw [← Category.assoc, h₄, Category.assoc, h₂, reassoc_of% hν']
  eq_local W φ ψ V k hk h v := by
    have hW : Etale W.hom := W.prop
    have hx' : Etale (p.obj (res hp x W)).hom := by
      rw [← Over.w (p.map (resHom hp x W))]
      infer_instance
    have hres : EtaleOverBaseChange s (p.obj (res hp t V)) := ht.of_etale (p.map (resHom hp t V))
    have h₁ : resOver hp τ k hk ≫ φ.1 = resOver hp τ k hk ≫ ψ.1 := congrArg Subtype.val h
    obtain ⟨t', ρ, hρ, ⟨y', hy'⟩, z, i, ω, hz, h₂, h₃⟩ := Hf φ.1 ψ.1 hx' hy (φ.2.trans ψ.2.symm) (resOver hp τ k hk) hres h₁ ((inv (resLeft hp t V)) v)
    have hi : Etale (p.map i).left := by
      have h₄ : Etale ((p.map i).left ≫ (p.obj (res hp x W)).hom) := by rw [Over.w]; exact hz
      exact Etale.of_comp _ (p.obj (res hp x W)).hom
    let W' : (p.obj x).left.Etale := Scheme.Etale.mk (((p.map i).left ≫ resLeft hp x W) ≫ W.hom)
    let a : W' ⟶ W := MorphismProperty.Over.homMk ((p.map i).left ≫ resLeft hp x W) rfl
    have hW' : (p.obj z).hom = W'.hom ≫ (p.obj x).hom := by
      rw [← Over.w (p.map (i ≫ resHom hp x W)), p.map_comp, Over.comp_left, map_resHom_left]
      change _ = (((p.map i).left ≫ resLeft hp x W) ≫ W.hom) ≫ (p.obj x).hom
      simp only [Category.assoc]
    let d : p.obj (res hp x W') ⟶ p.obj z := Over.homMk (resLeft hp x W') (by
      rw [hW', ← Over.w (p.map (resHom hp x W')), map_resHom_left, Category.assoc])
    have hd : d ≫ p.map i = p.map (resMap hp x a) := by
      refine Over.OverMorphism.ext ((cancel_mono (resLeft hp x W)).1 ?_)
      rw [resMap_left, Over.comp_left, Category.assoc]
      rfl
    obtain ⟨ν, ⟨-, hν'⟩, -⟩ := hp.unique_lift i (resMap hp x a) d hd
    refine ⟨W', a, (p.map ω).left y', ?_, Subtype.ext ?_⟩
    · have h₄ : (p.map ω).left ≫ (p.map i).left ≫ resLeft hp x W = (p.map ρ).left ≫ resLeft hp t V ≫ k := by
        rw [← Category.assoc, ← Over.comp_left, ← p.map_comp, h₃, p.map_comp, Over.comp_left, Category.assoc, resOver_left]
      change ((p.map i).left ≫ resLeft hp x W) ((p.map ω).left y') = k v
      rw [← Scheme.Hom.comp_apply, h₄, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hy', resLeft_inv_apply]
    · rw [homPresheafOver_map, homPresheafOver_map, ← hν', Category.assoc, Category.assoc, h₂]

end InverseImage

end SGA.SGA1.ExposeXIII.BigStack
