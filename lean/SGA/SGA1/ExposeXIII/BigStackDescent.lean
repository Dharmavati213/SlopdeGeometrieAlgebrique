/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackGluing

/-!
# SGA 1, Exposé XIII, 1.4: gluing rigid decorated objects

A decorated object is rigid if it has no automorphisms. Rigid objects are easy to glue.

* `DescentFamily.exists_glue`: rigid decorated objects which are locally isomorphic on the overlaps glue to one object.
* `exists_hom_of_rigid_charts`: let `f : X ⟶ Y` be proper. If an object over a base change is covered by rigid charts which agree on the overlaps, then near each
  point of the base it comes from an object over the inverse image of an étale `Y`-scheme.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X Y : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X} (hp : p.IsFiberedInGroupoids) {𝓓 : Decoration p} {x : EtObj p}

section Lift

include hp in
/-- An arrow to `z` lifts locally to an object `v` over `z`, if it does so on the bases. -/
lemma exists_local_lift {t : 𝓕} {v z : EtObj p} {T : Over X} (hT : Etale T.hom) (n : T ⟶ p.obj z.obj) (m : p.obj v.obj ⟶ T) (α : v.obj ⟶ z.obj)
    (hα : p.map α = m ≫ n) (φ : t ⟶ z.obj) (g : p.obj t ⟶ T) (hg : p.map φ = g ≫ n) (y : (p.obj t).left) (y' : (p.obj v.obj).left)
    (hy : m.left y' = g.left y) : ∃ (t' : 𝓕) (ρ : t' ⟶ t) (τ : t' ⟶ v.obj), Etale (p.map ρ).left ∧ y ∈ Set.range (p.map ρ).left ∧ τ ≫ α = ρ ≫ φ ∧
      p.map τ ≫ m = p.map ρ ≫ g := by
  let W : Over X := Over.mk (pullback.fst g.left m.left ≫ (p.obj t).hom)
  let a : W ⟶ p.obj t := Over.homMk (pullback.fst g.left m.left) rfl
  let b : W ⟶ p.obj v.obj := Over.homMk (pullback.snd g.left m.left) (by
    change _ ≫ (p.obj v.obj).hom = pullback.fst g.left m.left ≫ (p.obj t).hom
    rw [← Over.w m, ← Over.w g, pullback.condition_assoc])
  have hab : a ≫ g = b ≫ m := Over.OverMorphism.ext pullback.condition
  have hm : Etale m.left := etale_over_left hT v.etale m
  obtain ⟨t', e, ρ, hρ⟩ := exists_lift hp a
  have he := isIso_left e
  obtain ⟨τ, ⟨hτ, hτ'⟩, -⟩ := hp.unique_lift α (ρ ≫ φ) (e.hom ≫ b) (by
    rw [hα, p.map_comp, hg, hρ, Category.assoc, Category.assoc, ← reassoc_of% hab])
  obtain ⟨q, hq, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g.left) (g := m.left) y y' hy.symm
  refine ⟨t', ρ, τ, ?_, ⟨e.inv.left q, ?_⟩, hτ', ?_⟩
  · rw [hρ, Over.comp_left]
    have : Etale a.left := inferInstanceAs (Etale (pullback.fst g.left m.left))
    infer_instance
  · rw [hρ, Over.comp_left, Scheme.Hom.comp_apply]
    exact (congrArg a.left (left_hom_inv_apply e q)).trans hq
  · rw [hτ, hρ, Category.assoc, Category.assoc, hab]

end Lift

variable (H : IsEtaleStack p) (Hf : IsFaithfulUnder (𝟙 X) p) (Hg : IsFullUnder (𝟙 X) p) (hD : 𝓓.IsRigid) {B : X.Etale} (F : DescentFamily 𝓓 B)

namespace DescentFamily

include hp H Hf Hg hD

/-- An arrow to a member of the family gives an arrow with the same germ to any other member, over a given map of the bases. -/
lemma exists_hom {t : 𝓕} {j j' : F.J} (α : t ⟶ (F.z j).obj) (c : p.obj t ⟶ p.obj (F.z j').obj) (h : p.map α ≫ F.m j = c ≫ F.m j') :
    ∃ β : t ⟶ (F.z j').obj, p.map β = c ∧ 𝓓.GermEq t (F.d j) α (F.d j') β := by
  -- the product of the two bases
  have hj : Etale (F.m j).left := etale_over_left (etale_overOf B) (F.z j).etale (F.m j)
  let T : Over X := Over.mk (pullback.fst (F.m j).left (F.m j').left ≫ (p.obj (F.z j).obj).hom)
  let n : T ⟶ p.obj (F.z j).obj := Over.homMk (pullback.fst (F.m j).left (F.m j').left) rfl
  let n' : T ⟶ p.obj (F.z j').obj := Over.homMk (pullback.snd (F.m j).left (F.m j').left) (by
    change _ ≫ (p.obj (F.z j').obj).hom = pullback.fst (F.m j).left (F.m j').left ≫ (p.obj (F.z j).obj).hom
    rw [← Over.w (F.m j), ← Over.w (F.m j'), pullback.condition_assoc])
  have hn : n ≫ F.m j = n' ≫ F.m j' := Over.OverMorphism.ext pullback.condition
  have hT : Etale T.hom := by
    have h₁ : Etale (F.m j').left := etale_over_left (etale_overOf B) (F.z j').etale (F.m j')
    change Etale (pullback.fst (F.m j).left (F.m j').left ≫ (p.obj (F.z j).obj).hom)
    infer_instance
  have hrel := F.rel j j' T hT n n' hn
  have h' : (p.map α).left ≫ (F.m j).left = c.left ≫ (F.m j').left := congrArg (fun r ↦ r.left) h
  let g : p.obj t ⟶ T := Over.homMk (pullback.lift (p.map α).left c.left h') (by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ (p.obj (F.z j).obj).hom = _
    rw [pullback.lift_fst_assoc, Over.w])
  have hg : g ≫ n = p.map α := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hg' : g ≫ n' = c := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  -- the local arrows
  let P (s : 𝓕) (ρ : s ⟶ t) : Prop := ∃ β : s ⟶ (F.z j').obj, p.map β = p.map ρ ≫ c ∧ 𝓓.GermEq s (F.d j) (ρ ≫ α) (F.d j') β
  have hP : EtaleLocally p t P := fun y ↦ by
    obtain ⟨v, m, α₀, β₀, ⟨y', hy'⟩, h₁, h₂, h₃⟩ := hrel (g.left y)
    obtain ⟨s, ρ, τ, hρ, hy, h₄, h₅⟩ := exists_local_lift hp hT n m α₀ h₁ α g hg.symm y y' hy'
    refine ⟨s, ρ, hρ, hy, τ ≫ β₀, ?_, .of_eq α₀ β₀ τ h₄ rfl h₃⟩
    rw [p.map_comp, h₂, reassoc_of% h₅, hg']
  obtain ⟨β, hβ, hβ'⟩ := H.glue c P (fun s ρ h ↦ h.choose) hP (fun s ρ h ↦ h.choose_spec.1) fun s s' ρ ρ' h h' r k k' hkk' ↦ by
    have e₁ := h.choose_spec.2.precomp hp k
    have e₂ := h'.choose_spec.2.precomp hp k'
    rw [← Category.assoc, ← hkk', Category.assoc] at e₂
    refine hD.eq_of_germEq hp H.toIsEtalePrestack ?_ (e₁.symm.trans hp Hf Hg e₂)
    rw [p.map_comp, p.map_comp, h.choose_spec.1, h'.choose_spec.1, ← Category.assoc, ← Category.assoc, ← p.map_comp, ← p.map_comp, hkk']
  refine ⟨β, hβ, .of_local (hP.mono fun s ρ h ↦ ?_)⟩
  rw [hβ' s ρ h]
  exact h.choose_spec.2

/-- Rigid decorated objects which are locally isomorphic on the overlaps glue to one object. -/
theorem exists_glue : ∃ (x₀ : EtObj p) (e : p.obj x₀.obj ≅ overOf B) (α : ∀ j, (F.z j).obj ⟶ x₀.obj), (∀ j, p.map (α j) ≫ e.hom = F.m j) ∧
    ∀ (t : 𝓕) (j j' : F.J) (β : t ⟶ (F.z j).obj) (γ : t ⟶ (F.z j').obj), p.map β ≫ F.m j = p.map γ ≫ F.m j' → 𝓓.GermEq t (F.d j) β (F.d j') γ →
      β ≫ α j = γ ≫ α j' := by
  obtain ⟨x₀, e, α, h₁, h₂⟩ := H.effective (T := overOf B) (fun j ↦ (F.z j).obj) F.m
    (fun j ↦ etale_over_left (etale_overOf B) (F.z j).etale (F.m j)) F.covers
    (fun t j j' β γ ↦ p.map β ≫ F.m j = p.map γ ≫ F.m j' ∧ 𝓓.GermEq t (F.d j) β (F.d j') γ) (fun _ _ _ _ _ h ↦ h.1)
    (fun t j j' β c h ↦ by
      obtain ⟨γ, hγ, hγ'⟩ := F.exists_hom hp H Hf Hg hD β c h
      exact ⟨γ, hγ, by rw [hγ, h], hγ'⟩)
    (fun t j j' β γ γ' h h' hb ↦ hD.eq_of_germEq hp H.toIsEtalePrestack hb (h.2.symm.trans hp Hf Hg h'.2))
    (fun t j β ↦ ⟨rfl, .refl _ _⟩) (fun t j j' β γ h ↦ ⟨h.1.symm, h.2.symm⟩)
    (fun t i j k β γ δ h h' ↦ ⟨h.1.trans h'.1, h.2.trans hp Hf Hg h'.2⟩)
    (fun t t' κ i j β γ h ↦ ⟨by rw [p.map_comp, p.map_comp, Category.assoc, Category.assoc, h.1], h.2.precomp hp κ⟩)
  exact ⟨⟨x₀, etale_hom_of_iso e (etale_overOf B)⟩, e, α, h₁, fun t j j' β γ hb hg ↦ h₂ t j j' β γ ⟨hb, hg⟩⟩

end DescentFamily

section Charts

variable {t : 𝓕} {I : Type u} (c : I → ObjChart hp 𝓓 x t)

/-- Charts which agree on the overlaps agree at every object. -/
lemma germEq_of_charts (hcompat : ∀ (i j : I) (N₀ : (p.obj t).left.Etale) (q : N₀ ⟶ (c i).N) (q' : N₀ ⟶ (c j).N),
      𝓓.GermEq (res hp t N₀) (c i).d (resMap hp t q ≫ (c i).φ) (c j).d (resMap hp t q' ≫ (c j).φ)) {s : 𝓕} {i j : I}
    (κ : s ⟶ res hp t (c i).N) (κ' : s ⟶ res hp t (c j).N) (h : κ ≫ resHom hp t (c i).N = κ' ≫ resHom hp t (c j).N) :
    𝓓.GermEq s (c i).d (κ ≫ (c i).φ) (c j).d (κ' ≫ (c j).φ) := by
  let N₀ := Scheme.Etale.fibreProd (c i).N (c j).N
  let q : N₀ ⟶ (c i).N := Scheme.Etale.fibreFst _ _
  let q' : N₀ ⟶ (c j).N := Scheme.Etale.fibreSnd _ _
  have h₁ : ((p.map κ).left ≫ resLeft hp t (c i).N) ≫ (c i).N.hom = (p.map (κ ≫ resHom hp t (c i).N)).left := by
    rw [p.map_comp, Over.comp_left, map_resHom_left, Category.assoc]
  have h₂ : ((p.map κ').left ≫ resLeft hp t (c j).N) ≫ (c j).N.hom = (p.map (κ ≫ resHom hp t (c i).N)).left := by
    rw [h, p.map_comp, Over.comp_left, map_resHom_left, Category.assoc]
  let l : (p.obj s).left ⟶ N₀.left := pullback.lift _ _ (h₁.trans h₂.symm)
  have hl₁ : l ≫ q.left = (p.map κ).left ≫ resLeft hp t (c i).N := pullback.lift_fst _ _ _
  have hl₂ : l ≫ q'.left = (p.map κ').left ≫ resLeft hp t (c j).N := pullback.lift_snd _ _ _
  have hl : l ≫ N₀.hom = (p.map (κ ≫ resHom hp t (c i).N)).left := by
    have h₃ : q.left ≫ (c i).N.hom = N₀.hom := MorphismProperty.Over.w q
    rw [← h₃, reassoc_of% hl₁, ← Category.assoc, h₁]
  let μ := toRes hp (κ ≫ resHom hp t (c i).N) l hl
  have hμ₁ : μ ≫ resMap hp t q = κ := by
    refine hom_ext_res hp ?_ ?_
    · rw [p.map_comp, Over.comp_left, Category.assoc, resMap_left, reassoc_of% toRes_left hp _ l hl, hl₁]
    · rw [Category.assoc, resMap_hom, toRes_hom]
  have hμ₂ : μ ≫ resMap hp t q' = κ' := by
    refine hom_ext_res hp ?_ ?_
    · rw [p.map_comp, Over.comp_left, Category.assoc, resMap_left, reassoc_of% toRes_left hp _ l hl, hl₂]
    · rw [Category.assoc, resMap_hom, toRes_hom, h]
  have e := (hcompat i j N₀ q q').precomp hp μ
  rwa [reassoc_of% hμ₁, reassoc_of% hμ₂] at e

end Charts

section Proper

variable {f : X ⟶ Y} [IsProper f] (t : Pushforward f p) {I : Type u} (c : I → ObjChart hp 𝓓 x t.obj)

include H Hf Hg hD in
/-- **XIII 1.4**: let `f` be proper. If an object over a base change is covered by charts with values in rigid decorated objects, and the charts agree on the overlaps,
then near each point of the base it comes from an object over the inverse image of an étale `Y`-scheme. -/
theorem exists_hom_of_rigid_charts (hcov : ∀ y : (p.obj t.obj).left, ∃ (i : I) (n : (c i).N.left), (c i).N.hom n = y)
    (hcompat : ∀ (i j : I) (N₀ : (p.obj t.obj).left.Etale) (q : N₀ ⟶ (c i).N) (q' : N₀ ⟶ (c j).N),
      𝓓.GermEq (res hp t.obj N₀) (c i).d (resMap hp t.obj q ≫ (c i).φ) (c j).d (resMap hp t.obj q' ≫ (c j).φ)) (y' : t.base.left) :
    ∃ (Z₃ : t.base.left.Etale) (z₃ : Z₃.left) (A : Pushforward f p), Z₃.hom z₃ = y' ∧ Etale A.base.hom ∧ Nonempty (t.restrict hp Z₃ ⟶ A) := by
  obtain ⟨Z₃, z₃, Z₁, l, hl, F, hz₃, -, hloc⟩ := exists_descentFamily hp t c hcov hcompat y'
  obtain ⟨x₀, e, α, hα, hglue⟩ := F.exists_glue hp H Hf Hg hD
  let B := (Scheme.Etale.pullback f).obj Z₁
  let M := (Scheme.Etale.pullback t.proj).obj Z₃
  let s := (t.restrict hp Z₃).obj
  let δ : M.left ⟶ B.left := SectionMap.directImageMap t.isPullback.w l hl
  have hδ : δ ≫ B.hom = M.hom ≫ (p.obj t.obj).hom := SectionMap.directImageMap_hom t.isPullback.w l hl
  -- the map of the bases
  let b : p.obj s ⟶ p.obj x₀.obj := (Over.homMk (resLeft hp t.obj M ≫ δ) (by
    change (resLeft hp t.obj M ≫ δ) ≫ B.hom = _
    rw [Category.assoc, hδ]
    exact resLeft_hom hp t.obj M) : p.obj s ⟶ overOf B) ≫ e.inv
  have hb : (b ≫ e.hom).left = resLeft hp t.obj M ≫ δ := by
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    rfl
  let P (t' : 𝓕) (ρ : t' ⟶ s) : Prop := ∃ (j : F.J) (ψ : t' ⟶ (F.z j).obj) (i : I) (κ : t' ⟶ res hp t.obj (c i).N),
        (p.map ψ).left ≫ (F.m j).left = (p.map ρ).left ≫ resLeft hp t.obj M ≫ δ ∧
        κ ≫ resHom hp t.obj (c i).N = ρ ≫ resHom hp t.obj M ∧ 𝓓.GermEq t' (c i).d (κ ≫ (c i).φ) (F.d j) ψ
  have hbase (t' : 𝓕) (ρ : t' ⟶ s) (h : P t' ρ) : p.map (h.choose_spec.choose ≫ α h.choose) = p.map ρ ≫ b := by
    rw [← cancel_mono e.hom, p.map_comp, Category.assoc, hα, Category.assoc]
    refine Over.OverMorphism.ext ?_
    rw [Over.comp_left, Over.comp_left, hb]
    exact h.choose_spec.choose_spec.choose_spec.choose_spec.1
  have key {t₁ t₂ r : 𝓕} {ρ₁ : t₁ ⟶ s} {ρ₂ : t₂ ⟶ s} {k : r ⟶ t₁} {k' : r ⟶ t₂} (hkk' : k ≫ ρ₁ = k' ≫ ρ₂) (j j' : F.J) (ψ : t₁ ⟶ (F.z j).obj)
      (ψ' : t₂ ⟶ (F.z j').obj) (i i' : I) (κ : t₁ ⟶ res hp t.obj (c i).N) (κ' : t₂ ⟶ res hp t.obj (c i').N)
      (hψ : (p.map ψ).left ≫ (F.m j).left = (p.map ρ₁).left ≫ resLeft hp t.obj M ≫ δ) (hκ : κ ≫ resHom hp t.obj (c i).N = ρ₁ ≫ resHom hp t.obj M)
      (hg : 𝓓.GermEq t₁ (c i).d (κ ≫ (c i).φ) (F.d j) ψ)
      (hψ' : (p.map ψ').left ≫ (F.m j').left = (p.map ρ₂).left ≫ resLeft hp t.obj M ≫ δ) (hκ' : κ' ≫ resHom hp t.obj (c i').N = ρ₂ ≫ resHom hp t.obj M)
      (hg' : 𝓓.GermEq t₂ (c i').d (κ' ≫ (c i').φ) (F.d j') ψ') : k ≫ ψ ≫ α j = k' ≫ ψ' ≫ α j' := by
    rw [← Category.assoc, ← Category.assoc]
    refine hglue _ _ _ _ _ ?_ ?_
    · refine Over.OverMorphism.ext ?_
      have e₁ : (p.map k).left ≫ (p.map ρ₁).left = (p.map k').left ≫ (p.map ρ₂).left := by
        rw [← Over.comp_left, ← Over.comp_left, ← p.map_comp, ← p.map_comp, hkk']
      rw [p.map_comp, p.map_comp, Over.comp_left, Over.comp_left, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, hψ, hψ',
        reassoc_of% e₁]
    · have e₁ := germEq_of_charts hp c hcompat (k ≫ κ) (k' ≫ κ') (by rw [Category.assoc, Category.assoc, hκ, hκ', reassoc_of% hkk'])
      rw [Category.assoc, Category.assoc] at e₁
      exact ((hg.precomp hp k).symm.trans hp Hf Hg e₁).trans hp Hf Hg (hg'.precomp hp k')
  obtain ⟨β, hβ, -⟩ := H.glue b P (fun t' ρ h ↦ h.choose_spec.choose ≫ α h.choose) hloc hbase fun t₁ t₂ ρ₁ ρ₂ h h' r k k' hkk' ↦
    key hkk' _ _ _ _ _ _ _ _ h.choose_spec.choose_spec.choose_spec.choose_spec.1 h.choose_spec.choose_spec.choose_spec.choose_spec.2.1
      h.choose_spec.choose_spec.choose_spec.choose_spec.2.2 h'.choose_spec.choose_spec.choose_spec.choose_spec.1
      h'.choose_spec.choose_spec.choose_spec.choose_spec.2.1 h'.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  -- the object of the direct image
  have he := isIso_left e
  have hA : IsPullback (p.obj x₀.obj).hom (e.hom.left ≫ pullback.fst Z₁.hom f) f Z₁.hom := by
    have h₁ : e.hom.left ≫ pullback.snd Z₁.hom f = (p.obj x₀.obj).hom := Over.w e.hom
    rw [← h₁]
    exact isPullback_of_iso_pullback f Z₁.hom e.hom.left
  let A : Pushforward f p := ⟨Over.mk Z₁.hom, x₀.obj, _, hA⟩
  refine ⟨Z₃, z₃, A, hz₃, Z₁.prop, ⟨Pushforward.Hom.mk (A := t.restrict hp Z₃) (B := A) (Over.homMk (U := Over.mk (Z₃.hom ≫ t.base.hom))
    (V := Over.mk Z₁.hom) l hl) β ?_⟩⟩
  have h₂ : (p.map β).left ≫ e.hom.left = resLeft hp t.obj M ≫ δ := (congrArg (fun r ↦ r.left ≫ e.hom.left) hβ).trans hb
  change (p.map β).left ≫ e.hom.left ≫ pullback.fst Z₁.hom f = (resLeft hp t.obj M ≫ pullback.fst Z₃.hom t.proj) ≫ l
  rw [reassoc_of% h₂, Category.assoc]
  exact congrArg (resLeft hp t.obj M ≫ ·) (SectionMap.directImageMap_fst t.isPullback.w l hl)

end Proper

end SGA.SGA1.ExposeXIII.BigStack
