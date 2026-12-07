/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStack
import SGA.SGA1.ExposeXIII.ExactDiagrams

/-!
# SGA 1, Exposé XIII, 1.10 and 1.12: exact diagrams of stacks

The stacks are given by categories fibred in groupoids over all schemes, as in `SGA.SGA1.ExposeXIII.BigStack`.

* `FunctorOver p q`: a functor between two such categories, over the base.
* `IsExactOver`: XIII 1.10.2. Condition a) is `IsExactDiagram`.
* `isFaithfulUnder_of_isExactDiagram`, `isFullUnder_of_isExactDiagram`, `isEssSurjUnder_of_isExactOver`: a diagram chase.
* `FunctorOver.pushforward`, `isExactOver_pushforward`: XIII 1.10.4, the direct image of an exact diagram is exact.
* `IsCohomologicallyProperStackLEZero.of_isExactDiagram`, `IsCohomologicallyProperStackLEOne.of_isExactOver`: XIII 1.12.
-/

universe w₃ v₃ w₂ v₂ w₁ v₁ w v u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X Y S : Scheme.{u}}

section Groupoid

variable {𝓕 : Type w} [Category.{v} 𝓕] {p : 𝓕 ⥤ Over X}

lemma isIso_left {T T' : Over X} (i : T ≅ T') : IsIso i.hom.left :=
  inferInstanceAs (IsIso ((Over.forget X).map i.hom))

lemma etale_hom_of_iso {T T' : Over X} (i : T ≅ T') (h : Etale T'.hom) : Etale T.hom := by
  have := isIso_left i
  rw [← Over.w i.hom]
  infer_instance

lemma etale_left_of_eq {T T' T₁ T₁' : Over X} {f : T ⟶ T'} {f₁ : T₁ ⟶ T₁'} (i : T ≅ T₁) (j : T' ≅ T₁')
    (h : f = i.hom ≫ f₁ ≫ j.inv) (hf : Etale f₁.left) : Etale f.left := by
  have := isIso_left i
  have : IsIso j.inv.left := isIso_left j.symm
  rw [h, Over.comp_left, Over.comp_left]
  infer_instance

lemma hom_ext_of_groupoid (hp : p.IsFiberedInGroupoids) {x y z : 𝓕} {a b : x ⟶ y} (c : y ⟶ z) (h : p.map a = p.map b) (hc : a ≫ c = b ≫ c) :
    a = b :=
  (hp.unique_lift c (b ≫ c) (p.map b) (p.map_comp b c).symm).unique ⟨h, hc⟩ ⟨rfl, rfl⟩

lemma isIso_of_isIso_map (hp : p.IsFiberedInGroupoids) {x y : 𝓕} (a : x ⟶ y) [IsIso (p.map a)] : IsIso a := by
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := hp.unique_lift a (𝟙 y) (inv (p.map a)) (by rw [IsIso.inv_hom_id, p.map_id])
  refine ⟨b, hom_ext_of_groupoid hp a ?_ ?_, hb'⟩
  · rw [p.map_comp, hb, IsIso.hom_inv_id, p.map_id]
  · rw [Category.assoc, hb', Category.comp_id, Category.id_comp]

/-- A full comparison with a condition on the bases: if the bases of `x` and `y` are isomorphic, the arrows to `x` and `y` can be chosen
compatible with this isomorphism. -/
lemma IsFullUnder.vertical {s : X ⟶ S} (hp : p.IsFiberedInGroupoids) (H : IsFullUnder s p) {x y : 𝓕} (m : p.obj x ≅ p.obj y)
    (hx : Etale (p.obj x).hom) (hy : Etale (p.obj y).hom) {t : 𝓕} (τ : t ⟶ x) (σ : t ⟶ y) (ht : EtaleOverBaseChange s (p.obj t))
    (hm : p.map τ ≫ m.hom = p.map σ) :
    EtaleLocally p t fun t' ρ ↦ ∃ (z : 𝓕) (i : z ⟶ x) (j : z ⟶ y) (ω : t' ⟶ z),
      Etale (p.obj z).hom ∧ ω ≫ i = ρ ≫ τ ∧ ω ≫ j = ρ ≫ σ ∧ p.map i ≫ m.hom = p.map j := by
  refine (H hx hy τ σ ht).mono ?_
  rintro t' ρ ⟨z, i, j, ω, hz, h₁, h₂⟩
  -- the part of the base of `z` where the two maps agree
  let a : (p.obj z).left ⟶ pullback (p.obj y).hom (p.obj y).hom := pullback.lift (p.map i ≫ m.hom).left (p.map j).left
    (by rw [Over.w, Over.w])
  let E : Over X := Over.mk (pullback.fst a (pullback.diagonal (p.obj y).hom) ≫ (p.obj z).hom)
  let c : E ⟶ p.obj z := Over.homMk (pullback.fst a (pullback.diagonal (p.obj y).hom)) rfl
  have hc : c ≫ p.map i ≫ m.hom = c ≫ p.map j := by
    refine Over.OverMorphism.ext ?_
    have h₃ : c.left ≫ a = pullback.snd a (pullback.diagonal (p.obj y).hom) ≫ pullback.diagonal (p.obj y).hom := pullback.condition
    have h₄ : a ≫ pullback.fst _ _ = (p.map i ≫ m.hom).left := pullback.lift_fst _ _ _
    have h₅ : a ≫ pullback.snd _ _ = (p.map j).left := pullback.lift_snd _ _ _
    refine (congrArg (c.left ≫ ·) h₄.symm).trans (Eq.trans ?_ (congrArg (c.left ≫ ·) h₅))
    rw [reassoc_of% h₃, reassoc_of% h₃, pullback.diagonal_fst, pullback.diagonal_snd]
  have hce : Etale c.left := inferInstanceAs (Etale (pullback.fst a (pullback.diagonal (p.obj y).hom)))
  obtain ⟨z', e, κ, hκ⟩ := exists_lift hp c
  -- the map of bases
  have h₆ : (p.map ω).left ≫ a = ((p.map ω) ≫ p.map j).left ≫ pullback.diagonal (p.obj y).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.lift_fst, ← Over.comp_left, ← p.map_comp,
        h₂, ← Category.assoc, ← p.map_comp, h₁, p.map_comp, p.map_comp, Category.assoc, hm]
    · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, pullback.lift_snd, Over.comp_left]
  let b : p.obj t' ⟶ E := Over.homMk (pullback.lift _ _ h₆) (by
    change pullback.lift _ _ h₆ ≫ pullback.fst _ _ ≫ (p.obj z).hom = _
    rw [pullback.lift_fst_assoc, Over.w])
  have hb : b ≫ c = p.map ω := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  obtain ⟨ω', ⟨-, hω'⟩, -⟩ := hp.unique_lift κ ω (b ≫ e.inv) (by rw [hκ, Category.assoc, e.inv_hom_id_assoc, hb])
  refine ⟨z', κ ≫ i, κ ≫ j, ω', ?_, by rw [reassoc_of% hω', h₁], by rw [reassoc_of% hω', h₂], ?_⟩
  · refine etale_hom_of_iso e ?_
    change Etale (c.left ≫ (p.obj z).hom)
    infer_instance
  · rw [p.map_comp, p.map_comp, Category.assoc, hκ, Category.assoc, Category.assoc, hc]

end Groupoid

/-- A functor between categories over the category of `X`-schemes, compatible with the base up to a given isomorphism. -/
structure FunctorOver {𝓕 : Type w} [Category.{v} 𝓕] {𝓖 : Type w₁} [Category.{v₁} 𝓖] (p : 𝓕 ⥤ Over X) (q : 𝓖 ⥤ Over X) where
  /-- The functor. -/
  F : 𝓕 ⥤ 𝓖
  /-- The comparison of the bases. -/
  e : F ⋙ q ≅ p

namespace FunctorOver

variable {𝓕 : Type w} [Category.{v} 𝓕] {𝓖 : Type w₁} [Category.{v₁} 𝓖] {𝓗 : Type w₂} [Category.{v₂} 𝓗]
  {p : 𝓕 ⥤ Over X} {q : 𝓖 ⥤ Over X} {r : 𝓗 ⥤ Over X} (P : FunctorOver p q) (Q : FunctorOver q r)

/-- The comparison of the base of an object. -/
abbrev E (x : 𝓕) : q.obj (P.F.obj x) ≅ p.obj x := P.e.app x

lemma map_F {x y : 𝓕} (φ : x ⟶ y) : q.map (P.F.map φ) = (P.E x).hom ≫ p.map φ ≫ (P.E y).inv := by
  have h := P.e.hom.naturality φ
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact h

/-- The composite of two functors over the base. -/
@[simps]
def comp : FunctorOver p r := ⟨P.F ⋙ Q.F, Functor.isoWhiskerLeft P.F Q.e ≪≫ P.e⟩

/-- An arrow to the image of an object comes from an arrow. -/
lemma exists_lift (hp : p.IsFiberedInGroupoids) (hq : q.IsFiberedInGroupoids) {x : 𝓕} {z₁ : 𝓖} (β : z₁ ⟶ P.F.obj x) :
    ∃ (z : 𝓕) (i : z ⟶ x) (k : P.F.obj z ≅ z₁), P.F.map i = k.hom ≫ β ∧ Nonempty (p.obj z ≅ q.obj z₁) := by
  obtain ⟨z, ε, i, hi⟩ := BigStack.exists_lift hp (q.map β ≫ (P.E x).hom)
  have h₁ : q.map (P.F.map i) = ((P.E z) ≪≫ ε).hom ≫ q.map β := by
    rw [map_F, hi, Iso.trans_hom, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨k, ⟨hk, hk'⟩, -⟩ := hq.unique_lift β (P.F.map i) _ h₁.symm
  have : IsIso (q.map k) := by rw [hk]; infer_instance
  have := isIso_of_isIso_map hq k
  exact ⟨z, i, asIso k, hk'.symm, ⟨ε⟩⟩

/-- An arrow that becomes a lift after `P` is a lift. -/
lemma exists_hom (hp : p.IsFiberedInGroupoids) (hq : q.IsFiberedInGroupoids) {x z t : 𝓕} (i : z ⟶ x) (θ : t ⟶ x)
    (β : P.F.obj t ⟶ P.F.obj z) (h : β ≫ P.F.map i = P.F.map θ) : ∃ ω : t ⟶ z, ω ≫ i = θ ∧ P.F.map ω = β := by
  have h₁ : ((P.E t).inv ≫ q.map β ≫ (P.E z).hom) ≫ p.map i = p.map θ := by
    have h₂ := congrArg q.map h
    rw [q.map_comp, map_F, map_F] at h₂
    rw [← cancel_mono (P.E x).inv, ← cancel_epi (P.E t).hom]
    simpa using h₂
  obtain ⟨ω, ⟨hω, hω'⟩, -⟩ := hp.unique_lift i θ _ h₁
  refine ⟨ω, hω', hom_ext_of_groupoid hq (P.F.map i) ?_ (by rw [← P.F.map_comp, hω', h])⟩
  rw [map_F, hω]
  simp

/-- A local property of the image gives a local property. -/
lemma etaleLocally (hp : p.IsFiberedInGroupoids) (hq : q.IsFiberedInGroupoids) {t : 𝓕} {R : ∀ s : 𝓖, (s ⟶ P.F.obj t) → Prop}
    (h : EtaleLocally q (P.F.obj t) R) :
    EtaleLocally p t fun t' ρ ↦ ∃ (s : 𝓖) (σ : s ⟶ P.F.obj t) (k : P.F.obj t' ≅ s), R s σ ∧ P.F.map ρ = k.hom ≫ σ := fun y ↦ by
  obtain ⟨s, σ, hσ, ⟨y', hy'⟩, hR⟩ := h ((P.E t).inv.left y)
  obtain ⟨t', ρ, k, hk, -⟩ := P.exists_lift hp hq σ
  have h₁ : p.map ρ = ((P.E t').symm ≪≫ q.mapIso k).hom ≫ q.map σ ≫ (P.E t).hom := by
    have h₂ := congrArg q.map hk
    rw [map_F, q.map_comp] at h₂
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.eq_inv_comp, ← cancel_mono (P.E t).inv]
    simpa using h₂
  refine ⟨t', ρ, etale_left_of_eq ((P.E t').symm ≪≫ q.mapIso k) (P.E t).symm h₁ hσ,
    ⟨((P.E t').symm ≪≫ q.mapIso k).inv.left y', ?_⟩, s, σ, k, hR, hk⟩
  rw [h₁, Over.comp_left, Over.comp_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, left_hom_inv_apply, hy']
  exact left_hom_inv_apply (P.E t) y

lemma etaleOverBaseChange {s : X ⟶ S} {t : 𝓕} (h : EtaleOverBaseChange s (p.obj t)) : EtaleOverBaseChange s (q.obj (P.F.obj t)) := by
  have := isIso_left (P.E t)
  exact h.of_etale (P.E t).hom

lemma etale_hom {x : 𝓕} (h : Etale (p.obj x).hom) : Etale (q.obj (P.F.obj x)).hom :=
  etale_hom_of_iso (P.E x) h

end FunctorOver

section Exact

variable {𝓐 : Type w} [Category.{v} 𝓐] {𝓐₁ : Type w₁} [Category.{v₁} 𝓐₁] {𝓐₂ : Type w₂} [Category.{v₂} 𝓐₂] {𝓐₃ : Type w₃} [Category.{v₃} 𝓐₃]
  {p : 𝓐 ⥤ Over X} {p₁ : 𝓐₁ ⥤ Over X} {p₂ : 𝓐₂ ⥤ Over X} {p₃ : 𝓐₃ ⥤ Over X}

/-- An arrow between the images of an object by two functors lies over the identity of the base of the object. -/
def IsVertical (P Q : FunctorOver p p₁) {x : 𝓐} (u : P.F.obj x ⟶ Q.F.obj x) : Prop :=
  p₁.map u = (P.E x).hom ≫ (Q.E x).inv

lemma IsVertical.isIso {P Q : FunctorOver p p₁} (hp₁ : p₁.IsFiberedInGroupoids) {x : 𝓐} {u : P.F.obj x ⟶ Q.F.obj x} (h : IsVertical P Q u) :
    IsIso u := by
  have h₁ : p₁.map u = (P.E x).hom ≫ (Q.E x).inv := h
  have : IsIso (p₁.map u) := by rw [h₁]; infer_instance
  exact isIso_of_isIso_map hp₁ u

/-- The base change of a vertical arrow. -/
lemma IsVertical.exists_restrict {P Q : FunctorOver p p₁} (hp₁ : p₁.IsFiberedInGroupoids) {x x' : 𝓐} {u : P.F.obj x ⟶ Q.F.obj x}
    (h : IsVertical P Q u) (θ : x' ⟶ x) : ∃ u' : P.F.obj x' ⟶ Q.F.obj x', IsVertical P Q u' ∧ u' ≫ Q.F.map θ = P.F.map θ ≫ u := by
  have h₁ : p₁.map u = (P.E x).hom ≫ (Q.E x).inv := h
  obtain ⟨u', ⟨hu, hu'⟩, -⟩ := hp₁.unique_lift (Q.F.map θ) (P.F.map θ ≫ u) ((P.E x').hom ≫ (Q.E x').inv) (by
    rw [p₁.map_comp, P.map_F, Q.map_F, h₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc])
  exact ⟨u', hu, hu'⟩

variable (P : FunctorOver p p₁) (P₁ P₂ : FunctorOver p₁ p₂) (a : P.F ⋙ P₁.F ≅ P.F ⋙ P₂.F)

/-- **XIII 1.10.2**: the diagram `Φ ⟶ Φ₁ ⇉ Φ₂ ⇶ Φ₃` is exact. Condition a) is `IsExactDiagram`. In condition b) the isomorphism `u` lies over the
identity of the base. (SGA does not say this, but it is meant: `u` is an isomorphism of the fibre.) -/
def IsExactOver (P₁₂ P₂₃ P₃₁ : FunctorOver p₂ p₃) (a₁ : P₂.F ⋙ P₃₁.F ≅ P₁.F ⋙ P₁₂.F) (a₂ : P₂.F ⋙ P₁₂.F ≅ P₁.F ⋙ P₂₃.F)
    (a₃ : P₂.F ⋙ P₂₃.F ≅ P₁.F ⋙ P₃₁.F) : Prop :=
  IsExactDiagram P.F P₁.F P₂.F a ∧
    ∀ (x₁ : 𝓐₁) (u : P₁.F.obj x₁ ⟶ P₂.F.obj x₁), IsVertical P₁ P₂ u →
      P₂₃.F.map u ≫ a₃.hom.app x₁ ≫ P₃₁.F.map u ≫ a₁.hom.app x₁ ≫ P₁₂.F.map u ≫ a₂.hom.app x₁ = 𝟙 _ →
        ∃ (x : 𝓐) (i : P.F.obj x ≅ x₁), P₁.F.map i.hom ≫ u = a.hom.app x ≫ P₂.F.map i.hom

variable {P P₁ P₂ a}

lemma map_injective_of_isExactDiagram (h : IsExactDiagram P.F P₁.F P₂.F a) {x y : 𝓐} {φ ψ : x ⟶ y} (e : P.F.map φ = P.F.map ψ) : φ = ψ :=
  (h (P.F.map ψ) (a.hom.naturality ψ)).unique e rfl

lemma map_of_isVertical_comp' {Q Q' : FunctorOver p p₁} {R R' : FunctorOver p₁ p₂} {x : 𝓐} {u : R.F.obj (Q.F.obj x) ⟶ R'.F.obj (Q'.F.obj x)}
    (h : IsVertical (Q.comp R) (Q'.comp R') u) :
    p₂.map u = (R.E (Q.F.obj x)).hom ≫ (Q.E x).hom ≫ (Q'.E x).inv ≫ (R'.E (Q'.F.obj x)).inv := by
  have h₁ : p₂.map u = ((Q.comp R).E x).hom ≫ ((Q'.comp R').E x).inv := h
  rw [h₁]
  simp [FunctorOver.E]

lemma map_of_isVertical_comp {x : 𝓐} {u : P₁.F.obj (P.F.obj x) ⟶ P₂.F.obj (P.F.obj x)} (h : IsVertical (P.comp P₁) (P.comp P₂) u) :
    p₂.map u = (P₁.E (P.F.obj x)).hom ≫ (P₂.E (P.F.obj x)).inv := by
  have h₁ : p₂.map u = ((P.comp P₁).E x).hom ≫ ((P.comp P₂).E x).inv := h
  rw [h₁]
  simp [FunctorOver.E]

section Chase

variable {s : X ⟶ S} (hp : p.IsFiberedInGroupoids) (hp₁ : p₁.IsFiberedInGroupoids) (hp₂ : p₂.IsFiberedInGroupoids)
  (h : IsExactDiagram P.F P₁.F P₂.F a)

include hp hp₁ h in
lemma isFaithfulUnder_of_isExactDiagram (H₁ : IsFaithfulUnder s p₁) : IsFaithfulUnder s p := by
  intro x y φ ψ hx hy hφψ t τ ht hτ
  have h₁ := H₁ (P.F.map φ) (P.F.map ψ) (P.etale_hom hx) (P.etale_hom hy) (by rw [P.map_F, P.map_F, hφψ]) (P.F.map τ)
    (P.etaleOverBaseChange ht) (by rw [← P.F.map_comp, hτ, P.F.map_comp])
  refine (P.etaleLocally hp hp₁ h₁).mono ?_
  rintro t' ρ ⟨s, σ, k, ⟨z₁, i₁, ω₁, hz₁, hi₁, hω₁⟩, hρ⟩
  obtain ⟨z, i, m, hi, ⟨ε⟩⟩ := P.exists_lift hp hp₁ i₁
  obtain ⟨ω, hω, -⟩ := P.exists_hom hp hp₁ i (ρ ≫ τ) (k.hom ≫ ω₁ ≫ m.inv) (by
    rw [hi, Category.assoc, Category.assoc, m.inv_hom_id_assoc, hω₁, P.F.map_comp, hρ, Category.assoc])
  refine ⟨z, i, ω, etale_hom_of_iso ε hz₁, map_injective_of_isExactDiagram h ?_, hω⟩
  rw [P.F.map_comp, P.F.map_comp, hi, Category.assoc, Category.assoc, hi₁]

include hp hp₁ hp₂ h in
lemma isFullUnder_of_isExactDiagram (ha : ∀ x, IsVertical (P.comp P₁) (P.comp P₂) (a.hom.app x)) (H₁ : IsFullUnder s p₁)
    (H₂ : IsFaithfulUnder s p₂) : IsFullUnder s p := by
  intro x y hx hy t τ σ ht
  have h₁ := H₁ (P.etale_hom hx) (P.etale_hom hy) (P.F.map τ) (P.F.map σ) (P.etaleOverBaseChange ht)
  refine (P.etaleLocally hp hp₁ h₁).trans ?_
  rintro t' ρ hρe ⟨s, σ', k, ⟨z₁, i₁, j₁, ω₁, hz₁, hi₁, hj₁⟩, hρ⟩
  obtain ⟨z, i, m, hi, ⟨ε⟩⟩ := P.exists_lift hp hp₁ i₁
  have hz : Etale (p.obj z).hom := etale_hom_of_iso ε hz₁
  let j : P.F.obj z ⟶ P.F.obj y := m.hom ≫ j₁
  obtain ⟨ω, hω, hω'⟩ := P.exists_hom hp hp₁ i (ρ ≫ τ) (k.hom ≫ ω₁ ≫ m.inv) (by
    rw [hi, Category.assoc, Category.assoc, m.inv_hom_id_assoc, hi₁, P.F.map_comp, hρ, Category.assoc])
  have hωj : P.F.map ω ≫ j = P.F.map (ρ ≫ σ) := by
    rw [hω', Category.assoc, Category.assoc, m.inv_hom_id_assoc, hj₁, P.F.map_comp, hρ, Category.assoc]
  -- the two images of `j`
  let Q := P.comp P₁
  have hna {v w : 𝓐} (φ : v ⟶ w) : P₁.F.map (P.F.map φ) ≫ a.hom.app w = a.hom.app v ≫ P₂.F.map (P.F.map φ) := a.hom.naturality φ
  have hb : p₂.map (P₁.F.map j ≫ a.hom.app y) = p₂.map (a.hom.app z ≫ P₂.F.map j) := by
    rw [p₂.map_comp, p₂.map_comp, map_of_isVertical_comp (ha y), map_of_isVertical_comp (ha z), P₁.map_F, P₂.map_F]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h₂ := H₂ (P₁.F.map j ≫ a.hom.app y) (a.hom.app z ≫ P₂.F.map j) (Q.etale_hom hz) ((P.comp P₂).etale_hom hy) hb (P₁.F.map (P.F.map ω))
    (Q.etaleOverBaseChange (ht.of_etale (p.map ρ))) (by
      rw [← Category.assoc, ← P₁.F.map_comp, hωj, hna, ← Category.assoc, hna, Category.assoc, ← P₂.F.map_comp, hωj])
  refine (Q.etaleLocally hp hp₂ h₂).mono ?_
  rintro t'' ρ' ⟨s₂, σ₂, k₂, ⟨z₂, i₂, ω₂, hz₂, hi₂, hω₂⟩, hρ'⟩
  obtain ⟨z', i', m₂, hi', ⟨ε'⟩⟩ := Q.exists_lift hp hp₂ i₂
  have hi'₂ : P₁.F.map (P.F.map i') = m₂.hom ≫ i₂ := hi'
  obtain ⟨ω', hω'', -⟩ := Q.exists_hom hp hp₂ i' (ρ' ≫ ω) (k₂.hom ≫ ω₂ ≫ m₂.inv) (by
    rw [hi', Category.assoc, Category.assoc, m₂.inv_hom_id_assoc, hω₂, Q.F.map_comp, hρ', Category.assoc]
    rfl)
  obtain ⟨j', hj', -⟩ := h (P.F.map i' ≫ j) (by
    have h₃ : P₁.F.map (P.F.map i') ≫ P₁.F.map j ≫ a.hom.app y = P₁.F.map (P.F.map i') ≫ a.hom.app z ≫ P₂.F.map j := by
      rw [hi'₂, Category.assoc, Category.assoc, hi₂]
    rw [P₁.F.map_comp, P₂.F.map_comp, Category.assoc, h₃, ← Category.assoc, hna, Category.assoc])
  refine ⟨z', i' ≫ i, j', ω', etale_hom_of_iso ε' hz₂, ?_, ?_⟩
  · rw [reassoc_of% hω'', hω, Category.assoc]
  · refine map_injective_of_isExactDiagram h ?_
    rw [P.F.map_comp, hj', ← Category.assoc, ← P.F.map_comp, hω'', P.F.map_comp, Category.assoc, hωj, ← P.F.map_comp, Category.assoc]

variable {P₁₂ P₂₃ P₃₁ : FunctorOver p₂ p₃} {a₁ : P₂.F ⋙ P₃₁.F ≅ P₁.F ⋙ P₁₂.F} {a₂ : P₂.F ⋙ P₁₂.F ≅ P₁.F ⋙ P₂₃.F}
  {a₃ : P₂.F ⋙ P₂₃.F ≅ P₁.F ⋙ P₃₁.F}

variable (a₁ a₂ a₃) in
/-- The composite in the cocycle condition. -/
abbrev cocycle {x₁ : 𝓐₁} (u : P₁.F.obj x₁ ⟶ P₂.F.obj x₁) : P₂₃.F.obj (P₁.F.obj x₁) ⟶ P₂₃.F.obj (P₁.F.obj x₁) :=
  P₂₃.F.map u ≫ a₃.hom.app x₁ ≫ P₃₁.F.map u ≫ a₁.hom.app x₁ ≫ P₁₂.F.map u ≫ a₂.hom.app x₁

lemma cocycle_naturality {x₁ x₁' : 𝓐₁} {u : P₁.F.obj x₁ ⟶ P₂.F.obj x₁} {u' : P₁.F.obj x₁' ⟶ P₂.F.obj x₁'} (θ : x₁' ⟶ x₁)
    (hu : u' ≫ P₂.F.map θ = P₁.F.map θ ≫ u) :
    cocycle a₁ a₂ a₃ u' ≫ P₂₃.F.map (P₁.F.map θ) = P₂₃.F.map (P₁.F.map θ) ≫ cocycle a₁ a₂ a₃ u := by
  have n₁ : P₃₁.F.map (P₂.F.map θ) ≫ a₁.hom.app x₁ = a₁.hom.app x₁' ≫ P₁₂.F.map (P₁.F.map θ) := a₁.hom.naturality θ
  have n₂ : P₁₂.F.map (P₂.F.map θ) ≫ a₂.hom.app x₁ = a₂.hom.app x₁' ≫ P₂₃.F.map (P₁.F.map θ) := a₂.hom.naturality θ
  have n₃ : P₂₃.F.map (P₂.F.map θ) ≫ a₃.hom.app x₁ = a₃.hom.app x₁' ≫ P₃₁.F.map (P₁.F.map θ) := a₃.hom.naturality θ
  have e₁ := congrArg P₂₃.F.map hu
  have e₂ := congrArg P₃₁.F.map hu
  have e₃ := congrArg P₁₂.F.map hu
  rw [Functor.map_comp, Functor.map_comp] at e₁ e₂ e₃
  unfold cocycle
  simp only [Category.assoc]
  rw [← n₂, reassoc_of% e₃, ← reassoc_of% n₁, reassoc_of% e₂, ← reassoc_of% n₃, reassoc_of% e₁]

include hp hp₁ hp₂ in
lemma isEssSurjUnder_of_isExactOver (hp₃ : p₃.IsFiberedInGroupoids) (h : IsExactOver P P₁ P₂ a P₁₂ P₂₃ P₃₁ a₁ a₂ a₃)
    (ha : ∀ x, IsVertical (P.comp P₁) (P.comp P₂) (a.hom.app x))
    (ha₁ : ∀ x, IsVertical (P₂.comp P₃₁) (P₁.comp P₁₂) (a₁.hom.app x)) (ha₂ : ∀ x, IsVertical (P₂.comp P₁₂) (P₁.comp P₂₃) (a₂.hom.app x))
    (ha₃ : ∀ x, IsVertical (P₂.comp P₂₃) (P₁.comp P₃₁) (a₃.hom.app x)) (hc : ∀ x, cocycle a₁ a₂ a₃ (a.hom.app x) = 𝟙 _)
    (H₁ : IsEssSurjUnder s p₁) (H₂ : IsFullUnder s p₂) (H₃ : IsFaithfulUnder s p₃) : IsEssSurjUnder s p := by
  have hna {v w : 𝓐} (φ : v ⟶ w) : P₁.F.map (P.F.map φ) ≫ a.hom.app w = a.hom.app v ≫ P₂.F.map (P.F.map φ) := a.hom.naturality φ
  intro t ht
  -- an object of the second category
  refine (P.etaleLocally hp hp₁ (H₁ (P.etaleOverBaseChange ht))).trans ?_
  rintro t' ρ hρe ⟨s₁, -, k, ⟨x₁, hx₁, ⟨τ₀⟩⟩, -⟩
  have ht' := ht.of_etale (p.map ρ)
  let τ₁ : P.F.obj t' ⟶ x₁ := k.hom ≫ τ₀
  clear_value τ₁
  -- an isomorphism of its images
  let Q := P.comp P₁
  have h₂ := H₂.vertical hp₂ (x := P₁.F.obj x₁) (y := P₂.F.obj x₁) (P₁.E x₁ ≪≫ (P₂.E x₁).symm) (P₁.etale_hom hx₁) (P₂.etale_hom hx₁)
    (t := Q.F.obj t') (P₁.F.map τ₁) (a.hom.app t' ≫ P₂.F.map τ₁) (Q.etaleOverBaseChange ht') (by
      rw [p₂.map_comp, map_of_isVertical_comp (ha t'), P₁.map_F, P₂.map_F]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
        Iso.trans_hom, Iso.symm_hom])
  refine (Q.etaleLocally hp hp₂ h₂).trans ?_
  rintro t₂ ρ₂ hρ₂e ⟨s₂, σ₂, k₂, ⟨z₂, i₂, j₂, ω₂, hz₂, hi₂, hj₂, hv⟩, hρ₂⟩
  have ht₂ := ht'.of_etale (p.map ρ₂)
  obtain ⟨y₁, θ, m, hθ, ⟨ε⟩⟩ := P₁.exists_lift hp₁ hp₂ i₂
  have hy₁ : Etale (p₁.obj y₁).hom := etale_hom_of_iso ε hz₂
  obtain ⟨u, hu, hu'⟩ : ∃ u : P₁.F.obj y₁ ⟶ P₂.F.obj y₁, IsVertical P₁ P₂ u ∧ u ≫ P₂.F.map θ = m.hom ≫ j₂ := by
    obtain ⟨u, ⟨h₃, h₄⟩, -⟩ := hp₂.unique_lift (P₂.F.map θ) (m.hom ≫ j₂) ((P₁.E y₁).hom ≫ (P₂.E y₁).inv) (by
      have h₅ := congrArg p₂.map hθ
      rw [p₂.map_comp, P₁.map_F] at h₅
      rw [p₂.map_comp, ← hv, ← reassoc_of% h₅, P₂.map_F]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
        Iso.trans_hom, Iso.symm_hom])
    exact ⟨u, h₃, h₄⟩
  have hρ₂' : P₁.F.map (P.F.map ρ₂) = k₂.hom ≫ σ₂ := hρ₂
  obtain ⟨τ₂, hτ₂, hτ₂'⟩ := P₁.exists_hom hp₁ hp₂ θ (P.F.map ρ₂ ≫ τ₁) (k₂.hom ≫ ω₂ ≫ m.inv) (by
    rw [hθ, Category.assoc, Category.assoc, m.inv_hom_id_assoc, hi₂, P₁.F.map_comp, hρ₂', Category.assoc])
  have hcomp : P₁.F.map τ₂ ≫ u = a.hom.app t₂ ≫ P₂.F.map τ₂ := by
    refine hom_ext_of_groupoid hp₂ (P₂.F.map θ) ?_ ?_
    · have h₃ : p₂.map u = (P₁.E y₁).hom ≫ (P₂.E y₁).inv := hu
      rw [p₂.map_comp, p₂.map_comp, map_of_isVertical_comp (ha t₂), P₁.map_F, P₂.map_F, h₃]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
        Iso.trans_hom, Iso.symm_hom]
    · rw [Category.assoc, hu', hτ₂', Category.assoc, Category.assoc, m.inv_hom_id_assoc, hj₂, Category.assoc, ← P₂.F.map_comp, hτ₂,
        P₂.F.map_comp, ← reassoc_of% hna ρ₂, hρ₂', Category.assoc]
  -- the cocycle condition
  let R := Q.comp P₂₃
  have hv₁ {w₁ : 𝓐₁} {u : P₁.F.obj w₁ ⟶ P₂.F.obj w₁} (hu : IsVertical P₁ P₂ u) : p₃.map (cocycle a₁ a₂ a₃ u) = 𝟙 _ := by
    have h₃ : p₂.map u = (P₁.E w₁).hom ≫ (P₂.E w₁).inv := hu
    unfold cocycle
    simp only [p₃.map_comp]
    rw [map_of_isVertical_comp' (ha₁ w₁), map_of_isVertical_comp' (ha₂ w₁), map_of_isVertical_comp' (ha₃ w₁), P₂₃.map_F, P₃₁.map_F, P₁₂.map_F, h₃]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
        Iso.trans_hom, Iso.symm_hom]
  have h₃ := H₃ (cocycle a₁ a₂ a₃ u) (𝟙 _) ((P₁.comp P₂₃).etale_hom hy₁) ((P₁.comp P₂₃).etale_hom hy₁) (by rw [hv₁ hu, p₃.map_id])
    (P₂₃.F.map (P₁.F.map τ₂)) (R.etaleOverBaseChange ht₂) (by
      rw [← cocycle_naturality τ₂ hcomp.symm, hc, Category.id_comp, Category.comp_id])
  refine (R.etaleLocally hp hp₃ h₃).mono ?_
  rintro t₃ ρ₃ ⟨s₃, σ₃, k₃, ⟨z₃, i₃, ω₃, hz₃, hi₃, hω₃⟩, hρ₃⟩
  obtain ⟨w₁, θ', m', hθ', ⟨ε'⟩⟩ := (P₁.comp P₂₃).exists_lift hp₁ hp₃ i₃
  have hw₁ : Etale (p₁.obj w₁).hom := etale_hom_of_iso ε' hz₃
  have hρ₃' : P₂₃.F.map (P₁.F.map (P.F.map ρ₃)) = k₃.hom ≫ σ₃ := hρ₃
  have hθ'' : P₂₃.F.map (P₁.F.map θ') = m'.hom ≫ i₃ := hθ'
  obtain ⟨τ₃, hτ₃, -⟩ := (P₁.comp P₂₃).exists_hom hp₁ hp₃ θ' (P.F.map ρ₃ ≫ τ₂) (k₃.hom ≫ ω₃ ≫ m'.inv) (by
    change _ ≫ P₂₃.F.map (P₁.F.map θ') = P₂₃.F.map (P₁.F.map (P.F.map ρ₃ ≫ τ₂))
    rw [hθ'', Category.assoc, Category.assoc, m'.inv_hom_id_assoc, hω₃, P₁.F.map_comp, P₂₃.F.map_comp, hρ₃', Category.assoc])
  obtain ⟨u', huv, hu''⟩ := hu.exists_restrict hp₂ θ'
  have hcoc : cocycle a₁ a₂ a₃ u' = 𝟙 _ := by
    refine hom_ext_of_groupoid hp₃ (P₂₃.F.map (P₁.F.map θ')) (by rw [hv₁ huv, p₃.map_id]) ?_
    rw [cocycle_naturality θ' hu'', Category.id_comp, hθ'', Category.assoc, hi₃, Category.comp_id]
  obtain ⟨x, i, hi⟩ := h.2 w₁ u' huv hcoc
  have hcomp' : P₁.F.map τ₃ ≫ u' = a.hom.app t₃ ≫ P₂.F.map τ₃ := by
    refine hom_ext_of_groupoid hp₂ (P₂.F.map θ') ?_ ?_
    · have h₃ : p₂.map u' = (P₁.E w₁).hom ≫ (P₂.E w₁).inv := huv
      rw [p₂.map_comp, p₂.map_comp, map_of_isVertical_comp (ha t₃), P₁.map_F, P₂.map_F, h₃]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
        Iso.trans_hom, Iso.symm_hom]
    · rw [Category.assoc, hu'', ← Category.assoc, ← P₁.F.map_comp, hτ₃, P₁.F.map_comp, Category.assoc, hcomp, reassoc_of% hna ρ₃,
        Category.assoc, ← P₂.F.map_comp, ← P₂.F.map_comp, hτ₃]
  obtain ⟨τ, -, -⟩ := h.1 (τ₃ ≫ i.inv) (by
    have h₄ : P₁.F.map i.inv ≫ a.hom.app x = u' ≫ P₂.F.map i.inv := by
      rw [← cancel_mono (P₂.F.map i.hom), Category.assoc, ← hi, ← Category.assoc, ← P₁.F.map_comp, i.inv_hom_id, P₁.F.map_id, Category.id_comp,
        Category.assoc, ← P₂.F.map_comp, i.inv_hom_id, P₂.F.map_id, Category.comp_id]
    rw [P₁.F.map_comp, P₂.F.map_comp, Category.assoc, h₄, reassoc_of% hcomp'])
  refine ⟨x, ?_, ⟨τ⟩⟩
  exact etale_hom_of_iso ((P.E x).symm ≪≫ p₁.mapIso i) hw₁

end Chase

end Exact

section DirectImage

variable {𝓐 : Type w} [Category.{v} 𝓐] {𝓐₁ : Type w₁} [Category.{v₁} 𝓐₁] {𝓐₂ : Type w₂} [Category.{v₂} 𝓐₂] {𝓐₃ : Type w₃} [Category.{v₃} 𝓐₃]
  {p : 𝓐 ⥤ Over X} {p₁ : 𝓐₁ ⥤ Over X} {p₂ : 𝓐₂ ⥤ Over X} {p₃ : 𝓐₃ ⥤ Over X} (f : X ⟶ Y)

namespace FunctorOver

variable (P : FunctorOver p p₁)

/-- The direct image of an object by a functor over the base. -/
abbrev pushforwardObj (A : Pushforward f p) : Pushforward f p₁ where
  base := A.base
  obj := P.F.obj A.obj
  proj := (P.E A.obj).hom.left ≫ A.proj
  isPullback := by
    have := isIso_left (P.E A.obj)
    refine IsPullback.of_iso A.isPullback (asIso (P.E A.obj).hom.left).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp

/-- The direct image of an arrow by a functor over the base. -/
abbrev pushforwardMap {A B : Pushforward f p} (a : A ⟶ B) : P.pushforwardObj f A ⟶ P.pushforwardObj f B :=
  (⟨Pushforward.baseHom (A := A) (B := B) a, P.F.map (Pushforward.objHom (A := A) (B := B) a), by
    rw [P.map_F, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, Category.assoc, ← Pushforward.comm a]
    refine congrArg _ (congrArg _ ?_)
    rw [← Over.comp_left_assoc, Iso.inv_hom_id, Over.id_left, Category.id_comp]⟩ : Pushforward.Hom (P.pushforwardObj f A) (P.pushforwardObj f B))

/-- The direct image of a functor over the base. -/
def pushforward : FunctorOver (Pushforward.proj' f p) (Pushforward.proj' f p₁) where
  F :=
    { obj := fun A ↦ P.pushforwardObj f A
      map := fun a ↦ P.pushforwardMap f a
      map_id := fun A ↦ Pushforward.hom_ext rfl (P.F.map_id A.obj)
      map_comp := fun _ _ ↦ Pushforward.hom_ext rfl (P.F.map_comp _ _) }
  e := NatIso.ofComponents (fun A ↦ Iso.refl A.base) fun {A B} φ ↦
    (Category.comp_id (Pushforward.baseHom (A := A) (B := B) φ)).trans (Category.id_comp _).symm

end FunctorOver

section Iso

variable {Q Q' : FunctorOver p p₁} {R R' : FunctorOver p₁ p₂} (b : Q.F ⋙ R.F ≅ Q'.F ⋙ R'.F)
  (hb : ∀ x, IsVertical (Q.comp R) (Q'.comp R') (b.hom.app x))

include hb in
lemma comm_of_isVertical (A : Pushforward f p) :
    (p₂.map (b.hom.app A.obj)).left ≫ ((R'.pushforward f).F.obj ((Q'.pushforward f).F.obj A)).proj =
      ((R.pushforward f).F.obj ((Q.pushforward f).F.obj A)).proj ≫ (𝟙 A.base : A.base ⟶ A.base).left := by
  change _ ≫ (R'.E (Q'.F.obj A.obj)).hom.left ≫ (Q'.E A.obj).hom.left ≫ A.proj =
    ((R.E (Q.F.obj A.obj)).hom.left ≫ (Q.E A.obj).hom.left ≫ A.proj) ≫ _
  have h₁ := map_of_isVertical_comp' (hb A.obj)
  have h₂ : p₂.map (b.hom.app A.obj) ≫ (R'.E (Q'.F.obj A.obj)).hom ≫ (Q'.E A.obj).hom =
      (R.E (Q.F.obj A.obj)).hom ≫ (Q.E A.obj).hom := by
    rw [h₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have h₃ := congrArg Over.Hom.left h₂
  rw [Over.comp_left, Over.comp_left, Over.comp_left] at h₃
  rw [Over.id_left, Category.comp_id, ← Category.assoc (R'.E _).hom.left, ← Category.assoc, h₃, Category.assoc]

include hb in
lemma comm_of_isVertical_inv (A : Pushforward f p) :
    (p₂.map (b.inv.app A.obj)).left ≫ ((R.pushforward f).F.obj ((Q.pushforward f).F.obj A)).proj =
      ((R'.pushforward f).F.obj ((Q'.pushforward f).F.obj A)).proj ≫ (𝟙 A.base : A.base ⟶ A.base).left := by
  have h₁ := comm_of_isVertical f b hb A
  have h₂ := h₁.trans (Category.comp_id _)
  refine Eq.trans ?_ (Category.comp_id _).symm
  rw [← h₂, ← Category.assoc, ← Over.comp_left, ← p₂.map_comp, Iso.inv_hom_id_app, p₂.map_id, Over.id_left]
  exact Category.id_comp _

/-- The direct image of an isomorphism of functors over the base. -/
def pushforwardIso : (Q.pushforward f).F ⋙ (R.pushforward f).F ≅ (Q'.pushforward f).F ⋙ (R'.pushforward f).F :=
  NatIso.ofComponents (fun A ↦
    { hom := (⟨𝟙 A.base, b.hom.app A.obj, comm_of_isVertical f b hb A⟩ :
        Pushforward.Hom ((R.pushforward f).F.obj ((Q.pushforward f).F.obj A)) ((R'.pushforward f).F.obj ((Q'.pushforward f).F.obj A)))
      inv := (⟨𝟙 A.base, b.inv.app A.obj, comm_of_isVertical_inv f b hb A⟩ :
        Pushforward.Hom ((R'.pushforward f).F.obj ((Q'.pushforward f).F.obj A)) ((R.pushforward f).F.obj ((Q.pushforward f).F.obj A)))
      hom_inv_id := Pushforward.hom_ext (Category.id_comp _) (Iso.hom_inv_id_app b _)
      inv_hom_id := Pushforward.hom_ext (Category.id_comp _) (Iso.inv_hom_id_app b _) })
    fun {A B} φ ↦ Pushforward.hom_ext
      ((Category.comp_id (Pushforward.baseHom (A := A) (B := B) φ)).trans (Category.id_comp _).symm)
      (b.hom.naturality (Pushforward.objHom (A := A) (B := B) φ))

lemma isVertical_pushforwardIso (A : Pushforward f p) :
    IsVertical ((Q.pushforward f).comp (R.pushforward f)) ((Q'.pushforward f).comp (R'.pushforward f)) ((pushforwardIso f b hb).hom.app A) :=
  (Category.id_comp (𝟙 A.base)).symm.trans (by simp [FunctorOver.pushforward, FunctorOver.E]; rfl)

end Iso

section Exact

variable {P : FunctorOver p p₁} {P₁ P₂ : FunctorOver p₁ p₂} {a : P.F ⋙ P₁.F ≅ P.F ⋙ P₂.F}
  (ha : ∀ x, IsVertical (P.comp P₁) (P.comp P₂) (a.hom.app x))

/-- **XIII 1.10.4**, condition a), for the direct image. -/
theorem isExactDiagram_pushforward (h : IsExactDiagram P.F P₁.F P₂.F a) :
    IsExactDiagram (P.pushforward f).F (P₁.pushforward f).F (P₂.pushforward f).F (pushforwardIso f a ha) := by
  intro A B φ hφ
  let φ₁ : P.F.obj A.obj ⟶ P.F.obj B.obj := Pushforward.objHom (A := P.pushforwardObj f A) (B := P.pushforwardObj f B) φ
  let v : A.base ⟶ B.base := Pushforward.baseHom (A := P.pushforwardObj f A) (B := P.pushforwardObj f B) φ
  have hφ₁ : P₁.F.map φ₁ ≫ a.hom.app B.obj = a.hom.app A.obj ≫ P₂.F.map φ₁ :=
    congrArg (fun c : (P₁.pushforward f).F.obj ((P.pushforward f).F.obj A) ⟶ (P₂.pushforward f).F.obj ((P.pushforward f).F.obj B) ↦
      Pushforward.objHom c) hφ
  obtain ⟨ψ, hψ, hu⟩ := h φ₁ hφ₁
  have hc : (p₁.map φ₁).left ≫ (P.E B.obj).hom.left ≫ B.proj = ((P.E A.obj).hom.left ≫ A.proj) ≫ v.left :=
    Pushforward.comm (A := P.pushforwardObj f A) (B := P.pushforwardObj f B) φ
  have hc' : (p.map ψ).left ≫ B.proj = A.proj ≫ v.left := by
    have := isIso_left (P.E A.obj)
    rw [← cancel_epi (P.E A.obj).hom.left, ← Category.assoc (P.E A.obj).hom.left A.proj, ← hc, ← hψ, P.map_F, Over.comp_left, Over.comp_left,
      Category.assoc, Category.assoc]
    refine congrArg _ (congrArg _ ?_)
    rw [← Over.comp_left_assoc, Iso.inv_hom_id, Over.id_left, Category.id_comp]
  refine ⟨(⟨v, ψ, hc'⟩ : Pushforward.Hom A B), Pushforward.hom_ext rfl hψ, fun ψ' hψ' ↦ ?_⟩
  refine Pushforward.hom_ext ?_ (hu _ ?_)
  · exact congrArg (Pushforward.baseHom (A := P.pushforwardObj f A) (B := P.pushforwardObj f B)) hψ'
  · exact congrArg (Pushforward.objHom (A := P.pushforwardObj f A) (B := P.pushforwardObj f B)) hψ'

variable {P₁₂ P₂₃ P₃₁ : FunctorOver p₂ p₃} {a₁ : P₂.F ⋙ P₃₁.F ≅ P₁.F ⋙ P₁₂.F} {a₂ : P₂.F ⋙ P₁₂.F ≅ P₁.F ⋙ P₂₃.F}
  {a₃ : P₂.F ⋙ P₂₃.F ≅ P₁.F ⋙ P₃₁.F}
  (ha₁ : ∀ x, IsVertical (P₂.comp P₃₁) (P₁.comp P₁₂) (a₁.hom.app x)) (ha₂ : ∀ x, IsVertical (P₂.comp P₁₂) (P₁.comp P₂₃) (a₂.hom.app x))
  (ha₃ : ∀ x, IsVertical (P₂.comp P₂₃) (P₁.comp P₃₁) (a₃.hom.app x))

/-- **XIII 1.10.4**, for the direct image of an exact diagram. -/
theorem isExactOver_pushforward (h : IsExactOver P P₁ P₂ a P₁₂ P₂₃ P₃₁ a₁ a₂ a₃) :
    IsExactOver (P.pushforward f) (P₁.pushforward f) (P₂.pushforward f) (pushforwardIso f a ha) (P₁₂.pushforward f) (P₂₃.pushforward f)
      (P₃₁.pushforward f) (pushforwardIso f a₁ ha₁) (pushforwardIso f a₂ ha₂) (pushforwardIso f a₃ ha₃) := by
  refine ⟨isExactDiagram_pushforward f ha h.1, fun A u hu hc ↦ ?_⟩
  let u₁ : P₁.F.obj A.obj ⟶ P₂.F.obj A.obj := Pushforward.objHom (A := P₁.pushforwardObj f A) (B := P₂.pushforwardObj f A) u
  let v : A.base ⟶ A.base := Pushforward.baseHom (A := P₁.pushforwardObj f A) (B := P₂.pushforwardObj f A) u
  have hv : v = 𝟙 _ := hu.trans (Category.id_comp (𝟙 A.base))
  have hcomm : (p₂.map u₁).left ≫ (P₂.E A.obj).hom.left ≫ A.proj = ((P₁.E A.obj).hom.left ≫ A.proj) ≫ v.left :=
    Pushforward.comm (A := P₁.pushforwardObj f A) (B := P₂.pushforwardObj f A) u
  have hu₁ : IsVertical P₁ P₂ u₁ := by
    change p₂.map u₁ = (P₁.E A.obj).hom ≫ (P₂.E A.obj).inv
    rw [Iso.eq_comp_inv]
    refine Over.OverMorphism.ext (A.isPullback.hom_ext ?_ ?_)
    · rw [Over.w, Over.w]
    · rw [Over.comp_left, Category.assoc, hcomm, hv, Over.id_left, Category.comp_id]
  have hc₁ : cocycle a₁ a₂ a₃ u₁ = 𝟙 _ := congrArg (Pushforward.objHom
    (A := P₂₃.pushforwardObj f (P₁.pushforwardObj f A)) (B := P₂₃.pushforwardObj f (P₁.pushforwardObj f A))) hc
  obtain ⟨x, i, hi⟩ := h.2 A.obj u₁ hu₁ hc₁
  -- the object of the direct image
  let j : p.obj x ≅ p₁.obj A.obj := (P.E x).symm ≪≫ p₁.mapIso i
  have hj := isIso_left j
  let B : Pushforward f p := ⟨A.base, x, j.hom.left ≫ A.proj, by
    refine IsPullback.of_iso A.isPullback (asIso j.hom.left).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp⟩
  have h₁ : (p₁.map i.hom).left ≫ A.proj = ((P.E x).hom.left ≫ j.hom.left ≫ A.proj) ≫ (𝟙 A.base : A.base ⟶ A.base).left := by
    have h₂ : (P.E x).hom ≫ j.hom = p₁.map i.hom := (P.E x).hom_inv_id_assoc _
    rw [Over.id_left, Category.comp_id, ← Category.assoc, ← Over.comp_left, h₂]
  have h₂ : (p₁.map i.inv).left ≫ (P.E x).hom.left ≫ j.hom.left ≫ A.proj = A.proj ≫ (𝟙 A.base : A.base ⟶ A.base).left := by
    rw [Over.id_left, Category.comp_id] at h₁ ⊢
    rw [← h₁, ← Category.assoc, ← Over.comp_left, ← p₁.map_comp, i.inv_hom_id, p₁.map_id, Over.id_left, Category.id_comp]
  let I : (P.pushforward f).F.obj B ≅ A :=
    { hom := (⟨𝟙 A.base, i.hom, h₁⟩ : Pushforward.Hom (P.pushforwardObj f B) A)
      inv := (⟨𝟙 A.base, i.inv, h₂⟩ : Pushforward.Hom A (P.pushforwardObj f B))
      hom_inv_id := Pushforward.hom_ext (A := P.pushforwardObj f B) (B := P.pushforwardObj f B) (Category.id_comp _) i.hom_inv_id
      inv_hom_id := Pushforward.hom_ext (Category.id_comp _) i.inv_hom_id }
  refine ⟨B, I, Pushforward.hom_ext (A := P₁.pushforwardObj f (P.pushforwardObj f B)) (B := P₂.pushforwardObj f A) ?_ hi⟩
  change 𝟙 A.base ≫ v = 𝟙 A.base ≫ 𝟙 A.base
  rw [hv]

variable {f} {s : Y ⟶ S} (hp : p.IsFiberedInGroupoids) (hp₁ : p₁.IsFiberedInGroupoids) (hp₂ : p₂.IsFiberedInGroupoids)

include ha hp hp₁ hp₂ in
/-- **XIII 1.12 1)**: let `Φ ⟶ Φ₁ ⇉ Φ₂` be an exact diagram. If `(Φ₁, f)` is cohomologically proper in dimension `≤ 0` and `(Φ₂, f)` in dimension
`≤ -1`, then `(Φ, f)` is cohomologically proper in dimension `≤ 0`. (The stacks are given by their extensions to all `X`-schemes, and the diagram
of these extensions is exact. In SGA only the diagram on the étale site of `X` is supposed to be exact.) -/
theorem IsCohomologicallyProperStackLEZero.of_isExactDiagram (h : IsExactDiagram P.F P₁.F P₂.F a)
    (H₁ : IsCohomologicallyProperStackLEZero s f p₁) (H₂ : IsCohomologicallyProperStackLENegOne s f p₂) :
    IsCohomologicallyProperStackLEZero s f p :=
  ⟨isFaithfulUnder_of_isExactDiagram (Pushforward.isFiberedInGroupoids hp) (Pushforward.isFiberedInGroupoids hp₁)
      (isExactDiagram_pushforward f ha h) H₁.1,
    isFullUnder_of_isExactDiagram (Pushforward.isFiberedInGroupoids hp) (Pushforward.isFiberedInGroupoids hp₁)
      (Pushforward.isFiberedInGroupoids hp₂) (isExactDiagram_pushforward f ha h) (isVertical_pushforwardIso f a ha) H₁.2 H₂⟩

include ha ha₁ ha₂ ha₃ hp hp₁ hp₂ in
/-- **XIII 1.12 2)**: let `Φ ⟶ Φ₁ ⇉ Φ₂ ⇶ Φ₃` be an exact diagram. If `(Φ₁, f)` is cohomologically proper in dimension `≤ 1`, `(Φ₂, f)` in dimension
`≤ 0` and `(Φ₃, f)` in dimension `≤ -1`, then `(Φ, f)` is cohomologically proper in dimension `≤ 1`. (In SGA the first hypothesis is printed for
`Φ` instead of `Φ₁`. The stacks are given by their extensions to all `X`-schemes, and the diagram of these extensions is exact. In SGA only the
diagram on the étale site of `X` is supposed to be exact. The hypothesis `hc` is the commutative diagram of 1.10.2.) -/
theorem IsCohomologicallyProperStackLEOne.of_isExactOver (hp₃ : p₃.IsFiberedInGroupoids) (h : IsExactOver P P₁ P₂ a P₁₂ P₂₃ P₃₁ a₁ a₂ a₃)
    (hc : ∀ x, cocycle a₁ a₂ a₃ (a.hom.app x) = 𝟙 _)
    (H₁ : IsCohomologicallyProperStackLEOne s f p₁) (H₂ : IsCohomologicallyProperStackLEZero s f p₂)
    (H₃ : IsCohomologicallyProperStackLENegOne s f p₃) : IsCohomologicallyProperStackLEOne s f p := by
  have h₁ := isExactOver_pushforward f ha ha₁ ha₂ ha₃ h
  have h₂ := IsCohomologicallyProperStackLEZero.of_isExactDiagram ha hp hp₁ hp₂ h.1 H₁.leZero H₂.leNegOne
  refine ⟨h₂.1, h₂.2, isEssSurjUnder_of_isExactOver (Pushforward.isFiberedInGroupoids hp) (Pushforward.isFiberedInGroupoids hp₁)
    (Pushforward.isFiberedInGroupoids hp₂) (Pushforward.isFiberedInGroupoids hp₃) h₁ (isVertical_pushforwardIso f a ha)
    (isVertical_pushforwardIso f a₁ ha₁) (isVertical_pushforwardIso f a₂ ha₂) (isVertical_pushforwardIso f a₃ ha₃) (fun A ↦ ?_)
    H₁.2.2 H₂.2 H₃⟩
  refine Pushforward.hom_ext (A := P₂₃.pushforwardObj f (P₁.pushforwardObj f (P.pushforwardObj f A)))
    (B := P₂₃.pushforwardObj f (P₁.pushforwardObj f (P.pushforwardObj f A))) ?_ (hc A.obj)
  change 𝟙 A.base ≫ 𝟙 A.base ≫ 𝟙 A.base ≫ 𝟙 A.base ≫ 𝟙 A.base ≫ 𝟙 A.base = 𝟙 A.base
  simp only [Category.comp_id]

end Exact

end DirectImage

end SGA.SGA1.ExposeXIII.BigStack
