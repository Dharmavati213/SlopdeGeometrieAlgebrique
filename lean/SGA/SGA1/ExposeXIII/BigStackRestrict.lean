/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackProperReduction

/-!
# SGA 1, Exposé XIII, §1: the restriction of a stack

Let `p : 𝓕 ⥤ Over X` be a category fibred in groupoids, and `e : X₁ ⟶ X` a morphism. An object of `Restrict e p` is an object of `𝓕` together with
a map from its base to `X₁`, over `X`. If `p` is a stack which comes from the étale site of `X`, and `e` is étale, then `Restrict e p` is a stack which comes
from the étale site of `X₁`.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X X₁ : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕]

/-- The objects of `𝓕` whose base is a scheme over `X₁`. -/
structure Restrict (e : X₁ ⟶ X) (p : 𝓕 ⥤ Over X) where
  /-- The object of `𝓕`. -/
  obj : 𝓕
  /-- The map to `X₁`. -/
  map : (p.obj obj).left ⟶ X₁
  w : map ≫ e = (p.obj obj).hom

namespace Restrict

variable {e : X₁ ⟶ X} {p : 𝓕 ⥤ Over X}

/-- The arrows of `𝓕` whose base is a map over `X₁`. -/
@[ext]
structure Hom (A B : Restrict e p) where
  /-- The arrow of `𝓕`. -/
  hom : A.obj ⟶ B.obj
  comm : (p.map hom).left ≫ B.map = A.map

instance : Category (Restrict e p) where
  Hom := Hom
  id A := ⟨𝟙 _, by simp⟩
  comp a b := ⟨a.hom ≫ b.hom, by rw [p.map_comp, Over.comp_left, Category.assoc, b.comm, a.comm]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The arrow of `𝓕`. -/
abbrev objHom {A B : Restrict e p} (a : A ⟶ B) : A.obj ⟶ B.obj := Hom.hom a

/-- An arrow, from an arrow of `𝓕`. -/
abbrev homMk {A B : Restrict e p} (a : A.obj ⟶ B.obj) (h : (p.map a).left ≫ B.map = A.map) : A ⟶ B := (⟨a, h⟩ : Hom A B)

lemma comm {A B : Restrict e p} (a : A ⟶ B) : (p.map (objHom a)).left ≫ B.map = A.map := Hom.comm a

@[ext]
lemma hom_ext {A B : Restrict e p} {a b : A ⟶ B} (h : objHom a = objHom b) : a = b := Hom.ext h

@[simp] lemma comp_hom {A B C : Restrict e p} (a : A ⟶ B) (b : B ⟶ C) : objHom (a ≫ b) = objHom a ≫ objHom b := rfl
@[simp] lemma id_hom (A : Restrict e p) : objHom (𝟙 A) = 𝟙 A.obj := rfl

variable (e p) in
/-- The structure functor of the restriction. -/
@[simps]
def proj' : Restrict e p ⥤ Over X₁ where
  obj A := Over.mk A.map
  map a := Over.homMk (p.map (objHom a)).left (comm a)
  map_id A := Over.OverMorphism.ext (by simp)
  map_comp a b := Over.OverMorphism.ext (by simp)

/-- An arrow to the object of `𝓕`, as an object of the restriction. -/
@[simps]
def overObj (A : Restrict e p) {t : 𝓕} (ρ : t ⟶ A.obj) : Restrict e p := ⟨t, (p.map ρ).left ≫ A.map, by rw [Category.assoc, A.w, Over.w]⟩

/-- The arrow from this object. -/
abbrev overHom (A : Restrict e p) {t : 𝓕} (ρ : t ⟶ A.obj) : A.overObj ρ ⟶ A := homMk ρ rfl

/-- Every arrow to `A` comes from an arrow of `𝓕`. -/
lemma hom_ind {A : Restrict e p} {P : ∀ B : Restrict e p, Hom B A → Prop} (h : ∀ (t : 𝓕) (ρ : t ⟶ A.obj), P (A.overObj ρ) ⟨ρ, rfl⟩)
    (B : Restrict e p) (b : Hom B A) : P B b := by
  have key (t : 𝓕) (ρ : t ⟶ A.obj) (m : (p.obj t).left ⟶ X₁) (w : m ≫ e = (p.obj t).hom) (hρ : (p.map ρ).left ≫ A.map = m) :
      P ⟨t, m, w⟩ ⟨ρ, hρ⟩ := by
    subst hρ
    exact h t ρ
  exact key B.obj b.hom B.map B.w b.comm

/-- A map over `X₁` as a map over `X`. -/
def mapX {A B : Restrict e p} (b : (proj' e p).obj A ⟶ (proj' e p).obj B) : p.obj A.obj ⟶ p.obj B.obj :=
  Over.homMk b.left (by
    have h : b.left ≫ B.map = A.map := Over.w b
    rw [← B.w, ← A.w, reassoc_of% h])

lemma mapX_map {A B : Restrict e p} (a : A ⟶ B) : mapX ((proj' e p).map a) = p.map (objHom a) := Over.OverMorphism.ext rfl

/-- An isomorphism over `X₁` as an isomorphism over `X`. -/
def isoX {A B : Restrict e p} (i : (proj' e p).obj A ≅ (proj' e p).obj B) : p.obj A.obj ≅ p.obj B.obj where
  hom := mapX i.hom
  inv := mapX i.inv
  hom_inv_id := Over.OverMorphism.ext (congrArg (fun r ↦ r.left) i.hom_inv_id)
  inv_hom_id := Over.OverMorphism.ext (congrArg (fun r ↦ r.left) i.inv_hom_id)

lemma map_eq_of_map_eq {A B : Restrict e p} {a b : A ⟶ B} (h : (proj' e p).map a = (proj' e p).map b) : p.map (objHom a) = p.map (objHom b) :=
  Over.OverMorphism.ext (congrArg (fun r ↦ r.left) h)

lemma isFiberedInGroupoids (hp : p.IsFiberedInGroupoids) : (proj' e p).IsFiberedInGroupoids where
  exists_lift {V U} a A hA := by
    subst hA
    have key (T T' : Over X) (h : T = T') (m : T'.left ⟶ X₁) : ∃ hT : (Over.mk ((eqToHom h).left ≫ m) : Over X₁) = Over.mk m,
        (eqToHom hT).left = (eqToHom h).left := by
      subst h
      have h₁ (A B : Over X₁) (h : A = B) : (eqToHom h).left = eqToHom (congrArg (fun C ↦ C.left) h) := by
        subst h
        rfl
      exact ⟨congrArg Over.mk (Category.id_comp m), (h₁ _ _ _).trans rfl⟩
    have ha : a.left ≫ A.map = V.hom := Over.w a
    let g : Over.mk (V.hom ≫ e) ⟶ p.obj A.obj := Over.homMk a.left (by rw [← A.w, reassoc_of% ha]; rfl)
    obtain ⟨y, φ, h⟩ := hp.exists_lift g A.obj rfl
    have hy := IsHomLift.domain_eq p g φ
    have hφ : p.map φ = eqToHom hy ≫ g := by simpa using IsHomLift.fac' p g φ
    obtain ⟨hT, hT'⟩ := key _ _ hy V.hom
    let B : Restrict e p := ⟨y, (eqToHom hy).left ≫ V.hom, by
      rw [Category.assoc]
      exact Over.w (eqToHom hy)⟩
    have hb : (p.map φ).left ≫ A.map = B.map := by
      rw [hφ, Over.comp_left, Category.assoc]
      exact congrArg ((eqToHom hy).left ≫ ·) ha
    refine ⟨B, homMk φ hb, IsHomLift.of_fac' _ _ _ hT rfl ?_⟩
    rw [eqToHom_refl, Category.comp_id]
    refine Over.OverMorphism.ext ?_
    change (p.map φ).left = (eqToHom hT).left ≫ a.left
    rw [hT', hφ]
    rfl
  unique_lift {C A B} φ ψ a ha := by
    obtain ⟨χ, ⟨hχ, hχ'⟩, hu⟩ := hp.unique_lift (objHom φ) (objHom ψ) (mapX a) (Over.OverMorphism.ext (congrArg (fun r ↦ r.left) ha))
    have h₁ : (p.map χ).left ≫ A.map = B.map := by
      rw [hχ]
      exact Over.w a
    refine ⟨homMk χ h₁, ⟨Over.OverMorphism.ext ?_, hom_ext hχ'⟩, ?_⟩
    · change (p.map χ).left = a.left
      rw [hχ]
      rfl
    · rintro χ' ⟨h₂, h₃⟩
      refine hom_ext (hu _ ⟨?_, congrArg objHom h₃⟩)
      rw [← mapX_map, h₂]

lemma etaleLocally {A : Restrict e p} {P : ∀ B : Restrict e p, (B ⟶ A) → Prop} {Q : ∀ t : 𝓕, (t ⟶ A.obj) → Prop} (h : EtaleLocally p A.obj Q)
    (hQP : ∀ (t : 𝓕) (ρ : t ⟶ A.obj), Q t ρ → P (A.overObj ρ) (A.overHom ρ)) : EtaleLocally (proj' e p) A P := fun y ↦ by
  obtain ⟨t, ρ, h₁, h₂, h₃⟩ := h y
  exact ⟨A.overObj ρ, A.overHom ρ, h₁, h₂, hQP t ρ h₃⟩

lemma etaleLocally_obj {A : Restrict e p} {P : ∀ B : Restrict e p, (B ⟶ A) → Prop} {Q : ∀ t : 𝓕, (t ⟶ A.obj) → Prop}
    (h : EtaleLocally (proj' e p) A P) (hPQ : ∀ (B : Restrict e p) (b : B ⟶ A), P B b → Q B.obj (objHom b)) : EtaleLocally p A.obj Q := fun y ↦ by
  obtain ⟨B, b, h₁, h₂, h₃⟩ := h y
  exact ⟨B.obj, objHom b, h₁, h₂, hPQ B b h₃⟩

theorem isEtalePrestack (H : IsEtalePrestack p) : IsEtalePrestack (proj' e p) where
  ext A B a b h hl := hom_ext (H.ext _ _ (map_eq_of_map_eq h) (etaleLocally_obj hl fun _ _ h ↦ congrArg objHom h))
  glue A B b P α hP hb hc := by
    obtain ⟨β, hβ, hβ'⟩ := H.glue (mapX b) (fun t ρ ↦ P (A.overObj ρ) (A.overHom ρ)) (fun t ρ h ↦ objHom (α _ _ h))
      (etaleLocally_obj hP (hom_ind (P := fun B b ↦ P B b → P (A.overObj b.hom) (A.overHom b.hom)) fun _ _ h ↦ h))
      (fun t ρ h ↦ by
        rw [← mapX_map, hb]
        exact Over.OverMorphism.ext rfl)
      (fun t t' ρ ρ' h h' s k k' hkk' ↦ by
        have h₁ : (p.map k').left ≫ (A.overObj ρ').map = ((A.overObj ρ).overObj k).map := by
          change (p.map k').left ≫ (p.map ρ').left ≫ A.map = (p.map k).left ≫ (p.map ρ).left ≫ A.map
          rw [← Over.comp_left_assoc, ← Over.comp_left_assoc, ← p.map_comp, ← p.map_comp, hkk']
        exact congrArg objHom (hc _ _ _ _ h h' ((A.overObj ρ).overObj k) ((A.overObj ρ).overHom k) (homMk k' h₁) (hom_ext hkk')))
    have h₁ : (p.map β).left ≫ B.map = A.map := by
      rw [hβ]
      exact Over.w b
    exact ⟨homMk β h₁, Over.OverMorphism.ext (by change (p.map β).left = b.left; rw [hβ]; rfl),
      hom_ind (P := fun C c ↦ ∀ h : P C c, (show C ⟶ A from c) ≫ homMk β h₁ = α C c h) fun _ _ h ↦ hom_ext (hβ' _ _ h)⟩

theorem isEtaleStack (H : IsEtaleStack p) : IsEtaleStack (proj' e p) where
  toIsEtalePrestack := isEtalePrestack H.toIsEtalePrestack
  effective T I x g hg hcov R hbase hexists hunique hrefl hsymm htrans hprecomp := by
    have hgw (i : I) : (g i).left ≫ T.hom = (x i).map := Over.w (g i)
    let g' (i : I) : p.obj (x i).obj ⟶ Over.mk (T.hom ≫ e) := Over.homMk (g i).left (by
      change (g i).left ≫ T.hom ≫ e = _
      rw [reassoc_of% hgw, (x i).w])
    let R' (t : 𝓕) (i j : I) (α : t ⟶ (x i).obj) (β : t ⟶ (x j).obj) : Prop :=
      ∃ (m : (p.obj t).left ⟶ X₁) (hm : m ≫ e = (p.obj t).hom) (hα : (p.map α).left ≫ (x i).map = m) (hβ : (p.map β).left ≫ (x j).map = m),
        R ⟨t, m, hm⟩ i j (homMk α hα) (homMk β hβ)
    obtain ⟨x₀, e₀, α₀, h₁, h₂⟩ := H.effective (T := Over.mk (T.hom ≫ e)) (fun i ↦ (x i).obj) g' hg hcov R'
      (fun t i j α β ⟨m, hm, hα, hβ, h⟩ ↦ Over.OverMorphism.ext (congrArg (fun r ↦ r.left) (hbase _ _ _ _ _ h)))
      (fun t i j α c hc ↦ by
        have h₁ : c.left ≫ (x j).map = (p.map α).left ≫ (x i).map := by
          have h₂ : (p.map α).left ≫ (g i).left = c.left ≫ (g j).left := congrArg (fun r ↦ r.left) hc
          rw [← hgw, ← hgw, ← reassoc_of% h₂]
        let A : Restrict e p := (x i).overObj α
        obtain ⟨β, hβ, hR⟩ := hexists A i j ((x i).overHom α) (Over.homMk c.left h₁) (Over.OverMorphism.ext (congrArg (fun r ↦ r.left) hc))
        refine ⟨objHom β, Over.OverMorphism.ext (congrArg (fun r ↦ r.left) hβ), _, A.w, rfl, comm β, hR⟩)
      (fun t i j α β β' ⟨m, hm, hα, hβ, h⟩ ⟨m', hm', hα', hβ', h'⟩ hh ↦ by
        subst hα
        obtain rfl : _ = m' := hα'
        exact congrArg objHom (hunique _ _ _ _ _ _ h h' (Over.OverMorphism.ext (congrArg (fun r ↦ r.left) hh))))
      (fun t i α ↦ ⟨_, ((x i).overObj α).w, rfl, rfl, hrefl _ _ _⟩)
      (fun t i j α β ⟨m, hm, hα, hβ, h⟩ ↦ ⟨m, hm, hβ, hα, hsymm _ _ _ _ _ h⟩)
      (fun t i j k α β γ ⟨m, hm, hα, hβ, h⟩ ⟨m', hm', hβ', hγ, h'⟩ ↦ by
        subst hβ
        obtain rfl : _ = m' := hβ'
        exact ⟨_, hm, hα, hγ, htrans _ _ _ _ _ _ _ h h'⟩)
      (fun t t' κ i j α β ⟨m, hm, hα, hβ, h⟩ ↦ by
        let A : Restrict e p := ⟨t, m, hm⟩
        refine ⟨_, (A.overObj κ).w, ?_, ?_, hprecomp A (A.overObj κ) (A.overHom κ) _ _ _ _ h⟩
        · rw [p.map_comp, Over.comp_left, Category.assoc, hα]
          rfl
        · rw [p.map_comp, Over.comp_left, Category.assoc, hβ]
          rfl)
    have hiso := isIso_left e₀
    let A₀ : Restrict e p := ⟨x₀, e₀.hom.left ≫ T.hom, by
      rw [Category.assoc]
      exact Over.w e₀.hom⟩
    let i₀ : (proj' e p).obj A₀ ≅ T := Over.isoMk ((Over.forget X).mapIso e₀) rfl
    have h₃ (i : I) : (p.map (α₀ i)).left ≫ e₀.hom.left = (g i).left := congrArg (fun r ↦ r.left) (h₁ i)
    refine ⟨A₀, i₀, fun i ↦ homMk (α₀ i) (by change _ ≫ e₀.hom.left ≫ T.hom = _; rw [reassoc_of% h₃, hgw]), fun i ↦ Over.OverMorphism.ext (h₃ i),
      fun t i j β γ h ↦ hom_ext (h₂ _ _ _ _ _ ⟨t.map, t.w, comm β, comm γ, h⟩)⟩

section Etale

variable [Etale e]

lemma etale_hom {A : Restrict e p} (h : Etale ((proj' e p).obj A).hom) : Etale (p.obj A.obj).hom := by
  have h' : Etale A.map := h
  rw [← A.w]
  infer_instance

lemma etale_over {A : Restrict e p} (h : Etale ((proj' e p).obj A).hom) {t : 𝓕} (ρ : t ⟶ A.obj) (ht : Etale (p.obj t).hom) :
    Etale ((proj' e p).obj (A.overObj ρ)).hom := by
  have h' : Etale A.map := h
  have h₁ : Etale (p.obj A.obj).hom := etale_hom h
  have h₂ : Etale ((p.map ρ).left ≫ (p.obj A.obj).hom) := by rwa [Over.w]
  have h₃ : Etale (p.map ρ).left := Etale.of_comp _ (p.obj A.obj).hom
  change Etale ((p.map ρ).left ≫ A.map)
  infer_instance

theorem isFaithfulUnder (Hf : IsFaithfulUnder (𝟙 X) p) : IsFaithfulUnder (𝟙 X₁) (proj' e p) := by
  intro x y φ ψ hx hy hφψ t τ _ hτ
  refine etaleLocally (Hf (objHom φ) (objHom ψ) (etale_hom hx) (etale_hom hy) (map_eq_of_map_eq hφψ) (objHom τ) (etaleOverBaseChange_id _)
    (congrArg objHom hτ)) ?_
  rintro t' ρ ⟨z, i, ω, hz, h₁, h₂⟩
  refine ⟨x.overObj i, x.overHom i, homMk ω ?_, etale_over hx i hz, hom_ext h₁, hom_ext h₂⟩
  change (p.map ω).left ≫ (p.map i).left ≫ x.map = (p.map ρ).left ≫ t.map
  rw [← comm τ, ← Over.comp_left_assoc, ← Over.comp_left_assoc, ← p.map_comp, ← p.map_comp, h₂]

theorem isFullUnder (hp : p.IsFiberedInGroupoids) (Hg : IsFullUnder (𝟙 X) p) : IsFullUnder (𝟙 X₁) (proj' e p) := by
  refine IsFullUnder.of_vertical (isFiberedInGroupoids hp) ?_
  intro x y m hx hy t τ σ _ hm
  have h₀ : p.map (objHom τ) ≫ (isoX m).hom = p.map (objHom σ) := Over.OverMorphism.ext (congrArg (fun r ↦ r.left) hm)
  refine etaleLocally (IsFullUnder.vertical hp Hg (isoX m) (etale_hom hx) (etale_hom hy) (objHom τ) (objHom σ) (etaleOverBaseChange_id _) h₀) ?_
  rintro t' ρ ⟨z, i, j, ω, hz, h₁, h₂, h₃⟩
  have hm' : m.hom.left ≫ y.map = x.map := Over.w m.hom
  refine ⟨x.overObj i, x.overHom i, homMk j ?_, homMk ω ?_, etale_over hx i hz, hom_ext h₁, hom_ext h₂⟩
  · change (p.map j).left ≫ y.map = (p.map i).left ≫ x.map
    rw [← h₃, ← hm', Over.comp_left, Category.assoc]
    rfl
  · change (p.map ω).left ≫ (p.map i).left ≫ x.map = (p.map ρ).left ≫ t.map
    rw [← comm τ, ← Over.comp_left_assoc, ← Over.comp_left_assoc, ← p.map_comp, ← p.map_comp, h₁]

omit [Etale e] in
theorem isEssSurjUnder (hp : p.IsFiberedInGroupoids) (He : IsEssSurjUnder (𝟙 X) p) : IsEssSurjUnder (𝟙 X₁) (proj' e p) := by
  intro t _
  refine etaleLocally (He (etaleOverBaseChange_id (p.obj t.obj))) ?_
  rintro t' ρ ⟨x, hx, ⟨a⟩⟩
  let W : Over X := Over.mk (pullback.fst (p.obj x).hom e ≫ (p.obj x).hom)
  let c : W ⟶ p.obj x := Over.homMk (pullback.fst (p.obj x).hom e) rfl
  obtain ⟨x₁, i, α, hα⟩ := exists_lift hp c
  have hi := isIso_left i
  let A : Restrict e p := ⟨x₁, i.hom.left ≫ pullback.snd (p.obj x).hom e, by
    rw [Category.assoc, ← pullback.condition]
    exact Over.w i.hom⟩
  have h₀ : (p.map a).left ≫ (p.obj x).hom = (t.overObj ρ).map ≫ e := by rw [Over.w, (t.overObj ρ).w]; rfl
  let d : p.obj t' ⟶ W := Over.homMk (pullback.lift _ _ h₀) (by
    change pullback.lift _ _ h₀ ≫ pullback.fst _ _ ≫ (p.obj x).hom = _
    rw [pullback.lift_fst_assoc, Over.w])
  obtain ⟨a', ⟨ha, ha'⟩, -⟩ := hp.unique_lift α a (d ≫ i.inv) (by
    rw [hα, Category.assoc, i.inv_hom_id_assoc]
    exact Over.OverMorphism.ext (pullback.lift_fst _ _ _))
  have h₁ : (p.map a').left ≫ i.hom.left = d.left := by
    rw [ha, ← Over.comp_left, Category.assoc, i.inv_hom_id, Category.comp_id]
  refine ⟨A, ?_, ⟨homMk a' ?_⟩⟩
  · change Etale (i.hom.left ≫ pullback.snd (p.obj x).hom e)
    infer_instance
  · change (p.map a').left ≫ i.hom.left ≫ pullback.snd (p.obj x).hom e = (t.overObj ρ).map
    rw [reassoc_of% h₁]
    exact pullback.lift_snd _ _ _

end Etale

end Restrict

end SGA.SGA1.ExposeXIII.BigStack
