/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackAutomorphisms

/-!
# SGA 1, Exposé XIII, 1.4: decorated objects of a stack

Let `p : 𝓕 ⥤ Over X` be a stack which comes from the étale site of `X`. An object over an étale `X`-scheme can be decorated: for example, by an isomorphism with a
given object after a change of base.

* `EtObj p`: an object over an étale `X`-scheme.
* `Decoration p`: a set `D z` for each such object, which is contravariant in `z`.
* `GermEq`: two decorated objects which receive an arrow from `t` agree near `t`.
* `Rel`: two decorated objects which lie over `T` are locally isomorphic over `T`.
* `IsRigid`: a decorated object has no automorphisms.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X}

/-- An object over an étale `X`-scheme. -/
structure EtObj (p : 𝓕 ⥤ Over X) where
  /-- The object. -/
  obj : 𝓕
  etale : Etale (p.obj obj).hom

attribute [instance] EtObj.etale

/-- The base of an arrow between objects over étale `X`-schemes is étale. -/
lemma etale_map_left {v z : 𝓕} (hv : Etale (p.obj v).hom) (hz : Etale (p.obj z).hom) (a : v ⟶ z) : Etale (p.map a).left := by
  have h : Etale ((p.map a).left ≫ (p.obj z).hom) := by rwa [Over.w]
  exact Etale.of_comp _ (p.obj z).hom

lemma etale_over_left {T T' : Over X} (hT : Etale T.hom) (hT' : Etale T'.hom) (a : T' ⟶ T) : Etale a.left := by
  have h : Etale (a.left ≫ T.hom) := by rwa [Over.w]
  exact Etale.of_comp _ T.hom

/-- A set `D z` for each object `z` over an étale `X`-scheme, which is contravariant in `z`. -/
structure Decoration (p : 𝓕 ⥤ Over X) where
  /-- The sets. -/
  D (z : EtObj p) : Type u
  /-- The inverse images. -/
  pull {z z' : EtObj p} (a : z'.obj ⟶ z.obj) : D z → D z'
  pull_id {z : EtObj p} (d : D z) : pull (𝟙 z.obj) d = d
  pull_pull {z z' z'' : EtObj p} (a : z'.obj ⟶ z.obj) (b : z''.obj ⟶ z'.obj) (d : D z) : pull b (pull a d) = pull (b ≫ a) d

namespace Decoration

variable (𝓓 : Decoration p)

/-- A decorated object has no automorphisms. -/
def IsRigid : Prop :=
  ∀ ⦃z z' : EtObj p⦄ (i j : z'.obj ⟶ z.obj) (d : 𝓓.D z), p.map i = p.map j → 𝓓.pull i d = 𝓓.pull j d → i = j

/-- The decorated objects `(z₁, d₁)` and `(z₂, d₂)`, with arrows from `t`, agree near `t`. -/
def GermEq (t : 𝓕) {z₁ : EtObj p} (d₁ : 𝓓.D z₁) (φ₁ : t ⟶ z₁.obj) {z₂ : EtObj p} (d₂ : 𝓓.D z₂) (φ₂ : t ⟶ z₂.obj) : Prop :=
  EtaleLocally p t fun t' ρ ↦ ∃ (r : EtObj p) (i : r.obj ⟶ z₁.obj) (j : r.obj ⟶ z₂.obj) (ω : t' ⟶ r.obj),
    ω ≫ i = ρ ≫ φ₁ ∧ ω ≫ j = ρ ≫ φ₂ ∧ 𝓓.pull i d₁ = 𝓓.pull j d₂

variable {𝓓}

lemma GermEq.of_eq {t : 𝓕} {z₁ z₂ r : EtObj p} {d₁ : 𝓓.D z₁} {d₂ : 𝓓.D z₂} {φ₁ : t ⟶ z₁.obj} {φ₂ : t ⟶ z₂.obj} (i : r.obj ⟶ z₁.obj)
    (j : r.obj ⟶ z₂.obj) (ω : t ⟶ r.obj) (hi : ω ≫ i = φ₁) (hj : ω ≫ j = φ₂) (h : 𝓓.pull i d₁ = 𝓓.pull j d₂) : 𝓓.GermEq t d₁ φ₁ d₂ φ₂ :=
  etaleLocally_of_self ⟨r, i, j, ω, by rw [hi, Category.id_comp], by rw [hj, Category.id_comp], h⟩

lemma GermEq.refl {t : 𝓕} {z : EtObj p} (d : 𝓓.D z) (φ : t ⟶ z.obj) : 𝓓.GermEq t d φ d φ :=
  .of_eq (𝟙 z.obj) (𝟙 z.obj) φ (Category.comp_id _) (Category.comp_id _) rfl

lemma GermEq.symm {t : 𝓕} {z₁ z₂ : EtObj p} {d₁ : 𝓓.D z₁} {d₂ : 𝓓.D z₂} {φ₁ : t ⟶ z₁.obj} {φ₂ : t ⟶ z₂.obj} (h : 𝓓.GermEq t d₁ φ₁ d₂ φ₂) :
    𝓓.GermEq t d₂ φ₂ d₁ φ₁ :=
  h.mono fun _ _ ⟨r, i, j, ω, h₁, h₂, h₃⟩ ↦ ⟨r, j, i, ω, h₂, h₁, h₃.symm⟩

lemma GermEq.of_local {t : 𝓕} {z₁ z₂ : EtObj p} {d₁ : 𝓓.D z₁} {d₂ : 𝓓.D z₂} {φ₁ : t ⟶ z₁.obj} {φ₂ : t ⟶ z₂.obj}
    (h : EtaleLocally p t fun t' ρ ↦ 𝓓.GermEq t' d₁ (ρ ≫ φ₁) d₂ (ρ ≫ φ₂)) : 𝓓.GermEq t d₁ φ₁ d₂ φ₂ :=
  h.trans fun _ _ _ hs ↦ hs.mono fun _ _ ⟨r, i, j, ω, h₁, h₂, h₃⟩ ↦ ⟨r, i, j, ω, by rw [h₁, Category.assoc], by rw [h₂, Category.assoc], h₃⟩

lemma GermEq.precomp (hp : p.IsFiberedInGroupoids) {t s : 𝓕} {z₁ z₂ : EtObj p} {d₁ : 𝓓.D z₁} {d₂ : 𝓓.D z₂} {φ₁ : t ⟶ z₁.obj}
    {φ₂ : t ⟶ z₂.obj} (h : 𝓓.GermEq t d₁ φ₁ d₂ φ₂) (τ : s ⟶ t) : 𝓓.GermEq s d₁ (τ ≫ φ₁) d₂ (τ ≫ φ₂) :=
  (h.pullback hp τ).mono fun _ σ ⟨_, ρ, ω', ⟨r, i, j, ω, h₁, h₂, h₃⟩, e⟩ ↦
    ⟨r, i, j, ω' ≫ ω, by rw [Category.assoc, h₁, reassoc_of% e], by rw [Category.assoc, h₂, reassoc_of% e], h₃⟩

/-- The germ of the inverse image of a decorated object. -/
lemma GermEq.pull {t : 𝓕} {z z' : EtObj p} (d : 𝓓.D z) (a : z'.obj ⟶ z.obj) (φ' : t ⟶ z'.obj) : 𝓓.GermEq t (𝓓.pull a d) φ' d (φ' ≫ a) :=
  .of_eq (𝟙 z'.obj) a φ' (Category.comp_id _) rfl (by rw [𝓓.pull_pull, Category.id_comp])

/-- Two arrows from `t` to objects over étale `X`-schemes which agree after arrows to a third one go locally through one object. -/
lemma etaleLocally_common (hp : p.IsFiberedInGroupoids) (Hf : IsFaithfulUnder (𝟙 X) p) (Hg : IsFullUnder (𝟙 X) p) {t : 𝓕} {r r' z : EtObj p}
    (j : r.obj ⟶ z.obj) (j' : r'.obj ⟶ z.obj) (ω : t ⟶ r.obj) (ω' : t ⟶ r'.obj) (h : ω ≫ j = ω' ≫ j') :
    EtaleLocally p t fun t' ρ ↦ ∃ (q : EtObj p) (a : q.obj ⟶ r.obj) (b : q.obj ⟶ r'.obj) (c : t' ⟶ q.obj),
      c ≫ a = ρ ≫ ω ∧ c ≫ b = ρ ≫ ω' ∧ a ≫ j = b ≫ j' := by
  refine (Hg r.etale r'.etale ω ω' (etaleOverBaseChange_id _)).trans ?_
  rintro s ρ - ⟨q, a, b, c, hq, h₁, h₂⟩
  refine (Hf.of_ne hp (a ≫ j) (b ≫ j') hq z.etale c (etaleOverBaseChange_id _) (by
    rw [reassoc_of% h₁, reassoc_of% h₂, h])).mono ?_
  rintro s' ρ' ⟨q', i, c', hq', h₃, h₄⟩
  exact ⟨⟨q', hq'⟩, i ≫ a, i ≫ b, c', by rw [reassoc_of% h₄, h₁, Category.assoc], by rw [reassoc_of% h₄, h₂, Category.assoc],
    by rw [Category.assoc, h₃, Category.assoc]⟩

lemma GermEq.trans (hp : p.IsFiberedInGroupoids) (Hf : IsFaithfulUnder (𝟙 X) p) (Hg : IsFullUnder (𝟙 X) p) {t : 𝓕} {z₁ z₂ z₃ : EtObj p}
    {d₁ : 𝓓.D z₁} {d₂ : 𝓓.D z₂} {d₃ : 𝓓.D z₃} {φ₁ : t ⟶ z₁.obj} {φ₂ : t ⟶ z₂.obj} {φ₃ : t ⟶ z₃.obj} (h : 𝓓.GermEq t d₁ φ₁ d₂ φ₂)
    (h' : 𝓓.GermEq t d₂ φ₂ d₃ φ₃) : 𝓓.GermEq t d₁ φ₁ d₃ φ₃ := by
  refine EtaleLocally.trans h ?_
  rintro s ρ - ⟨r, i, j, ω, h₁, h₂, h₃⟩
  refine (EtaleLocally.pullback hp h' ρ).trans ?_
  rintro s' ρ' - ⟨t₂, ρ₂, ω₂, ⟨r', i', j', ω', h₁', h₂', h₃'⟩, e⟩
  refine (etaleLocally_common hp Hf Hg j i' (ρ' ≫ ω) (ω₂ ≫ ω') (by
    rw [Category.assoc, h₂, Category.assoc, h₁', reassoc_of% e])).mono ?_
  rintro s'' σ ⟨q, a, b, c, e₁, e₂, e₃⟩
  refine ⟨q, a ≫ i, b ≫ j', c, ?_, ?_, ?_⟩
  · rw [reassoc_of% e₁, h₁, Category.assoc, Category.assoc]
  · rw [reassoc_of% e₂, h₂', reassoc_of% e, Category.assoc, Category.assoc]
  · rw [← 𝓓.pull_pull, h₃, 𝓓.pull_pull, e₃, ← 𝓓.pull_pull, h₃', 𝓓.pull_pull]

/-- The part of an object where the bases of two arrows agree. -/
lemma exists_equalizer (hp : p.IsFiberedInGroupoids) {t : 𝓕} {r z : EtObj p} (i j : r.obj ⟶ z.obj) (ω : t ⟶ r.obj)
    (h : p.map (ω ≫ i) = p.map (ω ≫ j)) : ∃ (r' : EtObj p) (e : r'.obj ⟶ r.obj) (ω' : t ⟶ r'.obj), ω' ≫ e = ω ∧ p.map (e ≫ i) = p.map (e ≫ j) := by
  let a : (p.obj r.obj).left ⟶ pullback (p.obj z.obj).hom (p.obj z.obj).hom := pullback.lift (p.map i).left (p.map j).left (by rw [Over.w, Over.w])
  let E : Over X := Over.mk (pullback.fst a (pullback.diagonal (p.obj z.obj).hom) ≫ (p.obj r.obj).hom)
  let c : E ⟶ p.obj r.obj := Over.homMk (pullback.fst a (pullback.diagonal (p.obj z.obj).hom)) rfl
  have hc : c ≫ p.map i = c ≫ p.map j := by
    refine Over.OverMorphism.ext ?_
    have h₃ : c.left ≫ a = pullback.snd a (pullback.diagonal (p.obj z.obj).hom) ≫ pullback.diagonal (p.obj z.obj).hom := pullback.condition
    have h₄ : a ≫ pullback.fst _ _ = (p.map i).left := pullback.lift_fst _ _ _
    have h₅ : a ≫ pullback.snd _ _ = (p.map j).left := pullback.lift_snd _ _ _
    refine (congrArg (c.left ≫ ·) h₄.symm).trans (Eq.trans ?_ (congrArg (c.left ≫ ·) h₅))
    rw [reassoc_of% h₃, reassoc_of% h₃, pullback.diagonal_fst, pullback.diagonal_snd]
  have hce : Etale c.left := inferInstanceAs (Etale (pullback.fst a (pullback.diagonal (p.obj z.obj).hom)))
  obtain ⟨r', e, κ, hκ⟩ := exists_lift hp c
  have h₆ : (p.map ω).left ≫ a = (p.map ω ≫ p.map i).left ≫ pullback.diagonal (p.obj z.obj).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.lift_fst, Over.comp_left]
    · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, pullback.lift_snd, ← p.map_comp, h, p.map_comp, Over.comp_left]
  let b : p.obj t ⟶ E := Over.homMk (pullback.lift _ _ h₆) (by
    change pullback.lift _ _ h₆ ≫ pullback.fst _ _ ≫ (p.obj r.obj).hom = _
    rw [pullback.lift_fst_assoc, Over.w])
  have hb : b ≫ c = p.map ω := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  obtain ⟨ω', ⟨-, hω'⟩, -⟩ := hp.unique_lift κ ω (b ≫ e.inv) (by rw [hκ, Category.assoc, e.inv_hom_id_assoc, hb])
  refine ⟨⟨r', etale_hom_of_iso e ?_⟩, κ, ω', hω', by rw [p.map_comp, p.map_comp, hκ, Category.assoc, Category.assoc, hc]⟩
  change Etale (c.left ≫ (p.obj r.obj).hom)
  infer_instance

/-- Two arrows to a rigid decorated object with the same germ are equal. -/
lemma IsRigid.eq_of_germEq (hD : 𝓓.IsRigid) (hp : p.IsFiberedInGroupoids) (H : IsEtalePrestack p) {t : 𝓕} {z : EtObj p} {d : 𝓓.D z}
    {φ φ' : t ⟶ z.obj} (hφ : p.map φ = p.map φ') (h : 𝓓.GermEq t d φ d φ') : φ = φ' := by
  refine H.ext _ _ hφ (h.mono ?_)
  rintro s ρ ⟨r, i, j, ω, h₁, h₂, h₃⟩
  obtain ⟨r', e, ω', he, hb⟩ := exists_equalizer hp i j ω (by rw [h₁, h₂, p.map_comp, p.map_comp, hφ])
  have h₄ := hD (e ≫ i) (e ≫ j) d hb (by rw [← 𝓓.pull_pull, h₃, 𝓓.pull_pull])
  rw [← h₁, ← h₂, ← he, Category.assoc, Category.assoc, h₄]

section Rel

variable (𝓓) in
/-- The decorated objects `(z₁, d₁)` and `(z₂, d₂)`, pulled back to `T` by maps to their bases, are locally isomorphic. -/
def Rel (T : Over X) {z₁ : EtObj p} (d₁ : 𝓓.D z₁) (n₁ : T ⟶ p.obj z₁.obj) {z₂ : EtObj p} (d₂ : 𝓓.D z₂) (n₂ : T ⟶ p.obj z₂.obj) : Prop :=
  ∀ y : T.left, ∃ (v : EtObj p) (m : p.obj v.obj ⟶ T) (α : v.obj ⟶ z₁.obj) (β : v.obj ⟶ z₂.obj),
    y ∈ Set.range m.left ∧ p.map α = m ≫ n₁ ∧ p.map β = m ≫ n₂ ∧ 𝓓.pull α d₁ = 𝓓.pull β d₂

variable {T : Over X} {z₁ z₂ z₃ : EtObj p} {d₁ : 𝓓.D z₁} {d₂ : 𝓓.D z₂} {d₃ : 𝓓.D z₃} {n₁ : T ⟶ p.obj z₁.obj} {n₂ : T ⟶ p.obj z₂.obj}
  {n₃ : T ⟶ p.obj z₃.obj}

/-- An arrow over a map of étale `X`-schemes, up to an isomorphism of the base. -/
lemma exists_etObj_lift (hp : p.IsFiberedInGroupoids) (hT : Etale T.hom) (z : EtObj p) (n : T ⟶ p.obj z.obj) :
    ∃ (v : EtObj p) (e : p.obj v.obj ≅ T) (α : v.obj ⟶ z.obj), p.map α = e.hom ≫ n := by
  obtain ⟨v, e, α, h⟩ := exists_lift hp n
  exact ⟨⟨v, etale_hom_of_iso e hT⟩, e, α, h⟩

lemma Rel.pull (hp : p.IsFiberedInGroupoids) (hT : Etale T.hom) {z z' : EtObj p} (d : 𝓓.D z) (c : z'.obj ⟶ z.obj) (n' : T ⟶ p.obj z'.obj) :
    𝓓.Rel T (𝓓.pull c d) n' d (n' ≫ p.map c) := fun y ↦ by
  obtain ⟨v, e, α, h⟩ := exists_etObj_lift hp hT z' n'
  refine ⟨v, e.hom, α, α ≫ c, ⟨e.inv.left y, left_hom_inv_apply e y⟩, h, by rw [p.map_comp, h, Category.assoc], by rw [𝓓.pull_pull]⟩

lemma Rel.refl (hp : p.IsFiberedInGroupoids) (hT : Etale T.hom) {z : EtObj p} (d : 𝓓.D z) (n : T ⟶ p.obj z.obj) : 𝓓.Rel T d n d n := fun y ↦ by
  obtain ⟨v, e, α, h⟩ := exists_etObj_lift hp hT z n
  exact ⟨v, e.hom, α, α, ⟨e.inv.left y, left_hom_inv_apply e y⟩, h, h, rfl⟩

lemma Rel.symm (h : 𝓓.Rel T d₁ n₁ d₂ n₂) : 𝓓.Rel T d₂ n₂ d₁ n₁ := fun y ↦ by
  obtain ⟨v, m, α, β, h₁, h₂, h₃, h₄⟩ := h y
  exact ⟨v, m, β, α, h₁, h₃, h₂, h₄.symm⟩

/-- The fibre product of an object and an étale scheme over an étale scheme. -/
lemma exists_etObj_pullback (hp : p.IsFiberedInGroupoids) (hT : Etale T.hom) {T' : Over X} (hT' : Etale T'.hom) (a : T' ⟶ T) (v : EtObj p)
    (m : p.obj v.obj ⟶ T) (y : T'.left) (y' : (p.obj v.obj).left) (hy : m.left y' = a.left y) :
    ∃ (v' : EtObj p) (m' : p.obj v'.obj ⟶ T') (c : v'.obj ⟶ v.obj), y ∈ Set.range m'.left ∧ m' ≫ a = p.map c ≫ m := by
  let W : Over X := Over.mk (pullback.fst a.left m.left ≫ T'.hom)
  let b : W ⟶ T' := Over.homMk (pullback.fst a.left m.left) rfl
  let b' : W ⟶ p.obj v.obj := Over.homMk (pullback.snd a.left m.left) (by
    change _ ≫ (p.obj v.obj).hom = pullback.fst a.left m.left ≫ T'.hom
    rw [← Over.w m, ← Over.w a, pullback.condition_assoc])
  have hm : Etale m.left := etale_over_left hT v.etale m
  have hW : Etale W.hom := by
    change Etale (pullback.fst a.left m.left ≫ T'.hom)
    infer_instance
  obtain ⟨v', e, c, hc⟩ := exists_etObj_lift hp hW v b'
  obtain ⟨q, hq, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a.left) (g := m.left) y y' hy.symm
  refine ⟨v', e.hom ≫ b, c, ⟨e.inv.left q, ?_⟩, ?_⟩
  · rw [Over.comp_left, Scheme.Hom.comp_apply, left_hom_inv_apply e q]
    exact hq
  · rw [hc, Category.assoc, Category.assoc]
    exact congrArg (e.hom ≫ ·) (Over.OverMorphism.ext pullback.condition)

lemma Rel.precomp (hp : p.IsFiberedInGroupoids) (hT : Etale T.hom) {T' : Over X} (hT' : Etale T'.hom) (a : T' ⟶ T) (h : 𝓓.Rel T d₁ n₁ d₂ n₂) :
    𝓓.Rel T' d₁ (a ≫ n₁) d₂ (a ≫ n₂) := fun y ↦ by
  obtain ⟨v, m, α, β, ⟨y', hy'⟩, h₂, h₃, h₄⟩ := h (a.left y)
  obtain ⟨v', m', c, hy, hc⟩ := exists_etObj_pullback hp hT hT' a v m y y' hy'
  refine ⟨v', m', c ≫ α, c ≫ β, hy, ?_, ?_, by rw [← 𝓓.pull_pull, h₄, 𝓓.pull_pull]⟩
  · rw [p.map_comp, h₂, ← Category.assoc, ← hc, Category.assoc]
  · rw [p.map_comp, h₃, ← Category.assoc, ← hc, Category.assoc]

lemma Rel.trans (hp : p.IsFiberedInGroupoids) (hT : Etale T.hom) (h : 𝓓.Rel T d₁ n₁ d₂ n₂) (h' : 𝓓.Rel T d₂ n₂ d₃ n₃) :
    𝓓.Rel T d₁ n₁ d₃ n₃ := fun y ↦ by
  obtain ⟨v, m, α, β, ⟨y₁, hy₁⟩, h₂, h₃, h₄⟩ := h y
  obtain ⟨v', m', β', γ, ⟨y₂, hy₂⟩, h₂', h₃', h₄'⟩ := h' y
  obtain ⟨w, k, c, ⟨y₃, hy₃⟩, hc⟩ := exists_etObj_pullback hp hT v.etale m v' m' y₁ y₂ (hy₂.trans hy₁.symm)
  -- the arrow to `v`
  obtain ⟨c', hc', hc''⟩ := (hp.unique_lift β (c ≫ β') k (by
    rw [h₃, ← Category.assoc, hc, Category.assoc, p.map_comp, h₂'])).exists
  refine ⟨w, k ≫ m, c' ≫ α, c ≫ γ, ⟨y₃, by rw [Over.comp_left, Scheme.Hom.comp_apply, hy₃, hy₁]⟩, ?_, ?_, ?_⟩
  · rw [p.map_comp, hc', h₂, Category.assoc]
  · rw [p.map_comp, h₃', ← Category.assoc, ← hc]
  · rw [← 𝓓.pull_pull, h₄, 𝓓.pull_pull, hc'', ← 𝓓.pull_pull, h₄', 𝓓.pull_pull]

lemma Rel.of_local (h : ∀ y : T.left, ∃ (T' : Over X) (a : T' ⟶ T), y ∈ Set.range a.left ∧ 𝓓.Rel T' d₁ (a ≫ n₁) d₂ (a ≫ n₂)) :
    𝓓.Rel T d₁ n₁ d₂ n₂ := fun y ↦ by
  obtain ⟨T', a, ⟨y', hy'⟩, h'⟩ := h y
  obtain ⟨v, m, α, β, ⟨y₁, hy₁⟩, h₂, h₃, h₄⟩ := h' y'
  exact ⟨v, m ≫ a, α, β, ⟨y₁, by rw [Over.comp_left, Scheme.Hom.comp_apply, hy₁, hy']⟩, by rw [h₂, Category.assoc], by rw [h₃, Category.assoc], h₄⟩

end Rel

end Decoration

end SGA.SGA1.ExposeXIII.BigStack
