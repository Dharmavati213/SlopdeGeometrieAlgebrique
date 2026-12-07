/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackDescent

/-!
# SGA 1, Exposé XIII, 1.4: coproducts of objects, locally isomorphic objects

* `exists_coproduct`: a family of objects over étale `X`-schemes has a coproduct.
* `trivialDecoration`: the decoration with one element.
* `IsLocallyIso x`: any two inverse images of `x` on an étale `X`-scheme are locally isomorphic.
* `IsLocallyIso.etaleLocally_exists_hom`: then an arrow `s ⟶ x` can be moved, locally, to any other map from the base of `s` to the base of `x`.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X Y : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X}

section Coproduct

/-- Two arrows from an object with empty base are equal, if their bases are equal. -/
lemma hom_ext_of_isEmpty (H : IsEtalePrestack p) {t x : 𝓕} (ht : IsEmpty (p.obj t).left) {a b : t ⟶ x} (h : p.map a = p.map b) : a = b :=
  H.ext a b h fun y ↦ ht.elim y

/-- An object with empty base has an arrow over any map of the bases. -/
lemma exists_hom_of_isEmpty (H : IsEtalePrestack p) {t x : 𝓕} (ht : IsEmpty (p.obj t).left) (c : p.obj t ⟶ p.obj x) : ∃ β : t ⟶ x, p.map β = c := by
  obtain ⟨β, hβ, -⟩ := H.glue c (fun _ _ ↦ False) (fun _ _ h ↦ h.elim) (fun y ↦ ht.elim y) (fun _ _ h ↦ h.elim) (fun _ _ _ _ h ↦ h.elim)
  exact ⟨β, hβ⟩

/-- A family of objects over étale `X`-schemes has a coproduct. -/
theorem exists_coproduct (H : IsEtaleStack p) {I : Type u} (z : I → EtObj p) :
    ∃ (x : EtObj p) (a : ∀ i, (z i).obj ⟶ x.obj), ∀ y : (p.obj x.obj).left, ∃ i, y ∈ Set.range (p.map (a i)).left := by
  let B (i : I) : Scheme.{u} := (p.obj (z i).obj).left
  let T : Over X := Over.mk (Sigma.desc fun i ↦ (p.obj (z i).obj).hom)
  let g (i : I) : p.obj (z i).obj ⟶ T := Over.homMk (Sigma.ι B i) (Sigma.ι_desc _ _)
  have hg (i : I) : Etale (g i).left := inferInstanceAs (Etale (Sigma.ι B i))
  have hmono (i : I) : Mono (g i) := by
    have h₁ : Mono (g i).left := inferInstanceAs (Mono (Sigma.ι B i))
    exact Over.mono_of_mono_left _
  have hempty {t : 𝓕} {i j : I} (hij : i ≠ j) (a : p.obj t ⟶ p.obj (z i).obj) (b : p.obj t ⟶ p.obj (z j).obj) (h : a ≫ g i = b ≫ g j) :
      IsEmpty (p.obj t).left :=
    isEmpty_of_commSq_sigmaι_of_ne (g := B) ⟨congrArg (fun r ↦ r.left) h⟩ hij
  have hcov (y : T.left) : ∃ i, y ∈ Set.range (g i).left := by
    obtain ⟨i, q, hq⟩ := (sigmaOpenCover B).exists_eq y
    exact ⟨i, q, hq⟩
  -- two arrows agree if they have the same base, and are equal when the indices are the same
  let R (t : 𝓕) (i j : I) (α : t ⟶ (z i).obj) (β : t ⟶ (z j).obj) : Prop :=
    p.map α ≫ g i = p.map β ≫ g j ∧ ∀ h : i = j, α ≫ eqToHom (congrArg (fun k ↦ (z k).obj) h) = β
  have hH := H.toIsEtalePrestack
  obtain ⟨x₀, e, α, h₁, -⟩ := H.effective (T := T) (fun i ↦ (z i).obj) g hg hcov R (fun _ _ _ _ _ h ↦ h.1)
    (fun t i j α c h ↦ by
      by_cases hij : i = j
      · subst hij
        have h₂ : p.map α = c := (cancel_mono (g i)).1 h
        exact ⟨α, h₂, rfl, fun _ ↦ Category.comp_id _⟩
      · obtain ⟨β, hβ⟩ := exists_hom_of_isEmpty hH (hempty hij _ _ h) c
        exact ⟨β, hβ, by rw [hβ, h], fun h' ↦ (hij h').elim⟩)
    (fun t i j α β β' h h' hb ↦ by
      by_cases hij : i = j
      · rw [← h.2 hij, ← h'.2 hij]
      · exact hom_ext_of_isEmpty hH (hempty hij _ _ h.1) hb)
    (fun t i α ↦ ⟨rfl, fun _ ↦ Category.comp_id _⟩)
    (fun t i j α β h ↦ ⟨h.1.symm, fun hij ↦ by
      subst hij
      have h₂ : α ≫ 𝟙 _ = β := h.2 rfl
      change β ≫ 𝟙 _ = α
      rw [← h₂, Category.comp_id, Category.comp_id]⟩)
    (fun t i j k α β γ h h' ↦ ⟨h.1.trans h'.1, fun hik ↦ by
      subst hik
      by_cases hij : i = j
      · subst hij
        have h₂ : α ≫ 𝟙 _ = β := h.2 rfl
        have h₃ : β ≫ 𝟙 _ = γ := h'.2 rfl
        change α ≫ 𝟙 _ = γ
        rw [← h₃, ← h₂, Category.comp_id, Category.comp_id]
      · refine hom_ext_of_isEmpty hH (hempty hij _ _ h.1) ((cancel_mono (g i)).1 ?_)
        change p.map (α ≫ 𝟙 _) ≫ g i = _
        rw [Category.comp_id, h.1, h'.1]⟩)
    (fun t t' κ i j α β h ↦ ⟨by rw [p.map_comp, p.map_comp, Category.assoc, Category.assoc, h.1], fun hij ↦ by rw [Category.assoc, h.2 hij]⟩)
  have he := isIso_left e
  have hT : Etale T.hom := by
    have h₂ (i : I) : Etale (Sigma.ι B i ≫ T.hom) := by
      have h₃ : Sigma.ι B i ≫ T.hom = (p.obj (z i).obj).hom := Sigma.ι_desc _ _
      rw [h₃]
      exact (z i).etale
    exact (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (sigmaOpenCover B)).2 h₂
  refine ⟨⟨x₀, etale_hom_of_iso e hT⟩, α, fun y ↦ ?_⟩
  obtain ⟨i, q, hq⟩ := hcov (e.hom.left y)
  refine ⟨i, q, e.hom.left.injective ?_⟩
  rw [← hq, ← h₁ i, Over.comp_left, Scheme.Hom.comp_apply]

end Coproduct

section LocallyIso

variable (p) in
/-- The decoration with one element. -/
def trivialDecoration : Decoration p where
  D _ := PUnit
  pull _ _ := ⟨⟩
  pull_id _ := rfl
  pull_pull _ _ _ := rfl

/-- Any two inverse images of `x` on an étale `X`-scheme are locally isomorphic. -/
def IsLocallyIso (x : EtObj p) : Prop :=
  ∀ (T : Over X), Etale T.hom → ∀ n n' : T ⟶ p.obj x.obj, (trivialDecoration p).Rel T (z₁ := x) ⟨⟩ n (z₂ := x) ⟨⟩ n'

variable {x x' : EtObj p}

lemma IsLocallyIso.of_hom (hp : p.IsFiberedInGroupoids) (hx : IsLocallyIso x) (c : x'.obj ⟶ x.obj) : IsLocallyIso x' := by
  intro T hT n n' y
  obtain ⟨v, m, α, β, hy, h₁, h₂, -⟩ := hx T hT (n ≫ p.map c) (n' ≫ p.map c) y
  obtain ⟨α', ⟨hα, -⟩, -⟩ := hp.unique_lift c α (m ≫ n) (by rw [h₁, Category.assoc])
  obtain ⟨β', ⟨hβ, -⟩, -⟩ := hp.unique_lift c β (m ≫ n') (by rw [h₂, Category.assoc])
  exact ⟨v, m, α', β', hy, hα, hβ, rfl⟩

/-- An arrow to `x` can be moved, locally, to any other map of the bases. -/
lemma IsLocallyIso.etaleLocally_exists_hom (hp : p.IsFiberedInGroupoids) (hx : IsLocallyIso x) {s : 𝓕} (φ : s ⟶ x.obj) (b : p.obj s ⟶ p.obj x.obj) :
    EtaleLocally p s fun t' ρ ↦ ∃ φ' : t' ⟶ x.obj, p.map φ' = p.map ρ ≫ b := fun y ↦ by
  let T : Over X := Over.mk (pullback.fst (p.obj x.obj).hom (p.obj x.obj).hom ≫ (p.obj x.obj).hom)
  let n : T ⟶ p.obj x.obj := Over.homMk (pullback.fst (p.obj x.obj).hom (p.obj x.obj).hom) rfl
  let n' : T ⟶ p.obj x.obj := Over.homMk (pullback.snd (p.obj x.obj).hom (p.obj x.obj).hom) pullback.condition.symm
  have hT : Etale T.hom := by
    change Etale (pullback.fst (p.obj x.obj).hom (p.obj x.obj).hom ≫ (p.obj x.obj).hom)
    infer_instance
  let g : p.obj s ⟶ T := Over.homMk (pullback.lift (p.map φ).left b.left (by rw [Over.w, Over.w])) (by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ (p.obj x.obj).hom = _
    rw [pullback.lift_fst_assoc, Over.w])
  have hg : p.map φ = g ≫ n := Over.OverMorphism.ext (pullback.lift_fst _ _ _).symm
  have hg' : g ≫ n' = b := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  obtain ⟨v, m, α, β, ⟨y', hy'⟩, h₁, h₂, -⟩ := hx T hT n n' (g.left y)
  obtain ⟨t', ρ, τ, hρ, hy, -, h₃⟩ := exists_local_lift hp hT n m α h₁ φ g hg y y' hy'
  exact ⟨t', ρ, hρ, hy, τ ≫ β, by rw [p.map_comp, h₂, reassoc_of% h₃, hg']⟩

end LocallyIso

end SGA.SGA1.ExposeXIII.BigStack
