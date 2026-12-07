/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIV.UniversalEffectiveEpimorphisms

/-!
# SGA 3, Exposé V, 3 a) and 3.1: cokernels and inverse images of groupoids

Let `d₀, d₁ : X₁ ⟶ X₀` be two morphisms with a common section, for example the target and the source of a
groupoid. For `f₀ : Y₀ ⟶ X₀` let `Y₁` be the fibre product of `Y₀ × Y₀` and `X₁` over `X₀ × X₀`.

* 3.1: if `f₀` is a universal and effective epimorphism, then `(d₀, d₁)` has a cokernel iff `(e₀, e₁)` has one,
  and the cokernels are the same.

The composition of the groupoid is not used.
-/

universe v u

open CategoryTheory Limits

namespace SGA.SGA3.ExposeV

open ExposeIV

variable {C : Type u} [Category.{v} C] {X₀ X₁ Y₀ Y₁ Z : C}

/-- V 3 a): `Y₁` is the fibre product of `Y₀ × Y₀` and `X₁` over `X₀ × X₀`, described by its points. -/
structure IsInverseImage (d₀ d₁ : X₁ ⟶ X₀) (f₀ : Y₀ ⟶ X₀) (f₁ : Y₁ ⟶ X₁) (e₀ e₁ : Y₁ ⟶ Y₀) : Prop where
  w₀ : e₀ ≫ f₀ = f₁ ≫ d₀
  w₁ : e₁ ≫ f₀ = f₁ ≫ d₁
  existsUnique : ∀ ⦃T : C⦄ (y y' : T ⟶ Y₀) (x : T ⟶ X₁), y ≫ f₀ = x ≫ d₀ → y' ≫ f₀ = x ≫ d₁ →
    ∃! g : T ⟶ Y₁, g ≫ e₀ = y ∧ g ≫ e₁ = y' ∧ g ≫ f₁ = x

variable {d₀ d₁ : X₁ ⟶ X₀} {f₀ : Y₀ ⟶ X₀} {f₁ : Y₁ ⟶ X₁} {e₀ e₁ : Y₁ ⟶ Y₀}

/-- `p` is a cokernel of the pair `(d₀, d₁)`. -/
structure IsCokernel (d₀ d₁ : X₁ ⟶ X₀) (p : X₀ ⟶ Z) : Prop where
  w : d₀ ≫ p = d₁ ≫ p
  existsUnique : ∀ ⦃T : C⦄ (g : X₀ ⟶ T), d₀ ≫ g = d₁ ≫ g → ∃! h : Z ⟶ T, p ≫ h = g

/-- The same as mathlib's coequalizers. -/
theorem isCokernel_iff (p : X₀ ⟶ Z) :
    IsCokernel d₀ d₁ p ↔ ∃ w : d₀ ≫ p = d₁ ≫ p, Nonempty (IsColimit (Cofork.ofπ p w)) := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨w, ⟨Cofork.IsColimit.mk' _ fun s ↦ ⟨(h s.π s.condition).choose, (h s.π s.condition).choose_spec.1,
      fun hm ↦ (h s.π s.condition).choose_spec.2 _ hm⟩⟩⟩
  · rintro ⟨w, ⟨hc⟩⟩
    exact ⟨w, fun T g hg ↦ Cofork.IsColimit.existsUnique hc g hg⟩

/-- If `f₀` is a universal epimorphism, then so is the projection `Y₁ ⟶ X₁`. (Only "epimorphism" is stated.) -/
lemma IsInverseImage.epi (h : IsInverseImage d₀ d₁ f₀ f₁ e₀ e₁) (hf : IsUniversalEpi f₀) : Epi f₁ := by
  have := hf.quarrable d₀
  have h₁ : IsPullback (pullback.snd d₀ f₀) (pullback.fst d₀ f₀) f₀ d₀ := (IsPullback.of_hasPullback d₀ f₀).flip
  let a := pullback.fst d₀ f₀
  have := hf.quarrable (a ≫ d₁)
  have h₂ : IsPullback (pullback.snd (a ≫ d₁) f₀) (pullback.fst (a ≫ d₁) f₀) f₀ (a ≫ d₁) :=
    (IsPullback.of_hasPullback _ f₀).flip
  have : Epi a := hf.epi h₁
  have : Epi (pullback.fst (a ≫ d₁) f₀) := hf.epi h₂
  obtain ⟨g, ⟨-, -, hg⟩, -⟩ := h.existsUnique (pullback.fst (a ≫ d₁) f₀ ≫ pullback.snd d₀ f₀)
    (pullback.snd (a ≫ d₁) f₀) (pullback.fst (a ≫ d₁) f₀ ≫ a) (by rw [Category.assoc, Category.assoc, h₁.w])
    (by rw [Category.assoc, h₂.w])
  have : Epi (g ≫ f₁) := by rw [hg]; infer_instance
  exact epi_of_epi g f₁

/-- V 3.1, the main step: a morphism `g : Y₀ ⟶ T` with `e₀ g = e₁ g` comes from a unique `h : X₀ ⟶ T` with
`d₀ h = d₁ h`. -/
theorem IsInverseImage.existsUnique_desc (h : IsInverseImage d₀ d₁ f₀ f₁ e₀ e₁) (hf : IsUniversalEpi f₀)
    (hf' : IsEffectiveEpi f₀) {s : X₀ ⟶ X₁} (hs₀ : s ≫ d₀ = 𝟙 X₀) (hs₁ : s ≫ d₁ = 𝟙 X₀) {T : C} (g : Y₀ ⟶ T)
    (hg : e₀ ≫ g = e₁ ≫ g) : ∃! k : X₀ ⟶ T, f₀ ≫ k = g ∧ d₀ ≫ k = d₁ ≫ k := by
  have := hf'.effectiveEpi
  have := hf'.epi
  have := h.epi hf
  have hc : ∀ {W : C} (a b : W ⟶ Y₀), a ≫ f₀ = b ≫ f₀ → a ≫ g = b ≫ g := by
    intro W a b hab
    obtain ⟨c, ⟨hc₀, hc₁, -⟩, -⟩ := h.existsUnique a b (a ≫ f₀ ≫ s)
      (by rw [Category.assoc, Category.assoc, hs₀, Category.comp_id])
      (by rw [Category.assoc, Category.assoc, hs₁, Category.comp_id, hab])
    rw [← hc₀, ← hc₁, Category.assoc, Category.assoc, hg]
  have hd : f₀ ≫ EffectiveEpi.desc f₀ g hc = g := EffectiveEpi.fac _ _ _
  refine ⟨_, ⟨hd, ?_⟩, fun k hk ↦ ?_⟩
  · rw [← cancel_epi f₁, ← reassoc_of% h.w₀, ← reassoc_of% h.w₁, hd, hg]
  · rw [← cancel_epi f₀, hd, hk.1]

/-- V 3.1: let `f₀` be a universal and effective epimorphism. If `p` is a cokernel of `(d₀, d₁)`, then `f₀ ≫ p` is a
cokernel of `(e₀, e₁)`. -/
theorem IsInverseImage.isCokernel_comp (h : IsInverseImage d₀ d₁ f₀ f₁ e₀ e₁) (hf : IsUniversalEpi f₀)
    (hf' : IsEffectiveEpi f₀) {s : X₀ ⟶ X₁} (hs₀ : s ≫ d₀ = 𝟙 X₀) (hs₁ : s ≫ d₁ = 𝟙 X₀) {p : X₀ ⟶ Z}
    (hp : IsCokernel d₀ d₁ p) : IsCokernel e₀ e₁ (f₀ ≫ p) where
  w := by rw [reassoc_of% h.w₀, reassoc_of% h.w₁, hp.w]
  existsUnique T g hg := by
    obtain ⟨k, ⟨hk, hk'⟩, huniq⟩ := h.existsUnique_desc hf hf' hs₀ hs₁ g hg
    obtain ⟨l, hl, hl'⟩ := hp.existsUnique k hk'
    refine ⟨l, ?_, fun m hm ↦ hl' m (huniq _ ⟨?_, ?_⟩)⟩
    · change (f₀ ≫ p) ≫ l = g
      rw [Category.assoc, hl, hk]
    · rw [← Category.assoc, hm]
    · rw [← Category.assoc, hp.w, Category.assoc]

/-- V 3.1: let `f₀` be a universal and effective epimorphism. Every cokernel of `(e₀, e₁)` comes from a cokernel of
`(d₀, d₁)`. So one exists iff the other exists, and they are the same object. -/
theorem IsInverseImage.exists_isCokernel (h : IsInverseImage d₀ d₁ f₀ f₁ e₀ e₁) (hf : IsUniversalEpi f₀)
    (hf' : IsEffectiveEpi f₀) {s : X₀ ⟶ X₁} (hs₀ : s ≫ d₀ = 𝟙 X₀) (hs₁ : s ≫ d₁ = 𝟙 X₀) {q : Y₀ ⟶ Z}
    (hq : IsCokernel e₀ e₁ q) : ∃ p : X₀ ⟶ Z, f₀ ≫ p = q ∧ IsCokernel d₀ d₁ p := by
  have := hf'.epi
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := h.existsUnique_desc hf hf' hs₀ hs₁ q hq.w
  refine ⟨p, hp, hp', fun T g hg ↦ ?_⟩
  obtain ⟨l, hl, hl'⟩ := hq.existsUnique (f₀ ≫ g) (by rw [reassoc_of% h.w₀, reassoc_of% h.w₁, hg])
  refine ⟨l, ?_, fun m hm ↦ hl' m ?_⟩
  · change p ≫ l = g
    rw [← cancel_epi f₀, ← Category.assoc, hp, hl]
  · change q ≫ m = f₀ ≫ g
    have hm' : p ≫ m = g := hm
    rw [← hp, Category.assoc, hm']

end SGA.SGA3.ExposeV
