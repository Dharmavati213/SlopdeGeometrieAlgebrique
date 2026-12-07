/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# SGA 4, Exposé I, 6.5 (i) ⇔ (ii) and 6.5.2: fibred categories with discrete fibres

SGA's "fibrant functor" (SGA 1 VI 6.1) is mathlib's `Functor.IsFibered`.

* 6.5.2 (i): a fibred category is conservative if and only if its fibres are groupoids.
* 6.5.2 (ii): it is faithful if and only if, in its fibres, there is at most one arrow between two
  objects.
* 6.5, (i) ⇔ (ii): it is faithful and conservative if and only if its fibres are discrete. SGA calls
  a category discrete if all arrows are isomorphisms and there is at most one arrow between two
  objects.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory Functor

namespace SGA.SGA4.ExposeI

variable {X : Type u₁} [Category.{v₁} X] {S : Type u₂} [Category.{v₂} S] (p : X ⥤ S)

theorem map_fiber {R : S} {a b : p.Fiber R} (φ : a ⟶ b) :
    p.map φ.1 = eqToHom (a.2.trans b.2.symm) := by
  have := φ.2
  rw [IsHomLift.fac' p (𝟙 R) φ.1]
  simp

/-- An arrow of a fibred category is an arrow of a fibre followed by a cartesian arrow. -/
theorem exists_fac [p.IsFibered] {a b : X} (f : a ⟶ b) : ∃ (c : X) (φ : c ⟶ b)
    (_ : p.IsStronglyCartesian (p.map f) φ) (hc : p.obj c = p.obj a),
      ∀ g : a ⟶ b, p.map g = p.map f →
        ∃ χ : Fiber.mk (p := p) (rfl : p.obj a = p.obj a) ⟶ Fiber.mk hc, χ.1 ≫ φ = g := by
  let φ := IsPreFibered.pullbackMap (p := p) (a := b) rfl (p.map f)
  have hφ : p.IsCartesian (p.map f) φ := inferInstance
  refine ⟨_, φ, inferInstance, IsPreFibered.pullbackObj_proj rfl (p.map f), fun g hg => ?_⟩
  have hl : p.IsHomLift (p.map f) g := hg ▸ IsHomLift.map p g
  obtain ⟨χ, hχ, -⟩ := @IsCartesian.universal_property _ _ _ _ p _ _ _ _ (p.map f) φ hφ _ g hl
  exact ⟨⟨χ, hχ.1⟩, hχ.2⟩

/-- I.6.5.2 (i): a fibred category is conservative if and only if all arrows of its fibres are
isomorphisms. -/
theorem reflectsIsomorphisms_iff_fiber [p.IsFibered] : p.ReflectsIsomorphisms ↔
    ∀ (R : S) ⦃a b : p.Fiber R⦄ (φ : a ⟶ b), IsIso φ := by
  constructor
  · intro _ R a b φ
    have hl := φ.2
    have h : IsIso (p.map φ.1) := by
      rw [map_fiber]
      infer_instance
    have hi : IsIso φ.1 := isIso_of_reflects_iso φ.1 p
    have hl' : p.IsHomLift (𝟙 R) (inv φ.1) := IsHomLift.lift_id_inv_isIso p R φ.1
    exact ⟨⟨⟨inv φ.1, hl'⟩, Subtype.ext (IsIso.hom_inv_id φ.1), Subtype.ext (IsIso.inv_hom_id φ.1)⟩⟩
  · intro h
    refine ⟨fun {a b} f hf => ?_⟩
    obtain ⟨c, φ, hφ, hc, hfac⟩ := exists_fac p f
    obtain ⟨χ, hχ⟩ := hfac f rfl
    have := h _ χ
    have h₁ : IsIso χ.1 := inferInstanceAs (IsIso (Fiber.fiberInclusion.map χ))
    have h₂ : IsIso φ := IsStronglyCartesian.isIso_of_base_isIso p (p.map f) φ
    rw [← hχ]
    exact @IsIso.comp_isIso _ _ _ _ _ χ.1 φ h₁ h₂

/-- I.6.5.2 (ii): a fibred category is faithful if and only if, in its fibres, there is at most one
arrow between two objects. -/
theorem faithful_iff_fiber [p.IsFibered] : p.Faithful ↔
    ∀ (R : S) (a b : p.Fiber R), Subsingleton (a ⟶ b) := by
  constructor
  · intro _ R a b
    exact ⟨fun φ ψ => Subtype.ext (p.map_injective ((map_fiber p φ).trans (map_fiber p ψ).symm))⟩
  · intro h
    refine ⟨fun {a b} f g hfg => ?_⟩
    obtain ⟨c, φ, hφ, hc, hfac⟩ := exists_fac p f
    obtain ⟨χ, hχ⟩ := hfac f rfl
    obtain ⟨χ', hχ'⟩ := hfac g hfg.symm
    rw [← hχ, ← hχ', (h _ _ _).elim χ χ']

/-- I.6.5, (i) ⇔ (ii): a fibred category is faithful and conservative if and only if its fibres are
discrete. -/
theorem faithful_and_reflectsIsomorphisms_iff [p.IsFibered] :
    (p.Faithful ∧ p.ReflectsIsomorphisms) ↔ ∀ R : S,
      (∀ ⦃a b : p.Fiber R⦄ (φ : a ⟶ b), IsIso φ) ∧ ∀ a b : p.Fiber R, Subsingleton (a ⟶ b) := by
  rw [faithful_iff_fiber, reflectsIsomorphisms_iff_fiber]
  exact ⟨fun h R => ⟨h.2 R, h.1 R⟩, fun h => ⟨fun R => (h R).2, fun R => (h R).1⟩⟩

end SGA.SGA4.ExposeI
