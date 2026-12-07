/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import SGA.SGA4.ExposeIV.LeftAdjoints

/-!
# SGA 4, Exposé I, 7.13: a topos has enough injective objects

An object `I` is injective if every arrow `X → I` extends along every monomorphism `X → Y`.

* `injective_classifier`: if `Ω` classifies subobjects, then `Ω` is injective.
* `injective_power`: the powers `Ω^X` are injective.
* `mono_singleton`: there is a monomorphism `X → Ω^X`.
* `enoughInjectives_topos`: a topos has enough injective objects (I.7.13).

SGA proves 7.13 with injective modules. The proof here uses `Ω`.
-/

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace SGA.SGA4.ExposeIV

section

variable {E : Type u} [Category.{w} E] (c : Subobject.Classifier E)

/-- If `Ω` classifies subobjects, then `Ω` is injective: a subobject of `A` is also a subobject of
every `B` that contains `A`. -/
theorem injective_classifier [HasPullbacks E] : Injective c.Ω where
  factors {A B} g f _ := by
    let m : pullback g c.truth ⟶ A := pullback.fst g c.truth
    have hm : IsPullback m (pullback.snd g c.truth) g c.truth := IsPullback.of_hasPullback _ _
    have h₁ : IsPullback (𝟙 (pullback g c.truth)) m (m ≫ f) f :=
      IsPullback.of_isLimit' ⟨by rw [Category.id_comp]⟩ (PullbackCone.IsLimit.mk _
        (fun s => s.fst) (fun s => Category.comp_id _)
        (fun s => by
          rw [← cancel_mono f, Category.assoc]
          exact s.condition)
        (fun s t ht _ => by rw [← ht, Category.comp_id]))
    have h₂ := h₁.flip.paste_vert (c.isPullback (m ≫ f))
    exact ⟨c.χ (m ≫ f), (c.uniq m h₂).trans (c.uniq m hm).symm⟩

variable [CartesianMonoidalCategory E] [MonoidalClosed E]

/-- The powers `Ω^X` are injective. -/
theorem injective_power [HasPullbacks E] (X : E) : Injective ((ihom X).obj c.Ω) := by
  have := injective_classifier c
  have : (tensorLeft X).PreservesMonomorphisms :=
    ⟨fun {A B} f _ => ⟨fun a b hab => by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · have h := congrArg (· ≫ fst X B) hab
        simpa using h
      · have h := congrArg (· ≫ snd X B) hab
        have h' : (a ≫ snd X A) ≫ f = (b ≫ snd X A) ≫ f := by simpa using h
        exact (cancel_mono f).1 h'⟩⟩
  exact Injective.injective_of_adjoint (ihom.adjunction X) c.Ω

omit [MonoidalClosed E] in
/-- The diagonal is a monomorphism. -/
theorem mono_diagonal (X : E) : Mono (lift (𝟙 X) (𝟙 X)) :=
  ⟨fun a b hab => by
    have h := congrArg (· ≫ fst X X) hab
    simpa using h⟩

/-- The arrow from `X` to `Ω^X` that sends `x` to the set `{x}`. -/
noncomputable def singleton (X : E) : X ⟶ (ihom X).obj c.Ω :=
  have := mono_diagonal X
  MonoidalClosed.curry (c.χ (lift (𝟙 X) (𝟙 X)))

/-- The arrow from `X` to `Ω^X` is a monomorphism. -/
theorem mono_singleton (X : E) : Mono (singleton c X) := by
  have hd := mono_diagonal X
  refine ⟨fun {T} a b hab => ?_⟩
  -- `(a, b)` and `(a, a)` have the same image in `Ω`, so `(a, b)` is in the diagonal
  have key (h : T ⟶ X) : lift a h ≫ c.χ (lift (𝟙 X) (𝟙 X)) =
      lift a (𝟙 T) ≫ MonoidalClosed.uncurry (h ≫ singleton c X) := by
    rw [singleton, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      lift_whiskerLeft_assoc, Category.id_comp]
  have h₁ : lift a b ≫ c.χ (lift (𝟙 X) (𝟙 X)) =
      (a ≫ lift (𝟙 X) (𝟙 X)) ≫ c.χ (lift (𝟙 X) (𝟙 X)) := by
    rw [key b, ← hab, ← key a]
    simp
  have hp := c.isPullback (lift (𝟙 X) (𝟙 X))
  have hw : lift a b ≫ c.χ (lift (𝟙 X) (𝟙 X)) = (a ≫ c.χ₀ X) ≫ c.truth := by
    rw [h₁, Category.assoc, hp.w, Category.assoc]
  have hl := hp.lift_fst (lift a b) (a ≫ c.χ₀ X) hw
  have e₁ := congrArg (· ≫ fst X X) hl
  have e₂ := congrArg (· ≫ snd X X) hl
  simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id] at e₁ e₂
  exact e₁.symm.trans e₂

include c in
/-- A category with finite limits, inner `Hom` and an object that classifies subobjects has enough
injective objects. -/
theorem enoughInjectives_of_classifier [HasPullbacks E] : EnoughInjectives E where
  presentation X :=
    have := injective_power c X
    have := mono_singleton c X
    ⟨{ J := (ihom X).obj c.Ω, f := singleton c X }⟩

end

/-- I.7.13: the sheaves of sets on a small site have enough injective objects. -/
theorem enoughInjectives_sheaf {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) :
    EnoughInjectives (Sheaf J (Type w)) := by
  have hJ : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  obtain ⟨⟨c⟩⟩ := sheaf_hasSubobjectClassifier J
  let hc : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
  obtain ⟨hm⟩ := sheaf_monoidalClosed J
  have hmc : @MonoidalClosed (Sheaf J (Type w)) _ hc.toMonoidalCategory := hm
  have : HasPullbacks (Sheaf J (Type w)) := inferInstance
  exact @enoughInjectives_of_classifier (Sheaf J (Type w)) _ c hc hmc _

/-- I.7.13: a topos has enough injective objects. -/
theorem enoughInjectives_topos {E : Type u} [Category.{w} E] (hE : IsGrothendieckTopos.{w} E) :
    EnoughInjectives E := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := hE
  have := enoughInjectives_sheaf J
  exact EnoughInjectives.of_adjunction e.toAdjunction

end SGA.SGA4.ExposeIV
