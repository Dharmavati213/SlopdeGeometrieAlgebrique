/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstantSheafFunctions
import SGA.SGA1.ExposeXIII.IntegralBaseChange
import SGA.SGA1.ExposeXIII.ProperBaseChangeGeneral

/-!
# Constant sheaves which are cohomologically proper: descent

Let `f : X ⟶ Y` be a morphism of `S`-schemes and `E` a set. This file says when the constant sheaf with value `E` is cohomologically proper for `f`, relative to `S`, in
dimension `≤ 0` (`ConstLEZero`), or in dimension `≤ -1` (`ConstLENegOne`).

* `constLEZero_iff`: the comparison with `IsCohomologicallyProperLEZero`, for every constant sheaf with value `E`.
* `ConstLEZero.of_cover`: descent along a covering `X₁ ⟶ X`.
* `ConstLEZero.of_integral_base`: descent along an integral surjective change of the base `S₁ ⟶ S`. (In the proof of XIII 3.1, SGA uses only étale morphisms and radicial
  ones.)
* `ConstLEZero.comp_isProper`, `ConstLEZero.of_etale_cover`, `ConstLEZero.baseChange`: the formal properties.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (ConstantValue etalePullback etalePushforward etaleBaseChangeMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {S X Y : Scheme.{u}}

section Definitions

variable (s : Y ⟶ S) (f : X ⟶ Y) (E : Type u)

/-- The constant sheaf with value `E` is cohomologically proper for `f : X ⟶ Y` relative to `S`, in dimension `≤ 0`. -/
def ConstLEZero : Prop :=
  ∀ ⦃S' Y' X' : Scheme.{u}⦄ (t : S' ⟶ S) (s' : Y' ⟶ S') (g : Y' ⟶ Y) (h : X' ⟶ X) (f' : X' ⟶ Y'), IsPullback g s' s t → ∀ (hX : IsPullback h f' f g),
    FunctionsComeFromBase hX.w E ∧ FunctionsAgree hX.w E

/-- The constant sheaf with value `E` is cohomologically proper for `f : X ⟶ Y` relative to `S`, in dimension `≤ -1`. -/
def ConstLENegOne : Prop :=
  ∀ ⦃S' Y' X' : Scheme.{u}⦄ (t : S' ⟶ S) (s' : Y' ⟶ S') (g : Y' ⟶ Y) (h : X' ⟶ X) (f' : X' ⟶ Y'), IsPullback g s' s t → ∀ (hX : IsPullback h f' f g),
    FunctionsAgree hX.w E

variable {s f E}

lemma ConstLEZero.leNegOne (H : ConstLEZero s f E) : ConstLENegOne s f E :=
  fun _ _ _ t s' g h f' hY hX ↦ (H t s' g h f' hY hX).2

/-- For a constant sheaf with value `E`, this is cohomological properness. -/
theorem constLEZero_iff {A : Sheaf X.smallEtaleTopology (Type u)} (κ : ConstantValue A E) : ConstLEZero s f E ↔ IsCohomologicallyProperLEZero s f A :=
  forall₃_congr fun _ _ _ ↦ forall₅_congr fun _ _ _ _ _ ↦ forall₂_congr fun _ hX ↦ (isIso_etaleBaseChangeMap_iff hX.w κ).symm

variable (E) in
/-- The constant sheaf has constant value. -/
lemma nonempty_constantValue_constantSheaf (X : Scheme.{u}) : Nonempty (ConstantValue ((constantSheaf X.smallEtaleTopology (Type u)).obj E) E) :=
  Scheme.nonempty_constantValue (Iso.refl _)

lemma constLEZero_iff_constantSheaf : ConstLEZero s f E ↔ IsCohomologicallyProperLEZero s f ((constantSheaf X.smallEtaleTopology (Type u)).obj E) :=
  constLEZero_iff (nonempty_constantValue_constantSheaf E X).some

end Definitions

section Formal

variable {s : Y ⟶ S} {f : X ⟶ Y} {E : Type u}

lemma ConstLEZero.of_comp_base {S₀ : Scheme.{u}} (s₀ : S ⟶ S₀) (H : ConstLEZero s f E) : ConstLEZero (s ≫ s₀) f E := by
  rw [constLEZero_iff_constantSheaf] at H ⊢
  exact H.of_comp_base s₀

/-- Cohomological properness after a change of base. -/
lemma ConstLEZero.baseChange (H : ConstLEZero s f E) {S' Y' X' : Scheme.{u}} {t : S' ⟶ S} {s' : Y' ⟶ S'} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}
    (hY : IsPullback g s' s t) (hX : IsPullback h f' f g) : ConstLEZero s' f' E := by
  have κ := (nonempty_constantValue_constantSheaf E X).some
  exact (constLEZero_iff (constantValuePullback κ h)).2 (((constLEZero_iff κ).1 H).baseChange hY hX)

/-- XIII 1.8 for a constant sheaf: the composition with a proper morphism. -/
lemma ConstLEZero.comp_isProper {Z : Scheme.{u}} {sZ : Z ⟶ S} {g : Y ⟶ Z} [IsProper g] (H : ConstLEZero (g ≫ sZ) f E) : ConstLEZero sZ (f ≫ g) E := by
  rw [constLEZero_iff_constantSheaf] at H ⊢
  exact H.comp_isProper

/-- The composition with an integral morphism. -/
lemma ConstLEZero.comp_isIntegralHom {Z : Scheme.{u}} {sZ : Z ⟶ S} {g : Y ⟶ Z} [IsIntegralHom g] (H : ConstLEZero (g ≫ sZ) f E) : ConstLEZero sZ (f ≫ g) E := by
  rw [constLEZero_iff_constantSheaf] at H ⊢
  exact H.comp ((integralBaseChangeStatement g _).of_id sZ)

/-- Cohomological properness is local on `Y`. -/
lemma ConstLEZero.of_etale_cover {ι : Type*} {V : ι → Scheme.{u}} (e : ∀ i, V i ⟶ Y) [∀ i, Etale (e i)] (he : ∀ y : Y, ∃ i v, e i v = y)
    (H : ∀ i, ConstLEZero (e i ≫ s) (pullback.snd f (e i)) E) : ConstLEZero s f E := by
  have κ := (nonempty_constantValue_constantSheaf E X).some
  refine (constLEZero_iff κ).2 ((isCohomologicallyProperLEZero_iff_of_etale_cover e he).2 fun i ↦ ?_)
  exact (constLEZero_iff (constantValuePullback κ (pullback.fst f (e i)))).1 (H i)

end Formal

section Cover

variable {s : Y ⟶ S} {f : X ⟶ Y} {E : Type u} {X₁ : Scheme.{u}} (p : X₁ ⟶ X) [Surjective p]

/-- Dimension `≤ -1` can be checked on a surjective covering. -/
theorem ConstLENegOne.of_cover (H : ConstLENegOne s (p ≫ f) E) : ConstLENegOne s f E := by
  intro S' Y' X' t s' g h f' hY hX
  have hp := IsPullback.of_hasPullback p h
  have hX₁ : IsPullback (pullback.fst p h) (pullback.snd p h ≫ f') (p ≫ f) g := (hp.flip.paste_horiz hX.flip).flip
  exact FunctionsAgree.of_cover hX.w hp.w hX₁.w (H t s' g _ _ hY hX₁)

/-- Dimension `≤ 0` can be checked on a covering which is a quotient map, if dimension `≤ -1` holds for the fibre product of the covering with itself. -/
theorem ConstLEZero.of_cover (hq : IsUniversalQuotient p) (H₁ : ConstLEZero s (p ≫ f) E) (H₂ : ConstLENegOne s (pullback.fst p p ≫ p ≫ f) E) :
    ConstLEZero s f E := by
  intro S' Y' X' t s' g h f' hY hX
  have hp := IsPullback.of_hasPullback p h
  have hX₁ : IsPullback (pullback.fst p h) (pullback.snd p h ≫ f') (p ≫ f) g := (hp.flip.paste_horiz hX.flip).flip
  let p' := pullback.snd p h
  let h₁ := pullback.fst p h
  have hp' : Surjective p' := inferInstance
  have hX₂ : IsPullback (pullback.map p' p' p p h₁ h₁ h hp.w.symm hp.w.symm) (pullback.fst p' p' ≫ p' ≫ f') (pullback.fst p p ≫ p ≫ f) g := by
    have k₁ : IsPullback (pullback.map p' p' p p h₁ h₁ h hp.w.symm hp.w.symm) (pullback.fst p' p') (pullback.fst p p) h₁ := by
      refine IsPullback.of_right (h₁₂ := pullback.snd p p) (h₂₂ := p) (v₁₃ := p) ?_ (by simp) (IsPullback.of_hasPullback p p).flip
      have e₁ : pullback.map p' p' p p h₁ h₁ h hp.w.symm hp.w.symm ≫ pullback.snd p p = pullback.snd p' p' ≫ h₁ := by simp
      have e₂ : h₁ ≫ p = p' ≫ h := hp.w
      rw [e₁, e₂]
      exact (IsPullback.of_hasPullback p' p').flip.paste_horiz hp
    exact (k₁.flip.paste_horiz hX₁.flip).flip
  have h₁ := H₁ t s' g _ _ hY hX₁
  refine ⟨FunctionsComeFromBase.of_cover hX.w hp.w hq hX₁.w hX₂.w h₁.1 (H₂ t s' g _ _ hY hX₂), FunctionsAgree.of_cover hX.w hp.w hX₁.w h₁.2⟩

end Cover

section Base

/-- The fibre product of a change of base with itself. -/
lemma isPullback_map_self {A A₁ B B₁ : Scheme.{u}} {e : A₁ ⟶ A} {u : A₁ ⟶ B₁} {v : A ⟶ B} {σ : B₁ ⟶ B} (H : IsPullback e u v σ) :
    IsPullback (pullback.fst e e) (pullback.map e e σ σ u u v H.w H.w) u (pullback.fst σ σ) := by
  refine (IsPullback.of_right (h₁₂ := pullback.snd σ σ) (h₂₂ := σ) (v₁₃ := σ) ?_ (by simp) (IsPullback.of_hasPullback σ σ).flip).flip
  have e₁ : pullback.map e e σ σ u u v H.w H.w ≫ pullback.snd σ σ = pullback.snd e e ≫ u := by simp
  rw [e₁, ← H.w]
  exact (IsPullback.of_hasPullback e e).flip.paste_horiz H.flip

variable {s : Y ⟶ S} {f : X ⟶ Y} {E : Type u} {S₁ Y₁ X₁ : Scheme.{u}} {σ : S₁ ⟶ S} {s₁ : Y₁ ⟶ S₁} {eY : Y₁ ⟶ Y} {eX : X₁ ⟶ X} {f₁ : X₁ ⟶ Y₁}

/-- Cohomological properness descends along an integral surjective change of the base. -/
theorem ConstLEZero.of_integral_base [IsIntegralHom σ] [Surjective σ] (hY : IsPullback eY s₁ s σ) (hX : IsPullback eX f₁ f eY) (H : ConstLEZero s₁ f₁ E) :
    ConstLEZero s f E := by
  have heY : IsIntegralHom eY := MorphismProperty.of_isPullback hY.flip inferInstance
  have heX : IsIntegralHom eX := MorphismProperty.of_isPullback hX.flip inferInstance
  have heYs : Surjective eY := MorphismProperty.of_isPullback hY.flip inferInstance
  have heXs : Surjective eX := MorphismProperty.of_isPullback hX.flip inferInstance
  refine ConstLEZero.of_cover eX (isUniversalQuotient_of_isIntegralHom eX) ?_ (ConstLEZero.leNegOne ?_)
  · rw [hX.w]
    refine ConstLEZero.comp_isIntegralHom ?_
    rw [hY.w]
    exact H.of_comp_base σ
  · let Y₂ := pullback eY eY
    let f₂ : pullback eX eX ⟶ Y₂ := pullback.map eX eX eY eY f₁ f₁ f hX.w hX.w
    let s₂ : Y₂ ⟶ pullback σ σ := pullback.map eY eY σ σ s₁ s₁ s hY.w hY.w
    have k₁ : IsPullback (pullback.fst eX eX) f₂ f₁ (pullback.fst eY eY) := isPullback_map_self hX
    have k₂ : IsPullback (pullback.fst eY eY) s₂ s₁ (pullback.fst σ σ) := isPullback_map_self hY
    have h₂ : ConstLEZero s₂ f₂ E := H.baseChange k₂ k₁
    have e₁ : pullback.fst eX eX ≫ eX ≫ f = f₂ ≫ pullback.fst eY eY ≫ eY := by
      rw [← reassoc_of% k₁.w, hX.w]
    have e₂ : (pullback.fst eY eY ≫ eY) ≫ s = s₂ ≫ pullback.fst σ σ ≫ σ := by
      rw [← reassoc_of% k₂.w, Category.assoc, hY.w]
    rw [e₁]
    refine ConstLEZero.comp_isIntegralHom ?_
    rw [e₂]
    exact h₂.of_comp_base _

end Base

end SGA.SGA1.ExposeXIII
