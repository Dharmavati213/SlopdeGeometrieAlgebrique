/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.Effectiveness
import SGA.SGA3.ExposeV.EquivalenceRelations
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GroupoidOfEquivalenceRelation

/-!
# SGA 3, Exposé V, 4.1 (iv) for equivalence pairs and for descent data

* `exists_quotient_of_pair`: V.4.1 (iv) for an equivalence pair `d₀, d₁ : R ⇉ X` of `S`-schemes
  (an equivalence pair is the same as a groupoid with that source and target, Stacks 0233).
* `isEquivalenceRelation_descentDatum`: the pair `q₁, q₂ : X'' ⇉ X'` of a descent datum
  (SGA 1 VIII.7) is an equivalence relation in `Sch/S`.
* `isEffective_of_forall_orbit`: so V.4.1 (iv) gives the sufficient condition of SGA 1 VIII.7.6.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids Stacks.Morphisms

namespace SGA.SGA3.ExposeV

variable {S : Scheme.{u}}

/-- V.4.1 (iv), existence, for an equivalence pair `d₀, d₁ : R ⇉ X` with `d₁` finite locally free
and every `d₀ d₁⁻¹(x)` contained in an affine open subset of `X`. -/
theorem exists_quotient_of_pair {R X : Over S} (d₀ d₁ : R ⟶ X) [hE : IsEquivalenceRelation d₀ d₁]
    [hf : IsFiniteLocallyFree d₁.left]
    (hb : ∀ x : X.left, ∃ W : X.left.Opens, IsAffineOpen W ∧
      d₀.left '' (d₁.left ⁻¹' {x}) ⊆ (W : Set X.left)) :
    ∃ (Y : Over S) (p : X ⟶ Y), IsFiniteLocallyFree p.left ∧ IsFppfCoequalizer d₀ d₁ p := by
  let j : PreRelation R X := prod.lift d₀ d₁
  have h₀ : j.target = d₀ := prod.lift_fst _ _
  have h₁ : j.source = d₁ := prod.lift_snd _ _
  have : IsEquivalenceRelation j.target j.source := by rwa [h₀, h₁]
  obtain ⟨G, hG, -⟩ := existsUnique_groupoidScheme_of_isEquivalenceRelation j
  obtain ⟨ho, ha, hs, ht⟩ := hG
  obtain ⟨objects, arrows, source, target, comp, identity, inverse, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈,
    e₉, e₁₀, e₁₁⟩ := G
  dsimp only at ho ha
  subst ho ha
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hs ht
  have hs' : source = d₁ := by rw [← h₁]; exact hs
  have ht' : target = d₀ := by rw [← h₀]; exact ht
  subst hs' ht'
  exact exists_quotient_of_isEquivalenceRelation
    ⟨objects, arrows, source, target, comp, identity, inverse, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈,
      e₉, e₁₀, e₁₁⟩ hb

open SGA.SGA1.ExposeVIII

variable {S' : Scheme.{u}} {g : S' ⟶ S} (D : DescentDatum g)

/-- The scheme `X'` of a descent datum, as a scheme over `S`. -/
noncomputable abbrev descentObjects : Over S := Over.mk (D.a ≫ g)

/-- The scheme `X''` of a descent datum, as a scheme over `S`. -/
noncomputable abbrev descentArrows : Over S := Over.mk (D.q₁ ≫ D.a ≫ g)

lemma q₂_comp : D.q₂ ≫ D.a ≫ g = D.q₁ ≫ D.a ≫ g := by
  rw [reassoc_of% D.isPullback₁.w, reassoc_of% D.isPullback₂.w, pullback.condition]

/-- The map `q₁ : X'' ⟶ X'` of a descent datum, over `S`. -/
noncomputable abbrev descentHom₁ : descentArrows D ⟶ descentObjects D := Over.homMk D.q₁

/-- The map `q₂ : X'' ⟶ X'` of a descent datum, over `S`. -/
noncomputable abbrev descentHom₂ : descentArrows D ⟶ descentObjects D :=
  Over.homMk D.q₂ (q₂_comp D)

/-- VIII.7 of SGA 1: the pair `(q₁, q₂)` of a descent datum is jointly monic. -/
lemma descent_hom_ext {T : Scheme.{u}} {r r' : T ⟶ D.X''} (h₁ : r ≫ D.q₁ = r' ≫ D.q₁)
    (h₂ : r ≫ D.q₂ = r' ≫ D.q₂) : r = r' := by
  refine D.isPullback₁.hom_ext h₁ (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, ← D.isPullback₁.w, reassoc_of% h₁]
  · rw [Category.assoc, Category.assoc, ← D.isPullback₂.w, reassoc_of% h₂]

/-- The pair `(q₁, q₂)` of a descent datum (SGA 1 VIII.7) is an equivalence relation in `Sch/S`. -/
instance isEquivalenceRelation_descentDatum :
    IsEquivalenceRelation (descentHom₁ D) (descentHom₂ D) := by
  obtain ⟨r, hr₁, hr₂⟩ := D.refl (𝟙 D.X')
  obtain ⟨s, hs₁, hs₂⟩ := D.symm (𝟙 D.X'')
  rw [Category.id_comp] at hs₁ hs₂
  have hw := congr($(pullback.condition (f := descentHom₂ D) (g := descentHom₁ D)).left)
  obtain ⟨t, ht₁, ht₂⟩ := D.trans
    (pullback.fst (descentHom₂ D) (descentHom₁ D)).left
    (pullback.snd (descentHom₂ D) (descentHom₁ D)).left hw
  exact ⟨⟨{
    right_cancellation := fun Y f f' h h' ↦
      Over.OverMorphism.ext (descent_hom_ext D congr($(h).left) congr($(h').left))
    r := Over.homMk r (by
      change r ≫ D.q₁ ≫ D.a ≫ g = _
      rw [reassoc_of% hr₁]
      rfl)
    reflexivity₁ := Over.OverMorphism.ext hr₁
    reflexivity₂ := Over.OverMorphism.ext hr₂
    s := Over.homMk s (by
      change s ≫ D.q₁ ≫ D.a ≫ g = D.q₁ ≫ D.a ≫ g
      rw [reassoc_of% hs₁, q₂_comp])
    symmetry₁ := Over.OverMorphism.ext hs₁
    symmetry₂ := Over.OverMorphism.ext hs₂
    c := pullback.cone _ _
    isLimit := pullback.isLimit _ _
    t := Over.homMk t (by
      change t ≫ D.q₁ ≫ D.a ≫ g = _
      rw [reassoc_of% ht₁]
      exact Over.w (pullback.fst (descentHom₂ D) (descentHom₁ D) ≫ descentHom₁ D))
    transitivity₁ := Over.OverMorphism.ext ht₁
    transitivity₂ := Over.OverMorphism.ext ht₂ }⟩⟩

/-- SGA 1 VIII.7.6, sufficiency, from V.4.1 (iv): let `g` be finite locally free and surjective. A
descent datum relative to `g` whose classes `R(x') = q₂(q₁⁻¹(x'))` lie in affine open subsets of
`X'` is effective. -/
theorem isEffective_of_forall_orbit [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    [Surjective g] (hb : ∀ x : D.X', ∃ U : D.X'.Opens, IsAffineOpen U ∧ D.orbit x ⊆ U) :
    D.IsEffective := by
  have h₁ : IsFinite D.q₂ := MorphismProperty.of_isPullback (P := @IsFinite) D.isPullback₂.flip
    (MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_hasPullback g g) ‹_›)
  have h₂ : Flat D.q₂ := MorphismProperty.of_isPullback (P := @Flat) D.isPullback₂.flip
    (MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback g g) ‹_›)
  have h₃ : LocallyOfFinitePresentation D.q₂ :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) D.isPullback₂.flip
      (MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
        (IsPullback.of_hasPullback g g) ‹_›)
  have : IsFiniteLocallyFree (descentHom₂ D).left :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation D.q₂).mpr ⟨h₁, h₂, h₃⟩
  obtain ⟨Y, p, hp, h⟩ := exists_quotient_of_pair (descentHom₁ D) (descentHom₂ D) fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := hb x
    refine ⟨U, hU, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨s, hs₁, hs₂⟩ := D.symm (𝟙 D.X'')
    rw [Category.id_comp] at hs₁ hs₂
    refine hxU ⟨s r, ?_, ?_⟩
    · change D.q₁ (s r) = x
      rw [← Scheme.Hom.comp_apply, hs₁]
      exact hr
    · change D.q₂ (s r) = D.q₁ r
      rw [← Scheme.Hom.comp_apply, hs₂]
  have := ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p.left).mp hp).1
  exact D.isEffective_iff.mpr ⟨Y.left, p.left, h.isPullback.map (Over.forget S), h.surjective,
    h.flat, inferInstance⟩

end SGA.SGA3.ExposeV
