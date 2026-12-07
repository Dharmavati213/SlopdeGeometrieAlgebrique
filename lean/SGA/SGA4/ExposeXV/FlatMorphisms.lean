/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import SGA.Foundations.Etale.LocalAcyclicity
import SGA.Foundations.StrictLocalizationFunctorialFlat

/-!
# SGA 4 XV 1.14: flat morphisms are locally `(-1)`-acyclic

Locally `(-1)`-acyclic means that the maps between strict localizations are surjective. In terms of Milnor fibres: they are not empty.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA4.ExposeXV

variable {X S : Scheme.{u}}

/-- The map of strict localizations given by a flat morphism is surjective. -/
theorem surjective_strictLocalizationMap (f : X ⟶ S) [Flat f] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ X) :
    Surjective (f.strictLocalizationMap x) := by
  refine ⟨fun y => ?_⟩
  let φ := f.strictLocalizationMap x
  let z : Spec (.of Ω) := closedPoint Ω
  have h : x.toSpecStrictLocalization ≫ φ = (x ≫ f).toSpecStrictLocalization :=
    Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap x f
  have hz : φ (x.toSpecStrictLocalization z) = closedPoint (x ≫ f).strictLocalization := by
    rw [← Scheme.Hom.comp_apply, h]
    exact Scheme.Hom.toSpecStrictLocalization_apply (x ≫ f) z
  have hs : y ⤳ φ (x.toSpecStrictLocalization z) := by
    rw [hz]
    exact specializes_closedPoint y
  obtain ⟨y', -, hy'⟩ := Flat.generalizingMap φ hs
  exact ⟨y', hy'⟩

/-- XV.1.14, the example: a flat morphism is locally `(-1)`-acyclic, which means that its Milnor fibres are not empty. -/
theorem isLocallyAcyclicFor_nonempty_of_flat (f : X ⟶ S) [Flat f] : f.IsLocallyAcyclicFor fun Z => Nonempty Z := by
  intro Ω _ _ x K _ _ t _
  have := surjective_strictLocalizationMap f x
  have : Surjective (pullback.snd (f.strictLocalizationMap x) t) := inferInstance
  obtain ⟨y, -⟩ := (pullback.snd (f.strictLocalizationMap x) t).surjective (closedPoint K)
  exact ⟨y⟩

/-- The same after any change of base. -/
theorem isUniversallyLocallyAcyclicFor_nonempty_of_flat (f : X ⟶ S) [Flat f] :
    f.IsUniversallyLocallyAcyclicFor fun Z => Nonempty Z := by
  intro S' X' g g' f' h
  have : Flat f' := MorphismProperty.of_isPullback h inferInstance
  exact isLocallyAcyclicFor_nonempty_of_flat f'

end SGA.SGA4.ExposeXV
