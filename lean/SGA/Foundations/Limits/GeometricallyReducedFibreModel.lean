/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.FibreGeneralization
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.OpenLocus
import StacksFrontier.AlgebraicGeometry.Fibres.ReducedFibreLocus

/-!
# Geometrically reduced fibres of a proper flat model

* `AlgebraicGeometry.geometricallyReduced_fiberToSpecResidueField_iff_of_isPullback`: let `f'` be
  the base change of `f` along `g`. The fibre of `f'` at `y'` is geometrically reduced if and only
  if the fibre of `f` at `g y'` is.
* `AlgebraicGeometry.exists_geometricallyReduced_restrict`: let `f` be the base change of a proper
  flat morphism `f₀` of finite presentation along `g`, with geometrically reduced fibres. Over the
  open set of the points where the fibre of `f₀` is geometrically reduced (Stacks 0C0E), `f₀` has
  geometrically reduced fibres, and `g` factors through this open set.

This is how a proper flat noetherian model of a morphism with geometrically reduced fibres is made
to have geometrically reduced fibres too.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- The morphism of spectra of a field extension is surjective. -/
lemma surjective_spec_map_residueFieldMap {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (y' : Y') :
    Surjective (Spec.map (g.residueFieldMap y')) :=
  ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩

/-- The fibre of a base change is geometrically reduced if and only if the fibre below it is: let
`f'` be the base change of `f` along `g`. Then the fibre of `f'` at `y'` is geometrically reduced
if and only if the fibre of `f` at `g y'` is. -/
theorem geometricallyReduced_fiberToSpecResidueField_iff_of_isPullback {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {i : X' ⟶ X} {g : Y' ⟶ Y} (h : IsPullback i f' f g) (y' : Y') :
    GeometricallyReduced (f'.fiberToSpecResidueField y') ↔
      GeometricallyReduced (f.fiberToSpecResidueField (g y')) := by
  rw [geometricallyReduced_iff_forall_isGeometricallyReducedAt,
    geometricallyReduced_iff_forall_isGeometricallyReducedAt]
  have hp := isPullback_fiberToSpecResidueField_of_isPullback h y'
  let φ : f'.fiber y' ⟶ f.fiber (g y') := pullback.map f' (Y'.fromSpecResidueField y') f
    (Y.fromSpecResidueField (g y')) i (Spec.map (g.residueFieldMap y')) g h.w.symm (by simp)
  have hs : Surjective φ :=
    MorphismProperty.of_isPullback hp.flip (surjective_spec_map_residueFieldMap g y')
  have hc : φ ≫ f.fiberι (g y') = f'.fiberι y' ≫ i := pullback.lift_fst _ _ _
  have hz (z' : f'.fiber y') : f.fiberι (g y') (φ z') = i (f'.fiberι y' z') :=
    (Scheme.Hom.comp_apply _ _ z').symm.trans (congr($hc z').trans (Scheme.Hom.comp_apply _ _ z'))
  refine ⟨fun h' z ↦ ?_, fun h' z' ↦
    (isGeometricallyReducedAt_fiber_iff_of_isPullback h y' z' _ (hz z')).2 (h' _)⟩
  obtain ⟨z', rfl⟩ := hs.surj z
  exact (isGeometricallyReducedAt_fiber_iff_of_isPullback h y' z' _ (hz z')).1 (h' z')

/-- Geometric reducedness of a fibre comes down along a base change: let `f'` be the base change
of `f` along `g`, with geometrically reduced fibres. Then the fibre of `f` at `g y'` is
geometrically reduced. -/
theorem geometricallyReduced_fiberToSpecResidueField_of_isPullback {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {i : X' ⟶ X} {g : Y' ⟶ Y} (h : IsPullback i f' f g)
    [GeometricallyReduced f'] (y' : Y') : GeometricallyReduced (f.fiberToSpecResidueField (g y')) :=
  (geometricallyReduced_fiberToSpecResidueField_iff_of_isPullback h y').1
    ((GeometricallyReduced.iff_geometricallyReduced_fiber f').1 ‹_› y')

/-- Shrinking the base of a proper flat model: let `f` be the base change of `f₀` along `g`, with
geometrically reduced fibres, and `f₀` proper, flat and of finite presentation. Over the open set
`O` of the points where the fibre of `f₀` is geometrically reduced (Stacks 0C0E), `f₀` has
geometrically reduced fibres, and `g` factors through `O`. -/
lemma exists_geometricallyReduced_restrict {X Y X₀ Y₀ : Scheme.{u}} {f : X ⟶ Y} {f₀ : X₀ ⟶ Y₀}
    {e : X ⟶ X₀} {g : Y ⟶ Y₀} (h : IsPullback e f f₀ g) [IsProper f₀] [Flat f₀]
    [LocallyOfFinitePresentation f₀] [GeometricallyReduced f] :
    ∃ (O : Y₀.Opens) (g' : Y ⟶ O) (e' : X ⟶ f₀ ⁻¹ᵁ O), e' ≫ (f₀ ⁻¹ᵁ O).ι = e ∧
      IsPullback e' f (f₀ ∣_ O) g' ∧ GeometricallyReduced (f₀ ∣_ O) := by
  have hfp : FinitePresentation f₀ :=
    ⟨inferInstance, inferInstance, IsSeparated.instQuasiSeparated (f := f₀)⟩
  let O : Y₀.Opens := ⟨{y | GeometricallyReduced (f₀.fiberToSpecResidueField y)},
    isOpen_geometricallyReduced_fiber f₀ hfp⟩
  have hg : Set.range g ⊆ (O.ι.opensRange : Set Y₀) := by
    rw [Scheme.Opens.opensRange_ι]
    rintro _ ⟨y, rfl⟩
    exact geometricallyReduced_fiberToSpecResidueField_of_isPullback h y
  let g' : Y ⟶ O := IsOpenImmersion.lift O.ι g hg
  have hg' : g' ≫ O.ι = g := IsOpenImmersion.lift_fac _ _ _
  have he : Set.range e ⊆ ((f₀ ⁻¹ᵁ O).ι.opensRange : Set X₀) := by
    rw [Scheme.Opens.opensRange_ι]
    rintro _ ⟨x, rfl⟩
    change f₀ (e x) ∈ O
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
    have h₁ := hg ⟨f x, rfl⟩
    rwa [Scheme.Opens.opensRange_ι] at h₁
  let e' : X ⟶ f₀ ⁻¹ᵁ O := IsOpenImmersion.lift (f₀ ⁻¹ᵁ O).ι e he
  have he' : e' ≫ (f₀ ⁻¹ᵁ O).ι = e := IsOpenImmersion.lift_fac _ _ _
  have t : IsPullback (f₀ ⁻¹ᵁ O).ι (f₀ ∣_ O) f₀ O.ι := (isPullback_morphismRestrict f₀ O).flip
  have p : e' ≫ f₀ ∣_ O = f ≫ g' := by
    rw [← cancel_mono O.ι, Category.assoc, morphismRestrict_ι, reassoc_of% he', Category.assoc,
      hg', h.w]
  refine ⟨O, g', e', he', IsPullback.of_right (by rw [he', hg']; exact h) p t, ?_⟩
  refine (GeometricallyReduced.iff_geometricallyReduced_fiber _).2 fun y ↦ ?_
  exact (geometricallyReduced_fiberToSpecResidueField_iff_of_isPullback t y).2 y.2

end AlgebraicGeometry
