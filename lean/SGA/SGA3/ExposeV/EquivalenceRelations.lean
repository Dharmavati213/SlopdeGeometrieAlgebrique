/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Quotient
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.AffineQuotient
import StacksFrontier.AlgebraicGeometry.Groupoids.Slicing.GroupoidInverse
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteFlatQuotientCharts

/-!
# SGA 3, Exposé V, Theorem 4.1 for equivalence relations

A `(Sch/S)`-groupoid `X₂ ⇶ X₁ ⇉ X₀` is Stacks' `GroupoidScheme S`: `X₀` is `objects`, `X₁` is
`arrows`, `d₀` is `target` and `d₁` is `source`. Let `d₁` be finite locally free, let every
`d₀ d₁⁻¹(x)` lie in an affine open subset of `X₀`, and let `(d₀, d₁)` be an equivalence pair. Then
the quotient `p : X₀ ⟶ Y` exists: it is finite locally free and surjective, and
`X₁ ≅ X₀ ×_Y X₀`. This is V.4.1 (iv); existence is Stacks 07S6. The cokernel property in `Sch/S`,
the universal property for fppf sheaves and base change follow from
`SGA.Foundations.GroupScheme.Quotient`.

Not formalized here: the cokernel in the category of ringed spaces (V.4.1 (i)), and (i)–(iii) for
groupoids which are not equivalence relations, beyond the affine case
(`SGA.SGA3.ExposeV.AffineGroupoids`).
-/

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Groupoids Stacks.Morphisms
  AlgebraicGeometry.GroupoidScheme

namespace SGA.SGA3.ExposeV

variable {S : Scheme.{u}} (G : GroupoidScheme S)

/-- V.4.1, hypothesis a): if `d₁` is finite locally free, so is `d₀` (`d₀ = d₁ σ` with `σ` the
inverse of the groupoid). -/
theorem isFiniteLocallyFree_target [IsFiniteLocallyFree G.source.left] :
    IsFiniteLocallyFree G.target.left := by
  have : IsIso G.inverse.left := AlgebraicGeometry.groupoidInverse_left_isIso G
  have h := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    G.source.left).mp inferInstance
  have := h.1
  have := h.2.1
  have := h.2.2
  rw [← G.source_inverse, Over.comp_left]
  exact (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- V.4.1 (iv), existence: let `d₁` be finite locally free, let every `d₀ d₁⁻¹(x)` lie in an affine
open subset of `X₀`, and let `(d₀, d₁)` be an equivalence pair. There is a finite locally free
surjective morphism `p : X₀ ⟶ Y` such that `(d₀, d₁) : X₁ ⟶ X₀ ×_Y X₀` is an isomorphism. -/
theorem exists_quotient_of_isEquivalenceRelation [IsEquivalenceRelation G.target G.source]
    [IsFiniteLocallyFree G.source.left]
    (hb : ∀ x : G.objects.left, ∃ W : G.objects.left.Opens, IsAffineOpen W ∧
      G.target.left '' (G.source.left ⁻¹' {x}) ⊆ (W : Set G.objects.left)) :
    ∃ (Y : Over S) (p : G.objects ⟶ Y), IsFiniteLocallyFree p.left ∧
      IsFppfCoequalizer G.target G.source p := by
  have := isFiniteLocallyFree_target G
  obtain ⟨Q⟩ := Space.nonempty_finiteFlatQuotient_of_affineOrbits G
    fun Z _ ⟨z, hz⟩ ↦ ⟨z, hz, hb z⟩
  have hQ := Q.finiteLocallyFree
  have h := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    Q.quotientMap.left).mp hQ
  exact ⟨Q.space, Q.quotientMap, hQ, h.2.1, h.2.2, Q.surjective, Q.kernelPair⟩

variable {G} {Y : Over S} {p : G.objects ⟶ Y}

/-- V.4.1 (i) for equivalence pairs: `(Y, p)` is the cokernel of `(d₀, d₁)` in `Sch/S`. -/
noncomputable def isColimitOfIsQuotient (h : IsFppfCoequalizer G.target G.source p) :
    IsColimit (Cofork.ofπ p h.w) := h.isColimit

/-- V.4.1 (ii) for equivalence pairs: `p` is integral. -/
theorem isIntegralHom_of_isFiniteLocallyFree [IsFiniteLocallyFree p.left] :
    IsIntegralHom p.left :=
  have := ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p.left).mp ‹_›).1
  inferInstance

/-- V.4.1 (ii) for equivalence pairs: `p` is open. -/
theorem isOpenMap_of_isQuotient (h : IsFppfCoequalizer G.target G.source p) : IsOpenMap p.left := by
  have := h.flat
  have := h.locallyOfFinitePresentation
  exact p.left.isOpenMap

/-- V.4.1 (iii), (iv) for equivalence pairs: `X₁ ⟶ X₀ ×_Y X₀` is an isomorphism. -/
theorem isPullback_of_isQuotient (h : IsFppfCoequalizer G.target G.source p) :
    IsPullback G.target G.source p p := h.isPullback

/-- V.4.1 (iv): `(Y, p)` is the cokernel of `(d₀, d₁)` in the category of fppf sheaves: for an fppf
sheaf `F`, a section of `F` over `X₀` whose two restrictions to `X₁` agree comes from a unique
section over `Y`. -/
theorem existsUnique_section_of_isQuotient (h : IsFppfCoequalizer G.target G.source p)
    {F : (Over S)ᵒᵖ ⥤ Type w} (hF : Presieve.IsSheaf (Scheme.fppfTopology.over S) F)
    (s : F.obj (op G.objects)) (hs : F.map G.target.op s = F.map G.source.op s) :
    ∃! t : F.obj (op Y), F.map p.op t = s := h.existsUnique_map_eq hF s hs

/-- V.4.1 (iv): the formation of the quotient commutes with base change `Y' ⟶ Y`. -/
theorem isQuotient_pullback (h : IsFppfCoequalizer G.target G.source p) {Y' : Over S}
    (g : Y' ⟶ Y) :
    IsFppfCoequalizer (R := pullback (G.target ≫ p) g) (X := pullback p g)
      (pullback.lift (pullback.fst _ _ ≫ G.target) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition]))
      (pullback.lift (pullback.fst _ _ ≫ G.source) (pullback.snd _ _)
        (by rw [Category.assoc, ← h.w, pullback.condition]))
      (pullback.snd p g) := h.pullbackSnd g

/-- V.4.1, last assertion: the formation of the quotient commutes with base change `S' ⟶ S`. -/
theorem isQuotient_baseChange (h : IsFppfCoequalizer G.target G.source p) {S' : Scheme.{u}}
    (f : S' ⟶ S) :
    IsFppfCoequalizer ((Over.pullback f).map G.target) ((Over.pullback f).map G.source)
      ((Over.pullback f).map p) := h.baseChange f

variable (G) in
/-- V.4.1 (iv), affine case: the quotient is the spectrum of the ring of invariant functions. -/
theorem isQuotient_toInvariantSpectrum [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source] :
    IsFppfCoequalizer G.target G.source (toInvariantSpectrumOver G) := by
  have hp : IsFiniteLocallyFree (objectsToInvariantSpectrum G) := inferInstance
  have h := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    (objectsToInvariantSpectrum G)).mp hp
  exact ⟨h.2.1, h.2.2, ⟨surjective_objectsToInvariantSpectrum G⟩,
    IsPullback.of_map (Over.forget S)
      (by ext; exact (source_comp_objectsToInvariantSpectrum G).symm)
      (AlgebraicGeometry.GroupoidScheme.isPullback_objectsToInvariantSpectrum G)⟩

/-- V.4.1 (ii) for equivalence pairs: if `X₀` is affine, so is the quotient `Y`. -/
theorem isAffine_of_isQuotient [IsAffine G.objects.left] [IsFiniteLocallyFree G.source.left]
    [IsEquivalenceRelation G.target G.source] (h : IsFppfCoequalizer G.target G.source p) :
    IsAffine Y.left := by
  have := isFiniteLocallyFree_target G
  have : IsAffine G.arrows.left := isAffine_of_isAffineHom G.source.left
  let e := h.iso (isQuotient_toInvariantSpectrum G)
  have : IsAffine (invariantSpectrumOver G).left :=
    inferInstanceAs (IsAffine (Spec (.of (invariantRing G))))
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
  exact IsAffine.of_isIso e.hom.left

end SGA.SGA3.ExposeV
