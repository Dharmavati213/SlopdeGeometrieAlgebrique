/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChangeUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModuleStalksDetectZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperCohomologicalDimension.GeometricFibres

/-!
# SGA 4, Exposé XVII, 5.2.8.1: `Rf_!` has cohomological dimension at most `2d`

Let `f` be separated of finite type, with fibres of dimension at most `d`, and let `Λ` be a torsion
ring. Then `R^i f_! F = 0` for `i > 2d`.

The proof, as in SGA: by base change it is enough to look at one geometric fibre `X_ȳ`. There we may
choose the compactification. We take the closure of `X_ȳ` in some compactification: it has the same
dimension as `X_ȳ`. Then the bound for proper morphisms applies.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVII

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-- A separated scheme of finite type over a field has a compactification of the same dimension. -/
theorem exists_compactification_dim_le (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ j : CompactificationOf (Over.mk f),
      topologicalKrullDim j.space ≤ topologicalKrullDim X := by
  obtain ⟨c, hc⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace f
  let i : X ⟶ c.space := c.immersion
  have hq : QuasiCompact i := hc
  have hdom : IsDominant i.toImage :=
    AlgebraicGeometry.Scheme.instIsDominantToImageOfQuasiCompact i
  have : IsOpenImmersion i.toImage := isOpenImmersion_toImage i (.inl hq)
  have hp : IsProper (i.imageι ≫ c.toBase) := inferInstance
  have hw : i.toImage ≫ i.imageι ≫ c.toBase = f := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact CompactificationOf.immersion_toBase c
  refine ⟨⟨StructuredArrow.mk (Y := Over.mk (i.imageι ≫ c.toBase))
    (Over.homMk (U := Over.mk f) (V := Over.mk (i.imageι ≫ c.toBase)) i.toImage hw),
    inferInstanceAs (IsOpenImmersion i.toImage), hp⟩, ?_⟩
  have h₁ : LocallyOfFiniteType (i.imageι ≫ c.toBase) := IsProper.toLocallyOfFiniteType
  have h₂ : UniversallyClosed (i.imageι ≫ c.toBase) := IsProper.toUniversallyClosed
  have h₃ : QuasiCompact (i.imageι ≫ c.toBase) := instQuasiCompactOfUniversallyClosed _
  exact topologicalKrullDim_le_of_isOpenImmersion_of_denseRange k (i.imageι ≫ c.toBase) i.toImage
    i.toImage.denseRange

variable (Λ : Type) [CommRing Λ] (m : ℕ) (hm : 0 < m) (hΛ : (m : Λ) = 0)

include hm hΛ

/-- The bound `2d` over a field, for any compactification. -/
theorem isLE_lowerShriek_of_field (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
    (d : ℕ) (hd : topologicalKrullDim X ≤ d) (E : DerivedCategory (EtaleModules.{u, 0} Λ X))
    (b : ℤ) (hE : E.IsLE b) :
    ((derivedLowerShriekUnbounded.{u, 0} f j Λ).obj E).IsLE (b + (2 * d : ℕ)) := by
  obtain ⟨j', hj'⟩ := exists_compactification_dim_le k f
  have hfib : ∀ y, topologicalKrullDim (j'.toBase.fiber y) ≤ d := fun y ↦
    ((Scheme.Hom.isEmbedding (j'.toBase.fiberι y)).isInducing.topologicalKrullDim_le).trans
      (hj'.trans hd)
  have h := (bounds_derivedLowerShriekUnbounded Λ f j' m hm hΛ d hfib E).2 b hE
  exact DerivedCategory.TStructure.t.isLE_of_iso
    ((derivedLowerShriekUnboundedCompactificationIso f j' j Λ ⟨m, hm, hΛ⟩).app E) _

/-- XVII.5.2.8.1: let `f : X → Y` be separated of finite type, with all fibres of dimension at most
`d`, and let `j` be a compactification of `f`. If the complex `E` lives in degrees `≤ b`, then
`Rf_! E` lives in degrees `≤ b + 2d`. (So `R^i f_! F = 0` for a sheaf `F` and `i > 2d`.)

`Λ` is a constant commutative ring in which `m > 0` is zero. SGA takes any torsion sheaf `F`. -/
theorem isLE_lowerShriek {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (j : CompactificationOf (Over.mk f)) (d : ℕ)
    (hd : ∀ y : Y, topologicalKrullDim (f.fiber y) ≤ d)
    (E : DerivedCategory (EtaleModules.{u, 0} Λ X)) (b : ℤ) (hE : E.IsLE b) :
    ((derivedLowerShriekUnbounded.{u, 0} f j Λ).obj E).IsLE (b + (2 * d : ℕ)) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  refine isZero_of_forall_isZero_etaleModuleStalk_ofPoint Λ _ fun y ↦ ?_
  let ξ := GeometricPoint.ofPoint Y y
  refine IsZero.of_iso ?_ ((etaleModuleStalkIsoInverseImageGlobalSections.{u, 0} Λ ξ).app _)
  refine Functor.map_isZero (etaleModuleGlobalSections.{u, 0} Λ (Spec (.of ξ.residueField))) ?_
  -- the inverse image to the geometric point of the cohomology sheaf is zero
  let sq := IsPullback.of_hasPullback f ξ.hom
  have hs : IsSeparated (pullback.snd f ξ.hom) := MorphismProperty.of_isPullback sq ‹_›
  have hl : LocallyOfFiniteType (pullback.snd f ξ.hom) := MorphismProperty.of_isPullback sq ‹_›
  have hq : QuasiCompact (pullback.snd f ξ.hom) := MorphismProperty.of_isPullback sq ‹_›
  have hE' : ((etaleModuleDerivedInverseImage.{u, 0} Λ (pullback.fst f ξ.hom)).obj E).IsLE b := by
    rw [DerivedCategory.isLE_iff]
    intro n hn
    exact (Functor.map_isZero _ (DerivedCategory.isZero_of_isLE E b n hn)).of_iso
      (((etaleModuleInverseImage.{u, 0} Λ (pullback.fst f ξ.hom)).mapDerivedCategoryHomologyIso
        n).app E)
  have h := isLE_lowerShriek_of_field Λ m hm hΛ ξ.residueField (pullback.snd f ξ.hom)
    (j.baseChange sq) d (topologicalKrullDim_pullback_le_of_fiber f d hd ξ.hom) _ b hE'
  have h₀ : ((etaleModuleDerivedInverseImage.{u, 0} Λ (pullback.fst f ξ.hom) ⋙
      derivedLowerShriekUnbounded.{u, 0} (pullback.snd f ξ.hom) (j.baseChange sq) Λ).obj E).IsLE
        (b + (2 * d : ℕ)) := h
  have h' : ((etaleModuleDerivedInverseImage.{u, 0} Λ ξ.hom).obj
      ((derivedLowerShriekUnbounded.{u, 0} f j Λ).obj E)).IsLE (b + (2 * d : ℕ)) :=
    DerivedCategory.TStructure.t.isLE_of_iso
      ((derivedLowerShriekUnboundedBaseChangeIso Λ ⟨m, hm, hΛ⟩ sq j).app E).symm _
  exact (DerivedCategory.isZero_of_isLE _ _ i hi).of_iso
    (((etaleModuleInverseImage.{u, 0} Λ ξ.hom).mapDerivedCategoryHomologyIso i).app _).symm

end SGA.SGA4.ExposeXVII
