/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import SGA.Foundations.GroupScheme.HomomorphismsOverField
import SGA.Foundations.GroupScheme.Quotient
import StacksFrontier.AlgebraicGeometry.Properties.Constructible

/-!
# The image of a homomorphism of group schemes over a field

* `GroupScheme.isClosed_range`: let `u : G ⟶ H` be a quasi-compact homomorphism of group schemes
  locally of finite type over a field. Then the image of `u` is closed.

## References

* SGA 3, Exposé VI_A, 2.5.2 (a); Exposé VI_B, 1.2.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Topology

namespace AlgebraicGeometry.GroupScheme

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {G H : Over (Spec (.of K))} [GrpObj G] [GrpObj H]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u]

omit [IsAlgClosed K] [GrpObj G] [GrpObj H] [IsMonHom u] in
/-- A quasi-compact morphism `u` of schemes locally of finite type over a field: if its source is
not empty, then `u(G)` contains a nonempty open subset of its closure. -/
lemma exists_isOpen_inter_closedImage [Nonempty G.left] [QuasiCompact u.left] :
    ∃ V : Set H.left, IsOpen V ∧ V ∩ closedImage u ⊆ Set.range u.left ∧
      (V ∩ closedImage u).Nonempty := by
  obtain ⟨I, f, i, hfi, hicl, hdom, hqc⟩ : ∃ (I : Scheme.{u}) (f : G.left ⟶ I) (i : I ⟶ H.left),
      f ≫ i = u.left ∧ IsClosedImmersion i ∧ IsDominant f ∧ QuasiCompact f :=
    ⟨_, u.left.toImage, u.left.imageι, u.left.toImage_imageι, inferInstance, inferInstance,
      inferInstance⟩
  have hIlft : LocallyOfFiniteType (i ≫ H.hom) := inferInstance
  have hIn : IsLocallyNoetherian I := LocallyOfFiniteType.isLocallyNoetherian (i ≫ H.hom)
  have hflft : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ i ≫ H.hom) := by
      rw [reassoc_of% hfi, Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp f (i ≫ H.hom)
  have hflfp : LocallyOfFinitePresentation f := inferInstance
  have hlc : IsLocallyConstructible (Set.range f) := by
    rw [← Set.image_univ]
    exact f.isLocallyConstructible_image IsConstructible.univ.isLocallyConstructible
  let x : I := f (Classical.arbitrary G.left)
  let gp : I := (genericPoints.ofComponent
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩).1
  have hg : gp ∈ genericPoints I := (genericPoints.ofComponent
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩).2
  have hgr : gp ∈ Set.range f := by
    by_contra h
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp (f.denseRange gp) _
      (compl_mem_nhds_of_isLocallyConstructible_of_mem_genericPoints hlc hg h)
    exact hy hy'
  obtain ⟨V₀, hV₀, hVo, hgV⟩ := mem_nhds_iff.mp
    (mem_nhds_of_isLocallyConstructible_of_mem_genericPoints hlc hg hgr)
  obtain ⟨V, hV, rfl⟩ := i.isEmbedding.isOpen_iff.mp hVo
  have hrange : closedImage u = Set.range i := by
    refine subset_antisymm (closure_minimal ?_ i.isClosedEmbedding.isClosed_range) ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨f y, by rw [← hfi, Scheme.Hom.comp_apply]⟩
    · rintro _ ⟨z, rfl⟩
      refine map_mem_closure i.continuous (f.denseRange z) ?_
      rintro _ ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      rw [← hfi, Scheme.Hom.comp_apply]
  refine ⟨V, hV, ?_, i gp, hgV, hrange ▸ ⟨gp, rfl⟩⟩
  rintro y ⟨hyV, hy⟩
  rw [hrange] at hy
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨w, rfl⟩ := hV₀ hyV
  exact ⟨w, by rw [← hfi, Scheme.Hom.comp_apply]⟩

/-- Over an algebraically closed field, the image of a quasi-compact homomorphism of group schemes
locally of finite type is closed. -/
theorem isClosed_range_of_isAlgClosed [QuasiCompact u.left] : IsClosed (Set.range u.left) := by
  let W : Set H.left := {h | ∃ V : Set H.left, IsOpen V ∧ h ∈ V ∧
    V ∩ closedImage u ⊆ Set.range u.left}
  have hWopen : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    rintro h ⟨V, hV, hh, hVu⟩
    exact ⟨V, fun y hy ↦ ⟨V, hV, hy, hVu⟩, hV, hh⟩
  have hW : W = Set.univ := by
    refine eq_univ_of_invariant u hWopen ?_ ?_ ?_
    · rintro g h ⟨V, hV, hh, hVu⟩
      -- translate back by `g⁻¹`
      have key : ∀ (a : 𝟙_ (Over (Spec (.of K))) ⟶ G) (y : H.left),
          (leftTranslation (a⁻¹ ≫ u)).hom.left ((leftTranslation (a ≫ u)).hom.left y) = y := by
        intro a y
        have e : (leftTranslation (a ≫ u)).hom ≫ (leftTranslation (a⁻¹ ≫ u)).hom = 𝟙 H := by
          rw [GrpObj.inv_comp]
          change ((toUnit H ≫ a ≫ u) * 𝟙 H) ≫ ((toUnit H ≫ (a ≫ u)⁻¹) * 𝟙 H) = 𝟙 H
          rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
            toUnit_unique (_ ≫ toUnit H) (toUnit H), GrpObj.comp_inv, inv_mul_cancel_left]
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e]
        rfl
      refine ⟨(leftTranslation (g⁻¹ ≫ u)).hom.left ⁻¹' V,
        hV.preimage (leftTranslation (g⁻¹ ≫ u)).hom.left.continuous, ?_, ?_⟩
      · change (leftTranslation (g⁻¹ ≫ u)).hom.left ((leftTranslation (g ≫ u)).hom.left h) ∈ V
        rwa [key]
      · rintro y ⟨hyV, hy⟩
        obtain ⟨x, hx⟩ := hVu ⟨hyV, leftTranslation_mem_closedImage u g⁻¹ hy⟩
        refine ⟨(leftTranslation g).hom.left x, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, leftTranslation_hom_comp, Over.comp_left,
          Scheme.Hom.comp_apply, hx]
        have := key g⁻¹ y
        rwa [inv_inv] at this
    · intro h hh
      refine ⟨(closedImage u)ᶜ, isClosed_closure.isOpen_compl, hh, ?_⟩
      rintro y ⟨hy, hy'⟩
      exact absurd hy' hy
    · have : Nonempty G.left := ⟨pt η[G]⟩
      obtain ⟨V, hV, hVu, y, hyV, hy⟩ := exists_isOpen_inter_closedImage u
      exact ⟨y, ⟨V, hV, hyV, hVu⟩, hy⟩
  have : Set.range u.left = closedImage u := by
    refine subset_antisymm subset_closure fun y hy ↦ ?_
    obtain ⟨V, -, hyV, hVu⟩ := hW.ge (Set.mem_univ y)
    exact hVu ⟨hyV, hy⟩
  rw [this]
  exact isClosed_closure

end AlgClosed

section Field

variable {k : Type u} [Field k] {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u]

/-- Over a field, the image of a quasi-compact homomorphism of group schemes locally of finite type
is closed. -/
theorem isClosed_range [QuasiCompact u.left] : IsClosed (Set.range u.left) := by
  let K := AlgebraicClosure k
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hsq := isPullback_pullback_map_left f u
  let v : (Over.pullback f).obj G ⟶ (Over.pullback f).obj H := (Over.pullback f).map u
  have hG : LocallyOfFiniteType ((Over.pullback f).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom f))
  have hH : LocallyOfFiniteType ((Over.pullback f).obj H).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.hom f))
  have hqc : QuasiCompact v.left := MorphismProperty.of_isPullback (P := @QuasiCompact) hsq ‹_›
  let _ : GrpObj ((Over.pullback f).obj G) := GroupScheme.grpObjPullbackObj f G
  let _ : GrpObj ((Over.pullback f).obj H) := GroupScheme.grpObjPullbackObj f H
  have hvm : IsMonHom v := GroupScheme.isMonHom_pullback_map f u
  have hv : IsClosed (Set.range v.left) := isClosed_range_of_isAlgClosed v
  have hpre : (pullback.fst H.hom f) ⁻¹' Set.range u.left = Set.range v.left := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨z, -, hz⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hsq x y hx
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      refine ⟨pullback.fst G.hom f z, ?_⟩
      rw [← Scheme.Hom.comp_apply, hsq.w, Scheme.Hom.comp_apply]
  have hq : IsQuotientMap (pullback.fst H.hom f) := Flat.isQuotientMap_of_surjective _
  rw [← hq.isClosed_preimage, hpre]
  exact hv

end Field

end AlgebraicGeometry.GroupScheme
