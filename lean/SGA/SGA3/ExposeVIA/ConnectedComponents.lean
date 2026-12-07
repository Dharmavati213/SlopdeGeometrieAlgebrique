/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import SGA.Foundations.GroupScheme.HomomorphismsOverField
import SGA.Foundations.GroupScheme.Quotient
import SGA.SGA3.ExposeVIA.NeutralComponent
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Groupoids.GroupSchemeProperties.Dimension
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedPoint

/-!
# SGA 3, Exposé VI_A, 2.1 and 2.4.1: connected components of a group scheme over a field

* `connectedSpace_pullback`: 2.1.2, a product of connected schemes over a field is connected if one
  of them has a rational point.
* `preimage_connectedComponent`: 2.1.1, the neutral component is geometrically connected. No
  finiteness is assumed.
* `isIrreducible_connectedComponent`, `isCompact_connectedComponent`: 2.4.1, the connected components
  of a group scheme locally of finite type are irreducible and quasi-compact (so of finite type).
* `topologicalKrullDimAt_eq`, `equidimensional`: 2.4.1 and VI_B 1.5, on the dimensions. These are
  Stacks 045X.

SGA works over an artinian local ring; here the base is a field. Missing: 2.1.3.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIA

/-- VI_A 2.1.2: let `X` and `Y` be connected schemes over a field. If `X` has a rational point, then
`X ×_k Y` is connected. -/
theorem connectedSpace_pullback {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (g : Y ⟶ Spec (.of k)) [ConnectedSpace X] [ConnectedSpace Y] (s : Spec (.of k) ⟶ X)
    (hs : s ≫ f = 𝟙 _) : ConnectedSpace ↥(pullback f g) := by
  have : GeometricallyConnected f := geometricallyConnected_of_connectedSpace_of_section f s hs
  infer_instance

section BaseChange

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k)))) (K : Type u) [Field K] [Algebra k K]

/-- The group scheme `G_K` over an extension `K` of `k`. -/
noncomputable abbrev extend : Grp (Over (Spec (.of K))) :=
  (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj G

/-- The projection `G_K ⟶ G`. -/
noncomputable abbrev extendFst : (extend G K).X.left ⟶ G.X.left :=
  pullback.fst G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))

instance : Surjective (extendFst G K) :=
  inferInstanceAs (Surjective (pullback.fst G.X.hom _))

instance : UniversallyOpen (extendFst G K) :=
  inferInstanceAs (UniversallyOpen (pullback.fst G.X.hom _))

/-- The projection `G_K ⟶ G` sends the neutral element to the neutral element. -/
lemma extendFst_identityPoint : extendFst G K (identityPoint K (extend G K)) = identityPoint k G :=
  identityPoint_baseChange_fst k K G

/-- VI_A 2.1.1, over a field: the inverse image in `G_K` of the connected component of the neutral
element of `G` is the connected component of the neutral element of `G_K`. So `G⁰` is geometrically
connected. -/
theorem preimage_connectedComponent :
    extendFst G K ⁻¹' connectedComponent (identityPoint k G) =
      connectedComponent (identityPoint K (extend G K)) := by
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let i : (neutralComponent G).carrier.X ⟶ G.X := (neutralComponent G).ι.hom.hom
  have hgi := geometricallyIrreducible_neutralComponent G
  have hsq := isPullback_pullback_map_left f i
  have hirr : IrreducibleSpace ((Over.pullback f).obj (neutralComponent G).carrier.X).left :=
    hgi.geometrically_irreducibleSpace f (pullback.fst _ _) (pullback.snd _ _)
      (IsPullback.of_hasPullback _ _)
  have hpre : extendFst G K ⁻¹' connectedComponent (identityPoint k G) =
      Set.range ((Over.pullback f).map i).left := by
    rw [← range_neutralComponent]
    ext y
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨z, -, hz⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hsq x y hx
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      refine ⟨pullback.fst (neutralComponent G).carrier.X.hom f z, ?_⟩
      change (pullback.fst (neutralComponent G).carrier.X.hom f ≫ i.left) z = _
      rw [hsq.w, Scheme.Hom.comp_apply]
      rfl
  refine subset_antisymm ?_ ?_
  · have hconn : _root_.IsPreconnected (extendFst G K ⁻¹' connectedComponent (identityPoint k G)) := by
      rw [hpre]
      exact isPreconnected_range ((Over.pullback f).map i).left.continuous
    refine hconn.subset_connectedComponent ?_
    rw [Set.mem_preimage, extendFst_identityPoint]
    exact mem_connectedComponent
  · rw [← Set.image_subset_iff]
    refine (isPreconnected_connectedComponent.image _
      (extendFst G K).continuous.continuousOn).subset_connectedComponent ?_
    exact ⟨_, mem_connectedComponent, extendFst_identityPoint G K⟩

end BaseChange

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] (G : Grp (Over (Spec (.of K))))
  [LocallyOfFiniteType G.X.hom]

omit [IsAlgClosed K] in
/-- The connected components of a group scheme locally of finite type over a field are open. -/
lemma isOpen_connectedComponent {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] (x : X.left) : IsOpen (connectedComponent x) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian x

/-- Over an algebraically closed field, every connected component is a translate of the connected
component of the neutral element. -/
lemma exists_connectedComponent_eq (x : G.X.left) : ∃ g : 𝟙_ (Over (Spec (.of K))) ⟶ G.X,
    (leftTranslation g).hom.left '' connectedComponent (identityPoint K G) =
      connectedComponent x := by
  obtain ⟨g, hg⟩ := exists_pt_mem (G := G.X) (isOpen_connectedComponent G.X x)
    ⟨x, mem_connectedComponent⟩
  refine ⟨g, ?_⟩
  have : IsIso (leftTranslation g).hom.left := (Over.forget _).map_isIso (leftTranslation g).hom
  have h1 : (leftTranslation g).hom.left (identityPoint K G) = pt g := by
    have h2 : identityPoint K G = pt η[G.X] := rfl
    rw [h2, ← pt_comp, comp_leftTranslation_hom]
    have : (η[G.X] : 𝟙_ _ ⟶ G.X) = 1 := by
      rw [Hom.one_def, toUnit_unit, Category.id_comp]
    rw [this, _root_.mul_one]
  have h3 := (leftTranslation g).hom.left.homeomorph.isQuotientMap.image_connectedComponent
    (fun y ↦ by
      rw [← Homeomorph.image_symm, Set.image_singleton]
      exact isConnected_singleton) (identityPoint K G)
  refine h3.trans ?_
  change connectedComponent ((leftTranslation g).hom.left (identityPoint K G)) = _
  rw [h1]
  exact (connectedComponent_eq hg).symm

lemma isIrreducible_connectedComponent_of_isAlgClosed (x : G.X.left) :
    IsIrreducible (connectedComponent x) := by
  obtain ⟨g, hg⟩ := exists_connectedComponent_eq G x
  rw [← hg, ← range_neutralComponent, range_neutralComponent_eq_irreducibleComponent]
  exact isIrreducible_irreducibleComponent.image _
    (leftTranslation g).hom.left.continuous.continuousOn

lemma isCompact_connectedComponent_of_isAlgClosed (x : G.X.left) :
    IsCompact (connectedComponent x) := by
  obtain ⟨g, hg⟩ := exists_connectedComponent_eq G x
  have := compactSpace_neutralComponent G
  rw [← hg, ← range_neutralComponent]
  exact (isCompact_range (neutralComponent G).ι.hom.hom.left.continuous).image
    (leftTranslation g).hom.left.continuous

end AlgClosed

section Field

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom]

/-- The projection `X_K ⟶ X` is closed if `K` is algebraic over `k`. -/
lemma isClosedMap_pullback_fst (X : Over (Spec (.of k))) (K : Type u) [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] :
    IsClosedMap (pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  have : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  exact (pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))).isClosedMap

/-- The fibre of `X_K ⟶ X` over a closed point is finite, if `X` is locally of finite type. -/
lemma finite_preimage_pullback_fst (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (K : Type u) [Field K] [Algebra k K] {x : X.left} (hx : IsClosed {x}) :
    (pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⁻¹' {x}).Finite := by
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let j := X.left.fromSpecResidueField x
  have hfin : IsFinite (j ≫ X.hom) := by
    rw [isClosed_singleton_iff_isClosedImmersion] at hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  let T := pullback (j ≫ X.hom) f
  have hT : IsFinite (pullback.snd (j ≫ X.hom) f) := inferInstance
  have hTf : Finite ↥T := by
    have h1 := (pullback.snd (j ≫ X.hom) f).finite_preimage_singleton default
    have h2 : (pullback.snd (j ≫ X.hom) f) ⁻¹' {default} = Set.univ := by
      refine Set.eq_univ_of_forall fun t ↦ ?_
      have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
      exact Subsingleton.elim _ _
    rw [h2] at h1
    exact Set.finite_univ_iff.mp h1
  have hsq : IsPullback (pullback.map (j ≫ X.hom) f X.hom f j (𝟙 _) (𝟙 _) (by simp) (by simp))
      (pullback.fst (j ≫ X.hom) f) (pullback.fst X.hom f) j := by
    refine IsPullback.of_right (h₁₂ := pullback.snd X.hom f) (h₂₂ := X.hom) (v₁₃ := f) ?_
      (by simp) (IsPullback.of_hasPullback X.hom f).flip
    have : pullback.map (j ≫ X.hom) f X.hom f j (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        pullback.snd X.hom f = pullback.snd (j ≫ X.hom) f := by simp
    rw [this]
    exact (IsPullback.of_hasPullback _ _).flip
  refine (Set.finite_range (pullback.map (j ≫ X.hom) f X.hom f j (𝟙 _) (𝟙 _) (by simp)
    (by simp))).subset fun y hy ↦ ?_
  obtain ⟨z, hz, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hsq y default
    (by rw [show pullback.fst X.hom f y = x from hy]; exact (X.left.fromSpecResidueField_apply _ _).symm)
  exact ⟨z, hz⟩

variable (K : Type u) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

/-- For `K` algebraic over `k`, the image in `G` of a connected component of `G_K` is a connected
component. -/
lemma image_connectedComponent (y : (extend G K).X.left) :
    extendFst G K '' connectedComponent y = connectedComponent (extendFst G K y) := by
  have hlft : LocallyOfFiniteType (extend G K).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom _))
  have hopen : IsOpen (extendFst G K '' connectedComponent y) :=
    (extendFst G K).isOpenMap _ (isOpen_connectedComponent (extend G K).X y)
  have hclosed : IsClosed (extendFst G K '' connectedComponent y) :=
    isClosedMap_pullback_fst G.X K _ isClosed_connectedComponent
  refine subset_antisymm ((extendFst G K).continuous.image_connectedComponent_subset y) ?_
  exact isPreconnected_connectedComponent.subset_isClopen ⟨hclosed, hopen⟩
    ⟨extendFst G K y, mem_connectedComponent, y, mem_connectedComponent, rfl⟩

/-- VI_A 2.4.1, over a field: every connected component of a group scheme locally of finite type is
irreducible. -/
theorem isIrreducible_connectedComponent (x : G.X.left) : IsIrreducible (connectedComponent x) := by
  obtain ⟨y, rfl⟩ := (extendFst G (AlgebraicClosure k)).surjective x
  have hlft : LocallyOfFiniteType (extend G (AlgebraicClosure k)).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom _))
  rw [← image_connectedComponent]
  exact (isIrreducible_connectedComponent_of_isAlgClosed _ y).image _
    (extendFst G (AlgebraicClosure k)).continuous.continuousOn

/-- VI_A 2.4.1, over a field: every connected component of a group scheme locally of finite type is
quasi-compact, so it is of finite type. -/
theorem isCompact_connectedComponent (x : G.X.left) : IsCompact (connectedComponent x) := by
  let K := AlgebraicClosure k
  have hlft : LocallyOfFiniteType (extend G K).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom _))
  have : JacobsonSpace G.X.left := LocallyOfFiniteType.jacobsonSpace G.X.hom
  -- a closed point `c` of the component
  have hd : Dense (closedPoints G.X.left) := dense_iff_closure_eq.mpr closure_closedPoints
  obtain ⟨c, hcx, hc⟩ := hd.inter_open_nonempty _ (isOpen_connectedComponent G.X x)
    ⟨x, mem_connectedComponent⟩
  have hfin := finite_preimage_pullback_fst G.X K hc
  have hcover : connectedComponent x =
      ⋃ z ∈ extendFst G K ⁻¹' {c}, extendFst G K '' connectedComponent z := by
    refine subset_antisymm (fun y hy ↦ ?_) (Set.iUnion₂_subset fun z hz ↦ ?_)
    · obtain ⟨z, rfl⟩ := (extendFst G K).surjective y
      have h1 : connectedComponent (extendFst G K z) = connectedComponent x :=
        (connectedComponent_eq hy).symm
      rw [← h1, ← image_connectedComponent] at hcx
      obtain ⟨w, hw, hwc⟩ := hcx
      refine Set.mem_iUnion₂.mpr ⟨w, hwc, z, ?_, rfl⟩
      rw [← connectedComponent_eq hw]
      exact mem_connectedComponent
    · rw [image_connectedComponent, show extendFst G K z = c from hz]
      rw [connectedComponent_eq hcx]
  rw [hcover]
  exact hfin.isCompact_biUnion fun z _ ↦
    (isCompact_connectedComponent_of_isAlgClosed (extend G K) z).image
      (extendFst G K).continuous

/-- VI_A 2.4.1 and VI_B 1.5, over a field: a group scheme locally of finite type has the same
dimension at every point. -/
theorem topologicalKrullDimAt_eq (x : G.X.left) :
    topologicalKrullDimAt G.X.left x = topologicalKrullDim G.X.left :=
  letI : G.X.left.Over (Spec (.of k)) := ⟨G.X.hom⟩
  letI : GrpObj (G.X.left.asOver (Spec (.of k))) := G.grp
  haveI : LocallyOfFiniteType (G.X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType G.X.hom›
  (topologicalKrullDim_eq_topologicalKrullDimAt_of_groupScheme k G.X.left x).symm

/-- VI_A 2.4.1 and VI_B 1.5, over a field: all the irreducible components of a group scheme locally
of finite type have the same dimension. -/
theorem equidimensional : TopologicalSpace.Equidimensional G.X.left :=
  letI : G.X.left.Over (Spec (.of k)) := ⟨G.X.hom⟩
  letI : GrpObj (G.X.left.asOver (Spec (.of k))) := G.grp
  haveI : LocallyOfFiniteType (G.X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType G.X.hom›
  equidimensional_of_groupScheme k G.X.left

end Field

end SGA.SGA3.ExposeVIA
