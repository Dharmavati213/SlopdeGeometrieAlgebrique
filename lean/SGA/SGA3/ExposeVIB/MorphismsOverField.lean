/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import SGA.Foundations.GroupScheme.KernelLocal
import SGA.Foundations.GroupScheme.KernelOverField
import SGA.SGA3.ExposeVIA.ConnectedComponents
import SGA.SGA3.ExposeVIA.Homomorphisms
import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasiFinite
import StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget

/-!
# SGA 3, Exposé VI_B, §1: homomorphisms of group schemes over a field

SGA works over an artinian local ring `A`; here the base is a field `k`. Let `u : G ⟶ H` be a
homomorphism of group schemes over `k`, with `G` locally of finite type.

* 1.2, first assertion: if `u` is quasi-compact and `H` is locally of finite type, `u(G)` is closed.
* 1.3, 1.3.1: if `u` (resp. `G`) has one of the properties flat, smooth, étale, unramified, locally
  quasi-finite, at one point, it has this property. Here "at a point" means "on an open neighbourhood
  of the point", as in SGA; for "flat" it means that the map of local rings is flat, and then nothing
  is assumed on `G`.
* 1.4: properness.
* 1.4.1: (i) ⇔ (ii) ⇔ (iii) ⇔ (iv). Condition (v) is in `GroupsOverField.lean`.

1.3.2 is in `OpenMorphisms.lean`. Missing: the artinian base, the dimension formula of 1.2, 1.3.1.1,
1.6.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

variable {k : Type u} [Field k] {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]

section Closed

variable [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u]

/-- VI_B 1.2, first assertion, and VI_A 2.5.2 (a), over a field: the image of a quasi-compact
homomorphism `u` of group schemes locally of finite type is closed. -/
theorem isClosed_range [QuasiCompact u.left] : IsClosed (Set.range u.left) :=
  GroupScheme.isClosed_range u

end Closed

section OnePoint

variable (u : G ⟶ H) [IsMonHom u]

/-- VI_B 1.3, "flat", over a field: if `u` is flat at one point, it is flat. Nothing is assumed on
`G`. -/
theorem flat_of_flat_stalkMap {x : G.left} (hx : (u.left.stalkMap x).hom.Flat) : Flat u.left :=
  flat_of_isFlatAt u hx

variable [LocallyOfFiniteType G.hom]

/-- VI_B 1.3, "smooth", over a field: if `u` is smooth at one point, it is smooth. -/
theorem smooth_of_holdsAt {x : G.left} (hx : HoldsAt @Smooth u.left x) : Smooth u.left :=
  forall_of_holdsAt u hx

/-- VI_B 1.3, "étale", over a field: if `u` is étale at one point, it is étale. -/
theorem etale_of_holdsAt {x : G.left} (hx : HoldsAt @Etale u.left x) : Etale u.left :=
  forall_of_holdsAt u hx

/-- VI_B 1.3, "unramified", over a field: if `u` is unramified at one point, it is unramified. (`u`
is locally of finite type, so unramified is the same as formally unramified.) -/
theorem formallyUnramified_of_holdsAt {x : G.left} (hx : HoldsAt @FormallyUnramified u.left x) :
    FormallyUnramified u.left :=
  forall_of_holdsAt u hx

/-- VI_B 1.3, "quasi-finite", over a field: if `u` is quasi-finite at one point, it is locally
quasi-finite. -/
theorem locallyQuasiFinite_of_holdsAt {x : G.left} (hx : HoldsAt @LocallyQuasiFinite u.left x) :
    LocallyQuasiFinite u.left :=
  forall_of_holdsAt u hx

/-- VI_B 1.3 for "locally of finite presentation", over a field. -/
theorem locallyOfFinitePresentation_of_holdsAt {x : G.left}
    (hx : HoldsAt @LocallyOfFinitePresentation u.left x) : LocallyOfFinitePresentation u.left :=
  forall_of_holdsAt u hx

/-- The homomorphism from `G` to the unit group. -/
lemma isMonHom_toUnit (G : Over (Spec (.of k))) [GrpObj G] : IsMonHom (toUnit G) where
  one_hom := toUnit_unique _ _
  mul_hom := toUnit_unique _ _

/-- VI_B 1.3.1, over a field, for any property `P` that is local on the source, stable under base
change, and descends: if `G` has property `P` over `k` at one point, it has it everywhere. -/
theorem forall_structure_of_holdsAt (G : Over (Spec (.of k))) [GrpObj G] [LocallyOfFiniteType G.hom]
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange] [IsZariskiLocalAtSource P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] {x : G.left} (hx : HoldsAt P G.hom x) :
    P G.hom := by
  have e : (toUnit G).left = G.hom := (Category.comp_id _).symm.trans (Over.w (toUnit G))
  have := isMonHom_toUnit G
  rw [← e] at hx ⊢
  exact forall_of_holdsAt (toUnit G) hx

/-- VI_B 1.3.1, "smooth", over a field. -/
theorem smooth_structure_of_holdsAt (G : Over (Spec (.of k))) [GrpObj G]
    [LocallyOfFiniteType G.hom] {x : G.left} (hx : HoldsAt @Smooth G.hom x) : Smooth G.hom :=
  forall_structure_of_holdsAt G hx

/-- VI_B 1.3.1, "étale", over a field. -/
theorem etale_structure_of_holdsAt (G : Over (Spec (.of k))) [GrpObj G]
    [LocallyOfFiniteType G.hom] {x : G.left} (hx : HoldsAt @Etale G.hom x) : Etale G.hom :=
  forall_structure_of_holdsAt G hx

/-- VI_B 1.3.1, "unramified", over a field. -/
theorem formallyUnramified_structure_of_holdsAt (G : Over (Spec (.of k))) [GrpObj G]
    [LocallyOfFiniteType G.hom] {x : G.left} (hx : HoldsAt @FormallyUnramified G.hom x) :
    FormallyUnramified G.hom :=
  forall_structure_of_holdsAt G hx

/-- VI_B 1.3.1, "locally quasi-finite", over a field. -/
theorem locallyQuasiFinite_structure_of_holdsAt (G : Over (Spec (.of k))) [GrpObj G]
    [LocallyOfFiniteType G.hom] {x : G.left} (hx : HoldsAt @LocallyQuasiFinite G.hom x) :
    LocallyQuasiFinite G.hom :=
  forall_structure_of_holdsAt G hx

end OnePoint

section Proper

variable [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u]
  {N : Over (Spec (.of k))} {i : N ⟶ G}

omit [LocallyOfFiniteType H.hom] [GrpObj G] [GrpObj H] [IsMonHom u] in
lemma locallyOfFiniteType_left : LocallyOfFiniteType u.left := by
  have : LocallyOfFiniteType (u.left ≫ H.hom) := by
    rw [Over.w]
    infer_instance
  exact locallyOfFiniteType_of_comp u.left H.hom

omit [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] [GrpObj H] [IsMonHom u] in
lemma isSeparated_left : IsSeparated u.left := by
  have : IsSeparated (u.left ≫ H.hom) := by
    rw [Over.w]
    exact GroupScheme.isSeparated_hom G
  exact IsSeparated.of_comp u.left H.hom

/-- VI_B 1.4, (i) ⇔ (iii), over a field: a quasi-compact homomorphism of group schemes locally of
finite type is proper iff its kernel is proper. -/
theorem isProper_iff_kernel [QuasiCompact u.left] (hN : IsPullback i (toUnit N) u η[H]) :
    IsProper u.left ↔ IsProper N.hom := by
  refine ⟨fun h ↦ kernel_of_prop @IsProper hN h, fun h ↦ ?_⟩
  have h1 := universallyClosed_of_kernel u hN inferInstance
  have h2 := locallyOfFiniteType_left u
  have h3 := isSeparated_left u
  exact { }

/-- VI_B 1.4, (i) ⇔ (ii), over a field: a quasi-compact homomorphism of group schemes locally of
finite type is proper iff one of its nonempty fibres is proper. -/
theorem isProper_iff_fiber [QuasiCompact u.left] (hN : IsPullback i (toUnit N) u η[H]) :
    IsProper u.left ↔ ∃ x : G.left, IsProper (u.left.fiberToSpecResidueField (u.left x)) := by
  refine ⟨fun h ↦ ⟨pt η[G], ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · exact MorphismProperty.pullback_snd (P := @IsProper) _ _ h
  · have := isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
    exact (isProper_iff_kernel u hN).mpr (kernel_of_fiber @IsProper hN x hx)

omit [LocallyOfFiniteType H.hom] in
/-- VI_B 1.4.1, (i) ⇔ (iii), over a field: a homomorphism of group schemes locally of finite type is
locally quasi-finite iff its kernel is discrete (that is, locally quasi-finite over `k`). -/
theorem locallyQuasiFinite_iff_kernel (hN : IsPullback i (toUnit N) u η[H]) :
    LocallyQuasiFinite u.left ↔ LocallyQuasiFinite N.hom :=
  have := locallyOfFiniteType_left u
  GroupScheme.locallyQuasiFinite_iff_kernel hN

omit [LocallyOfFiniteType H.hom] in
/-- VI_B 1.4.1, (i) ⇔ (ii), over a field: a homomorphism of group schemes locally of finite type is
locally quasi-finite iff it is quasi-finite at one point. -/
theorem locallyQuasiFinite_iff_exists_holdsAt :
    LocallyQuasiFinite u.left ↔ ∃ x : G.left, HoldsAt @LocallyQuasiFinite u.left x :=
  ⟨fun h ↦ ⟨pt η[G], HoldsAt.of_prop h _⟩, fun ⟨_, hx⟩ ↦ locallyQuasiFinite_of_holdsAt u hx⟩

/-- VI_B 1.4.1, (i) ⇒ (iv), over an algebraically closed field: the restriction of a locally
quasi-finite homomorphism to the neutral component is finite. -/
lemma isFinite_neutralComponent_comp (G : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom]
    (u : G.X ⟶ H) [IsMonHom u] [LocallyQuasiFinite u.left] :
    IsFinite ((ExposeVIA.neutralComponent G).ι.hom.hom.left ≫ u.left) := by
  let j : (ExposeVIA.neutralComponent G).carrier.X ⟶ G.X := (ExposeVIA.neutralComponent G).ι.hom.hom
  have hj : IsMonHom j := inferInstanceAs (IsMonHom (ExposeVIA.neutralComponent G).ι.hom.hom)
  have hjo : IsOpenImmersion j.left := ExposeVIA.isOpenImmersion_neutralComponent G
  have hlft : LocallyOfFiniteType (ExposeVIA.neutralComponent G).carrier.X.hom := by
    rw [← Over.w j]
    infer_instance
  have hcomp : CompactSpace (ExposeVIA.neutralComponent G).carrier.X.left :=
    ExposeVIA.compactSpace_neutralComponent G
  have hsep : H.left.IsSeparated := ExposeVIA.isSeparated (Grp.mk H)
  have hqf : LocallyQuasiFinite (j ≫ u).left := by
    rw [Over.comp_left]
    infer_instance
  have hqc : QuasiCompact (j ≫ u).left := inferInstance
  exact ExposeVIA.isFinite_of_locallyQuasiFinite (j ≫ u)

/-- If `X` is covered by the images of finitely many `X' i ⟶ X`, and each `X' i ⟶ X ⟶ Y` is
universally closed, then so is `X ⟶ Y`. -/
lemma universallyClosed_of_finite_cover {I : Type*} [Finite I] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (X' : I → Scheme.{u}) (a : ∀ i, X' i ⟶ X) (ha : ∀ x, ∃ i, x ∈ Set.range (a i))
    (h : ∀ i, UniversallyClosed (a i ≫ f)) : UniversallyClosed f := by
  constructor
  intro X₁ Y₁ i₁ i₂ f' hsq Z hZ
  have key : f' '' Z = ⋃ i, (pullback.fst i₁ (a i) ≫ f') ''
      (pullback.fst i₁ (a i) ⁻¹' Z) := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, w, hw⟩ := ha (i₁ z)
      obtain ⟨p, hp, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback z w hw.symm
      refine ⟨i, p, ?_, ?_⟩
      · change pullback.fst i₁ (a i) p ∈ Z
        rwa [hp]
      · change f' (pullback.fst i₁ (a i) p) = f' z
        rw [hp]
    · rintro ⟨i, p, hp, rfl⟩
      exact ⟨pullback.fst i₁ (a i) p, hp, (Scheme.Hom.comp_apply _ _ _).symm⟩
  rw [key]
  refine isClosed_iUnion_of_finite fun i ↦ ?_
  have h1 := (h i).universally_isClosedMap _ _ _
    ((IsPullback.of_hasPullback i₁ (a i)).paste_horiz hsq)
  exact h1 _ (hZ.preimage (pullback.fst i₁ (a i)).continuous)

/-- VI_B 1.4.1, (i) ⇒ (iv), over a field: the restriction of a locally quasi-finite homomorphism
between group schemes locally of finite type to a connected component is finite. -/
theorem isFinite_connectedComponent_comp (G : Grp (Over (Spec (.of k))))
    [LocallyOfFiniteType G.X.hom] (u : G.X ⟶ H) [IsMonHom u] [LocallyQuasiFinite u.left]
    (x : G.X.left) :
    IsFinite (Scheme.Opens.ι (X := G.X.left)
      ⟨connectedComponent x, ExposeVIA.isOpen_connectedComponent G.X x⟩ ≫ u.left) := by
  let K := AlgebraicClosure k
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let GK := ExposeVIA.extend G K
  let _ : GrpObj ((Over.pullback f).obj H) := GroupScheme.grpObjPullbackObj f H
  let v : GK.X ⟶ (Over.pullback f).obj H := (Over.pullback f).map u
  have hvm : IsMonHom v := GroupScheme.isMonHom_pullback_map f u
  have hsq : IsPullback (ExposeVIA.extendFst G K) v.left u.left (pullback.fst H.hom f) :=
    isPullback_pullback_map_left f u
  have hGK : LocallyOfFiniteType GK.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom f))
  have hHK : LocallyOfFiniteType ((Over.pullback f).obj H).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.hom f))
  have hvq : LocallyQuasiFinite v.left :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) hsq ‹_›
  let C : G.X.left.Opens := ⟨connectedComponent x, ExposeVIA.isOpen_connectedComponent G.X x⟩
  let C' : GK.X.left.Opens := ExposeVIA.extendFst G K ⁻¹ᵁ C
  -- a closed point of the component
  have : JacobsonSpace G.X.left := LocallyOfFiniteType.jacobsonSpace G.X.hom
  have hd : Dense (closedPoints G.X.left) := dense_iff_closure_eq.mpr closure_closedPoints
  obtain ⟨c, hcx, hc⟩ := hd.inter_open_nonempty _ (ExposeVIA.isOpen_connectedComponent G.X x)
    ⟨x, mem_connectedComponent⟩
  have hfin : (ExposeVIA.extendFst G K ⁻¹' {c}).Finite :=
    ExposeVIA.finite_preimage_pullback_fst G.X K hc
  have hfin' : Finite ↥(ExposeVIA.extendFst G K ⁻¹' {c}) := hfin
  choose g hg using fun z : ↥(ExposeVIA.extendFst G K ⁻¹' {c}) ↦
    ExposeVIA.exists_connectedComponent_eq GK z.1
  let j : (ExposeVIA.neutralComponent GK).carrier.X ⟶ GK.X :=
    (ExposeVIA.neutralComponent GK).ι.hom.hom
  have hjr : Set.range j.left = connectedComponent (identityPoint K GK) :=
    ExposeVIA.range_neutralComponent GK
  have hrange : ∀ z, Set.range (j.left ≫ (leftTranslation (g z)).hom.left) =
      connectedComponent z.1 := fun z ↦ by
    rw [← hg z, ← hjr, ← Set.range_comp]
    rfl
  have hC' : ∀ z : ↥(ExposeVIA.extendFst G K ⁻¹' {c}), connectedComponent z.1 ⊆ (C' : Set _) := by
    intro z y hy
    change ExposeVIA.extendFst G K y ∈ connectedComponent x
    have h1 : ExposeVIA.extendFst G K y ∈ connectedComponent (ExposeVIA.extendFst G K z.1) := by
      rw [← ExposeVIA.image_connectedComponent]
      exact ⟨y, hy, rfl⟩
    rw [show ExposeVIA.extendFst G K z.1 = c from z.2] at h1
    rwa [connectedComponent_eq hcx]
  have huc : UniversallyClosed (C'.ι ≫ v.left) := by
    refine universallyClosed_of_finite_cover (C'.ι ≫ v.left)
      (fun _ : ↥(ExposeVIA.extendFst G K ⁻¹' {c}) ↦ (ExposeVIA.neutralComponent GK).carrier.X.left)
      (fun z ↦ IsOpenImmersion.lift C'.ι (j.left ≫ (leftTranslation (g z)).hom.left) (by
        rw [hrange, Scheme.Opens.range_ι]
        exact hC' z)) (fun y ↦ ?_) (fun z ↦ ?_)
    · have hy : ExposeVIA.extendFst G K y.1 ∈ connectedComponent x := y.2
      rw [connectedComponent_eq hy] at hcx
      rw [← ExposeVIA.image_connectedComponent] at hcx
      obtain ⟨w, hw, hwc⟩ := hcx
      refine ⟨⟨w, hwc⟩, ?_⟩
      have h1 : y.1 ∈ connectedComponent w := by
        rw [← connectedComponent_eq hw]
        exact mem_connectedComponent
      rw [← hrange ⟨w, hwc⟩] at h1
      obtain ⟨t, ht⟩ := h1
      refine ⟨t, C'.ι.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
      exact ht
    · rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, ← Over.comp_left,
        leftTranslation_hom_comp, Over.comp_left, ← Category.assoc]
      have h1 : IsFinite (j.left ≫ v.left) := isFinite_neutralComponent_comp GK v
      have h2 : IsIso (leftTranslation (g z ≫ v)).hom.left :=
        (Over.forget _).map_isIso (leftTranslation (g z ≫ v)).hom
      infer_instance
  have hdesc : UniversallyClosed (C.ι ≫ u.left) := by
    have h1 := (isPullback_morphismRestrict (ExposeVIA.extendFst G K) C).paste_vert hsq
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) h1.flip
      (fpqc_pullback_fst_algebraMap K H) huc
  have hlft := locallyOfFiniteType_left u
  have hsep := isSeparated_left u
  have hprop : IsProper (C.ι ≫ u.left) := { }
  have hqf : LocallyQuasiFinite (C.ι ≫ u.left) := inferInstance
  exact (IsFinite.iff_isProper_and_locallyQuasiFinite _).mpr ⟨hprop, hqf⟩

/-- VI_B 1.4.1, (i) ⇔ (iv), over a field: a homomorphism of group schemes locally of finite type is
locally quasi-finite iff its restriction to every connected component is finite. -/
theorem locallyQuasiFinite_iff_connectedComponent (G : Grp (Over (Spec (.of k))))
    [LocallyOfFiniteType G.X.hom] (u : G.X ⟶ H) [IsMonHom u] :
    LocallyQuasiFinite u.left ↔ ∀ x : G.X.left, IsFinite (Scheme.Opens.ι (X := G.X.left)
      ⟨connectedComponent x, ExposeVIA.isOpen_connectedComponent G.X x⟩ ≫ u.left) := by
  refine ⟨fun _ ↦ isFinite_connectedComponent_comp G u, fun h ↦ ?_⟩
  refine HoldsAt.forall_iff.mp fun x ↦
    ⟨⟨connectedComponent x, ExposeVIA.isOpen_connectedComponent G.X x⟩,
      mem_connectedComponent, ?_⟩
  have := h x
  infer_instance

end Proper

end SGA.SGA3.ExposeVIB
