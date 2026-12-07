/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import SGA.SGA3.ExposeVIB.MorphismsOverField

/-!
# SGA 3, Exposé VI_B, 1.3.2: open homomorphisms over a field

* `universallyOpen_tfae`: 1.3.2, for a homomorphism of group schemes locally of finite type.

SGA works over an artinian local ring; here the base is a field.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

/-- A surjective closed immersion is universally open. -/
lemma universallyOpen_of_isClosedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    [Surjective f] : UniversallyOpen f := by
  constructor
  intro X' Y' i₁ i₂ f' hsq
  have h1 : IsClosedImmersion f' := MorphismProperty.of_isPullback hsq.flip ‹_›
  have h2 : Surjective f' := MorphismProperty.of_isPullback (P := @Surjective) hsq.flip ‹_›
  exact (h1.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective h2.surj).isOpenMap

/-- If `f ≫ g` is universally open and `f` is surjective, then `g` is universally open. -/
lemma universallyOpen_of_comp_surjective {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [UniversallyOpen (f ≫ g)] [Surjective f] : UniversallyOpen g := by
  constructor
  intro X' Y' i₁ i₂ f' H
  have h1 := UniversallyOpen.universally_isOpenMap _ _ _
    ((IsPullback.of_hasPullback i₁ f).paste_horiz H)
  intro U hU
  have hs : Surjective (pullback.fst i₁ f) := inferInstance
  have h2 : f' '' U = (pullback.fst i₁ f ≫ f') '' (pullback.fst i₁ f ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, rfl⟩ := hs.surj z
      exact ⟨w, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨pullback.fst i₁ f w, hw, rfl⟩
  rw [h2]
  exact h1 _ (hU.preimage (pullback.fst i₁ f).continuous)

section Reduced

variable {k : Type u} [Field k] [PerfectField k]

/-- VI_A 0.2, over a perfect field: the reduced subgroup of a group scheme. -/
lemma exists_reduced (G : Over (Spec (.of k))) [GrpObj G] :
    ∃ (R : Over (Spec (.of k))) (_ : GrpObj R) (j : R ⟶ G) (_ : IsMonHom j),
      IsClosedImmersion j.left ∧ Surjective j.left ∧ IsReduced R.left := by
  obtain ⟨R, e, h⟩ := ExposeVIA.exists_reduced_subgroup (Grp.mk G)
  refine ⟨R.carrier.X, inferInstance, R.ι.hom.hom, inferInstanceAs (IsMonHom R.ι.hom.hom),
    R.isClosedImmersion, ⟨?_⟩, ?_⟩
  · rw [← Set.range_eq_univ, Set.eq_univ_iff_forall]
    intro x
    let I := Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds G.left)
    have h1 : Set.range I.subschemeι = Set.univ := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    obtain ⟨y, rfl⟩ := h1.ge (Set.mem_univ x)
    have h2 : I.subschemeι = e.hom.left ≫ R.ι.hom.hom.left := congrArg (·.left) h
    exact ⟨e.hom.left y, congr($(h2.symm) y)⟩
  · have h1 : IsReduced (Over.mk ((Scheme.IdealSheafData.vanishingIdeal
        (⊤ : TopologicalSpace.Closeds G.left)).subschemeι ≫ G.hom)).left :=
      Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal ⊤
    have h2 : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
    exact isReduced_of_isOpenImmersion e.inv.left

end Reduced

/-- A morphism from a reduced scheme factors through a surjective closed immersion. -/
lemma exists_fac_of_isReduced {S : Scheme.{u}} {R H T : Over S} (j : R ⟶ H) [IsClosedImmersion j.left]
    [Surjective j.left] (f : T ⟶ H) [IsReduced T.left] : ∃ l : T ⟶ R, l ≫ j = f := by
  have h1 : IsIso (pullback.snd j.left f.left) :=
    isIso_of_isClosedImmersion_of_surjective _
  have h2 : (inv (pullback.snd j.left f.left) ≫ pullback.fst j.left f.left) ≫ j.left = f.left := by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  refine ⟨Over.homMk (inv (pullback.snd j.left f.left) ≫ pullback.fst j.left f.left) ?_, ?_⟩
  · rw [← Over.w j, ← Category.assoc, h2, Over.w]
  · ext1
    exact h2

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {G H : Over (Spec (.of K))} [GrpObj G] [GrpObj H]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u]

/-- Over an algebraically closed field: a homomorphism of group schemes locally of finite type whose
image contains a generic point of the target is universally open. -/
lemma universallyOpen_of_mem_genericPoints_of_isAlgClosed {x : G.left}
    (hx : u.left x ∈ genericPoints H.left) : UniversallyOpen u.left := by
  obtain ⟨Gr, _, jG, _, _, _, _⟩ := exists_reduced G
  obtain ⟨Hr, _, jH, _, _, _, _⟩ := exists_reduced H
  obtain ⟨v, hv⟩ := exists_fac_of_isReduced jH (jG ≫ u)
  have hjH : Mono jH := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono jH.left))
  have hvm : IsMonHom v := by
    refine { one_hom := ?_, mul_hom := ?_ }
    · rw [← cancel_mono jH, Category.assoc, hv, IsMonHom.one_hom_assoc, IsMonHom.one_hom,
        IsMonHom.one_hom]
    · rw [← cancel_mono jH, Category.assoc, hv, IsMonHom.mul_hom_assoc, IsMonHom.mul_hom,
        Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, hv]
  have hHr : LocallyOfFiniteType Hr.hom := by
    rw [← Over.w jH]
    infer_instance
  have hGr : LocallyOfFiniteType Gr.hom := by
    rw [← Over.w jG]
    infer_instance
  have hHn : IsLocallyNoetherian Hr.left := LocallyOfFiniteType.isLocallyNoetherian Hr.hom
  have hvl : LocallyOfFiniteType v.left := locallyOfFiniteType_left v
  obtain ⟨y, hy⟩ := jG.left.surjective x
  have hvy : v.left y ∈ genericPoints Hr.left := by
    have h1 : jH.left (v.left y) = u.left x := by
      rw [← hy, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, hv,
        Over.comp_left]
    have ho : IsOpenEmbedding jH.left := by
      have := universallyOpen_of_isClosedImmersion jH.left
      exact .of_continuous_injective_isOpenMap jH.left.continuous
        jH.left.isClosedEmbedding.injective jH.left.isOpenMap
    change closure {v.left y} ∈ irreducibleComponents Hr.left
    rw [ho.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, h1]
    refine preimage_mem_irreducibleComponents hx ho ⟨u.left x, subset_closure rfl, ?_⟩
    exact ⟨_, h1⟩
  have hvf : Flat v.left := flat_of_genericPoint_mem_range v hvy
  have hvlfp : LocallyOfFinitePresentation v.left := inferInstance
  have hvo : UniversallyOpen v.left := inferInstance
  have hjo : UniversallyOpen jH.left := universallyOpen_of_isClosedImmersion _
  have h1 : UniversallyOpen (jG.left ≫ u.left) := by
    rw [← Over.comp_left, ← hv, Over.comp_left]
    infer_instance
  exact universallyOpen_of_comp_surjective jG.left u.left

end AlgClosed

section Field

variable {k : Type u} [Field k] (G H : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType H.X.hom] (u : G.X ⟶ H.X) [IsMonHom u]

variable {G H}

/-- Over a field: a homomorphism of group schemes locally of finite type whose image contains a
generic point of the target is universally open. -/
lemma universallyOpen_of_mem_genericPoints {x : G.X.left}
    (hx : u.left x ∈ genericPoints H.X.left) : UniversallyOpen u.left := by
  let K := AlgebraicClosure k
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hsq := isPullback_pullback_map_left f u
  let v : (Over.pullback f).obj G.X ⟶ (Over.pullback f).obj H.X := (Over.pullback f).map u
  have hG : LocallyOfFiniteType ((Over.pullback f).obj G.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom f))
  have hH : LocallyOfFiniteType ((Over.pullback f).obj H.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom f))
  let _ : GrpObj ((Over.pullback f).obj G.X) := GroupScheme.grpObjPullbackObj f G.X
  let _ : GrpObj ((Over.pullback f).obj H.X) := GroupScheme.grpObjPullbackObj f H.X
  have hvm : IsMonHom v := GroupScheme.isMonHom_pullback_map f u
  -- a generic point of `H_K` over `u(x)`
  obtain ⟨y₀, hy₀⟩ := (pullback.fst H.X.hom f).surjective (u.left x)
  let C := (⟨irreducibleComponent y₀, irreducibleComponent_mem_irreducibleComponents y₀⟩ :
    irreducibleComponents ((Over.pullback f).obj H.X).left)
  let y := (genericPoints.ofComponent C).1
  have hy : y ∈ genericPoints ((Over.pullback f).obj H.X).left := (genericPoints.ofComponent C).2
  have hyy : y ⤳ y₀ := by
    have h1 : IsGenericPoint y (irreducibleComponent y₀) :=
      genericPoints.isGenericPoint_ofComponent C
    exact h1.specializes mem_irreducibleComponent
  have hfst : pullback.fst H.X.hom f y = u.left x := by
    have h1 : pullback.fst H.X.hom f y ⤳ u.left x := by
      rw [← hy₀]
      exact hyy.map (pullback.fst H.X.hom f).continuous
    have h2 : IsIrreducible (closure {pullback.fst H.X.hom f y}) := isIrreducible_singleton.closure
    have h3 : closure {u.left x} ⊆ closure {pullback.fst H.X.hom f y} :=
      specializes_iff_closure_subset.mp h1
    exact (h1.antisymm (specializes_iff_closure_subset.mpr (hx.2 h2 h3))).eq
  obtain ⟨z, -, hz⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hsq x y hfst.symm
  have hv : UniversallyOpen v.left :=
    universallyOpen_of_mem_genericPoints_of_isAlgClosed v (x := z) (hz ▸ hy)
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hsq.flip
    (fpqc_pullback_fst_algebraMap K H.X) hv

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
/-- The image of the neutral component by a homomorphism is contained in the neutral component. -/
lemma image_neutralComponent_subset :
    u.left '' connectedComponent (identityPoint k G) ⊆ connectedComponent (identityPoint k H) := by
  refine (isPreconnected_connectedComponent.image _
    u.left.continuous.continuousOn).subset_connectedComponent
      ⟨identityPoint k G, mem_connectedComponent, ?_⟩
  change u.left (pt η[G.X]) = pt η[H.X]
  rw [← pt_comp, IsMonHom.one_hom]

/-- VI_B 1.3.2, over a field (SGA: over an artinian local ring). Let `u : G ⟶ H` be a homomorphism
of group schemes locally of finite type. The following conditions are equivalent:

* (i) `u` is universally open;
* (ii) `u` is open;
* (iii) `u` is open at a point: it sends the neighbourhoods of `x` to neighbourhoods of `u(x)`;
* (iv) `u(G⁰)` is dense in `H⁰`;
* (iv') `u(G⁰) = H⁰`;
* (v) the image of `u` contains a generic point of `H`. (SGA: for one connected component `C` of `G`,
  contained in the connected component `D` of `H`, the morphism `C ⟶ D` is dominant. This means that
  the image of the generic point of `C` is the generic point of `D`.) -/
theorem universallyOpen_tfae : [UniversallyOpen u.left, IsOpenMap u.left,
    ∃ x : G.X.left, 𝓝 (u.left x) ≤ Filter.map u.left (𝓝 x),
    connectedComponent (identityPoint k H) ⊆
      closure (u.left '' connectedComponent (identityPoint k G)),
    u.left '' connectedComponent (identityPoint k G) = connectedComponent (identityPoint k H),
    ∃ x : G.X.left, u.left x ∈ genericPoints H.X.left].TFAE := by
  have hgen : ∀ h : H.X.left, ∃ w : H.X.left, w ∈ genericPoints H.X.left ∧
      ∀ U : Set H.X.left, IsOpen U → (U ∩ connectedComponent h).Nonempty → w ∈ U := by
    intro h
    let C := (⟨irreducibleComponent h, irreducibleComponent_mem_irreducibleComponents h⟩ :
      irreducibleComponents H.X.left)
    have h1 : connectedComponent h = irreducibleComponent h := by
      refine eq_irreducibleComponent
        (ExposeVIA.isIrreducible_connectedComponent H h).2 ?_
      exact isIrreducible_irreducibleComponent.isConnected.isPreconnected.subset_connectedComponent
        mem_irreducibleComponent
    refine ⟨(genericPoints.ofComponent C).1, (genericPoints.ofComponent C).2, fun U hU hne ↦ ?_⟩
    have h2 : IsGenericPoint (genericPoints.ofComponent C).1 (irreducibleComponent h) :=
      genericPoints.isGenericPoint_ofComponent C
    rw [h1] at hne
    obtain ⟨y, hyU, hy⟩ := hne
    exact (h2.specializes hy).mem_open hU hyU
  tfae_have 1 → 2 := fun _ ↦ u.left.isOpenMap
  tfae_have 2 → 3 := fun h ↦ ⟨pt η[G.X], h.nhds_le _⟩
  tfae_have 3 → 6 := by
    rintro ⟨x, hx⟩
    obtain ⟨w, hw, hU⟩ := hgen (u.left x)
    have h1 : u.left '' Set.univ ∈ 𝓝 (u.left x) :=
      hx (Filter.image_mem_map Filter.univ_mem)
    obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp h1
    obtain ⟨y, -, hy⟩ := hV (hU V hVo ⟨_, hxV, mem_connectedComponent⟩)
    exact ⟨y, hy ▸ hw⟩
  tfae_have 6 → 1 := fun ⟨_, hx⟩ ↦ universallyOpen_of_mem_genericPoints u hx
  tfae_have 2 → 4 := by
    intro h y hy
    have hirr := ExposeVIA.isIrreducible_connectedComponent H (identityPoint k H)
    have ho : IsOpen (u.left '' connectedComponent (identityPoint k G)) :=
      h _ (ExposeVIA.isOpen_connectedComponent G.X _)
    obtain ⟨z, hz⟩ : (u.left '' connectedComponent (identityPoint k G)).Nonempty :=
      ⟨_, identityPoint k G, mem_connectedComponent, rfl⟩
    have h1 := subset_closure_inter_of_isPreirreducible_of_isOpen hirr.2 ho
      ⟨z, image_neutralComponent_subset u hz, hz⟩
    exact closure_mono Set.inter_subset_right (h1 hy)
  tfae_have 4 → 5 := by
    intro h
    refine subset_antisymm (image_neutralComponent_subset u) (h.trans ?_)
    let j : (ExposeVIA.neutralComponent G).carrier.X ⟶ G.X :=
      (ExposeVIA.neutralComponent G).ι.hom.hom
    have hj : IsMonHom j := inferInstanceAs (IsMonHom (ExposeVIA.neutralComponent G).ι.hom.hom)
    have hjo : IsOpenImmersion j.left := ExposeVIA.isOpenImmersion_neutralComponent G
    have hlft : LocallyOfFiniteType (ExposeVIA.neutralComponent G).carrier.X.hom := by
      rw [← Over.w j]
      infer_instance
    have hcomp : CompactSpace (ExposeVIA.neutralComponent G).carrier.X.left :=
      ExposeVIA.compactSpace_neutralComponent G
    have hsep : H.X.left.IsSeparated := ExposeVIA.isSeparated H
    have hqc : QuasiCompact (j ≫ u).left := inferInstance
    have hcl := isClosed_range (j ≫ u)
    have hr : Set.range (j ≫ u).left = u.left '' connectedComponent (identityPoint k G) := by
      rw [← ExposeVIA.range_neutralComponent, ← Set.range_comp]
      rfl
    rw [← hr, hcl.closure_eq]
  tfae_have 5 → 6 := by
    intro h
    obtain ⟨w, hw, hU⟩ := hgen (identityPoint k H)
    have h1 : w ∈ connectedComponent (identityPoint k H) :=
      hU _ (ExposeVIA.isOpen_connectedComponent H.X _) ⟨_, mem_connectedComponent,
        mem_connectedComponent⟩
    rw [← h] at h1
    obtain ⟨x, -, rfl⟩ := h1
    exact ⟨x, hw⟩
  tfae_finish

end Field

end SGA.SGA3.ExposeVIB
