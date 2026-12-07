/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import SGA.Foundations.GroupScheme.FpqcQuotient
import SGA.Foundations.GroupScheme.ImageOverField
import SGA.Foundations.GroupScheme.LocalPropertyOverField
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Reduced

/-!
# Properties of a homomorphism and of its kernel

Let `u : G ⟶ H` be a homomorphism of group schemes over `S`, with kernel `N`. The base change of `u`
along itself is the projection `G × N ⟶ G`.

* `GroupScheme.prop_of_kernel`: if `u` is faithfully flat and quasi-compact, every property of
  `N ⟶ S` which is stable under base change and descends is a property of `u`.
* `GroupScheme.universallyClosed_of_kernel`: over an algebraically closed field, for `u`
  quasi-compact between group schemes locally of finite type, `u` is universally closed if `N` is. No
  flatness is needed.

## References

* SGA 3, Exposé VI_B, 1.4.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Topology

namespace AlgebraicGeometry.GroupScheme

section Base

variable {S : Scheme.{u}} {N G H : Over S} [GrpObj G] [GrpObj H] {u : G ⟶ H} [IsMonHom u]
  {i : N ⟶ G}

/-- If `N` is the kernel of `u`, the base change of `u` along itself is `G × N ⟶ G`. -/
lemma isPullback_kernel_left (hN : IsPullback i (toUnit N) u η[H]) :
    IsPullback (G ◁ i ≫ μ[G]).left (fst G N).left u.left u.left :=
  (GrpObj.isPullback_kernel_pair hN).map (Over.forget S)

omit [GrpObj G] [IsMonHom u] in
/-- The structure morphism of the kernel of `u` is a base change of `u`. -/
lemma isPullback_kernel_hom (hN : IsPullback i (toUnit N) u η[H]) :
    IsPullback i.left N.hom u.left (η[H] : 𝟙_ (Over S) ⟶ H).left := by
  have h := hN.map (Over.forget S)
  have e : (toUnit N).left = N.hom := by
    have := Over.w (toUnit N)
    exact (Category.comp_id _).symm.trans this
  have h' : IsPullback i.left (toUnit N).left u.left (η[H] : 𝟙_ (Over S) ⟶ H).left := h
  rwa [e] at h'

omit [GrpObj G] [IsMonHom u] in
/-- The kernel has the properties of `u` which are stable under base change. -/
lemma kernel_of_prop (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (hN : IsPullback i (toUnit N) u η[H]) (hu : P u.left) : P N.hom :=
  MorphismProperty.of_isPullback (isPullback_kernel_hom hN) hu

omit [GrpObj G] in
/-- The projection `G × N ⟶ G` has the properties of `N ⟶ S` which are stable under base change. -/
lemma fst_left_of_prop (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (hN : P N.hom) : P (fst G N).left :=
  P.pullback_fst G.hom N.hom hN

/-- Let `u` be faithfully flat and quasi-compact. If its kernel `N ⟶ S` has a property which is
stable under base change and descends along faithfully flat quasi-compact morphisms, then so does
`u`. -/
theorem prop_of_kernel (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] [Surjective u.left] [Flat u.left]
    [QuasiCompact u.left] (hN : IsPullback i (toUnit N) u η[H]) (h : P N.hom) : P u.left :=
  MorphismProperty.of_isPullback_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}))
    (isPullback_kernel_left hN).flip ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    (fst_left_of_prop P h)

end Base

/-- Let `f : X ⟶ Y` be a morphism whose base change along itself is universally closed. Suppose that
`ρ : X' ⟶ X` is a surjective closed immersion, and that `ρ ≫ f` is the composition of a faithfully
flat quasi-compact morphism `r` and a closed immersion `i`. Then `f` is universally closed. -/
lemma universallyClosed_of_self_pullback {X' X I Y : Scheme.{u}} {ρ : X' ⟶ X} {f : X ⟶ Y}
    {r : X' ⟶ I} {i : I ⟶ Y} (hri : r ≫ i = ρ ≫ f) [IsClosedImmersion ρ] [Surjective ρ]
    [IsClosedImmersion i] [Surjective r] [Flat r] [QuasiCompact r]
    (h : UniversallyClosed (pullback.snd f f)) : UniversallyClosed f := by
  -- the base change of `ρ ≫ f` along itself
  have h1 : UniversallyClosed (pullback.snd (ρ ≫ f) (ρ ≫ f)) := by
    have h2 : UniversallyClosed (pullback.snd f (ρ ≫ f)) := by
      have h4 : UniversallyClosed (pullback.snd (pullback.snd f f) ρ) :=
        MorphismProperty.pullback_snd _ _ h
      rw [← pullbackLeftPullbackSndIso_inv_snd_snd]
      infer_instance
    rw [← pullbackRightPullbackFstIso_inv_snd_snd]
    infer_instance
  have h7 : IsPullback (𝟙 X') r (ρ ≫ f) i := by
    refine IsPullback.of_isLimit' ⟨by rw [Category.id_comp, hri]⟩ (PullbackCone.IsLimit.mk _
      (fun s ↦ s.fst) (fun s ↦ Category.comp_id _) (fun s ↦ ?_) (fun s m h₁ _ ↦ ?_))
    · rw [← cancel_mono i, Category.assoc, hri, s.condition]
    · rw [← h₁, Category.comp_id]
  have h8 := (IsPullback.of_hasPullback r r).paste_horiz h7
  rw [hri] at h8
  have h9 : UniversallyClosed (pullback.snd r r) := by
    rw [← h8.isoPullback_hom_snd]
    infer_instance
  have h10 : UniversallyClosed r :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback r r).flip ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h9
  have h11 : UniversallyClosed (ρ ≫ f) := by
    rw [← hri]
    infer_instance
  exact UniversallyClosed.of_comp_surjective ρ f

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {G H : Over (Spec (.of K))} [GrpObj G] [GrpObj H]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u]

omit [IsAlgClosed K] [GrpObj G] [GrpObj H] [IsMonHom u] in
/-- Let `u` be a quasi-compact morphism of schemes locally of finite type over a field, whose base
change along itself is universally closed. If the source is not empty, `u` is universally closed
over an open subset which meets the closure of the image. -/
lemma exists_universallyClosed_morphismRestrict [Nonempty G.left] [QuasiCompact u.left]
    (h : UniversallyClosed (pullback.snd u.left u.left)) :
    ∃ V : H.left.Opens, UniversallyClosed (u.left ∣_ V) ∧
      ((V : Set H.left) ∩ closedImage u).Nonempty := by
  -- the reduced subscheme of `G`
  obtain ⟨Z, ρ, hZ, hρ, hρs⟩ : ∃ (Z : Scheme.{u}) (ρ : Z ⟶ G.left), IsReduced Z ∧
      IsClosedImmersion ρ ∧ Surjective ρ := by
    refine ⟨_, (Scheme.IdealSheafData.vanishingIdeal
      (⊤ : TopologicalSpace.Closeds G.left)).subschemeι,
      Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal ⊤, inferInstance, ⟨?_⟩⟩
    rw [← Set.range_eq_univ, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨I, r, i, hri, hicl, hdom, hqc, hI⟩ : ∃ (I : Scheme.{u}) (r : Z ⟶ I) (i : I ⟶ H.left),
      r ≫ i = ρ ≫ u.left ∧ IsClosedImmersion i ∧ IsDominant r ∧ QuasiCompact r ∧ IsReduced I :=
    ⟨_, (ρ ≫ u.left).toImage, (ρ ≫ u.left).imageι, (ρ ≫ u.left).toImage_imageι, inferInstance,
      inferInstance, inferInstance, Scheme.Hom.isReduced_image _⟩
  have hIlft : LocallyOfFiniteType (i ≫ H.hom) := inferInstance
  have hIn : IsLocallyNoetherian I := LocallyOfFiniteType.isLocallyNoetherian (i ≫ H.hom)
  have hrlft : LocallyOfFiniteType r := by
    have : LocallyOfFiniteType (r ≫ i ≫ H.hom) := by
      rw [reassoc_of% hri, Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp r (i ≫ H.hom)
  have hrlfp : LocallyOfFinitePresentation r := inferInstance
  have hZne : Nonempty Z := ⟨(ρ.surjective (Classical.arbitrary G.left)).choose⟩
  let x : I := r (Classical.arbitrary Z)
  let gp : I := (genericPoints.ofComponent
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩).1
  have hg : gp ∈ genericPoints I := (genericPoints.ofComponent
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩).2
  have hlc : IsLocallyConstructible (Set.range r) := by
    rw [← Set.image_univ]
    exact r.isLocallyConstructible_image IsConstructible.univ.isLocallyConstructible
  have hgr : gp ∈ Set.range r := by
    by_contra h
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp (r.denseRange gp) _
      (compl_mem_nhds_of_isLocallyConstructible_of_mem_genericPoints hlc hg h)
    exact hy hy'
  have hn1 := mem_nhds_of_isLocallyConstructible_of_mem_genericPoints hlc hg hgr
  -- the points where `r` is not flat
  let F : Set Z := {z | IsFlatAt r.toLRSHom.toShHom z}
  have hF : IsOpen F := isOpen_setOf_isFlatAt r
  have hlc' : IsLocallyConstructible (r '' Fᶜ) := by
    let J := Scheme.IdealSheafData.vanishingIdeal (⟨Fᶜ, hF.isClosed_compl⟩ :
      TopologicalSpace.Closeds Z)
    have h1 : Set.range J.subschemeι = Fᶜ := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have h2 : Set.range (J.subschemeι ≫ r) = r '' Fᶜ := by
      rw [← h1, ← Set.range_comp]
      rfl
    rw [← h2, ← Set.image_univ]
    exact (J.subschemeι ≫ r).isLocallyConstructible_image
      IsConstructible.univ.isLocallyConstructible
  have hn2 : (r '' Fᶜ)ᶜ ∈ 𝓝 gp := by
    refine compl_mem_nhds_of_isLocallyConstructible_of_mem_genericPoints hlc' hg ?_
    rintro ⟨z, hz, hzg⟩
    refine hz ?_
    have hf := isField_stalk_of_closure_mem_irreducibleComponents I (r z) (hzg ▸ hg)
    change (r.stalkMap z).hom.Flat
    algebraize [(r.stalkMap z).hom]
    let _ := hf.toField
    exact (inferInstance : Module.Flat (I.presheaf.stalk (r z)) (Z.presheaf.stalk z))
  obtain ⟨V₀, hV₀, hVo, hgV⟩ := mem_nhds_iff.mp (Filter.inter_mem hn1 hn2)
  obtain ⟨V', hV', rfl⟩ := i.isEmbedding.isOpen_iff.mp hVo
  let V : H.left.Opens := ⟨V', hV'⟩
  refine ⟨V, ?_, i gp, hgV, ?_⟩
  · have hflat : Flat (r ∣_ (i ⁻¹ᵁ V)) := Flat.of_stalkMap _ fun z ↦ by
      refine (isFlatAt_iff_of_isPullback (isPullback_morphismRestrict r (i ⁻¹ᵁ V)).flip z).mpr ?_
      by_contra hz
      exact (hV₀ z.2).2 ⟨_, hz, rfl⟩
    have hsurj : Surjective (r ∣_ (i ⁻¹ᵁ V)) := ⟨fun y ↦ by
      obtain ⟨z, hz⟩ := (hV₀ y.2).1
      refine ⟨⟨z, ?_⟩, ?_⟩
      · change r z ∈ i ⁻¹ᵁ V
        rw [hz]
        exact y.2
      · refine (i ⁻¹ᵁ V).ι.injective ?_
        rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
        exact hz⟩
    have hρV : Surjective (ρ ∣_ (u.left ⁻¹ᵁ V)) :=
      IsZariskiLocalAtTarget.restrict (P := @Surjective) hρs _
    have hVe : r ⁻¹ᵁ i ⁻¹ᵁ V = ρ ⁻¹ᵁ u.left ⁻¹ᵁ V := by
      change (r ≫ i) ⁻¹ᵁ V = (ρ ≫ u.left) ⁻¹ᵁ V
      rw [hri]
    refine universallyClosed_of_self_pullback (ρ := ρ ∣_ (u.left ⁻¹ᵁ V)) (f := u.left ∣_ V)
      (r := (Z.isoOfEq hVe).inv ≫ r ∣_ (i ⁻¹ᵁ V)) (i := i ∣_ V) ?_ ?_
    · rw [← cancel_mono V.ι, Category.assoc, Category.assoc, Category.assoc, morphismRestrict_ι,
        morphismRestrict_ι_assoc, Scheme.isoOfEq_inv_ι_assoc, hri, morphismRestrict_ι,
        morphismRestrict_ι_assoc]
    · have h1 : IsPullback (u.left ⁻¹ᵁ V).ι (u.left ∣_ V) u.left V.ι :=
        (isPullback_morphismRestrict u.left V).flip
      have h2 := (IsPullback.of_hasPullback (u.left ∣_ V) (u.left ∣_ V)).paste_horiz h1
      rw [morphismRestrict_ι] at h2
      have h3 : UniversallyClosed (pullback.snd u.left ((u.left ⁻¹ᵁ V).ι ≫ u.left)) := by
        have h4 : UniversallyClosed (pullback.snd (pullback.snd u.left u.left) (u.left ⁻¹ᵁ V).ι) :=
          MorphismProperty.pullback_snd _ _ h
        rw [← pullbackLeftPullbackSndIso_inv_snd_snd]
        infer_instance
      rw [← h2.isoPullback_hom_snd]
      infer_instance
  · refine map_mem_closure i.continuous (r.denseRange gp) ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨ρ y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hri, Scheme.Hom.comp_apply]

/-- Over an algebraically closed field, let `u` be a quasi-compact homomorphism of group schemes
locally of finite type, with kernel `N`. If `N` is universally closed, then `u` is universally
closed. -/
theorem universallyClosed_of_kernel_of_isAlgClosed [QuasiCompact u.left]
    {N : Over (Spec (.of K))} {i : N ⟶ G} (hN : IsPullback i (toUnit N) u η[H])
    (h : UniversallyClosed N.hom) : UniversallyClosed u.left := by
  have hself : UniversallyClosed (pullback.snd u.left u.left) := by
    rw [← (isPullback_kernel_left hN).isoPullback_inv_snd]
    have : UniversallyClosed (fst G N).left := fst_left_of_prop @UniversallyClosed h
    infer_instance
  let W : Set H.left := {h | ∃ (V : Scheme.{u}) (j : V ⟶ H.left), IsOpenImmersion j ∧
    h ∈ Set.range j ∧ UniversallyClosed (pullback.snd u.left j)}
  have hWopen : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    rintro h ⟨V, j, hj, hh, hf⟩
    exact ⟨Set.range j, fun y hy ↦ ⟨V, j, hj, hy, hf⟩, j.isOpenEmbedding.isOpen_range, hh⟩
  have hW : W = Set.univ := by
    refine eq_univ_of_invariant u hWopen ?_ ?_ ?_
    · rintro g h ⟨V, j, hj, ⟨y, hy⟩, hf⟩
      have hiso : IsIso (leftTranslation (g ≫ u)).hom.left :=
        (Over.forget _).map_isIso (leftTranslation (g ≫ u)).hom
      refine ⟨V, j ≫ (leftTranslation (g ≫ u)).hom.left, inferInstance, ⟨y, ?_⟩, ?_⟩
      · rw [Scheme.Hom.comp_apply, hy]
      · have h1 : IsPullback (leftTranslation g).hom.left u.left u.left
            (leftTranslation (g ≫ u)).hom.left := by
          have : IsPullback (leftTranslation g).hom u u (leftTranslation (g ≫ u)).hom :=
            IsPullback.of_horiz_isIso ⟨leftTranslation_hom_comp u g⟩
          exact this.map (Over.forget _)
        have h2 := (IsPullback.of_hasPullback u.left j).paste_horiz h1
        rw [← h2.isoPullback_inv_snd]
        infer_instance
    · intro h hh
      let V : H.left.Opens := ⟨(closedImage u)ᶜ, isClosed_closure.isOpen_compl⟩
      have hempty : IsEmpty ↥(pullback u.left V.ι) := by
        refine ⟨fun x ↦ ?_⟩
        have h1 : u.left (pullback.fst u.left V.ι x) = V.ι (pullback.snd u.left V.ι x) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
        have h2 : V.ι (pullback.snd u.left V.ι x) ∈ (closedImage u)ᶜ :=
          (pullback.snd u.left V.ι x).2
        rw [← h1] at h2
        exact h2 (mem_closedImage u _)
      exact ⟨V, V.ι, inferInstance, ⟨⟨h, hh⟩, rfl⟩, inferInstance⟩
    · have : Nonempty G.left := ⟨pt η[G]⟩
      obtain ⟨V, hV, y, hyV, hy⟩ := exists_universallyClosed_morphismRestrict u hself
      refine ⟨y, ⟨V, V.ι, inferInstance, ⟨⟨y, hyV⟩, rfl⟩, ?_⟩, hy⟩
      have h1 := (isPullback_morphismRestrict u.left V).flip
      rw [← h1.isoPullback_inv_snd]
      infer_instance
  have hall : ∀ h : H.left, h ∈ W := fun h ↦ hW ▸ Set.mem_univ h
  choose V j hj hmem hf using hall
  let 𝒰 : H.left.OpenCover :=
    Scheme.Cover.mkOfCovers H.left V j fun h ↦ ⟨h, (hmem h).choose, (hmem h).choose_spec⟩
  exact IsZariskiLocalAtTarget.of_openCover (P := @UniversallyClosed) (𝒰 := 𝒰) fun h ↦ hf h

end AlgClosed

section Field

variable {k : Type u} [Field k] {G H N : Over (Spec (.of k))} [GrpObj G] [GrpObj H]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u] {i : N ⟶ G}

/-- The kernel commutes with base change. -/
lemma isPullback_kernel_baseChange {S S' : Scheme.{u}} {N G H : Over S} [GrpObj H] {u : G ⟶ H}
    {i : N ⟶ G} (hN : IsPullback i (toUnit N) u η[H]) (f : S' ⟶ S) :
    IsPullback ((Over.pullback f).map i) (toUnit _) ((Over.pullback f).map u)
      η[(Over.pullback f).obj H] := by
  have h1 := hN.map (Over.pullback f)
  have h2 : η[(Over.pullback f).obj H] =
      Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map η[H] := rfl
  refine IsPullback.of_iso h1 (Iso.refl _) (Iso.refl _)
    (asIso (Functor.LaxMonoidal.ε (Over.pullback f))).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · exact toUnit_unique _ _
  · simp
  · rw [h2]
    simp

/-- Over a field, let `u` be a quasi-compact homomorphism of group schemes locally of finite type,
with kernel `N`. If `N` is universally closed, then `u` is universally closed. -/
theorem universallyClosed_of_kernel [QuasiCompact u.left]
    (hN : IsPullback i (toUnit N) u η[H]) (h : UniversallyClosed N.hom) :
    UniversallyClosed u.left := by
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
  have hv : UniversallyClosed v.left := by
    refine universallyClosed_of_kernel_of_isAlgClosed v (isPullback_kernel_baseChange hN f) ?_
    exact MorphismProperty.pullback_snd (P := @UniversallyClosed) N.hom f h
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hsq.flip
    (fpqc_pullback_fst_algebraMap K H) hv

end Field

end AlgebraicGeometry.GroupScheme
