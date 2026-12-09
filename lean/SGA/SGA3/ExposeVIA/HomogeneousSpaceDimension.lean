/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.HomogeneousSpaces
import SGA.SGA3.ExposeVIA.DimensionFormula

/-!
# SGA 3, Exposé VI_A, 2.5.4: the dimension of a homogeneous space

Let `G` be a group scheme locally of finite type over a field, acting on a scheme `X` locally of
finite type, such that `G × X ⟶ X × X`, `(g, x) ↦ (g x, x)`, is surjective. Let `x` be a rational
point of `X` over an algebraic closure and `F` its stabilizer (the fibre of `g ↦ g x` over `x`,
given as a pullback `IsPullback i (toUnit F) (orbitMap G x) x`).

* `topologicalKrullDim_connectedComponent_add_of_field`: **2.5.4 (ii)**, every connected component
  `C` of `X` has `dim C + dim F = dim G`. In particular the components all have the same dimension
  (the last claim of 2.5.4 (i)).
* Over an algebraically closed field: `topologicalKrullDim_orbit_add` (`dim G⁰x + dim F = dim G`),
  `topologicalKrullDim_connectedComponent_eq_orbit` (every component is a translate of `G⁰x`),
  `topologicalKrullDim_connectedComponent_add`.

The proof is that of 2.5.2 (b) (`DimensionFormula`), with `g ↦ g x` in place of `u` and `F` in
place of the kernel. `X` need not be quasi-separated, so the generic dimension formula is applied to
an affine open of `G⁰` mapped into an affine open of `X`. Over any field: a component `C` of `X` is
open and closed, its preimage over `k̄` has the dimension of `C` and is a union of components of
`X_{k̄}`.

* `topologicalKrullDim_connectedComponent_add_of_isArtinianRing`: as SGA states it, over an
  artinian local ring `A`, with `x` a rational point of `X ⊗_A k̄`: the closed fibre is
  homeomorphic to the whole (2.5.1).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIA

variable {K : Type u} [Field K] [IsAlgClosed K] {G X : Over (Spec (.of K))} [GrpObj G]
  [ModObj G X] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom]

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] in
/-- The stabilizer of `x`, as a set, is the preimage of `x` under `g ↦ g x`. -/
lemma range_stabilizer_left {F : Over (Spec (.of K))} {i : F ⟶ G} (x : 𝟙_ _ ⟶ X)
    (hF : IsPullback i (toUnit F) (orbitMap G x) x) :
    Set.range i.left = (orbitMap G x).left ⁻¹' {pt x} := by
  have h : IsPullback i.left (toUnit F).left (orbitMap G x).left x.left := hF.map (Over.forget _)
  have : Subsingleton (𝟙_ (Over (Spec (.of K)))).left :=
    inferInstanceAs (Subsingleton (Spec (.of K)))
  have h1 : Set.range i.left = Set.range (pullback.fst (orbitMap G x).left x.left) := by
    rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (h.isoPullback.hom).homeomorph.surjective.range_comp _
  rw [h1, Scheme.Pullback.range_fst]
  congr 1
  ext y
  refine ⟨?_, fun hy ↦ ⟨_, hy.symm⟩⟩
  rintro ⟨p, rfl⟩
  exact congrArg _ (Subsingleton.elim _ _)

variable [Surjective (ModObj.leftSMul G X).left]

/-- **VI_A 2.5.4 (ii)** for the component of `x`, over an algebraically closed field: with `F` the
stabilizer of a rational point `x`, `dim G⁰x + dim F = dim G`. -/
theorem topologicalKrullDim_orbit_add (x : 𝟙_ _ ⟶ X) {F : Over (Spec (.of K))} [GrpObj F]
    {i : F ⟶ G} (hF : IsPullback i (toUnit F) (orbitMap G x) x) :
    topologicalKrullDim (orbit G x) + topologicalKrullDim F.left = topologicalKrullDim G.left := by
  set f := (orbitMap G x).left with hfdef
  let G₀ := (neutralComponent (Grp.mk G)).carrier
  let j := (neutralComponent (Grp.mk G)).ι
  set jl := j.hom.hom.left
  have hιo : IsOpenImmersion jl := isOpenImmersion_neutralComponent (Grp.mk G)
  have : LocallyOfFiniteType G₀.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  have : IrreducibleSpace G₀.X.left := irreducibleSpace_neutralComponent (Grp.mk G)
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ X.hom) := by rw [hfdef, Over.w]; infer_instance
    exact locallyOfFiniteType_of_comp f X.hom
  set f₀ := jl ≫ f
  set eG := pt (η[G] : 𝟙_ _ ⟶ G)
  have hfe : f eG = pt x := by
    change (orbitMap G x).left (pt η[G]) = pt x
    rw [← pt_comp, comp_orbitMap, toUnit_unit, Category.id_comp]
    have : (η[G] : 𝟙_ _ ⟶ G) = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
    rw [this, one_smul]
  -- the orbit
  have horbit : Set.range f₀ = orbit G x := by
    change _ = f '' connectedComponent (identityPoint K (Grp.mk G))
    rw [← range_neutralComponent (Grp.mk G), ← Set.range_comp]
    rfl
  have hclosed : IsClosed (orbit G x) := isClosed_orbit G x
  set e₀ := identityPoint K G₀
  have he₀ : jl e₀ = eG := by
    change j.hom.hom.left (pt η[G₀.X]) = pt η[G]
    rw [← pt_comp, IsMonHom.one_hom]
  -- an affine open `U` of `X` around `x`, and an affine open `W'` of `G⁰` mapped into `U`
  obtain ⟨_, ⟨U0, hU, rfl⟩, hxU, -⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (pt x)) isOpen_univ
  let U : X.left.Opens := U0
  have : IsAffine U.toScheme := hU
  obtain ⟨_, ⟨W0, hW', rfl⟩, he₀W', hW'U⟩ :=
    G₀.X.left.isBasis_affineOpens.exists_subset_of_mem_open
      (show e₀ ∈ f₀ ⁻¹ᵁ U by
        change f (jl e₀) ∈ U
        rw [he₀, hfe]
        exact hxU) (f₀ ⁻¹ᵁ U).2
  let W' : G₀.X.left.Opens := W0
  have : IsAffine W'.toScheme := hW'
  have hW'irr : IsIrreducible (W' : Set G₀.X.left) :=
    ⟨⟨e₀, he₀W'⟩, (IrreducibleSpace.isIrreducible_univ _).2.open_subset W'.2 (Set.subset_univ _)⟩
  have : IrreducibleSpace W'.toScheme := Subtype.irreducibleSpace hW'irr
  have hr₀ : Set.range (W'.ι ≫ f₀) ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hW'U z.2
  let g₀ : W'.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (W'.ι ≫ f₀) hr₀
  have hg₀ : g₀ ≫ U.ι = W'.ι ≫ f₀ := IsOpenImmersion.lift_fac _ _ _
  have : LocallyOfFiniteType g₀ := by
    have : LocallyOfFiniteType (g₀ ≫ U.ι) := by rw [hg₀]; infer_instance
    exact locallyOfFiniteType_of_comp g₀ U.ι
  have : IsLocallyNoetherian W'.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (W'.ι ≫ G₀.X.hom)
  have : LocallyOfFiniteType g₀.toImage := by
    have : LocallyOfFiniteType (g₀.toImage ≫ g₀.imageι) := by
      rw [g₀.toImage_imageι]
      infer_instance
    exact locallyOfFiniteType_of_comp g₀.toImage g₀.imageι
  have : IsLocallyNoetherian g₀.image :=
    LocallyOfFiniteType.isLocallyNoetherian (g₀.imageι ≫ U.ι ≫ X.hom)
  have : IrreducibleSpace g₀.image := by
    have h1 : IsIrreducible (Set.range g₀.toImage) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ g₀.toImage.continuous.continuousOn
    have h2 := h1.closure
    rw [g₀.toImage.denseRange.closure_range] at h2
    exact (irreducibleSpace_def _).mpr h2
  obtain ⟨O, hO, hOne, hform⟩ :=
    exists_isOpen_nonempty_topologicalKrullDimAt_eq_add_fiber_of_irreducibleSpace g₀.toImage
  obtain ⟨w, hw⟩ := exists_pt_mem (G := G₀.X) (W'.ι.isOpenMap _ hO) (hOne.image _)
  obtain ⟨w', hw'O, hw'⟩ := hw
  have h := hform _ hw'O
  rw [← W'.ι.isOpenEmbedding.topologicalKrullDimAt_eq, hw',
    ← hιo.base_open.topologicalKrullDimAt_eq,
    topologicalKrullDimAt_eq (Grp.mk G)] at h
  rw [h]
  have hqc : QuasiCompact g₀ := inferInstance
  have hR : Set.range g₀.imageι = U.ι ⁻¹' orbit G x := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker,
      U.ι.isEmbedding.isInducing.closure_eq_preimage_closure_image]
    congr 1
    have h1 : U.ι '' Set.range g₀ = f₀ '' W' := by
      ext p
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨W'.ι z, z.2, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← hg₀, Scheme.Hom.comp_apply]
      · rintro ⟨z, hz, rfl⟩
        refine ⟨g₀ ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, ?_⟩
        rw [← Scheme.Hom.comp_apply, hg₀]
        rfl
    rw [h1]
    refine subset_antisymm (closure_minimal ?_ hclosed) ?_
    · rintro _ ⟨z, -, rfl⟩
      rw [← horbit]
      exact ⟨z, rfl⟩
    · rw [← horbit, ← Set.image_univ, ← (W'.2.dense ⟨e₀, he₀W'⟩).closure_eq]
      exact image_closure_subset_closure_image f₀.continuous
  -- the orbit as a reduced closed subscheme
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨orbit G x, hclosed⟩
  have hI : Set.range I.subschemeι = orbit G x := by
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  let hO' : I.subscheme ≃ₜ orbit G x :=
    I.subschemeι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hI)
  have : IrreducibleSpace I.subscheme := by
    have := Subtype.irreducibleSpace (isIrreducible_orbit (G := G) x)
    refine (irreducibleSpace_def _).mpr ?_
    change IsIrreducible (Set.univ : Set I.subscheme)
    rw [← Set.image_univ_of_surjective hO'.symm.surjective]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ hO'.symm.continuous.continuousOn
  have hdimO (q : orbit G x) : topologicalKrullDimAt (orbit G x) q =
      topologicalKrullDim (orbit G x) := by
    rw [← hO'.apply_symm_apply q, ← topologicalKrullDimAt_eq_of_homeomorph hO',
      ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible K I.subscheme
        (I.subschemeι ≫ X.hom)]
    exact IsHomeomorph.topologicalKrullDim_eq _ hO'.isHomeomorph
  congr 1 <;> symm
  · have hgw : g₀.imageι (g₀.toImage w') ∈ U.ι ⁻¹' orbit G x := by
      rw [← hR]
      exact ⟨_, rfl⟩
    rw [topologicalKrullDimAt_eq_of_homeomorph
      (g₀.imageι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hR)) (g₀.toImage w')]
    change topologicalKrullDimAt (U.ι ⁻¹' orbit G x)
      (⟨g₀.imageι (g₀.toImage w'), hgw⟩ : U.ι ⁻¹' orbit G x) = _
    rw [← (U.ι.isOpenEmbedding.restrictPreimage (orbit G x)).topologicalKrullDimAt_eq]
    exact hdimO _
  · let gs : 𝟙_ (Over (Spec (.of K))) ⟶ G := w ≫ j.hom.hom
    set y := pt gs
    have hy' : (W'.ι ≫ jl) w' = y := by
      rw [Scheme.Hom.comp_apply, hw']
      rfl
    let B := f ⁻¹' {f y}
    have key (c : W'.toScheme) : U.ι (g₀.imageι (g₀.toImage c)) = f ((W'.ι ≫ jl) c) := by
      calc U.ι (g₀.imageι (g₀.toImage c)) = U.ι (g₀ c) := by
            rw [← Scheme.Hom.comp_apply g₀.toImage g₀.imageι, g₀.toImage_imageι]
        _ = (W'.ι ≫ f₀) c := by rw [← Scheme.Hom.comp_apply g₀ U.ι, hg₀]
        _ = f ((W'.ι ≫ jl) c) := rfl
    have hinj (a b : W'.toScheme) :
        g₀.toImage a = g₀.toImage b ↔ f ((W'.ι ≫ jl) a) = f ((W'.ι ≫ jl) b) := by
      constructor
      · intro hab
        rw [← key, ← key, hab]
      · intro hab
        apply g₀.imageι.isEmbedding.injective
        apply U.ι.isEmbedding.injective
        rw [key, key, hab]
    have hA : g₀.toImage ⁻¹' {g₀.toImage w'} = (W'.ι ≫ jl) ⁻¹' B := by
      ext z
      simp only [B, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hinj, hy']
    have hw'B : w' ∈ (W'.ι ≫ jl) ⁻¹' B := show f ((W'.ι ≫ jl) w') = f y by rw [hy']
    have e1 : topologicalKrullDimAt (g₀.toImage.fiber (g₀.toImage w')) (g₀.toImage.asFiber w') =
        topologicalKrullDimAt ((W'.ι ≫ jl) ⁻¹' B) ⟨w', hw'B⟩ := by
      rw [topologicalKrullDimAt_eq_of_homeomorph
        ((g₀.toImage.fiberHomeo _).trans (Homeomorph.setCongr hA))]
      congr 1
      exact Subtype.ext (g₀.toImage.fiberι_asFiber w')
    have e2 : topologicalKrullDimAt ((W'.ι ≫ jl) ⁻¹' B) ⟨w', hw'B⟩ =
        topologicalKrullDimAt B ⟨y, rfl⟩ := by
      rw [← ((W'.ι ≫ jl).isOpenEmbedding.restrictPreimage B).topologicalKrullDimAt_eq]
      congr 1
      exact Subtype.ext hy'
    -- the translation by `gs`
    let τ := (leftTranslation gs).hom.left
    let τ' := (translation X gs).hom.left
    have : IsIso τ := (Over.forget _).map_isIso (leftTranslation gs).hom
    have : IsIso τ' := (Over.forget _).map_isIso (translation X gs).hom
    have hτ (z : G.left) : f (τ z) = τ' (f z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      exact congrArg (fun φ : G ⟶ X ↦ φ.left z) (leftTranslation_orbitMap x gs)
    have hτe : τ eG = y := by
      change (leftTranslation gs).hom.left (pt η[G]) = pt gs
      rw [← pt_comp, comp_leftTranslation_hom]
      have : (η[G] : 𝟙_ _ ⟶ G) = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
      rw [this, _root_.mul_one]
    have hiff (z : G.left) : z ∈ f ⁻¹' {pt x} ↔ τ z ∈ B := by
      simp only [B, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hτ, ← hτe, hτ, hfe]
      exact τ'.homeomorph.injective.eq_iff.symm
    have e3 : topologicalKrullDimAt B ⟨y, rfl⟩ =
        topologicalKrullDimAt (f ⁻¹' {pt x}) ⟨eG, hfe⟩ := by
      rw [topologicalKrullDimAt_eq_of_homeomorph (τ.homeomorph.subtype hiff) ⟨eG, hfe⟩]
      congr 1
      exact Subtype.ext hτe.symm
    -- the stabilizer
    have hiN : Set.range i.left = f ⁻¹' {pt x} := range_stabilizer_left x hF
    have hpb : IsPullback i.left (toUnit F).left f x.left := hF.map (Over.forget _)
    have : Subsingleton (𝟙_ (Over (Spec (.of K)))).left :=
      inferInstanceAs (Subsingleton (Spec (.of K)))
    have : IsClosedImmersion x.left := isClosedImmersion_of_comp_eq_id X.hom _ (Over.w x)
    have : IsClosedImmersion i.left :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb.flip inferInstance
    have : LocallyOfFiniteType F.hom := by
      rw [← Over.w i]
      infer_instance
    obtain ⟨x0, hx0⟩ : eG ∈ Set.range i.left := by
      rw [hiN]
      exact hfe
    let Φ4 : F.left ≃ₜ f ⁻¹' {pt x} :=
      i.left.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hiN)
    have e4 : topologicalKrullDimAt (f ⁻¹' {pt x}) ⟨eG, hfe⟩ = topologicalKrullDimAt F.left x0 := by
      rw [topologicalKrullDimAt_eq_of_homeomorph Φ4 x0]
      congr 1
      exact Subtype.ext hx0.symm
    rw [e1, e2, e3, e4]
    exact topologicalKrullDimAt_eq (Grp.mk F) x0

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom]
  [Surjective (ModObj.leftSMul G X).left] in
lemma image_connectedComponent' {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (a : A) : e '' connectedComponent a = connectedComponent (e a) := by
  rw [← connectedComponentIn_univ, ← connectedComponentIn_univ,
    e.image_connectedComponentIn (Set.mem_univ a), Set.image_univ_of_surjective e.surjective]

/-- VI_A 2.5.4 (i) over an algebraically closed field: every connected component of `X` is a
translate of `G⁰x` by a rational point of `G`, so all have the same dimension. -/
theorem topologicalKrullDim_connectedComponent_eq_orbit (x : 𝟙_ _ ⟶ X) (p : X.left) :
    topologicalKrullDim (connectedComponent p) = topologicalKrullDim (orbit G x) := by
  have := surjective_orbitMap (G := G) x
  set f := (orbitMap G x).left
  obtain ⟨c, rfl⟩ := f.surjective p
  obtain ⟨gs, hgs⟩ := exists_pt_mem (G := G) (isOpen_connectedComponent G c)
    ⟨c, mem_connectedComponent⟩
  let τ := (leftTranslation gs).hom.left
  let τ' := (translation X gs).hom.left
  have : IsIso τ := (Over.forget _).map_isIso (leftTranslation gs).hom
  have : IsIso τ' := (Over.forget _).map_isIso (translation X gs).hom
  have hτ (z : G.left) : f (τ z) = τ' (f z) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact congrArg (fun φ : G ⟶ X ↦ φ.left z) (leftTranslation_orbitMap x gs)
  have hτe : τ (identityPoint K (Grp.mk G)) = pt gs := by
    change (leftTranslation gs).hom.left (pt η[G]) = pt gs
    rw [← pt_comp, comp_leftTranslation_hom]
    have : (η[G] : 𝟙_ _ ⟶ G) = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
    rw [this, _root_.mul_one]
  have hτn : τ.homeomorph '' neutralSet G = connectedComponent (pt gs) := by
    rw [neutralSet, image_connectedComponent']
    exact congrArg connectedComponent hτe
  have hc : c ∈ τ.homeomorph '' neutralSet G := by
    rw [hτn, ← connectedComponent_eq hgs]
    exact mem_connectedComponent
  obtain ⟨h, hh, rfl⟩ := hc
  have hfh : f h ∈ orbit G x := ⟨h, hh, rfl⟩
  have h1 : connectedComponent (f (τ.homeomorph h)) =
      τ'.homeomorph '' connectedComponent (f h) := by
    rw [image_connectedComponent']
    exact congrArg connectedComponent (hτ h)
  rw [h1, orbit_eq_connectedComponent G hfh]
  exact (IsHomeomorph.topologicalKrullDim_eq _
    (τ'.homeomorph.image (connectedComponent (f h))).isHomeomorph).symm

/-- **VI_A 2.5.4 (ii)** over an algebraically closed field: with `F` the stabilizer of a rational
point `x`, every connected component `C` of `X` has `dim C + dim F = dim G`. -/
theorem topologicalKrullDim_connectedComponent_add (x : 𝟙_ _ ⟶ X) {F : Over (Spec (.of K))}
    [GrpObj F] {i : F ⟶ G} (hF : IsPullback i (toUnit F) (orbitMap G x) x) (p : X.left) :
    topologicalKrullDim (connectedComponent p) + topologicalKrullDim F.left =
      topologicalKrullDim G.left := by
  rw [topologicalKrullDim_connectedComponent_eq_orbit (G := G) x p,
    topologicalKrullDim_orbit_add x hF]

end SGA.SGA3.ExposeVIA

namespace SGA.SGA3.ExposeVIA

/-- The morphism `Spec k̄ ⟶ Spec k` for an algebraic closure `k̄` of `k`. -/
noncomputable abbrev specAlgClosure (k : Type u) [Field k] :
    Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

variable {k : Type u} [Field k] {G X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] [Surjective (ModObj.leftSMul G X).left]

attribute [local instance] modObjPullback

/-- **VI_A 2.5.4 (ii)** over a field `k`: let `x` be a rational point of `X_{k̄}` and `F` its
stabilizer in `G_{k̄}`. Every connected component `C` of `X` has `dim C + dim F = dim G`. In
particular the connected components of `X` all have the same dimension (2.5.4 (i)). -/
theorem topologicalKrullDim_connectedComponent_add_of_field
    (x : 𝟙_ (Over (Spec (.of (AlgebraicClosure k)))) ⟶ (Over.pullback (specAlgClosure k)).obj X)
    {F : Over (Spec (.of (AlgebraicClosure k)))} [GrpObj F]
    {i : F ⟶ (Over.pullback (specAlgClosure k)).obj G}
    (hF : IsPullback i (toUnit F) (orbitMap _ x) x) (p : X.left) :
    topologicalKrullDim (connectedComponent p) + topologicalKrullDim F.left =
      topologicalKrullDim G.left := by
  have : LocallyOfFiniteType ((Over.pullback (specAlgClosure k)).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom (specAlgClosure k)))
  have : LocallyOfFiniteType ((Over.pullback (specAlgClosure k)).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom (specAlgClosure k)))
  have hcomp (z : ((Over.pullback (specAlgClosure k)).obj X).left) :=
    topologicalKrullDim_connectedComponent_eq_orbit (G := (Over.pullback (specAlgClosure k)).obj G)
      x z
  have hadd : topologicalKrullDim (orbit ((Over.pullback (specAlgClosure k)).obj G) x) +
      topologicalKrullDim F.left =
        topologicalKrullDim ((Over.pullback (specAlgClosure k)).obj G).left :=
    topologicalKrullDim_orbit_add x hF
  have hG : topologicalKrullDim ((Over.pullback (specAlgClosure k)).obj G).left =
      topologicalKrullDim G.left :=
    topologicalKrullDim_eq_of_isPullback_field (IsPullback.of_hasPullback G.hom (specAlgClosure k))
  set q := pullback.fst X.hom (specAlgClosure k)
  set C := connectedComponent p
  have hCclosed : IsClosed C := isClosed_connectedComponent
  have hCopen : IsOpen C := isOpen_connectedComponent X p
  have hq := topologicalKrullDim_preimage_pullback_fst X.hom (specAlgClosure k) hCclosed
  have : Surjective (specAlgClosure k) :=
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint (AlgebraicClosure k), Subsingleton.elim _ _⟩⟩
  obtain ⟨p', hp'⟩ := q.surjective p
  have hclopen : IsClopen (q ⁻¹' C) :=
    ⟨hCclosed.preimage q.continuous, hCopen.preimage q.continuous⟩
  have hsub : connectedComponent p' ⊆ q ⁻¹' C :=
    hclopen.connectedComponent_subset (by
      rw [Set.mem_preimage, hp']
      exact mem_connectedComponent)
  have hD : topologicalKrullDim (q ⁻¹' C) =
      topologicalKrullDim (orbit ((Over.pullback (specAlgClosure k)).obj G) x) := by
    refine le_antisymm ?_ ?_
    · refine topologicalKrullDim_le_of_forall_mem_irreducibleComponents fun W hW ↦ ?_
      obtain ⟨⟨z, hzC⟩, hzW⟩ := hW.1.nonempty
      have hpre : _root_.IsPreconnected (Subtype.val '' W) :=
        hW.1.isPreirreducible.isPreconnected.image _ continuous_subtype_val.continuousOn
      have hWz : Subtype.val '' W ⊆ connectedComponent z :=
        hpre.subset_connectedComponent ⟨_, hzW, rfl⟩
      rw [← hcomp z]
      let φ : W → connectedComponent z := fun w ↦ ⟨w.1.1, hWz ⟨w.1, w.2, rfl⟩⟩
      have hφ : Topology.IsInducing φ :=
        (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal).codRestrict _
      exact hφ.topologicalKrullDim_le
    · rw [← hcomp p']
      exact topologicalKrullDim_le_of_subset hsub
  rw [← hq, hD, hadd, hG]

end SGA.SGA3.ExposeVIA

namespace SGA.SGA3.ExposeVIA

open SGA.SGA3.ExposeVIB

variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsLocalRing A]
  {G X : Over (Spec (.of A))} [GrpObj G] [ModObj G X] [LocallyOfFiniteType G.hom]
  [LocallyOfFiniteType X.hom] [Surjective (ModObj.leftSMul G X).left]

attribute [local instance] modObjPullback

/-- **VI_A 2.5.4 (ii)**, as SGA states it: over an artinian local ring `A` with residue field `k`,
let `x` be a rational point of `X ⊗_A k̄` (written `(X ⊗_A k) ⊗_k k̄`) and `F` its stabilizer in
`G ⊗_A k̄`. Every connected component `C` of `X` has `dim C + dim F = dim G`. -/
theorem topologicalKrullDim_connectedComponent_add_of_isArtinianRing
    (x : 𝟙_ (Over (Spec (.of (AlgebraicClosure
      ((Spec (.of A)).residueField (IsLocalRing.closedPoint A)))))) ⟶
      (Over.pullback (specAlgClosure _)).obj (fibre X (IsLocalRing.closedPoint A)))
    {F : Over (Spec (.of (AlgebraicClosure
      ((Spec (.of A)).residueField (IsLocalRing.closedPoint A)))))} [GrpObj F]
    {i : F ⟶ (Over.pullback (specAlgClosure _)).obj (fibre G (IsLocalRing.closedPoint A))}
    (hF : IsPullback i (toUnit F) (orbitMap _ x) x) (p : X.left) :
    topologicalKrullDim (connectedComponent p) + topologicalKrullDim F.left =
      topologicalKrullDim G.left := by
  have := locallyOfFiniteType_fibre G (IsLocalRing.closedPoint A)
  have := locallyOfFiniteType_fibre X (IsLocalRing.closedPoint A)
  have hX := isHomeomorph_fiberι_of_isArtinianRing X.hom (IsLocalRing.closedPoint A)
  have hG : topologicalKrullDim (fibre G (IsLocalRing.closedPoint A)).left =
      topologicalKrullDim G.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (isHomeomorph_fiberι_of_isArtinianRing G.hom (IsLocalRing.closedPoint A))
  obtain ⟨p', rfl⟩ := hX.surjective p
  have key := topologicalKrullDim_connectedComponent_add_of_field x hF p'
  rw [hG] at key
  rw [← key]
  congr 1
  let e := hX.homeomorph
  change topologicalKrullDim (connectedComponent (e p')) = _
  rw [← image_connectedComponent']
  exact (IsHomeomorph.topologicalKrullDim_eq _ (e.image _).isHomeomorph).symm

end SGA.SGA3.ExposeVIA
