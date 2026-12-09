/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.ConnectedComponents
import SGA.SGA3.ExposeVIA.NeutralComponent
import SGA.SGA3.ExposeVIA.ImageComponents
import SGA.SGA3.ExposeVIA.ArtinianNeutralComponent
import SGA.Foundations.GroupScheme.KernelOverField
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveIdeal
import SGA.Foundations.GroupScheme.ImageOverField
import SGA.Foundations.GroupScheme.HomomorphismsOverField
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.GenericDominantDimensionFormula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

/-!
# SGA 3, Exposé VI_A, 2.5.2 (a), (b): dimensions of the image and the kernel

Let `u : G ⟶ H` be a quasi-compact homomorphism of group schemes locally of finite type over a
field, with kernel `N` (given as a pullback of the unit section, `IsPullback i (toUnit N) u η`).

* `topologicalKrullDim_eq_add_of_isArtinianRing`: **2.5.2 (b)** as SGA states it, over an artinian
  local ring: each space is homeomorphic to its closed fibre, so this is the case of a field.
* `topologicalKrullDim_eq_add`: **2.5.2 (b)**, `dim G = dim u(G) + dim N`, over any field.
* `topologicalKrullDim_eq_add_of_isAlgClosed`: the same over an algebraically closed field. Stacks'
  generic dimension formula (0DS4) for `G⁰ ⟶ u(G⁰)` gives
  `dim_w G = dim_{u(w)} u(G⁰) + dim_w(fibre)` on a nonempty open set, which has a rational point
  `w`. The translation by `w` carries the fibre through `w` onto the kernel, and all local
  dimensions of groups are equal.
* `topologicalKrullDim_range_eq_neutralComponent`: `dim u(G) = dim u(G⁰)` over an algebraically
  closed field: an irreducible closed subset of `u(G)` is the closure of a point `u(x)`, and `x`
  lies in a translate of `G⁰` by a rational point.
* `topologicalKrullDim_eq_of_isPullback_field`: the dimension of a scheme locally of finite type
  over a field does not change under extension of the field (Stacks 05F8).
* `topologicalKrullDim_connectedComponentIn_range`: **2.5.2 (a)**, last claim: the connected
  components of `u(G)` (which are irreducible, `ImageComponents`) all have the dimension of `u(G)`.
  Over an algebraically closed field they are the translates of `u(G⁰)`. Over an artinian local
  ring: `topologicalKrullDim_connectedComponentIn_range_of_isArtinianRing`.

Dimensions are Krull dimensions of the underlying spaces (`topologicalKrullDim`); `u(G)` is a closed
subset of `H` (2.5.2 (a)).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIA

variable {K : Type u} [Field K] [IsAlgClosed K] {G H : Grp (Over (Spec (.of K)))}
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

omit [IsAlgClosed K] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
/-- The kernel of `u`, as a set, is the preimage of the unit point. -/
lemma range_kernel_left {N : Over (Spec (.of K))} {i : N ⟶ G.X} (u : G ⟶ H)
    (hN : IsPullback i (toUnit N) u.hom.hom η[H.X]) :
    Set.range i.left = u.hom.hom.left ⁻¹' {pt (η[H.X] : 𝟙_ _ ⟶ H.X)} := by
  have h : IsPullback i.left (toUnit N).left u.hom.hom.left (η[H.X] : 𝟙_ _ ⟶ H.X).left :=
    hN.map (Over.forget _)
  have : Subsingleton (𝟙_ (Over (Spec (.of K)))).left :=
    inferInstanceAs (Subsingleton (Spec (.of K)))
  have h1 : Set.range i.left =
      Set.range (pullback.fst u.hom.hom.left (η[H.X] : 𝟙_ _ ⟶ H.X).left) := by
    rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (h.isoPullback.hom).homeomorph.surjective.range_comp _
  rw [h1, Scheme.Pullback.range_fst]
  congr 1
  ext y
  refine ⟨?_, fun hy ↦ ⟨_, hy.symm⟩⟩
  rintro ⟨p, rfl⟩
  exact congrArg _ (Subsingleton.elim _ _)

omit [IsAlgClosed K] in
lemma quasiCompact_neutralComponent_ι :
    QuasiCompact (neutralComponent G).ι.hom.hom.left := by
  have : CompactSpace (neutralComponent G).carrier.X.left := compactSpace_neutralComponent G
  have : QuasiCompact (neutralComponent G).carrier.X.hom :=
    (quasiCompact_iff_compactSpace _).mpr inferInstance
  have : QuasiCompact ((neutralComponent G).ι.hom.hom.left ≫ G.X.hom) := by
    rw [Over.w]
    infer_instance
  have : IsSeparated G.X.hom := isSeparated_hom G.X
  exact QuasiCompact.of_comp _ G.X.hom

/-- Over an algebraically closed field, `u(G)` and `u(G⁰)` have the same dimension: an irreducible
closed subset of `u(G)` is the closure of a point `u(x)`, and `x` is in a translate `g G⁰` by a
rational point, so the subset lies in the translate `u(g) u(G⁰)`. -/
theorem topologicalKrullDim_range_eq_neutralComponent (u : G ⟶ H) [QuasiCompact u.hom.hom.left] :
    topologicalKrullDim (Set.range u.hom.hom.left) =
      topologicalKrullDim (Set.range ((neutralComponent G).ι.hom.hom.left ≫ u.hom.hom.left)) := by
  set f := u.hom.hom.left
  set jl := (neutralComponent G).ι.hom.hom.left
  have : QuasiCompact jl := quasiCompact_neutralComponent_ι
  have : LocallyOfFiniteType (neutralComponent G).carrier.X.hom := by
    have := isOpenImmersion_neutralComponent G
    rw [← Over.w (neutralComponent G).ι.hom.hom]
    infer_instance
  set Z₀ := Set.range (jl ≫ f)
  have hsub : Z₀ ⊆ Set.range f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨jl x, rfl⟩
  refine le_antisymm ?_ (topologicalKrullDim_le_of_subset hsub)
  have : QuasiCompact ((neutralComponent G).ι ≫ u).hom.hom.left :=
    inferInstanceAs (QuasiCompact (jl ≫ f))
  have hZ₀ : IsClosed Z₀ := GroupScheme.isClosed_range ((neutralComponent G).ι ≫ u).hom.hom
  have hZ : IsClosed (Set.range f) := GroupScheme.isClosed_range u.hom.hom
  refine topologicalKrullDim_le_of_forall_mem_irreducibleComponents fun W hW ↦ ?_
  let W' : Set H.X.left := Subtype.val '' W
  have hW'irr : IsIrreducible W' := hW.1.image _ continuous_subtype_val.continuousOn
  have hW'cl : IsClosed W' :=
    hZ.isClosedMap_subtype_val _ (isClosed_of_mem_irreducibleComponents W hW)
  obtain ⟨t, ht⟩ := QuasiSober.sober hW'irr hW'cl
  obtain ⟨z, -, hzt⟩ := ht.mem
  obtain ⟨x, hx⟩ := z.2
  obtain ⟨g, hg⟩ := exists_connectedComponent_eq G x
  obtain ⟨x₁, hx₁, hx₁x⟩ : x ∈ (leftTranslation g).hom.left '' connectedComponent
      (identityPoint K G) := hg ▸ mem_connectedComponent
  rw [← range_neutralComponent] at hx₁
  obtain ⟨x₀, rfl⟩ := hx₁
  let τ' := (leftTranslation (g ≫ u.hom.hom)).hom.left
  have : IsIso τ' := (Over.forget _).map_isIso (leftTranslation (g ≫ u.hom.hom)).hom
  have hτ (y : G.X.left) : f ((leftTranslation g).hom.left y) = τ' (f y) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact congrArg (fun φ : G.X ⟶ H.X ↦ φ.left y) (leftTranslation_hom_comp u.hom.hom g)
  let T := τ' '' Z₀
  have hT : IsClosed T := τ'.homeomorph.isClosedMap _ hZ₀
  have htT : t ∈ T := ⟨(jl ≫ f) x₀, ⟨x₀, rfl⟩, by
    rw [← hzt, ← hx, ← hx₁x, hτ, Scheme.Hom.comp_apply]⟩
  have hW'T : W' ⊆ T := by
    rw [← ht.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr htT) hT
  let φ : W → Z₀ := fun w ↦ ⟨τ'.homeomorph.symm w.1.1, by
    obtain ⟨a, ha, he⟩ := hW'T ⟨w.1, w.2, rfl⟩
    rw [← he]
    convert ha using 1
    exact τ'.homeomorph.symm_apply_apply a⟩
  have hφ : Topology.IsInducing φ :=
    (τ'.homeomorph.symm.isInducing.comp
      (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)).codRestrict _
  exact hφ.topologicalKrullDim_le

/-- **VI_A 2.5.2 (b)** over an algebraically closed field: let `u : G ⟶ H` be a quasi-compact
homomorphism of group schemes locally of finite type over `K`, with kernel `N`. Then
`dim G = dim u(G) + dim N`. The generic dimension formula (Stacks 0DS4) for `G⁰ ⟶ u(G⁰)` gives
this at some rational point `w` of `G⁰`, and the translation by `w` carries the fibre through `w`
onto the kernel. -/
theorem topologicalKrullDim_eq_add_of_isAlgClosed (u : G ⟶ H) [QuasiCompact u.hom.hom.left]
    {N : Over (Spec (.of K))} [GrpObj N] {i : N ⟶ G.X}
    (hN : IsPullback i (toUnit N) u.hom.hom η[H.X]) :
    topologicalKrullDim G.X.left =
      topologicalKrullDim (Set.range u.hom.hom.left) + topologicalKrullDim N.left := by
  set f := u.hom.hom.left with hfdef
  let j := (neutralComponent G).ι
  set jl := j.hom.hom.left
  have hιo : IsOpenImmersion jl := isOpenImmersion_neutralComponent G
  have : LocallyOfFiniteType (neutralComponent G).carrier.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  have : IrreducibleSpace (neutralComponent G).carrier.X.left :=
    irreducibleSpace_neutralComponent G
  have : QuasiCompact jl := quasiCompact_neutralComponent_ι
  set f₀ := jl ≫ f
  have : IsLocallyNoetherian (neutralComponent G).carrier.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian (neutralComponent G).carrier.X.hom
  have : IsLocallyNoetherian H.X.left := LocallyOfFiniteType.isLocallyNoetherian H.X.hom
  have : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ H.X.hom) := by rw [hfdef, Over.w u.hom.hom]; infer_instance
    exact locallyOfFiniteType_of_comp f H.X.hom
  have : LocallyOfFiniteType f₀.toImage := by
    have : LocallyOfFiniteType (f₀.toImage ≫ f₀.imageι) := by
      rw [f₀.toImage_imageι]
      infer_instance
    exact locallyOfFiniteType_of_comp f₀.toImage f₀.imageι
  have : IsLocallyNoetherian f₀.image :=
    LocallyOfFiniteType.isLocallyNoetherian (f₀.imageι ≫ H.X.hom)
  have : QuasiCompact (j ≫ u).hom.hom.left := inferInstanceAs (QuasiCompact (jl ≫ f))
  have hclosed : IsClosed (Set.range f₀) := GroupScheme.isClosed_range (j ≫ u).hom.hom
  have hrange : Set.range f₀.imageι = Set.range f₀ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker, hclosed.closure_eq]
  have : IrreducibleSpace f₀.image := by
    have h1 : IsIrreducible (Set.range f₀.toImage) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ f₀.toImage.continuous.continuousOn
    have h2 := h1.closure
    rw [f₀.toImage.denseRange.closure_range] at h2
    exact (irreducibleSpace_def _).mpr h2
  obtain ⟨O, hO, hOne, hform⟩ :=
    exists_isOpen_nonempty_topologicalKrullDimAt_eq_add_fiber_of_irreducibleSpace f₀.toImage
  obtain ⟨w, hw⟩ := exists_pt_mem (G := (neutralComponent G).carrier.X) hO hOne
  have h := hform _ hw
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible K f₀.image
    (f₀.imageι ≫ H.X.hom), ← hιo.base_open.topologicalKrullDimAt_eq, topologicalKrullDimAt_eq G]
    at h
  rw [h, topologicalKrullDim_range_eq_neutralComponent u]
  congr 1
  · rw [IsHomeomorph.topologicalKrullDim_eq _
      f₀.imageι.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph, hrange]
  · set w' := pt w
    let g : 𝟙_ (Over (Spec (.of K))) ⟶ G.X := w ≫ j.hom.hom
    set y := pt g
    have hy : jl w' = y := rfl
    set eH := pt (η[H.X] : 𝟙_ _ ⟶ H.X)
    set eG := pt (η[G.X] : 𝟙_ _ ⟶ G.X)
    let B := f ⁻¹' {f y}
    -- the fibre of `G⁰ ⟶ u(G⁰)` through `w` is open in the fibre of `u` through `w`
    have hA : f₀.toImage ⁻¹' {f₀.toImage w'} = jl ⁻¹' B := by
      ext x
      simp only [B, Set.mem_preimage, Set.mem_singleton_iff]
      rw [← hy, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      change _ ↔ f₀ x = f₀ w'
      constructor
      · intro hx
        rw [← f₀.toImage_imageι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx]
      · intro hx
        refine f₀.imageι.isEmbedding.injective ?_
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, f₀.toImage_imageι, hx]
    have hw'B : w' ∈ jl ⁻¹' B := show f (jl w') = f y by rw [hy]
    have e1 : topologicalKrullDimAt (f₀.toImage.fiber (f₀.toImage w')) (f₀.toImage.asFiber w') =
        topologicalKrullDimAt (jl ⁻¹' B) ⟨w', hw'B⟩ := by
      rw [topologicalKrullDimAt_eq_of_homeomorph
        ((f₀.toImage.fiberHomeo _).trans (Homeomorph.setCongr hA))]
      congr 1
      exact Subtype.ext (f₀.toImage.fiberι_asFiber w')
    have e2 : topologicalKrullDimAt (jl ⁻¹' B) ⟨w', hw'B⟩ =
        topologicalKrullDimAt B ⟨y, rfl⟩ :=
      ((hιo.base_open.restrictPreimage B).topologicalKrullDimAt_eq _).symm
    -- the translation by `g`
    let τ := (leftTranslation g).hom.left
    let τ' := (leftTranslation (g ≫ u.hom.hom)).hom.left
    have : IsIso τ := (Over.forget _).map_isIso (leftTranslation g).hom
    have : IsIso τ' := (Over.forget _).map_isIso (leftTranslation (g ≫ u.hom.hom)).hom
    have hτ (x : G.X.left) : f (τ x) = τ' (f x) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      exact congrArg (fun φ : G.X ⟶ H.X ↦ φ.left x) (leftTranslation_hom_comp u.hom.hom g)
    have hτe : τ eG = y := by
      change (leftTranslation g).hom.left (pt η[G.X]) = pt g
      rw [← pt_comp, comp_leftTranslation_hom]
      have : (η[G.X] : 𝟙_ _ ⟶ G.X) = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
      rw [this, _root_.mul_one]
    have hfe : f eG = eH := by
      change u.hom.hom.left (pt η[G.X]) = pt η[H.X]
      rw [← pt_comp, IsMonHom.one_hom]
    have hiff (x : G.X.left) : x ∈ f ⁻¹' {eH} ↔ τ x ∈ B := by
      simp only [B, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hτ, ← hτe, hτ, hfe]
      exact τ'.homeomorph.injective.eq_iff.symm
    have e3 : topologicalKrullDimAt B ⟨y, rfl⟩ =
        topologicalKrullDimAt (f ⁻¹' {eH}) ⟨eG, hfe⟩ := by
      rw [topologicalKrullDimAt_eq_of_homeomorph (τ.homeomorph.subtype hiff) ⟨eG, hfe⟩]
      congr 1
      exact Subtype.ext hτe.symm
    -- the kernel
    have hiN : Set.range i.left = f ⁻¹' {eH} := range_kernel_left u hN
    have hpb : IsPullback i.left (toUnit N).left f (η[H.X] : 𝟙_ _ ⟶ H.X).left :=
      hN.map (Over.forget _)
    have : Subsingleton (𝟙_ (Over (Spec (.of K)))).left :=
      inferInstanceAs (Subsingleton (Spec (.of K)))
    have : IsClosedImmersion (η[H.X] : 𝟙_ _ ⟶ H.X).left :=
      isClosedImmersion_of_comp_eq_id H.X.hom _ (Over.w (η[H.X] : 𝟙_ _ ⟶ H.X))
    have : IsClosedImmersion i.left :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb.flip inferInstance
    have : LocallyOfFiniteType N.hom := by
      rw [← Over.w i]
      infer_instance
    obtain ⟨x0, hx0⟩ : eG ∈ Set.range i.left := by
      rw [hiN]
      exact hfe
    let Φ4 : N.left ≃ₜ f ⁻¹' {eH} :=
      i.left.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hiN)
    have e4 : topologicalKrullDimAt (f ⁻¹' {eH}) ⟨eG, hfe⟩ = topologicalKrullDimAt N.left x0 := by
      rw [topologicalKrullDimAt_eq_of_homeomorph Φ4 x0]
      congr 1
      exact Subtype.ext hx0.symm
    rw [e1, e2, e3, e4]
    exact topologicalKrullDimAt_eq (Grp.mk N) x0

omit [IsAlgClosed K] in
/-- The dimension of a scheme locally of finite type over a field does not change under an
extension of the field (Stacks 05F8: the dimension of the fibres does not change under base
change). -/
lemma topologicalKrullDim_eq_of_isPullback_field {k : Type u} [Field k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {p' : X' ⟶ Spec (.of K)} {q : X' ⟶ X} {e : Spec (.of K) ⟶ Spec (.of k)}
    (h : IsPullback q p' p e) [LocallyOfFiniteType p] :
    topologicalKrullDim X' = topologicalKrullDim X := by
  have h1 := congrFun (Scheme.Hom.fiberDimension_eq_of_isPullback h) (IsLocalRing.closedPoint K)
  change topologicalKrullDim (p'.fiber _) = topologicalKrullDim (p.fiber _) at h1
  rwa [IsHomeomorph.topologicalKrullDim_eq _
      (isHomeomorph_fiberι_of_isArtinianRing (A := K) p' _),
    IsHomeomorph.topologicalKrullDim_eq _ (isHomeomorph_fiberι_of_isArtinianRing (A := k) p _)]
    at h1

omit [IsAlgClosed K] in
/-- For `X` locally of finite type over a field `k`, a field extension `K` and a closed subset
`C` of `X`, the preimage of `C` in `X_K` has the dimension of `C`. -/
lemma topologicalKrullDim_preimage_pullback_fst {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (e : Spec (.of K) ⟶ Spec (.of k)) {C : Set X}
    (hC : IsClosed C) :
    topologicalKrullDim (pullback.fst p e ⁻¹' C) = topologicalKrullDim C := by
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨C, hC⟩
  have hI : Set.range I.subschemeι = C := by
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  set q := pullback.fst p e
  have hV : Set.range (pullback.snd I.subschemeι q) = q ⁻¹' C := by
    rw [Scheme.Pullback.range_snd, hI]
  have hpaste : IsPullback (pullback.fst I.subschemeι q)
      (pullback.snd I.subschemeι q ≫ pullback.snd p e) (I.subschemeι ≫ p) e :=
    (IsPullback.of_hasPullback I.subschemeι q).paste_vert (IsPullback.of_hasPullback p e)
  rw [← hV, ← IsHomeomorph.topologicalKrullDim_eq _
      (pullback.snd I.subschemeι q).isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph,
    topologicalKrullDim_eq_of_isPullback_field hpaste,
    IsHomeomorph.topologicalKrullDim_eq _
      I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph, hI]

end SGA.SGA3.ExposeVIA

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k] {G H : Grp (Over (Spec (.of k)))}
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

/-- **VI_A 2.5.2 (b)**, over a field: let `u : G ⟶ H` be a quasi-compact homomorphism of group
schemes locally of finite type over `k`, with kernel `N`. Then `dim G = dim u(G) + dim N`.
The three dimensions do not change under extension of `k` to an algebraic closure. -/
theorem topologicalKrullDim_eq_add (u : G ⟶ H) [QuasiCompact u.hom.hom.left]
    {N : Over (Spec (.of k))} [GrpObj N] {i : N ⟶ G.X}
    (hN : IsPullback i (toUnit N) u.hom.hom η[H.X]) :
    topologicalKrullDim G.X.left =
      topologicalKrullDim (Set.range u.hom.hom.left) + topologicalKrullDim N.left := by
  let K := AlgebraicClosure k
  let e : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let u' := (GroupScheme.baseChange e).map u
  have : LocallyOfFiniteType ((GroupScheme.baseChange e).obj G).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom e))
  have : LocallyOfFiniteType ((GroupScheme.baseChange e).obj H).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom e))
  have hsq := isPullback_pullback_map_left e u.hom.hom
  have : QuasiCompact u'.hom.hom.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hsq ‹_›
  let _ : GrpObj ((Over.pullback e).obj N) := GroupScheme.grpObjPullbackObj e N
  let v : pullback G.X.hom e ⟶ pullback H.X.hom e := ((Over.pullback e).map u.hom.hom).left
  have key : topologicalKrullDim (pullback G.X.hom e : Scheme.{u}) =
      topologicalKrullDim (Set.range v) + topologicalKrullDim ((Over.pullback e).obj N).left :=
    topologicalKrullDim_eq_add_of_isAlgClosed u' (isPullback_kernel_baseChange hN e)
  -- the kernel is locally of finite type
  have hpb : IsPullback i.left (toUnit N).left u.hom.hom.left (η[H.X] : 𝟙_ _ ⟶ H.X).left :=
    hN.map (Over.forget _)
  have : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (Subsingleton (Spec (.of k)))
  have : IsClosedImmersion (η[H.X] : 𝟙_ _ ⟶ H.X).left :=
    isClosedImmersion_of_comp_eq_id H.X.hom _ (Over.w (η[H.X] : 𝟙_ _ ⟶ H.X))
  have : IsClosedImmersion i.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb.flip inferInstance
  have : LocallyOfFiniteType N.hom := by
    rw [← Over.w i]
    infer_instance
  have hG : topologicalKrullDim (pullback G.X.hom e : Scheme.{u}) = topologicalKrullDim G.X.left :=
    topologicalKrullDim_eq_of_isPullback_field (IsPullback.of_hasPullback G.X.hom e)
  have hNd : topologicalKrullDim ((Over.pullback e).obj N).left = topologicalKrullDim N.left :=
    topologicalKrullDim_eq_of_isPullback_field (IsPullback.of_hasPullback N.hom e)
  -- the image
  set f := u.hom.hom.left
  set q := pullback.fst H.X.hom e
  have hclosed : IsClosed (Set.range f) := GroupScheme.isClosed_range u.hom.hom
  have hr' : Set.range v = q ⁻¹' Set.range f := by
    have h1 : Set.range v = Set.range (pullback.snd f q) := by
      change Set.range ((Over.pullback e).map u.hom.hom).left = _
      rw [← hsq.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp]
      exact (hsq.isoPullback.hom).homeomorph.surjective.range_comp _
    rw [h1, Scheme.Pullback.range_snd]
  have hZ : topologicalKrullDim (Set.range v) = topologicalKrullDim (Set.range f) := by
    rw [hr', topologicalKrullDim_preimage_pullback_fst H.X.hom e hclosed]
  rw [← hG, key, hZ, hNd]

end SGA.SGA3.ExposeVIA

namespace SGA.SGA3.ExposeVIA

open SGA.SGA3.ExposeVIB

variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsLocalRing A]
  {G H : Grp (Over (Spec (.of A)))} [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

omit [IsArtinianRing A] [IsLocalRing A] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType H.X.hom] in
/-- The image of `u_s` is the preimage of the image of `u`. -/
lemma range_fibreMap_left (u : G ⟶ H) (s : Spec (.of A)) :
    Set.range (fibreMap u.hom.hom s).left = fibreFst H.X s ⁻¹' Set.range u.hom.hom.left := by
  have hpb := isPullback_fibreMap u.hom.hom s
  have h1 : Set.range (fibreMap u.hom.hom s).left =
      Set.range (pullback.snd u.hom.hom.left (fibreFst H.X s)) := by
    rw [← hpb.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (hpb.isoPullback.hom).homeomorph.surjective.range_comp _
  rw [h1, Scheme.Pullback.range_snd]

/-- **VI_A 2.5.2 (b)**, as SGA states it: over an artinian local ring `A`, let `u : G ⟶ H` be a
quasi-compact homomorphism of group schemes locally of finite type, with kernel `N`. Then
`dim G = dim u(G) + dim N`. Each of these spaces is homeomorphic to its closed fibre. -/
theorem topologicalKrullDim_eq_add_of_isArtinianRing (u : G ⟶ H) [QuasiCompact u.hom.hom.left]
    {N : Over (Spec (.of A))} [GrpObj N] {i : N ⟶ G.X}
    (hN : IsPullback i (toUnit N) u.hom.hom η[H.X]) :
    topologicalKrullDim G.X.left =
      topologicalKrullDim (Set.range u.hom.hom.left) + topologicalKrullDim N.left := by
  let s := IsLocalRing.closedPoint A
  have := locallyOfFiniteType_fibre G.X s
  have := locallyOfFiniteType_fibre H.X s
  have hpb := isPullback_fibreMap u.hom.hom s
  have : QuasiCompact (fibreMap u.hom.hom s).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hpb inferInstance
  let u' : fibreGrp G.X s ⟶ fibreGrp H.X s := Grp.homMk (fibreMap u.hom.hom s)
  have : QuasiCompact u'.hom.hom.left := ‹QuasiCompact (fibreMap u.hom.hom s).left›
  have key := topologicalKrullDim_eq_add u'
    (isPullback_kernel_baseChange hN ((Spec (.of A)).fromSpecResidueField s))
  have hG : topologicalKrullDim (fibre G.X s).left = topologicalKrullDim G.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _ (isHomeomorph_fiberι_of_isArtinianRing G.X.hom s)
  have hNd : topologicalKrullDim (fibre N s).left = topologicalKrullDim N.left :=
    IsHomeomorph.topologicalKrullDim_eq _ (isHomeomorph_fiberι_of_isArtinianRing N.hom s)
  have hH := isHomeomorph_fiberι_of_isArtinianRing H.X.hom s
  have hr := range_fibreMap_left u s
  have hZ : topologicalKrullDim (Set.range (fibreMap u.hom.hom s).left) =
      topologicalKrullDim (Set.range u.hom.hom.left) := by
    rw [hr]
    exact IsHomeomorph.topologicalKrullDim_eq _
      (hH.homeomorph.subtype (p := (· ∈ fibreFst H.X s ⁻¹' Set.range u.hom.hom.left))
        (q := (· ∈ Set.range u.hom.hom.left)) fun _ ↦ Iff.rfl).isHomeomorph
  rw [← hG, ← hNd, ← hZ]
  exact key

end SGA.SGA3.ExposeVIA

namespace SGA.SGA3.ExposeVIA

variable {K : Type u} [Field K] [IsAlgClosed K] {G H : Grp (Over (Spec (.of K)))}
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

/-- **VI_A 2.5.2 (a)**, last claim, over an algebraically closed field: every connected component
of `u(G)` is a translate of `u(G⁰)`, so it has the dimension of `u(G)`. -/
theorem topologicalKrullDim_connectedComponentIn_range_of_isAlgClosed (u : G ⟶ H)
    [QuasiCompact u.hom.hom.left] {y : H.X.left} (hy : y ∈ Set.range u.hom.hom.left) :
    topologicalKrullDim (connectedComponentIn (Set.range u.hom.hom.left) y) =
      topologicalKrullDim (Set.range u.hom.hom.left) := by
  set f := u.hom.hom.left
  set jl := (neutralComponent G).ι.hom.hom.left
  have : QuasiCompact jl := quasiCompact_neutralComponent_ι
  have : LocallyOfFiniteType (neutralComponent G).carrier.X.hom := by
    have := isOpenImmersion_neutralComponent G
    rw [← Over.w (neutralComponent G).ι.hom.hom]
    infer_instance
  have : IrreducibleSpace (neutralComponent G).carrier.X.left :=
    irreducibleSpace_neutralComponent G
  set Z := Set.range f
  set Z₀ := Set.range (jl ≫ f)
  have : QuasiCompact ((neutralComponent G).ι ≫ u).hom.hom.left :=
    inferInstanceAs (QuasiCompact (jl ≫ f))
  have hZ₀ : IsClosed Z₀ := GroupScheme.isClosed_range ((neutralComponent G).ι ≫ u).hom.hom
  have hZ : IsClosed Z := GroupScheme.isClosed_range u.hom.hom
  set C := connectedComponentIn Z y
  have hCirr : IsIrreducible C := isIrreducible_connectedComponentIn_range_of_field u.hom.hom hy
  have hCcl : IsClosed C := by
    change IsClosed (connectedComponentIn Z y)
    rw [connectedComponentIn_eq_image hy]
    exact hZ.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  obtain ⟨t, ht⟩ := QuasiSober.sober hCirr hCcl
  have htC : t ∈ C := ht.mem
  obtain ⟨x, hx⟩ : t ∈ Z := connectedComponentIn_subset _ _ htC
  obtain ⟨g, hg⟩ := exists_connectedComponent_eq G x
  obtain ⟨x₁, hx₁, hx₁x⟩ : x ∈ (leftTranslation g).hom.left '' connectedComponent
      (identityPoint K G) := hg ▸ mem_connectedComponent
  rw [← range_neutralComponent] at hx₁
  obtain ⟨x₀, rfl⟩ := hx₁
  let τ' := (leftTranslation (g ≫ u.hom.hom)).hom.left
  have : IsIso τ' := (Over.forget _).map_isIso (leftTranslation (g ≫ u.hom.hom)).hom
  have hτ (z : G.X.left) : f ((leftTranslation g).hom.left z) = τ' (f z) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact congrArg (fun φ : G.X ⟶ H.X ↦ φ.left z) (leftTranslation_hom_comp u.hom.hom g)
  let T := τ'.homeomorph '' Z₀
  have hT : IsClosed T := τ'.homeomorph.isClosedMap _ hZ₀
  have htT : t ∈ T := ⟨(jl ≫ f) x₀, ⟨x₀, rfl⟩, by
    change τ' _ = t
    rw [← hx, ← hx₁x, hτ, Scheme.Hom.comp_apply]⟩
  have hTZ : T ⊆ Z := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨(leftTranslation g).hom.left (jl z), by rw [hτ]; rfl⟩
  have hTconn : _root_.IsPreconnected T := by
    have h1 : IsIrreducible Z₀ := by
      change IsIrreducible (Set.range (jl ≫ f))
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ (jl ≫ f).continuous.continuousOn
    exact (h1.image _ τ'.homeomorph.continuous.continuousOn).2.isPreconnected
  have hCT : C = T := by
    refine subset_antisymm ?_ ?_
    · have := closure_minimal (Set.singleton_subset_iff.mpr htT) hT
      rwa [ht.def] at this
    · change T ⊆ connectedComponentIn Z y
      rw [connectedComponentIn_eq htC]
      exact hTconn.subset_connectedComponentIn htT hTZ
  rw [hCT, topologicalKrullDim_range_eq_neutralComponent u]
  exact (IsHomeomorph.topologicalKrullDim_eq _ (τ'.homeomorph.image Z₀).isHomeomorph).symm

end SGA.SGA3.ExposeVIA

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k] {G H : Grp (Over (Spec (.of k)))}
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

/-- **VI_A 2.5.2 (a)**, last claim, over a field: the connected components of `u(G)` all have the
dimension of `u(G)`. Over `k̄` they are translates of `u(G⁰)`; a connected component `C` of `u(G)`
contains the image of a connected component of `u_{k̄}(G_{k̄})`, and its preimage over `k̄` has the
dimension of `C`. -/
theorem topologicalKrullDim_connectedComponentIn_range (u : G ⟶ H)
    [QuasiCompact u.hom.hom.left] {y : H.X.left} (hy : y ∈ Set.range u.hom.hom.left) :
    topologicalKrullDim (connectedComponentIn (Set.range u.hom.hom.left) y) =
      topologicalKrullDim (Set.range u.hom.hom.left) := by
  set f := u.hom.hom.left
  refine le_antisymm (topologicalKrullDim_le_of_subset (connectedComponentIn_subset _ _)) ?_
  let K := AlgebraicClosure k
  let e : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let u' := (GroupScheme.baseChange e).map u
  have : LocallyOfFiniteType ((GroupScheme.baseChange e).obj G).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom e))
  have : LocallyOfFiniteType ((GroupScheme.baseChange e).obj H).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom e))
  have hsq := isPullback_pullback_map_left e u.hom.hom
  have : QuasiCompact u'.hom.hom.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hsq ‹_›
  let v : pullback G.X.hom e ⟶ pullback H.X.hom e := ((Over.pullback e).map u.hom.hom).left
  set q := pullback.fst H.X.hom e
  have hclosed : IsClosed (Set.range f) := GroupScheme.isClosed_range u.hom.hom
  have hr' : Set.range v = q ⁻¹' Set.range f := by
    have h1 : Set.range v = Set.range (pullback.snd f q) := by
      change Set.range ((Over.pullback e).map u.hom.hom).left = _
      rw [← hsq.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp]
      exact (hsq.isoPullback.hom).homeomorph.surjective.range_comp _
    rw [h1, Scheme.Pullback.range_snd]
  have hZ : topologicalKrullDim (Set.range v) = topologicalKrullDim (Set.range f) := by
    rw [hr', topologicalKrullDim_preimage_pullback_fst H.X.hom e hclosed]
  have hCcl : IsClosed (connectedComponentIn (Set.range f) y) := by
    rw [connectedComponentIn_eq_image hy]
    exact hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  -- a point over `y`
  have : Surjective e := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  obtain ⟨y', hy'⟩ := q.surjective y
  have hy'v : y' ∈ Set.range v := by
    rw [hr', Set.mem_preimage, hy']
    exact hy
  have hC' : topologicalKrullDim (connectedComponentIn (Set.range v) y') =
      topologicalKrullDim (Set.range v) :=
    topologicalKrullDim_connectedComponentIn_range_of_isAlgClosed u' hy'v
  have hsub : connectedComponentIn (Set.range v) y' ⊆
      q ⁻¹' connectedComponentIn (Set.range f) y := by
    intro z hz
    have hpre : _root_.IsPreconnected (q '' connectedComponentIn (Set.range v) y') :=
      isPreconnected_connectedComponentIn.image _ q.continuous.continuousOn
    have hsubZ : q '' connectedComponentIn (Set.range v) y' ⊆ Set.range f := by
      rintro _ ⟨a, ha, rfl⟩
      have := connectedComponentIn_subset _ _ ha
      rw [hr'] at this
      exact this
    exact hpre.subset_connectedComponentIn ⟨y', mem_connectedComponentIn hy'v, hy'⟩ hsubZ
      ⟨z, hz, rfl⟩
  calc topologicalKrullDim (Set.range f) = topologicalKrullDim (Set.range v) := hZ.symm
    _ = topologicalKrullDim (connectedComponentIn (Set.range v) y') := hC'.symm
    _ ≤ topologicalKrullDim (q ⁻¹' connectedComponentIn (Set.range f) y) :=
      topologicalKrullDim_le_of_subset hsub
    _ = topologicalKrullDim (connectedComponentIn (Set.range f) y) :=
      topologicalKrullDim_preimage_pullback_fst H.X.hom e hCcl

end SGA.SGA3.ExposeVIA

namespace SGA.SGA3.ExposeVIA

open SGA.SGA3.ExposeVIB

variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsLocalRing A]
  {G H : Grp (Over (Spec (.of A)))} [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

/-- **VI_A 2.5.2 (a)**, last claim, as SGA states it: over an artinian local ring, the connected
components of `u(G)` all have the dimension of `u(G)`. (The closed fibre is homeomorphic to the
whole.) -/
theorem topologicalKrullDim_connectedComponentIn_range_of_isArtinianRing (u : G ⟶ H)
    [QuasiCompact u.hom.hom.left] {y : H.X.left} (hy : y ∈ Set.range u.hom.hom.left) :
    topologicalKrullDim (connectedComponentIn (Set.range u.hom.hom.left) y) =
      topologicalKrullDim (Set.range u.hom.hom.left) := by
  let s : Spec (.of A) := IsLocalRing.closedPoint A
  have := locallyOfFiniteType_fibre G.X s
  have := locallyOfFiniteType_fibre H.X s
  have hpb := isPullback_fibreMap u.hom.hom s
  have : QuasiCompact (fibreMap u.hom.hom s).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hpb inferInstance
  let u' : fibreGrp G.X s ⟶ fibreGrp H.X s := Grp.homMk (fibreMap u.hom.hom s)
  have : QuasiCompact u'.hom.hom.left := ‹QuasiCompact (fibreMap u.hom.hom s).left›
  have hH := isHomeomorph_fiberι_of_isArtinianRing H.X.hom s
  let e := hH.homeomorph
  have hr : Set.range (fibreMap u.hom.hom s).left = e ⁻¹' Set.range u.hom.hom.left :=
    range_fibreMap_left u s
  obtain ⟨y', rfl⟩ := hH.surjective y
  have hy' : y' ∈ Set.range (fibreMap u.hom.hom s).left := by
    rw [hr]
    exact hy
  have h1 : topologicalKrullDim (connectedComponentIn (Set.range (fibreMap u.hom.hom s).left) y') =
      topologicalKrullDim (Set.range (fibreMap u.hom.hom s).left) :=
    topologicalKrullDim_connectedComponentIn_range u' hy'
  have hcc : e '' connectedComponentIn (Set.range (fibreMap u.hom.hom s).left) y' =
      connectedComponentIn (Set.range u.hom.hom.left) (e y') := by
    refine (e.image_connectedComponentIn hy').trans ?_
    rw [hr, Set.image_preimage_eq _ e.surjective]
  have hZ : topologicalKrullDim (Set.range (fibreMap u.hom.hom s).left) =
      topologicalKrullDim (Set.range u.hom.hom.left) := by
    rw [hr]
    exact IsHomeomorph.topologicalKrullDim_eq _
      (e.subtype (p := (· ∈ e ⁻¹' Set.range u.hom.hom.left))
        (q := (· ∈ Set.range u.hom.hom.left)) fun _ ↦ Iff.rfl).isHomeomorph
  change topologicalKrullDim (connectedComponentIn _ (e y')) = _
  rw [← hcc, ← IsHomeomorph.topologicalKrullDim_eq _ (e.image _).isHomeomorph, ← hZ]
  exact h1

end SGA.SGA3.ExposeVIA
