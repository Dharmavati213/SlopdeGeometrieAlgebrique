/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.CohenMacaulayLocusPresentation
import StacksFrontier.AlgebraicGeometry.FlatGoodDiagram.FlatModel
import StacksFrontier.AlgebraicGeometry.Limits.NoetherianApproximation.Absolute
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.Witnesses
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.Composition

/-!
# SGA 4, Exposé XVIII, 2.3: the Cohen–Macaulay locus is of finite presentation, over any base

Let `f : X → S` be flat and locally of finite presentation, and let `U` be the open set of the points where `f` is
Cohen–Macaulay (`cohenMacaulayOpens`). SGA says that `U` is "relatively of finite presentation": the inclusion `U → X` is of
finite presentation. The file `CohenMacaulayLocusPresentation` proves this when `S` is locally noetherian. Here it is proved
for every `S` (`finitePresentation_cohenMacaulayOpens`).

The only point is that `U → X` is quasi-compact. The proof is SGA's: reduce to a noetherian base.

1. The question is local: it is enough that `U ∩ V` is quasi-compact for `V` affine, with `f(V)` in an affine `W`.
2. Write `W` as a limit of noetherian schemes `W_i` (Stacks 01ZA). The map `V → W` comes from a flat map `Z → W_i` of finite
   presentation (Stacks 01ZM and 04AI).
3. The Cohen–Macaulay locus of `V → W` is the inverse image of the one of `Z → W_i` (Stacks 045U). On the noetherian scheme
   `Z` every open set is quasi-compact, and `V → Z` is quasi-compact.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXVIII

/-- A set `U ∩ V` is compact if `V` is compact and each point of `V` has an open neighbourhood `N ⊆ V` with `U ∩ N`
compact. -/
theorem isCompact_inter_of_forall_mem {T : Type*} [TopologicalSpace T] {U V : Set T} (hV : IsCompact V)
    (h : ∀ x ∈ V, ∃ N : Set T, IsOpen N ∧ x ∈ N ∧ N ⊆ V ∧ IsCompact (U ∩ N)) : IsCompact (U ∩ V) := by
  choose N hNo hxN hNV hNc using h
  obtain ⟨t, ht⟩ := hV.elim_finite_subcover (fun x : V => N x x.2) (fun x => hNo x x.2)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxN x hx⟩)
  have heq : U ∩ V = ⋃ x ∈ t, U ∩ N x x.2 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hyU, hyV⟩
      obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht hyV)
      exact ⟨x, hx, hyU, hy⟩
    · rintro ⟨x, -, hyU, hy⟩
      exact ⟨hyU, hNV x x.2 hy⟩
  rw [heq]
  exact t.isCompact_biUnion fun x _ => hNc x x.2

/-- Being Cohen–Macaulay at a point does not depend on how the morphism is written. -/
theorem isCohenMacaulayAt_iff_of_eq {X S : Scheme.{u}} {f g : X ⟶ S} (h : f = g)
    (hf : ∀ s : S, IsLocallyNoetherian (f.fiber s)) (hg : ∀ s : S, IsLocallyNoetherian (g.fiber s)) (x : X) :
    Scheme.Hom.IsCohenMacaulayAt f hf x ↔ Scheme.Hom.IsCohenMacaulayAt g hg x := by
  subst h
  rfl

/-- Open immersions on both sides do not change the Cohen–Macaulay locus: if `g ≫ j = i ≫ f` with `i`, `j` open
immersions, then `g` is Cohen–Macaulay at `x` exactly when `f` is Cohen–Macaulay at `i x`. -/
theorem isCohenMacaulayAt_iff_of_comm {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g : X' ⟶ S') (i : X' ⟶ X)
    (j : S' ⟶ S) [IsOpenImmersion i] [IsOpenImmersion j] [Flat f] [LocallyOfFinitePresentation f] [Flat g]
    [LocallyOfFinitePresentation g] (h : g ≫ j = i ≫ f) (x : X') :
    Scheme.Hom.IsCohenMacaulayAt g (isLocallyNoetherian_fiber g) x ↔
      Scheme.Hom.IsCohenMacaulayAt f (isLocallyNoetherian_fiber f) (i x) := by
  have hj := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation j
  have hi := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation i
  have hgj := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation (g ≫ j)
  have hif := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation (i ≫ f)
  have e1 : Scheme.Hom.IsCohenMacaulayAt g (isLocallyNoetherian_fiber g) x ↔
      Scheme.Hom.IsCohenMacaulayAt (g ≫ j) hgj x :=
    ⟨fun hx => isCohenMacaulayAt_comp g j _ hj hgj x hx
        (Scheme.Hom.isCohenMacaulayAt_of_isOpenImmersion j hj (g x)),
      fun hx => isCohenMacaulayAt_left_of_comp_of_flatAt g j _ hgj x hx (Flat.stalkMap g x)⟩
  have e2 : Scheme.Hom.IsCohenMacaulayAt (i ≫ f) hif x ↔
      Scheme.Hom.IsCohenMacaulayAt f (isLocallyNoetherian_fiber f) (i x) :=
    ⟨fun hx => isCohenMacaulayAt_right_of_comp_of_flatAt i f _ hif x hx (Flat.stalkMap i x),
      fun hx => isCohenMacaulayAt_comp i f hi _ hif x
        (Scheme.Hom.isCohenMacaulayAt_of_isOpenImmersion i hi x) hx⟩
  exact e1.trans ((isCohenMacaulayAt_iff_of_eq h hgj hif x).trans e2)

/-- If `f` is, up to isomorphism, the base change of `Z → T` along `g : S → T`, then the Cohen–Macaulay locus of `f` is the
inverse image of the one of `Z → T` (Stacks 045U). -/
theorem cohenMacaulay_eq_preimage_of_iso {X S T : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    (g : S ⟶ T) (Z : Over T) [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]
    (e : Over.mk f ≅ (Over.pullback g).obj Z) :
    {x : X | Scheme.Hom.IsCohenMacaulayAt f (isLocallyNoetherian_fiber f) x} =
      (e.hom.left ≫ pullback.fst Z.hom g) ⁻¹'
        {z : Z.left | Scheme.Hom.IsCohenMacaulayAt Z.hom (isLocallyNoetherian_fiber Z.hom) z} := by
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  have hw : f ≫ 𝟙 S = e.hom.left ≫ pullback.snd Z.hom g := by
    rw [Category.comp_id]
    exact (Over.w e.hom).symm
  have hbc := isCohenMacaulayAt_pullback_locus Z.hom g
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  rw [isCohenMacaulayAt_iff_of_comm (pullback.snd Z.hom g) f e.hom.left (𝟙 S) hw x]
  have hx := congrArg (fun s : Set (pullback Z.hom g : Scheme) => e.hom.left x ∈ s) hbc
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, eq_iff_iff] at hx
  rw [Scheme.Hom.comp_apply]
  exact hx

/-- XVIII.2.3, the affine case: if `X` and `S` are affine and `f : X → S` is flat and of finite presentation, then the
Cohen–Macaulay locus of `f` is quasi-compact. -/
theorem isCompact_cohenMacaulay_of_isAffine {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] [IsAffine X] [IsAffine S] :
    IsCompact {x : X | Scheme.Hom.IsCohenMacaulayAt f (isLocallyNoetherian_fiber f) x} := by
  obtain ⟨I, _, _, _, D, c, hD, -, -, hN, -, -, ⟨hc⟩, hpt⟩ := exists_isLimit_finiteType_isNoetherian S
  subst hpt
  have : ∀ i, IsNoetherian (D.obj i) := hN
  have : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a) := hD
  have hfp : FinitePresentation f := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨i, Z, ⟨hZ1, hZ2, -⟩, hZflat, ⟨e⟩⟩ := exists_flat_model_of_small_limit D c hc f hfp
  have : LocallyOfFinitePresentation Z.hom := hZ1
  have : QuasiCompact Z.hom := hZ2
  have : Flat Z.hom := hZflat
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  have : IsNoetherian Z.left := {}
  have : QuasiSeparatedSpace Z.left := IsLocallyNoetherian.quasiSeparatedSpace
  have : CompactSpace (Over.mk f).left := inferInstanceAs (CompactSpace X)
  have : QuasiCompact (e.hom.left ≫ pullback.fst Z.hom (c.π.app i)) := quasiCompact_of_compactSpace _
  rw [cohenMacaulay_eq_preimage_of_iso f (c.π.app i) Z e]
  exact QuasiCompact.isCompact_preimage (f := e.hom.left ≫ pullback.fst Z.hom (c.π.app i)) _
    (isOpen_cohenMacaulay Z.hom) (TopologicalSpace.NoetherianSpace.isCompact _)

/-- XVIII.2.3: the inclusion of the Cohen–Macaulay locus of a flat morphism, locally of finite presentation, is
quasi-compact. Any base `S`. -/
theorem quasiCompact_cohenMacaulayOpens_ι {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] :
    QuasiCompact (cohenMacaulayOpens f).ι := by
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro V hV
  rw [(cohenMacaulayOpens f).ι.isOpenEmbedding.isEmbedding.isCompact_iff, Scheme.Hom.coe_preimage,
    Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_comm]
  refine isCompact_inter_of_forall_mem hV.isCompact fun x hx => ?_
  obtain ⟨W, hW, hxW, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (show f x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨V', hV', hxV', hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ V ⊓ f ⁻¹ᵁ W from ⟨hx, hxW⟩)
  change X.Opens at V'
  change S.Opens at W
  have : IsAffine V' := hV'
  have : IsAffine W := hW
  let g : V'.toScheme ⟶ W.toScheme := f.resLE W V' (hle.trans inf_le_right)
  have hg : g ≫ W.ι = V'.ι ≫ f := Scheme.Hom.resLE_comp_ι _ _
  refine ⟨V', V'.isOpen, hxV', hle.trans inf_le_left, ?_⟩
  have himage : (cohenMacaulayOpens f : Set X) ∩ V' =
      V'.ι '' {y : V'.toScheme | Scheme.Hom.IsCohenMacaulayAt g (isLocallyNoetherian_fiber g) y} := by
    have hpre : {y : V'.toScheme | Scheme.Hom.IsCohenMacaulayAt g (isLocallyNoetherian_fiber g) y} =
        V'.ι ⁻¹' (cohenMacaulayOpens f : Set X) := by
      ext y
      exact isCohenMacaulayAt_iff_of_comm f g V'.ι W.ι hg y
    rw [hpre, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  rw [himage]
  exact (isCompact_cohenMacaulay_of_isAffine g).image V'.ι.continuous

/-- XVIII.2.3, "relatively of finite presentation", as in SGA, over any base: the inclusion of the Cohen–Macaulay locus of a
flat morphism `f`, locally of finite presentation, is of finite presentation (locally of finite presentation, quasi-compact and
quasi-separated). SGA asks `f` to be of finite presentation; "locally" is enough. -/
theorem finitePresentation_cohenMacaulayOpens {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] :
    FinitePresentation (cohenMacaulayOpens f).ι :=
  ⟨inferInstance, quasiCompact_cohenMacaulayOpens_ι f, inferInstance⟩

end SGA.SGA4.ExposeXVIII
