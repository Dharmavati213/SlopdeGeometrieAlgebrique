/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.BertiniDimension
import SGA.SGA1.ExposeXIII.AsphericityBaseDescent
import SGA.SGA1.ExposeXIII.LocalAcyclicitySmooth
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricallyReducedGenericFibre
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.OpenLocus

/-!
# SGA 1, Exposé XIII, 3.3: generic local `0`-acyclicity

Let `S` be an irreducible scheme and `f : X ⟶ S` a morphism of finite type.

* `exists_isUniversallyLocallyZeroAcyclic`: there is a nonempty open subset of `S` over which `f` is universally locally `0`-acyclic.

This is the first part of the proof of XIII 3.3. It does not use resolution of singularities.

* `exists_opens_preimage_le`: let `h : T ⟶ U` be integral and surjective, with `T` irreducible. Every nonempty open subset of `T` contains the inverse image of a
  nonempty open subset of `U`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- Let `h : T ⟶ U` be integral and surjective, with `T` irreducible. Every nonempty open subset of `T` contains the inverse image of a nonempty open subset of `U`. -/
theorem exists_opens_preimage_le {T U : Scheme.{u}} (h : T ⟶ U) [IsIntegralHom h] [IrreducibleSpace T] (V : T.Opens) (hV : (V : Set T).Nonempty) :
    ∃ W : U.Opens, (W : Set U).Nonempty ∧ h ⁻¹ᵁ W ≤ V := by
  have hcl : IsClosed (h '' (V : Set T)ᶜ) := h.isClosedMap _ V.isOpen.isClosed_compl
  refine ⟨⟨(h '' (V : Set T)ᶜ)ᶜ, hcl.isOpen_compl⟩, ⟨h (genericPoint T), ?_⟩, fun t ht ↦ ?_⟩
  · rintro ⟨y, hy, hyh⟩
    have h₁ : genericPoint T = y := h.eq_of_specializes_of_isIntegralHom (genericPoint_specializes y) hyh.symm
    rw [← h₁] at hy
    exact hy (((genericPoint_spec T).mem_open_set_iff V.isOpen).2 (by simpa using hV))
  · by_contra hn
    exact ht ⟨t, hn, rfl⟩

section Opens

variable {P : ObjectProperty Scheme.{u}} {X S : Scheme.{u}} {f : X ⟶ S}

/-- Universal local acyclicity over the image of an open immersion. -/
lemma isUniversallyLocallyAcyclicFor_opensRange {U XU : Scheme.{u}} {j : U ⟶ S} [IsOpenImmersion j] {g' : XU ⟶ X} {fU : XU ⟶ U}
    (hsq : IsPullback g' fU f j) (h : fU.IsUniversallyLocallyAcyclicFor P) : (pullback.snd f j.opensRange.ι).IsUniversallyLocallyAcyclicFor P := by
  let e : (j.opensRange : Scheme.{u}) ⟶ U := IsOpenImmersion.lift j j.opensRange.ι (by simp)
  have he : e ≫ j = j.opensRange.ι := IsOpenImmersion.lift_fac _ _ _
  let l : pullback f j.opensRange.ι ⟶ XU := hsq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e) (by rw [Category.assoc, he, pullback.condition])
  have hl₁ : l ≫ g' = pullback.fst _ _ := hsq.lift_fst _ _ _
  have hl₂ : l ≫ fU = pullback.snd _ _ ≫ e := hsq.lift_snd _ _ _
  have hl : IsPullback l (pullback.snd f j.opensRange.ι) fU e := by
    refine IsPullback.of_right (h₁₂ := g') (h₂₂ := j) (v₁₃ := f) ?_ hl₂ hsq
    rw [hl₁, he]
    exact IsPullback.of_hasPullback _ _
  exact h.of_isPullback hl

/-- Universal local acyclicity over a smaller open subset. -/
lemma isUniversallyLocallyAcyclicFor_of_le {V W : S.Opens} (hVW : W ≤ V) (h : (pullback.snd f V.ι).IsUniversallyLocallyAcyclicFor P) :
    (pullback.snd f W.ι).IsUniversallyLocallyAcyclicFor P := by
  let e := S.homOfLE hVW
  have he : e ≫ V.ι = W.ι := S.homOfLE_ι hVW
  have hsq : IsPullback (pullback.fst f V.ι) (pullback.snd f V.ι) f V.ι := IsPullback.of_hasPullback _ _
  let l : pullback f W.ι ⟶ pullback f V.ι := hsq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e) (by rw [Category.assoc, he, pullback.condition])
  have hl₁ : l ≫ pullback.fst f V.ι = pullback.fst _ _ := hsq.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd f V.ι = pullback.snd _ _ ≫ e := hsq.lift_snd _ _ _
  have hl : IsPullback l (pullback.snd f W.ι) (pullback.snd f V.ι) e := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f V.ι) (h₂₂ := V.ι) (v₁₃ := f) ?_ hl₂ hsq
    rw [hl₁, he]
    exact IsPullback.of_hasPullback _ _
  exact h.of_isPullback hl

end Opens

/-- **XIII 3.3, the first part of the proof**: let `S` be irreducible and `f : X ⟶ S` of finite type. There is a nonempty open subset of `S` over which `f` is universally
locally `0`-acyclic.

SGA asks that `f` is of finite presentation. The hypothesis of 3.3 on resolution of singularities is not needed here. -/
theorem exists_isUniversallyLocallyZeroAcyclic {X S : Scheme.{u}} (f : X ⟶ S) [IrreducibleSpace S] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ V : S.Opens, (V : Set S).Nonempty ∧ (pullback.snd f V.ι).IsUniversallyLocallyZeroAcyclic := by
  obtain ⟨V, hV, Y', g, hg, hgu, hY', _, h⟩ := exists_finiteUniversalHomeomorphism_geometricallyReduced_genericFiber f
  let Q := pullback (g ≫ V.ι) f
  let X' := Q.nilradical.subscheme
  let r : X' ⟶ Q := Q.nilradical.subschemeι
  let f' : X' ⟶ Y' := r ≫ pullback.fst (g ≫ V.ι) f
  obtain ⟨-, -, hflat, hfp, hred⟩ := h
  have hflat' : Flat f' := hflat
  have hfp' : LocallyOfFinitePresentation f' := hfp.1
  have hqc' : QuasiCompact f' := hfp.2.1
  have hY'i : AlgebraicGeometry.IsIntegral Y' := hY'
  -- an open subset of `Y'` over which the fibres are geometrically reduced
  have hη : GeometricallyReduced (f'.fiberToSpecResidueField (genericPoint Y')) := hred _ (genericPoint_spec Y')
  obtain ⟨V', hV', hV'r⟩ := exists_opens_nonempty_geometricallyReduced_morphismRestrict_of_finiteType f' (genericPoint Y') (genericPoint_spec Y')
  obtain ⟨W, hW, hWV⟩ := exists_opens_preimage_le g V' (by
    obtain ⟨v⟩ := hV'
    exact ⟨v.1, v.2⟩)
  -- the base change to `W`
  let gW : (g ⁻¹ᵁ W : Scheme.{u}) ⟶ W := g ∣_ W
  have hgs : Surjective g := by
    have h₁ : IsHomeomorph g := hgu.universally_isHomeomorph _ _ _ IsPullback.of_id_snd
    exact ⟨h₁.surjective⟩
  have hgWf : IsIntegralHom gW := inferInstance
  have hgWs : Surjective gW := MorphismProperty.of_isPullback (isPullback_morphismRestrict g W).flip hgs
  let j : (W : Scheme.{u}) ⟶ S := W.ι ≫ V.ι
  let i : (g ⁻¹ᵁ W : Scheme.{u}) ⟶ Y' := (g ⁻¹ᵁ W).ι
  have hij : i ≫ g ≫ V.ι = gW ≫ j := by
    simp only [i, gW, j]
    rw [← Category.assoc, ← Category.assoc, morphismRestrict_ι]
  have hi : i = Y'.homOfLE hWV ≫ V'.ι := (Y'.homOfLE_ι hWV).symm
  -- over `g⁻¹ W` the reduction of `X` is flat with geometrically reduced fibres
  let XW := pullback f (gW ≫ j)
  let fW : XW ⟶ (g ⁻¹ᵁ W : Scheme.{u}) := pullback.snd f (gW ≫ j)
  have hXW : IsPullback (pullback.fst f (gW ≫ j)) fW f (gW ≫ j) := IsPullback.of_hasPullback _ _
  have hQ : IsPullback (pullback.snd (g ≫ V.ι) f) (pullback.fst (g ≫ V.ι) f) f (g ≫ V.ι) := (IsPullback.of_hasPullback _ _).flip
  let l : XW ⟶ Q := hQ.lift (pullback.fst f (gW ≫ j)) (fW ≫ i) (by rw [Category.assoc, hij]; exact hXW.w)
  have hl₁ : l ≫ pullback.snd (g ≫ V.ι) f = pullback.fst f (gW ≫ j) := hQ.lift_fst _ _ _
  have hl₂ : l ≫ pullback.fst (g ≫ V.ι) f = fW ≫ i := hQ.lift_snd _ _ _
  have hl : IsPullback l fW (pullback.fst (g ≫ V.ι) f) i := by
    refine IsPullback.of_right (h₁₂ := pullback.snd (g ≫ V.ι) f) (h₂₂ := g ≫ V.ι) (v₁₃ := f) ?_ hl₂ hQ
    rw [hl₁, hij]
    exact hXW
  let rW : pullback r l ⟶ XW := pullback.snd r l
  have hrW : IsPullback (pullback.fst r l) (rW ≫ fW) f' i := (IsPullback.of_hasPullback r l).paste_vert hl
  have hfV' : IsPullback (pullback.fst f' V'.ι) (pullback.snd f' V'.ι) f' V'.ι := IsPullback.of_hasPullback _ _
  have hgr : GeometricallyReduced (pullback.snd f' V'.ι) := by
    have h₁ : IsPullback (f' ⁻¹ᵁ V').ι (f' ∣_ V') f' V'.ι := (isPullback_morphismRestrict f' V').flip
    have h₂ : (h₁.isoPullback.inv ≫ f' ∣_ V') = pullback.snd f' V'.ι := by simp
    rw [← h₂]
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyReduced _ _).2 hV'r
  have hfl : Flat (pullback.snd f' V'.ι) := inferInstance
  have hlf : LocallyOfFinitePresentation (pullback.snd f' V'.ι) := inferInstance
  have h₁ : (pullback.snd f' V'.ι).IsUniversallyLocallyZeroAcyclic := localAcyclicityFlatReducedStatement _
  let m : pullback r l ⟶ pullback f' V'.ι := hfV'.lift (pullback.fst r l) ((rW ≫ fW) ≫ Y'.homOfLE hWV) (by
    rw [Category.assoc, Category.assoc, Y'.homOfLE_ι hWV]
    simpa only [Category.assoc] using hrW.w)
  have hm₁ : m ≫ pullback.fst f' V'.ι = pullback.fst r l := hfV'.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd f' V'.ι = (rW ≫ fW) ≫ Y'.homOfLE hWV := hfV'.lift_snd _ _ _
  have hm : IsPullback m (rW ≫ fW) (pullback.snd f' V'.ι) (Y'.homOfLE hWV) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f' V'.ι) (h₂₂ := V'.ι) (v₁₃ := f') ?_ hm₂ hfV'
    rw [hm₁, ← hi]
    exact hrW
  have h₂ : (rW ≫ fW).IsUniversallyLocallyZeroAcyclic := h₁.of_isPullback hm
  -- so `X` is universally locally `0`-acyclic over `g⁻¹ W`, and over `W`
  have hr₁ : IsClosedImmersion r := inferInstance
  have hr₂ : Surjective r := by
    refine ⟨fun x ↦ ?_⟩
    have h₃ : Set.range r = Set.univ := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      rw [← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have h₄ : x ∈ Set.range r := by
      rw [h₃]
      trivial
    exact h₄
  have hrW₁ : IsClosedImmersion rW := MorphismProperty.pullback_snd r l hr₁
  have hrW₂ : Surjective rW := MorphismProperty.pullback_snd r l hr₂
  have h₃ : fW.IsUniversallyLocallyZeroAcyclic := isUniversallyLocallyAcyclicFor_of_universallyInjective isRadicialInvariant_connectedSpace rW h₂
  have hXj : IsPullback (pullback.fst f j) (pullback.snd f j) f j := IsPullback.of_hasPullback _ _
  let n : XW ⟶ pullback f j := hXj.lift (pullback.fst f (gW ≫ j)) (fW ≫ gW) (by rw [Category.assoc]; exact hXW.w)
  have hn₁ : n ≫ pullback.fst f j = pullback.fst f (gW ≫ j) := hXj.lift_fst _ _ _
  have hn₂ : n ≫ pullback.snd f j = fW ≫ gW := hXj.lift_snd _ _ _
  have hn : IsPullback n fW (pullback.snd f j) gW := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f j) (h₂₂ := j) (v₁₃ := f) ?_ hn₂ hXj
    rw [hn₁]
    exact hXW
  have h₄ : (pullback.snd f j).IsUniversallyLocallyZeroAcyclic := isUniversallyLocallyAcyclicFor_of_isIntegralHom_base isRadicialInvariant_connectedSpace hn h₃
  refine ⟨j.opensRange, ?_, isUniversallyLocallyAcyclicFor_opensRange hXj h₄⟩
  obtain ⟨w, hw⟩ := hW
  exact ⟨j ⟨w, hw⟩, ⟨w, hw⟩, rfl⟩

end SGA.SGA1.ExposeXIII
