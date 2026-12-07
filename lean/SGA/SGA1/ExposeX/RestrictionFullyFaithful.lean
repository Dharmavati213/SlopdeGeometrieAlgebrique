/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.FundamentalGroupDescent

/-!
# SGA 1, Exposé X, 2.10–2.11: what a full inverse image functor gives

In X.2.10–2.11 and in the Lefschetz theorem X.2.13, the object of study is a morphism
`i : Y ⟶ X` (a hyperplane section) and the inverse image functor `X' ↦ X' ×_X Y` from the étale
coverings of `X` to those of `Y`. SGA derives the three conclusions of X.2.10–2.11 from one
another by the dictionary of V.6.9. This file proves that dictionary for schemes, for an
arbitrary morphism `i : Y ⟶ X` with `X` connected:

* `connectedSpace_of_full_of_faithful_pullback`: if the inverse image functor is fully faithful,
  `Y` is connected;
* `connectedSpace_pullback_of_full`: if `Y` is connected and the functor is full, the inverse
  image `X' ×_X Y` of a connected étale covering `X'` of `X` is connected (the conclusion of
  X.2.11);
* `surjective_map_of_full`: under the same hypotheses `π₁(Y) → π₁(X)` is surjective (the
  conclusion of X.2.10);
* `bijective_map_of_isEquivalence`: if the functor is an equivalence, `π₁(Y) → π₁(X)` is bijective
  (the conclusion of X.2.13).

The first statement is not in V.6.9, which starts from two Galois categories: here `Y` is not
known to be connected beforehand.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeX

open SGA.SGA1.ExposeV

variable {X Y : Scheme.{u}}

/-- A morphism `g : X ⟶ X ⨿ X` whose image lies in the image of an open immersion `j` which is a
section of the codiagonal, and which is itself a section of the codiagonal, is `j`. -/
private lemma eq_of_range_subset (j g : X ⟶ X ⨿ X) [IsOpenImmersion j]
    (hj : j ≫ coprod.desc (𝟙 X) (𝟙 X) = 𝟙 X) (hg : g ≫ coprod.desc (𝟙 X) (𝟙 X) = 𝟙 X)
    (h : Set.range g ⊆ Set.range j) : g = j := by
  have h1 : IsOpenImmersion.lift j g h = 𝟙 X :=
    calc IsOpenImmersion.lift j g h
        = IsOpenImmersion.lift j g h ≫ j ≫ coprod.desc (𝟙 X) (𝟙 X) := by
          rw [hj, Category.comp_id]
      _ = g ≫ coprod.desc (𝟙 X) (𝟙 X) := by rw [IsOpenImmersion.lift_fac_assoc]
      _ = 𝟙 X := hg
  rw [← IsOpenImmersion.lift_fac j g h, h1, Category.id_comp]

/-- A section of the codiagonal `X ⨿ X ⟶ X` over a connected scheme is one of the two
inclusions. -/
private lemma eq_inl_or_eq_inr [ConnectedSpace X] (g : X ⟶ X ⨿ X)
    (hg : g ≫ coprod.desc (𝟙 X) (𝟙 X) = 𝟙 X) : g = coprod.inl ∨ g = coprod.inr := by
  have hc := isCompl_range_inl_inr X X
  have hopen : IsOpen (Set.range (coprod.inl : X ⟶ X ⨿ X)) :=
    (coprod.inl : X ⟶ X ⨿ X).isOpenEmbedding.isOpen_range
  have hclosed : IsClosed (Set.range (coprod.inl : X ⟶ X ⨿ X)) := by
    rw [← isOpen_compl_iff, hc.compl_eq]
    exact (coprod.inr : X ⟶ X ⨿ X).isOpenEmbedding.isOpen_range
  have hV : IsClopen (g ⁻¹' Set.range (coprod.inl : X ⟶ X ⨿ X)) :=
    ⟨hclosed.preimage g.continuous, hopen.preimage g.continuous⟩
  rcases isClopen_iff.mp hV with h | h
  · right
    refine eq_of_range_subset coprod.inr g (coprod.inr_desc _ _) hg ?_
    rintro _ ⟨x, rfl⟩
    rw [← hc.compl_eq]
    exact fun hx ↦ (Set.eq_empty_iff_forall_notMem.mp h x) hx
  · left
    refine eq_of_range_subset coprod.inl g (coprod.inl_desc _ _) hg ?_
    rintro _ ⟨x, rfl⟩
    exact (Set.eq_univ_iff_forall.mp h x)

/-- The trivial étale covering `X ⟶ X`. -/
private noncomputable def trivialCovering (X : Scheme.{u}) : FEt X :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) ⟨inferInstance, inferInstance⟩

variable (i : Y ⟶ X)

/-- X.2.10, the connectedness of `Y`, in general form: let `i : Y ⟶ X` be a morphism to a
connected scheme such that the inverse image functor from the étale coverings of `X` to those of
`Y` is fully faithful. Then `Y` is connected. (The sections of `Y ⨿ Y ⟶ Y`, that is the open
and closed subsets of `Y`, come from sections of `X ⨿ X ⟶ X`.) -/
theorem connectedSpace_of_full_of_faithful_pullback [ConnectedSpace X]
    [(FEt.pullback i).Full] [(FEt.pullback i).Faithful] : ConnectedSpace Y := by
  let T : FEt X := trivialCovering X
  let D : FEt X := FEt.coprodObj T T
  let inl : T ⟶ D := (FEt.coprodCofan T T).inl
  let inr : T ⟶ D := (FEt.coprodCofan T T).inr
  let A : FEt Y := (FEt.pullback i).obj T
  -- the two inclusions stay disjoint after base change
  have hfst (φ : T ⟶ D) : ((FEt.pullback i).map φ).left ≫ pullback.fst D.hom i =
      pullback.fst T.hom i ≫ φ.left := pullback.lift_fst _ _ _
  have hne (p : A.left) :
      ((FEt.pullback i).map inl).left p ≠ ((FEt.pullback i).map inr).left p := by
    intro h
    have h' := congrArg (pullback.fst D.hom i) h
    have h1 : pullback.fst D.hom i (((FEt.pullback i).map inl).left p) =
        (coprod.inl : X ⟶ X ⨿ X) (pullback.fst T.hom i p) :=
      congrArg (fun φ : A.left ⟶ D.left ↦ φ p) (hfst inl)
    have h2 : pullback.fst D.hom i (((FEt.pullback i).map inr).left p) =
        (coprod.inr : X ⟶ X ⨿ X) (pullback.fst T.hom i p) :=
      congrArg (fun φ : A.left ⟶ D.left ↦ φ p) (hfst inr)
    exact inl_ne_inr X X _ _ (h1.symm.trans (h'.trans h2))
  -- it suffices to see that the base change of the trivial covering is connected
  suffices h : ConnectedSpace A.left by
    have hiso : IsIso (pullback.snd T.hom i) := by
      have : IsIso T.hom := inferInstanceAs (IsIso (𝟙 X))
      infer_instance
    have : ConnectedSpace ↥(pullback T.hom i) := h
    exact (pullback.snd T.hom i).homeomorph.surjective.connectedSpace
      (pullback.snd T.hom i).continuous
  refine connectedSpace_iff_clopen.mpr ⟨?_, fun s hs ↦ ?_⟩
  · -- `Y` is not empty: otherwise the two inclusions would have the same inverse image
    by_contra hA
    rw [not_nonempty_iff] at hA
    have h : (FEt.pullback i).map inl = (FEt.pullback i).map inr :=
      (FEt.isInitialOfIsEmpty A).hom_ext _ _
    have h' := congrArg (fun φ : T ⟶ D ↦ φ.left) ((FEt.pullback i).map_injective h)
    obtain ⟨x⟩ : Nonempty X := inferInstance
    exact inl_ne_inr X X x x (congrArg (fun φ : X ⟶ X ⨿ X ↦ φ x) h')
  · -- an open and closed subset `s` defines a section of `Y ⨿ Y ⟶ Y`, hence of `X ⨿ X ⟶ X`
    let U : A.left.Opens := ⟨s, hs.isOpen⟩
    let V : A.left.Opens := ⟨sᶜ, hs.compl.isOpen⟩
    have hUV : IsCompl U V := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      constructor <;> ext x <;> simp [U, V]
    have hc := FEt.restrictIsColimit A U V hs.isClosed hs.compl.isClosed hUV
    let c : BinaryCofan (FEt.restrict A U hs.isClosed) (FEt.restrict A V hs.compl.isClosed) :=
      BinaryCofan.mk (FEt.restrictι A U hs.isClosed ≫ (FEt.pullback i).map inl)
        (FEt.restrictι A V hs.compl.isClosed ≫ (FEt.pullback i).map inr)
    obtain ⟨g, hg⟩ := (FEt.pullback i).map_surjective (hc.desc c)
    have hU : FEt.restrictι A U hs.isClosed ≫ (FEt.pullback i).map g =
        FEt.restrictι A U hs.isClosed ≫ (FEt.pullback i).map inl :=
      hg ▸ hc.fac c ⟨WalkingPair.left⟩
    have hV : FEt.restrictι A V hs.compl.isClosed ≫ (FEt.pullback i).map g =
        FEt.restrictι A V hs.compl.isClosed ≫ (FEt.pullback i).map inr :=
      hg ▸ hc.fac c ⟨WalkingPair.right⟩
    have hgl : g.left ≫ coprod.desc (𝟙 X) (𝟙 X) = 𝟙 X := MorphismProperty.Over.w g
    rcases eq_inl_or_eq_inr (X := X) g.left hgl with h | h
    · -- the section is the first inclusion: the complement of `s` is empty
      right
      have hg' : g = inl := MorphismProperty.Over.Hom.ext h
      rw [hg'] at hV
      refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
      by_contra hp
      exact hne p (congrArg (fun φ ↦ φ.left (⟨p, hp⟩ : V)) hV)
    · left
      have hg' : g = inr := MorphismProperty.Over.Hom.ext h
      rw [hg'] at hU
      refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      exact hne p (congrArg (fun φ ↦ φ.left (⟨p, hp⟩ : U)) hU).symm

variable [ConnectedSpace X] [ConnectedSpace Y]

/-- V.6.9 for schemes: if the inverse image functor along a morphism `i : Y ⟶ X` of connected
schemes is full, it sends connected étale coverings to connected étale coverings. -/
theorem preservesIsConnected_pullback_of_full [(FEt.pullback i).Full] :
    PreservesIsConnected (FEt.pullback i) := by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have : FiberFunctor (FEt.pullback i ⋙ FEt.fiber _ (geometricPointAt Y y)) :=
    fiberFunctor_of_iso (FEt.pullbackFiberIso _ i (geometricPointAt Y y)).symm
  exact ExposeIX.preservesIsConnected_of_full (FEt.pullback i)
    (FEt.fiber _ (geometricPointAt Y y))

/-- X.2.11, in general form: let `i : Y ⟶ X` be a morphism of connected schemes such that the
inverse image functor on étale coverings is full. Then for every connected étale covering `X'`
of `X`, the induced covering `Y' = X' ×_X Y` of `Y` is connected. -/
theorem connectedSpace_pullback_of_full [(FEt.pullback i).Full] (X' : FEt X)
    [ConnectedSpace X'.left] : ConnectedSpace ↥(pullback X'.hom i) := by
  have := preservesIsConnected_pullback_of_full i
  have : IsConnected X' := FEt.isConnected_of_connectedSpace X'
  have : IsConnected ((FEt.pullback i).obj X') := PreservesIsConnected.preserves
  exact FEt.connectedSpace_of_isConnected ((FEt.pullback i).obj X')

/-- X.2.10, the surjectivity, in general form: let `i : Y ⟶ X` be a morphism of connected schemes
such that the inverse image functor on étale coverings is full. Then for every geometric point
`y` of `Y`, the homomorphism `π₁(Y, y) → π₁(X, i(y))` is surjective. -/
theorem surjective_map_of_full [(FEt.pullback i).Full] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ Y) : Function.Surjective (etaleFundamentalGroup.map Ω i y) :=
  have := preservesIsConnected_pullback_of_full i
  autMap_surjective _ _ fun _ _ ↦ PreservesIsConnected.preserves

omit [ConnectedSpace X] [ConnectedSpace Y] in
/-- V.6.10 for schemes, one direction: if the inverse image functor along `i : Y ⟶ X` is an
equivalence between the categories of étale coverings, then for every geometric point `y` of `Y`,
the homomorphism `π₁(Y, y) → π₁(X, i(y))` is bijective. -/
theorem bijective_map_of_isEquivalence [(FEt.pullback i).IsEquivalence] (Ω : Type u) [Field Ω]
    (y : Spec (.of Ω) ⟶ Y) : Function.Bijective (etaleFundamentalGroup.map Ω i y) :=
  autMap_bijective _ _

end SGA.SGA1.ExposeX
