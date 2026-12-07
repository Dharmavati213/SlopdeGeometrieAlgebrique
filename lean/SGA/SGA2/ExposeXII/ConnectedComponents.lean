/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.RestrictionFullyFaithful
import StacksFrontier.Topology.Noetherian.LocallyConnected

/-!
# `π₀` and a fully faithful inverse image of étale coverings

SGA 2 XII.3.5 derives from the Lefschetz condition (X.2.4) that `π₀(X₀) → π₀(X)` is bijective.
This file proves the general fact behind it: let `i : Y ⟶ X` be a morphism of schemes such that the
inverse image functor `X' ↦ X' ×_X Y` from the étale coverings of `X` to those of `Y` is fully
faithful. Then

* every open and closed subset of `Y` is the inverse image of an open and closed subset of `X`
  (`exists_isClopen_preimage_eq_of_full`, from fullness: open and closed subsets are sections of
  the trivial double covering);
* every nonempty open and closed subset of `X` meets the image of `Y`
  (`exists_mem_of_isClopen_of_faithful`, from faithfulness);
* if the connected components of `X` and `Y` are open (e.g. `X`, `Y` locally noetherian), the map
  `π₀(Y) → π₀(X)` is bijective (`bijective_connectedComponentsMap_of_full_of_faithful`).

This refines `SGA.SGA1.ExposeX.connectedSpace_of_full_of_faithful_pullback` (the case `X`
connected); [Stacks, Tag 0BQA] (1) is the analogous statement for an equivalence.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA2.ExposeXII

open SGA.SGA1.ExposeV

variable {X Y : Scheme.{u}} (i : Y ⟶ X)

/-- The trivial étale covering `X ⟶ X`. -/
private noncomputable def trivialCovering (X : Scheme.{u}) : FEt X :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) ⟨inferInstance, inferInstance⟩

/-- The range of `coprod.inl : X ⟶ X ⨿ X` is open and closed. -/
private lemma isClopen_range_inl (X : Scheme.{u}) :
    IsClopen (Set.range (coprod.inl : X ⟶ X ⨿ X)) := by
  have hc := isCompl_range_inl_inr X X
  refine ⟨?_, (coprod.inl : X ⟶ X ⨿ X).isOpenEmbedding.isOpen_range⟩
  rw [← isOpen_compl_iff, hc.compl_eq]
  exact (coprod.inr : X ⟶ X ⨿ X).isOpenEmbedding.isOpen_range

/-- If the inverse image functor of étale coverings along `i : Y ⟶ X` is full, every open and
closed subset of `Y` is the inverse image of an open and closed subset of `X`. The subset `s`
defines a morphism from the trivial covering of `Y` to the trivial double covering `Y ⨿ Y`, which
comes from a section `g` of `X ⨿ X ⟶ X`; then `s = i⁻¹(g⁻¹(X ⨿ ∅))`. -/
theorem exists_isClopen_preimage_eq_of_full [(FEt.pullback i).Full] {s : Set Y}
    (hs : IsClopen s) : ∃ D : Set X, IsClopen D ∧ i ⁻¹' D = s := by
  let T : FEt X := trivialCovering X
  let D : FEt X := FEt.coprodObj T T
  let inl : T ⟶ D := (FEt.coprodCofan T T).inl
  let inr : T ⟶ D := (FEt.coprodCofan T T).inr
  let A : FEt Y := (FEt.pullback i).obj T
  have hfst (φ : T ⟶ D) : ((FEt.pullback i).map φ).left ≫ pullback.fst D.hom i =
      pullback.fst T.hom i ≫ φ.left := pullback.lift_fst _ _ _
  -- the clopen subset `s` of `Y`, seen in `A.left = X ×_X Y`
  let q : A.left ⟶ Y := pullback.snd T.hom i
  have hq : pullback.fst T.hom i = q ≫ i :=
    (Category.comp_id (pullback.fst T.hom i)).symm.trans (pullback.condition (f := T.hom) (g := i))
  let s' : Set A.left := q ⁻¹' s
  have hs' : IsClopen s' := hs.preimage q.continuous
  let U : A.left.Opens := ⟨s', hs'.isOpen⟩
  let V : A.left.Opens := ⟨s'ᶜ, hs'.compl.isOpen⟩
  have hUV : IsCompl U V := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor <;> ext x <;> simp [U, V]
  have hc := FEt.restrictIsColimit A U V hs'.isClosed hs'.compl.isClosed hUV
  let c : BinaryCofan (FEt.restrict A U hs'.isClosed) (FEt.restrict A V hs'.compl.isClosed) :=
    BinaryCofan.mk (FEt.restrictι A U hs'.isClosed ≫ (FEt.pullback i).map inl)
      (FEt.restrictι A V hs'.compl.isClosed ≫ (FEt.pullback i).map inr)
  obtain ⟨g, hg⟩ := (FEt.pullback i).map_surjective (hc.desc c)
  have hU : FEt.restrictι A U hs'.isClosed ≫ (FEt.pullback i).map g =
      FEt.restrictι A U hs'.isClosed ≫ (FEt.pullback i).map inl :=
    hg ▸ hc.fac c ⟨WalkingPair.left⟩
  have hV : FEt.restrictι A V hs'.compl.isClosed ≫ (FEt.pullback i).map g =
      FEt.restrictι A V hs'.compl.isClosed ≫ (FEt.pullback i).map inr :=
    hg ▸ hc.fac c ⟨WalkingPair.right⟩
  -- the clopen subset of `X`
  let E : Set X := g.left ⁻¹' Set.range (coprod.inl : X ⟶ X ⨿ X)
  have hE : IsClopen E := (isClopen_range_inl X).preimage g.left.continuous
  -- `g` agrees with `inl` over `s'` and with `inr` off `s'`
  have hgp (φ : T ⟶ D) (p : A.left)
      (h : ((FEt.pullback i).map g).left p = ((FEt.pullback i).map φ).left p) :
      g.left (pullback.fst T.hom i p) = φ.left (pullback.fst T.hom i p) := by
    have e1 : pullback.fst D.hom i (((FEt.pullback i).map g).left p) =
        g.left (pullback.fst T.hom i p) := congrArg (fun ψ : A.left ⟶ D.left ↦ ψ p) (hfst g)
    have e2 : pullback.fst D.hom i (((FEt.pullback i).map φ).left p) =
        φ.left (pullback.fst T.hom i p) := congrArg (fun ψ : A.left ⟶ D.left ↦ ψ p) (hfst φ)
    rw [← e1, ← e2, h]
  have key (p : A.left) : p ∈ s' ↔ pullback.fst T.hom i p ∈ E := by
    constructor
    · intro hp
      have h := congrArg (fun φ ↦ φ.left (⟨p, hp⟩ : U)) hU
      have := hgp inl p h
      exact ⟨_, this.symm⟩
    · intro hp
      by_contra hp'
      have h := congrArg (fun φ ↦ φ.left (⟨p, hp'⟩ : V)) hV
      have := hgp inr p h
      obtain ⟨x, hx⟩ := hp
      exact inl_ne_inr X X x _ (hx.trans this)
  refine ⟨E, hE, Set.ext fun y ↦ ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, q p = y := by
    have : IsIso q := by
      have : IsIso T.hom := inferInstanceAs (IsIso (𝟙 X))
      change IsIso (pullback.snd T.hom i)
      infer_instance
    exact q.homeomorph.surjective y
  have hfp : pullback.fst T.hom i p = i (q p) :=
    congrArg (fun ψ : A.left ⟶ X ↦ ψ p) hq
  change i (q p) ∈ E ↔ p ∈ s'
  rw [key, hfp]
  exact Iff.rfl

/-- If the inverse image functor of étale coverings along `i : Y ⟶ X` is faithful, every nonempty
open and closed subset `D` of `X` meets the image of `Y`: otherwise the two inclusions of the
covering `D` of `X` into `D ⨿ D` would become equal over `Y`. -/
theorem exists_mem_of_isClopen_of_faithful [(FEt.pullback i).Faithful] {D : Set X}
    (hD : IsClopen D) (hne : D.Nonempty) : ∃ y : Y, i y ∈ D := by
  by_contra hmiss
  simp only [not_exists] at hmiss
  let T : FEt X := trivialCovering X
  let W : T.left.Opens := ⟨D, hD.isOpen⟩
  let B : FEt X := FEt.restrict T W hD.isClosed
  let C : FEt X := FEt.coprodObj B B
  let inl : B ⟶ C := (FEt.coprodCofan B B).inl
  let inr : B ⟶ C := (FEt.coprodCofan B B).inr
  have hB : IsEmpty ((FEt.pullback i).obj B).left := by
    refine ⟨fun p ↦ ?_⟩
    have h := congrArg (fun φ : ((FEt.pullback i).obj B).left ⟶ X ↦ φ p)
      (pullback.condition (f := B.hom) (g := i))
    have hmem : B.hom (pullback.fst B.hom i p) ∈ D := (pullback.fst B.hom i p).2
    exact hmiss _ (h ▸ hmem)
  have h : (FEt.pullback i).map inl = (FEt.pullback i).map inr :=
    (FEt.isInitialOfIsEmpty _).hom_ext _ _
  have h' := congrArg (fun φ : B ⟶ C ↦ φ.left) ((FEt.pullback i).map_injective h)
  obtain ⟨x, hx⟩ := hne
  exact inl_ne_inr B.left B.left ⟨x, hx⟩ ⟨x, hx⟩
    (congrArg (fun φ : B.left ⟶ B.left ⨿ B.left ↦ φ ⟨x, hx⟩) h')

/-- Let `i : Y ⟶ X` be a morphism of schemes whose connected components are open (for instance
locally noetherian schemes). If the inverse image functor `X' ↦ X' ×_X Y` from the étale coverings
of `X` to those of `Y` is fully faithful, then `π₀(Y) → π₀(X)` is bijective. -/
theorem bijective_connectedComponentsMap_of_full_of_faithful [LocallyConnectedSpace X]
    [LocallyConnectedSpace Y] [(FEt.pullback i).Full] [(FEt.pullback i).Faithful] :
    Function.Bijective i.continuous.connectedComponentsMap := by
  constructor
  · intro a b hab
    obtain ⟨y₁, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y₂, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      ConnectedComponents.coe_eq_coe'] at hab
    obtain ⟨E, hE, hpre⟩ := exists_isClopen_preimage_eq_of_full i
      (isClopen_connectedComponent (x := y₁))
    have h₁ : i y₁ ∈ E := by
      change y₁ ∈ i ⁻¹' E
      rw [hpre]
      exact mem_connectedComponent
    have h₂ : y₂ ∈ connectedComponent y₁ := by
      rw [← hpre]
      exact hE.connectedComponent_subset h₁ (connectedComponent_eq hab ▸ mem_connectedComponent)
    exact ConnectedComponents.coe_eq_coe'.mpr (connectedComponent_eq h₂ ▸ mem_connectedComponent)
  · intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, hy⟩ := exists_mem_of_isClopen_of_faithful i
      (isClopen_connectedComponent (x := x)) ⟨x, mem_connectedComponent⟩
    refine ⟨y, ?_⟩
    rw [Continuous.connectedComponentsMap_mk, ConnectedComponents.coe_eq_coe']
    exact hy

/-- A noetherian topological space is locally connected ([Stacks, Tag 04MF]). -/
theorem locallyConnectedSpace_of_noetherianSpace (α : Type*) [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] : LocallyConnectedSpace α :=
  TopologicalSpace.IsLocallyNoetherianSpace.locallyConnectedSpace α fun _ ↦
    ⟨Set.univ, isOpen_univ, trivial, inferInstance⟩

end SGA.SGA2.ExposeXII
