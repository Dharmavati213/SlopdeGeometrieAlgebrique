/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.ComponentPoints

/-!
# SGA 1, IX.5.1: the fundamental group by descent, with generators and relations

Let `g : S' ⟶ S` be an effective descent morphism for étale coverings, `S` connected, and suppose
that the connected components of `S'`, `S'' = S' ×_S S'` and `S''' = S' ×_S S' ×_S S'` are open.
Choose a geometric point in every component of `S'`, `S''`, `S'''` (`ComponentPoints`), the classes
of paths of IX.5 (`DescentPaths`, which exist by `nonempty_descentPaths`), a base component `s₀` of
`S'`, and for every component `s'` of `S'` a walk from `s₀` to `s'` in the graph with vertices the
components of `S'` and edges the components of `S''` (it exists by `nonempty_descentWalk`). Then:

* `isGaloisTypeCompletion_etaleDescentHom`, `galoisTypeGroupEquivEtaleFundamentalGroup` (IX.5.1):
  `π₁(S)` is the group of Galois type with generators the `π_{s'}` and the `g_{s''}`, and SGA's
  relations a), b), c);
* `isTopologicallyFG_etaleFundamentalGroup_of_effectiveDescent` (IX.5.2): if `S'` and `S''` have
  finitely many components and the fundamental groups of the components of `S'` are topologically
  finitely generated, so is `π₁(S)`.

In SGA the walk is a single edge `s̄' ∈ E''` with `q₁(s̄') = s'₀`, `q₂(s̄') = s'`, which need not
exist (see the footnote to IX.5.1 and the module docstring of `DescentGroup`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open ExposeV (FEt finiteEtaleHom etaleFundamentalGroup)

/-- IX.5: a class of paths between the image of a geometric point and the chosen geometric point of
its component. -/
theorem ComponentPoints.nonempty_iso_pullback {T T' : Scheme.{u}}
    [DiscreteTopology (ConnectedComponents T')] {E' : Type u} (p' : ComponentPoints T' E')
    (f : T ⟶ T') {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ T) (i : E')
    (hi : i = p'.index (f (centre t))) :
    Nonempty (ExposeV.FEt.pullback f ⋙ ExposeV.FEt.fiber Ω t ≅ p'.fiber i) := by
  subst hi
  obtain ⟨γ⟩ := p'.nonempty_iso_fiber (p'.index (f (centre t))) (t ≫ f) (by
    rw [centre_comp, p'.comp_index])
  exact ⟨ExposeV.FEt.pullbackFiberIso Ω f t ≪≫ γ⟩

section Scheme

variable {S S' : Scheme.{u}} (g : S' ⟶ S) {E' E'' E''' : Type u}
  (p' : ComponentPoints S' E') (p'' : ComponentPoints (pullback g g) E'')
  (p''' : ComponentPoints (pullback (pullback.snd g g) (pullback.fst g g)) E''')

/-- IX.5: a choice of classes of paths between the images of the chosen geometric points of the
components of `S''` and `S'''` and the chosen geometric points of `S'` and `S''`. -/
abbrev DescentPaths : Type _ := (fetDescentDiagram g).PathData p'.fiber p''.fiber p'''.fiber

lemma mk_eq_mk_of_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) {x x' : X}
    (h : (ConnectedComponents.mk x : ConnectedComponents X) = ConnectedComponents.mk x') :
    (ConnectedComponents.mk (f x) : ConnectedComponents Y) = ConnectedComponents.mk (f x') := by
  rw [ConnectedComponents.coe_eq_coe'] at h ⊢
  exact hf.image_connectedComponent_subset x' (Set.mem_image_of_mem f h)

variable [DiscreteTopology (ConnectedComponents S')]
  [DiscreteTopology (ConnectedComponents ↥(pullback g g))]

/-- IX.5: the classes of paths exist. -/
theorem nonempty_descentPaths : Nonempty (DescentPaths g p' p'' p''') := by
  let q₁ (k : E'') : E' := p'.index (pullback.fst g g (centre (p''.pt k)))
  let q₂ (k : E'') : E' := p'.index (pullback.snd g g (centre (p''.pt k)))
  let q₂₁ (t : E''') : E'' := p''.index (tripleProj₂₁ g (centre (p'''.pt t)))
  let q₃₂ (t : E''') : E'' := p''.index (tripleProj₃₂ g (centre (p'''.pt t)))
  let q₃₁ (t : E''') : E'' := p''.index (tripleProj₃₁ g (centre (p'''.pt t)))
  have h (f : pullback g g ⟶ S') (x : ↥(pullback g g)) :
      p'.index (f (centre (p''.pt (p''.index x)))) = p'.index (f x) :=
    p'.index_eq (mk_eq_mk_of_continuous f.continuous (p''.mk_centre_index x))
  have hcomp {f₁ f₂ : pullback (pullback.snd g g) (pullback.fst g g) ⟶ pullback g g}
      {a b : pullback g g ⟶ S'} (e : f₁ ≫ a = f₂ ≫ b) (t : E''') :
      p'.index (a (centre (p''.pt (p''.index (f₁ (centre (p'''.pt t))))))) =
        p'.index (b (centre (p''.pt (p''.index (f₂ (centre (p'''.pt t))))))) := by
    rw [h, h, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e]
  have hd₁ (k : E'') := p'.nonempty_iso_pullback (pullback.fst g g) (p''.pt k) (q₁ k) rfl
  have hd₂ (k : E'') := p'.nonempty_iso_pullback (pullback.snd g g) (p''.pt k) (q₂ k) rfl
  have hd₂₁ (t : E''') := p''.nonempty_iso_pullback (tripleProj₂₁ g) (p'''.pt t) (q₂₁ t) rfl
  have hd₃₂ (t : E''') := p''.nonempty_iso_pullback (tripleProj₃₂ g) (p'''.pt t) (q₃₂ t) rfl
  have hd₃₁ (t : E''') := p''.nonempty_iso_pullback (tripleProj₃₁ g) (p'''.pt t) (q₃₁ t) rfl
  exact ⟨{
    q₁ := q₁
    q₂ := q₂
    q₂₁ := q₂₁
    q₃₂ := q₃₂
    q₃₁ := q₃₁
    h₁ := fun t ↦ hcomp (pullback.lift_fst _ _ _).symm t
    h₂ := fun t ↦ hcomp pullback.condition t
    h₃ := fun t ↦ hcomp (pullback.lift_snd _ _ _) t
    d₁ := fun k ↦ (hd₁ k).some
    d₂ := fun k ↦ (hd₂ k).some
    d₂₁ := fun t ↦ (hd₂₁ t).some
    d₃₂ := fun t ↦ (hd₃₂ t).some
    d₃₁ := fun t ↦ (hd₃₁ t).some }⟩

variable [DiscreteTopology (ConnectedComponents ↥(pullback (pullback.snd g g) (pullback.fst g g)))]

instance fiberFunctor_pullback_fiber [ConnectedSpace S] (i : E') :
    FiberFunctor (ExposeV.FEt.pullback g ⋙ p'.fiber i) :=
  ExposeV.fiberFunctor_of_iso (ExposeV.FEt.pullbackFiberIso (p'.Ω i) g (p'.pt i)).symm

variable {g p' p'' p'''} (P : DescentPaths g p' p'' p''')

include P in
/-- IX.5: if `S` is connected, the graph with vertices the components of `S'` and edges the
components of `S''` is connected. So the walks used in IX.5.1 exist. -/
theorem nonempty_descentWalk [ConnectedSpace S] [(fetComparison g).EssSurj] (s₀ s : E') :
    Nonempty (DescentWalk P.q₁ P.q₂ s₀ s) :=
  have := fiberFunctor_pullback_fiber g p'
  P.nonempty_walk (ExposeV.FEt.pullback g) (fetCanonicalDatum g) s₀
    (isCocycle_fetCanonicalDatum g) p'.isMultiFiber p''.isMultiFiber.toIsFullFiber
    p'''.isMultiFiber.toIsFaithfulFiber s

variable (s₀ : E') (W : ∀ s, DescentWalk P.q₁ P.q₂ s₀ s)

/-- IX.5: the canonical homomorphism to `π₁(S)` from the group with generators the `π_{s'}` and the
`g_{s''}`, and the relations a), b), c). -/
noncomputable def etaleDescentHom :
    (P.groupData s₀ W).Grp →* etaleFundamentalGroup (p'.Ω s₀) (p'.pt s₀ ≫ g) :=
  (autPullbackFiberContinuousMulEquiv g (p'.Ω s₀) (p'.pt s₀)).toMulEquiv.toMonoidHom.comp
    (P.descentHom (ExposeV.FEt.pullback g) (fetCanonicalDatum g) s₀ W
      (isCocycle_fetCanonicalDatum g))

/-- **IX.5.1.** Let `g : S' ⟶ S` be an effective descent morphism for étale coverings (full and
essentially surjective comparison functor suffice), `S` connected, and suppose that the connected
components of `S'`, `S''`, `S'''` are open. Then `π₁(S)`, at the image of the geometric point of
the component `s₀` of `S'`, is the group of Galois type generated by the `π_{s'}` and the `g_{s''}`,
subject to the relations a), b), c).

Difference with SGA: relation b) uses walks from `s₀` to `s'` in the graph of components instead
of edges `s̄'`, which need not exist (footnote to IX.5.1). If `W` consists of edges
(`DescentWalk.ofEdge`), relation b) is SGA's `g_{s̄'} = g_{s̄'₀}`. -/
theorem isGaloisTypeCompletion_etaleDescentHom [ConnectedSpace S] [(fetComparison g).EssSurj]
    [(fetComparison g).Full] :
    IsGaloisTypeCompletion (P.groupData s₀ W).vertex (etaleDescentHom P s₀ W) := by
  have := fiberFunctor_pullback_fiber g p' s₀
  exact (P.isGaloisTypeCompletion_descentHom (ExposeV.FEt.pullback g) (fetCanonicalDatum g) s₀ W
    (isCocycle_fetCanonicalDatum g) p'.isMultiFiber p''.isMultiFiber.toIsFullFiber
    p'''.isMultiFiber.toIsFaithfulFiber).comp_equiv _

/-- **IX.5.1**, as an isomorphism of topological groups with the limit of the finite quotients. -/
noncomputable def galoisTypeGroupEquivEtaleFundamentalGroup [ConnectedSpace S]
    [(fetComparison g).EssSurj] [(fetComparison g).Full] :
    GaloisTypeGroup (P.groupData s₀ W).vertex ≃ₜ*
      etaleFundamentalGroup (p'.Ω s₀) (p'.pt s₀ ≫ g) :=
  (isGaloisTypeCompletion_etaleDescentHom P s₀ W).galoisTypeGroupEquiv

end Scheme

section FinitelyGenerated

variable {S S' : Scheme.{u}} (g : S' ⟶ S)

/-- Topological finite generation is invariant under isomorphisms of topological groups. -/
lemma isTopologicallyFG_of_equiv {Γ Γ' : Type*} [Group Γ] [TopologicalSpace Γ] [Group Γ']
    [TopologicalSpace Γ'] (h : ExposeXIII.IsTopologicallyFG Γ) (e : Γ ≃ₜ* Γ') :
    ExposeXIII.IsTopologicallyFG Γ' := by
  classical
  obtain ⟨t, ht⟩ := h
  refine ⟨t.image e, ?_⟩
  have himage : ((Subgroup.closure (↑(t.image e) : Set Γ') : Subgroup Γ') : Set Γ') =
      e '' ((Subgroup.closure (t : Set Γ) : Subgroup Γ) : Set Γ) := by
    rw [Finset.coe_image]
    exact congrArg SetLike.coe (MonoidHom.map_closure e.toMulEquiv.toMonoidHom (t : Set Γ)).symm
  rw [himage]
  exact e.surjective.denseRange.dense_image e.continuous ht

/-- The source of a descent morphism for étale coverings of a non-empty scheme is not empty. -/
lemma nonempty_of_full_fetComparison [Nonempty S] [(fetComparison g).Full] : Nonempty S' := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have : IsEmpty ↥(pullback g g) := Function.isEmpty (pullback.fst g g)
  let X : FEt S := MorphismProperty.Over.mk ⊤ (𝟙 S) (MorphismProperty.id_mem _ _)
  let Y : FEt S := emptyCover S
  have : IsEmpty ((ExposeV.FEt.pullback g).obj X).left :=
    have : S' → False := fun x ↦ hempty.false x
    ⟨fun x ↦ this (((ExposeV.FEt.pullback g).obj X).hom x)⟩
  have h1 := isInitialOfIsEmptyLeft ((ExposeV.FEt.pullback g).obj X)
  have : IsEmpty ((fetDescentDiagram g).p₁.obj ((ExposeV.FEt.pullback g).obj X)).left :=
    have h : ↥(pullback g g) → False := fun x ↦ IsEmpty.false x
    ⟨fun x ↦ h (((fetDescentDiagram g).p₁.obj ((ExposeV.FEt.pullback g).obj X)).hom x)⟩
  have h2 := isInitialOfIsEmptyLeft
    ((fetDescentDiagram g).p₁.obj ((ExposeV.FEt.pullback g).obj X))
  let m : (fetComparison g).obj X ⟶ (fetComparison g).obj Y :=
    ⟨h1.to ((ExposeV.FEt.pullback g).obj Y), h2.hom_ext _ _⟩
  have : IsEmpty Y.left := (inferInstance : IsEmpty (∅ : Scheme.{u}))
  exact (Function.isEmpty ((fetComparison g).preimage m).left).false (Classical.arbitrary S)

/-- **IX.5.2.** Let `g : S' ⟶ S` be an effective descent morphism for étale coverings, with `S`
connected. Suppose that `S'` and `S''` have finitely many connected components and those of `S'''`
are open, and that the fundamental groups of the components of `S'` are topologically finitely
generated. Then the fundamental group of `S` is topologically finitely generated.

The fundamental group of the component of `S'` that contains the geometric point `s'` is taken in
SGA's form, as the automorphism group of the fibre functor at `s'` of the étale coverings of `S'`.
It is the fundamental group of the component as a scheme (`ComponentPoints.surjective_autMap` and
`ComponentPoints.injective_autMap`). -/
theorem isTopologicallyFG_etaleFundamentalGroup_of_effectiveDescent [ConnectedSpace S]
    [(fetComparison g).IsEquivalence] [Finite (ConnectedComponents S')]
    [Finite (ConnectedComponents ↥(pullback g g))]
    [DiscreteTopology (ConnectedComponents ↥(pullback (pullback.snd g g) (pullback.fst g g)))]
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ S'),
      ExposeXIII.IsTopologicallyFG (etaleFundamentalGroup Ω s'))
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    ExposeXIII.IsTopologicallyFG (etaleFundamentalGroup Ω s) := by
  obtain ⟨p'⟩ := ComponentPoints.nonempty S'
  obtain ⟨p''⟩ := ComponentPoints.nonempty (pullback g g)
  obtain ⟨p'''⟩ := ComponentPoints.nonempty (pullback (pullback.snd g g) (pullback.fst g g))
  obtain ⟨P⟩ := nonempty_descentPaths g p' p'' p'''
  have hne : Nonempty S' := nonempty_of_full_fetComparison g
  let s₀ : ConnectedComponents S' := ConnectedComponents.mk hne.some
  let W (s) := (nonempty_descentWalk P s₀ s).some
  have hG := DescentGroupData.isTopologicallyFG_of_isGaloisTypeCompletion
    (isGaloisTypeCompletion_etaleDescentHom P s₀ W) (fun i ↦ h (p'.Ω i) (p'.pt i))
  obtain ⟨e⟩ := etaleFundamentalGroup.nonempty_continuousMulEquiv (p'.Ω s₀) Ω (p'.pt s₀ ≫ g) s
  exact isTopologicallyFG_of_equiv hG e

end FinitelyGenerated

end SGA.SGA1.ExposeIX

