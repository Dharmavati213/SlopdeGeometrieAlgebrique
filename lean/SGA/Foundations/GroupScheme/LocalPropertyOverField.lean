/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import SGA.Foundations.GroupScheme.HomomorphismsOverField
import SGA.Foundations.GroupScheme.Quotient
import SGA.Foundations.GroupScheme.Translation
import Mathlib.AlgebraicGeometry.FunctionField
import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.PointwiseBaseChange

/-!
# Local properties of homomorphisms of group schemes over a field

Let `k` be a field, `G` a group scheme locally of finite type over `k`, and `u : G ⟶ H` a
homomorphism of group schemes. If `u` has a property at one point, it has it everywhere.

* `AlgebraicGeometry.HoldsAt P f x`: the morphism `f` has property `P` on an open neighbourhood of
  `x`.
* `GroupScheme.forall_of_holdsAt`: if `u` has property `P` at one point, it has property `P`. Here
  `P` is local on the source, stable under base change, and descends along faithfully flat
  quasi-compact morphisms.
* `GroupScheme.flat_of_isFlatAt`: if `u` is flat at one point (that is, the map of local rings is
  flat), then `u` is flat. No finiteness is needed for `G`.

## References

* SGA 3, Exposé VI_B, 1.3.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

/-- The morphism `f` has property `P` on an open neighbourhood of `x`. -/
def HoldsAt (P : MorphismProperty Scheme.{u}) {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ P (U.ι ≫ f)

namespace HoldsAt

variable {P : MorphismProperty Scheme.{u}} {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y}

lemma isOpen_setOf : IsOpen {x | HoldsAt P f x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U, hxU, hU⟩
  exact ⟨U, fun y hy ↦ ⟨U, hy, hU⟩, U.isOpen, hxU⟩

lemma of_prop [IsZariskiLocalAtSource P] (hf : P f) (x : X) : HoldsAt P f x :=
  ⟨⊤, trivial, IsZariskiLocalAtSource.comp hf _⟩

/-- If `P` is local on the source, `f` has property `P` iff it has this property at every point. -/
lemma forall_iff [IsZariskiLocalAtSource P] : (∀ x, HoldsAt P f x) ↔ P f := by
  refine ⟨fun h ↦ ?_, fun h x ↦ of_prop h x⟩
  choose U hx hU using h
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := P) (X.openCoverOfIsOpenCover U ?_)).mpr
    fun x ↦ hU x
  exact TopologicalSpace.IsOpenCover.mk
    (top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)

lemma of_comp_isOpenImmersion {g : X' ⟶ X} [IsOpenImmersion g] [P.RespectsIso] {x : X'}
    (h : HoldsAt P (g ≫ f) x) : HoldsAt P f (g x) := by
  obtain ⟨U, hxU, hU⟩ := h
  refine ⟨g ''ᵁ U, ⟨x, hxU, rfl⟩, ?_⟩
  have : (g.isoImage U).hom ≫ (g ''ᵁ U).ι ≫ f = U.ι ≫ g ≫ f := by
    rw [← Category.assoc, Scheme.Hom.isoImage_hom_ι, Category.assoc]
  rwa [← P.cancel_left_of_respectsIso (g.isoImage U).hom, this]

/-- The property at a point is stable under base change. -/
lemma of_isPullback [P.IsStableUnderBaseChange] {p : X' ⟶ X} {f' : X' ⟶ Y'} {q : Y' ⟶ Y}
    (h : IsPullback p f' f q) {x' : X'} (hx : HoldsAt P f (p x')) : HoldsAt P f' x' := by
  obtain ⟨U, hxU, hU⟩ := hx
  refine ⟨p ⁻¹ᵁ U, hxU, ?_⟩
  have h1 := (isPullback_morphismRestrict p U).paste_vert h
  exact MorphismProperty.of_isPullback h1 hU

/-- The property at a point is invariant under isomorphisms. -/
lemma of_isIso [P.IsStableUnderBaseChange] {α : X ⟶ X} {β : Y ⟶ Y} [IsIso α] [IsIso β]
    (h : α ≫ f = f ≫ β) {x : X} (hx : HoldsAt P f (α x)) : HoldsAt P f x :=
  of_isPullback (IsPullback.of_horiz_isIso ⟨h⟩) hx

end HoldsAt

namespace GroupScheme

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {G H : Over (Spec (.of K))} [GrpObj G] [GrpObj H]
  (u : G ⟶ H) [IsMonHom u]

/-- Over an algebraically closed field: an open subset of a group scheme locally of finite type,
which is not empty and is stable under translations, is everything. -/
lemma eq_univ_of_translation [LocallyOfFiniteType G.hom] {V : Set G.left} (hV : IsOpen V)
    (hne : V.Nonempty) (hinv : ∀ (g : 𝟙_ (Over (Spec (.of K))) ⟶ G) (x : G.left),
      (leftTranslation g).hom.left x ∈ V → x ∈ V) : V = Set.univ := by
  have hJ : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  by_contra hVne
  have hcl : IsClosed Vᶜ := hV.isClosed_compl
  obtain ⟨x, hxV, hx⟩ : (Vᶜ ∩ closedPoints G.left).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    have := closure_inter_closedPoints hcl
    rw [he, closure_empty] at this
    exact hVne (Set.compl_empty_iff.mp this.symm)
  obtain ⟨y, rfl⟩ := exists_pt_eq (G := G) hx
  obtain ⟨g, hg⟩ := exists_pt_mem (G := G) hV hne
  refine hxV (hinv (g * y⁻¹) _ ?_)
  rwa [← pt_comp, comp_leftTranslation_hom, inv_mul_cancel_right]

/-- Over an algebraically closed field: a property which holds at one point holds at all points. -/
lemma holdsAt_of_isAlgClosed [LocallyOfFiniteType G.hom] {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {x : G.left} (hx : HoldsAt P u.left x) (y : G.left) :
    HoldsAt P u.left y := by
  have h : {y | HoldsAt P u.left y} = Set.univ := by
    refine eq_univ_of_translation HoldsAt.isOpen_setOf ⟨x, hx⟩ fun g z hz ↦ ?_
    have : IsIso (leftTranslation g).hom.left := (Over.forget _).map_isIso (leftTranslation g).hom
    have : IsIso (leftTranslation (g ≫ u)).hom.left :=
      (Over.forget _).map_isIso (leftTranslation (g ≫ u)).hom
    exact HoldsAt.of_isIso (β := (leftTranslation (g ≫ u)).hom.left)
      (by rw [← Over.comp_left, leftTranslation_hom_comp, Over.comp_left]) hz
  exact h.ge (Set.mem_univ y)

end AlgClosed

section Field

variable {k : Type u} [Field k] {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]
  (u : G ⟶ H) [IsMonHom u]

/-- The projection `X_K ⟶ X`, for a field extension `K` of `k`, is faithfully flat and
quasi-compact. -/
lemma fpqc_pullback_fst_algebraMap (K : Type u) [Field K] [Algebra k K]
    (X : Over (Spec (.of k))) :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Let `G` be a group scheme locally of finite type over a field, and `u : G ⟶ H` a homomorphism
of group schemes. If `u` has property `P` at one point, it has property `P`. -/
theorem forall_of_holdsAt [LocallyOfFiniteType G.hom] {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [IsZariskiLocalAtSource P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] {x : G.left}
    (hx : HoldsAt P u.left x) : P u.left := by
  let K := AlgebraicClosure k
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hsq := isPullback_pullback_map_left f u
  let v : (Over.pullback f).obj G ⟶ (Over.pullback f).obj H := (Over.pullback f).map u
  have hG : LocallyOfFiniteType ((Over.pullback f).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom f))
  let _ : GrpObj ((Over.pullback f).obj G) := GroupScheme.grpObjPullbackObj f G
  let _ : GrpObj ((Over.pullback f).obj H) := GroupScheme.grpObjPullbackObj f H
  have hvm : IsMonHom v := GroupScheme.isMonHom_pullback_map f u
  obtain ⟨x', hx'⟩ := (fpqc_pullback_fst_algebraMap K G).1.1.surj x
  have hv : P v.left := by
    refine HoldsAt.forall_iff.mp fun y ↦
      holdsAt_of_isAlgClosed v (x := x') (HoldsAt.of_isPullback hsq ?_) y
    rw [hx']
    exact hx
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hsq.flip
    (fpqc_pullback_fst_algebraMap K H) hv

/-- Let `u : G ⟶ H` be a homomorphism of group schemes over a field. If `u` is flat at one point
(the map of local rings is flat), then `u` is flat. -/
theorem flat_of_isFlatAt {x : G.left} (hx : (u.left.stalkMap x).hom.Flat) : Flat u.left := by
  refine Flat.of_stalkMap _ fun y ↦ ?_
  refine mem_locus_of_hom_eq u @Flat (fun {X Y} f ↦ {x | (f.stalkMap x).hom.Flat})
    (fun {X' Y' p f' q} h hq x' ↦ ?_) inferInstance ?_ hx
  · have : Flat q := hq
    exact isFlatAt_iff_of_isPullback h x'
  · have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    exact Subsingleton.elim _ _

/-- Let `u : G ⟶ H` be a homomorphism of group schemes over a field. If `u` is flat on a nonempty
open subset, then `u` is flat. -/
theorem flat_of_holdsAt {x : G.left} (hx : HoldsAt @Flat u.left x) : Flat u.left := by
  obtain ⟨U, hxU, hU⟩ := hx
  exact flat_of_isFlatAt u (isFlatAt_of_flat_comp_ι u.left hU hxU)

/-- Let `u : G ⟶ H` be a homomorphism of group schemes over a field, with `H` reduced. If a generic
point of `H` is in the image of `u`, then `u` is flat. -/
theorem flat_of_genericPoint_mem_range [IsReduced H.left] {x : G.left}
    (hx : u.left x ∈ genericPoints H.left) : Flat u.left := by
  refine flat_of_isFlatAt u (x := x) ?_
  have hF := isField_stalk_of_closure_mem_irreducibleComponents H.left (u.left x) hx
  algebraize [(u.left.stalkMap x).hom]
  let _ := hF.toField
  exact (inferInstance : Module.Flat (H.left.presheaf.stalk (u.left x)) (G.left.presheaf.stalk x))

end Field

end GroupScheme

end AlgebraicGeometry
