/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.KernelScheme
import SGA.SGA3.ExposeXII.BaseChange
import SGA.SGA3.ExposeXII.ConnectedFibres
import SGA.SGA3.ExposeXIX.TorusFibres

/-!
# SGA 3, Exposé XIX, 1.4 over a base: the invariants of a torus have connected fibres

Let `Q` act on a group `H` over `S` by group automorphisms, and `f : S' ⟶ S`.

* `actionBaseChange f a`: the action of `Q_{S'}` on `H_{S'}`. A point of `H_{S'}` over an `S'`-scheme `X` is a point of `H` over `X`, and
  `Q_{S'}` acts through this identification.
* `isInvariant_actionBaseChange_iff`, `rangeFunctor_baseChange`: the invariants commute with base change, `(H^Q)_{S'} = (H_{S'})^{Q_{S'}}`.
* `hasConnectedGeometricFibres_invariants`, `connectedSpace_fibre_invariants`: XIX 1.4 (ii). If `Q` is a torus and `H` is affine and smooth
  with connected fibres, the invariants `H^Q` have connected (geometric) fibres.
* `exists_invariants_of_isTorus`: XIX 1.4 (i) and (ii) together, as SGA states them, for a torus `Q`.

As in SGA, (ii) is the field case (`connectedSpace_invariants_of_isTorus`) on each geometric fibre.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXII
open CategoryTheory.PresheafGroupAction

namespace SGA.SGA3.ExposeXIX

section BaseChange

variable {S S' : Scheme.{u}} (f : S' ⟶ S) {H Q : Grp (Over S)} (a : PresheafGroupAction (yonedaGrpObj H.X) (yonedaGrpObj Q.X))

/-- The base change of an action: `Q_{S'}` acts on `H_{S'}`. A point `q` of `Q_{S'}` over an `S'`-scheme `X` is a point of `Q` over `X`,
and it acts on the points of `H_{S'}` over `X`, which are the points of `H` over `X`. -/
noncomputable def actionBaseChange :
    PresheafGroupAction (yonedaGrpObj ((GroupScheme.baseChange f).obj H).X) (yonedaGrpObj ((GroupScheme.baseChange f).obj Q).X) where
  toMulAut U := (MulAut.congr (GroupScheme.pointsMulEquiv f H.X U.unop).symm).toMonoidHom.comp
    ((a.toMulAut (op ((Over.map f).obj U.unop))).comp (GroupScheme.pointsMulEquiv f Q.X U.unop).toMonoidHom)
  map_toMulAut {U V} g q h := by
    refine (GroupScheme.pointsMulEquiv f H.X V.unop).injective ?_
    change GroupScheme.pointsMulEquiv f H.X V.unop (g.unop ≫ (GroupScheme.pointsMulEquiv f H.X U.unop).symm
        (a.act (GroupScheme.pointsMulEquiv f Q.X U.unop q) (GroupScheme.pointsMulEquiv f H.X U.unop h))) =
      GroupScheme.pointsMulEquiv f H.X V.unop ((GroupScheme.pointsMulEquiv f H.X V.unop).symm
        (a.act (GroupScheme.pointsMulEquiv f Q.X V.unop (g.unop ≫ q)) (GroupScheme.pointsMulEquiv f H.X V.unop (g.unop ≫ h))))
    rw [GroupScheme.pointsMulEquiv_comp, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, GroupScheme.pointsMulEquiv_comp,
      GroupScheme.pointsMulEquiv_comp, comp_act]

/-- `GroupScheme.pointsMulEquiv_comp`, for the points of `A_{S'}` written with `GroupScheme.baseChange`. -/
lemma pointsMulEquiv_comp_baseChange (A : Grp (Over S)) {T T' : Over S'} (h : T' ⟶ T) (x : T ⟶ ((GroupScheme.baseChange f).obj A).X) :
    GroupScheme.pointsMulEquiv f A.X T' (h ≫ x : T' ⟶ ((GroupScheme.baseChange f).obj A).X) =
      (Over.map f).map h ≫ GroupScheme.pointsMulEquiv f A.X T x :=
  GroupScheme.pointsMulEquiv_comp f A.X h x

/-- The action of `Q_{S'}` on `H_{S'}`, on points: it is the action of `Q` on `H`. -/
lemma pointsMulEquiv_act {X : Over S'} (q : X ⟶ ((GroupScheme.baseChange f).obj Q).X) (h : X ⟶ ((GroupScheme.baseChange f).obj H).X) :
    GroupScheme.pointsMulEquiv f H.X X ((actionBaseChange f a).act q h) =
      a.act (GroupScheme.pointsMulEquiv f Q.X X q) (GroupScheme.pointsMulEquiv f H.X X h) :=
  MulEquiv.apply_symm_apply _ _

/-- A point of `H_{S'}` is invariant under `Q_{S'}` iff it is invariant under `Q`, as a point of `H`. -/
lemma isInvariant_actionBaseChange_iff {X : Over S'} (x : X ⟶ ((GroupScheme.baseChange f).obj H).X) :
    (actionBaseChange f a).IsInvariant x ↔ a.IsInvariant (GroupScheme.pointsMulEquiv f H.X X x) := by
  constructor
  · intro hx W g q
    -- `W` is an `S`-scheme over `X`, hence an `S'`-scheme
    let W' : Over S' := Over.mk (g.left ≫ X.hom)
    let g' : W' ⟶ X := Over.homMk g.left rfl
    let e : (Over.map f).obj W' ≅ W := Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (by
      rw [← Over.w g]
      exact (Category.assoc _ _ _).symm))
    have he : (Over.map f).map g' = e.hom ≫ g := Over.OverMorphism.ext (Category.id_comp _).symm
    have h1 := congrArg (GroupScheme.pointsMulEquiv f H.X W') (hx g' ((GroupScheme.pointsMulEquiv f Q.X W').symm (e.hom ≫ q)))
    rw [pointsMulEquiv_act, MulEquiv.apply_symm_apply, pointsMulEquiv_comp_baseChange, he, Category.assoc, ← comp_act] at h1
    exact (cancel_epi e.hom).mp h1
  · intro hx Z g q
    refine (GroupScheme.pointsMulEquiv f H.X Z).injective ?_
    rw [pointsMulEquiv_act, pointsMulEquiv_comp_baseChange, hx]

/-- A point of `H_{S'}` comes from the base change `I_{S'}` of a subgroup `t : I ⟶ H` iff, as a point of `H`, it comes from `I`. -/
lemma exists_comp_baseChange_iff {I : Grp (Over S)} (t : I ⟶ H) {X : Over S'} (x : X ⟶ ((GroupScheme.baseChange f).obj H).X) :
    (∃ y : X ⟶ ((GroupScheme.baseChange f).obj I).X, y ≫ ((GroupScheme.baseChange f).map t).hom.hom = x) ↔
      ∃ y : (Over.map f).obj X ⟶ I.X, y ≫ t.hom.hom = GroupScheme.pointsMulEquiv f H.X X x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨GroupScheme.pointsMulEquiv f I.X X y, (GroupScheme.pointsMulEquiv_comp_map f t y).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨(GroupScheme.pointsMulEquiv f I.X X).symm y, (GroupScheme.pointsMulEquiv f H.X X).injective ?_⟩
    refine (GroupScheme.pointsMulEquiv_comp_map f t _).trans ?_
    rw [MulEquiv.apply_symm_apply, hy]

/-- The invariants commute with base change: if `t : I ⟶ H` is a subgroup whose points are the invariants `H^Q`, then the points of the base
change `I_{S'} ⟶ H_{S'}` are the invariants of `Q_{S'}`. -/
theorem rangeFunctor_baseChange {I : Grp (Over S)} (t : I ⟶ H) (ht : rangeFunctor t.hom.hom = a.invariants) :
    rangeFunctor ((GroupScheme.baseChange f).map t).hom.hom = (actionBaseChange f a).invariants := by
  refine SubgroupFunctor.ext fun U ↦ ?_
  obtain ⟨X⟩ := U
  ext x
  refine (mem_rangeFunctor_iff _ (x : X ⟶ ((GroupScheme.baseChange f).obj H).X)).trans ((exists_comp_baseChange_iff f t x).trans ?_)
  rw [← mem_rangeFunctor_iff, ht]
  exact (isInvariant_actionBaseChange_iff f a x).symm

end BaseChange

section Fibres

variable {S : Scheme.{u}} {H Q : Grp (Over S)} (a : PresheafGroupAction (yonedaGrpObj H.X) (yonedaGrpObj Q.X))

/-- XIX 1.4 (ii), on the geometric fibres: let `Q` be a torus acting on a group `H` which is affine and smooth over `S`, with connected
geometric fibres, and `t : I ⟶ H` a closed subgroup whose points are the invariants `H^Q`. Then the geometric fibres of `I` are connected.
(SGA: fibres; see `connectedSpace_fibre_invariants`.) -/
theorem hasConnectedGeometricFibres_invariants (hQ : IsTorus Q) [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (hH : ExposeXII.HasConnectedGeometricFibres H) {I : Grp (Over S)} (t : I ⟶ H) [IsClosedImmersion t.hom.hom.left]
    (ht : rangeFunctor t.hom.hom = a.invariants) : ExposeXII.HasConnectedGeometricFibres I := fun Ω _ _ q ↦ by
  have i1 : ConnectedSpace ((GroupScheme.baseChange q).obj H).X.left := hH Ω q
  have i2 : IsClosedImmersion ((GroupScheme.baseChange q).map t).hom.hom.left :=
    MorphismProperty.of_isPullback (isPullback_pullback_map_left q t.hom.hom) inferInstance
  exact connectedSpace_invariants_of_isTorus (actionBaseChange q a) (hQ.baseChange q) ((GroupScheme.baseChange q).map t)
    (rangeFunctor_baseChange q a t ht)

/-- XIX 1.4 (ii): let `Q` be a torus acting on a group `H` which is affine and smooth over `S`, with connected fibres, and `t : I ⟶ H` a
closed subgroup whose points are the invariants `H^Q`. Then the fibres of `I` are connected. -/
theorem connectedSpace_fibre_invariants (hQ : IsTorus Q) [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (hH : ∀ s : S, ConnectedSpace (ExposeVIB.fibre H.X s).left) {I : Grp (Over S)} (t : I ⟶ H) [IsClosedImmersion t.hom.hom.left]
    (ht : rangeFunctor t.hom.hom = a.invariants) (s : S) : ConnectedSpace (ExposeVIB.fibre I.X s).left :=
  connectedSpace_pullback_of_comp I.X (S.fromSpecResidueField s) _
    (hasConnectedGeometricFibres_invariants a hQ (hasConnectedGeometricFibres_of_connectedSpace hH) t ht _ (geomPointOver s))

/-- XIX 1.4, (i) and (ii): let `Q` be a torus acting on a group `H` which is separated and smooth over `S`. The invariants `H^Q` are a
closed subgroup scheme `t : I ⟶ H`, smooth over `S`. If moreover `H` is affine over `S` with connected fibres, so is `I`. -/
theorem exists_invariants_of_isTorus (hQ : IsTorus Q) [Smooth H.X.hom] [IsSeparated H.X.hom] :
    ∃ (I : Grp (Over S)) (t : I ⟶ H), IsClosedImmersion t.hom.hom.left ∧ Smooth I.X.hom ∧ rangeFunctor t.hom.hom = a.invariants ∧
      (IsAffineHom H.X.hom → (∀ s : S, ConnectedSpace (ExposeVIB.fibre H.X s).left) →
        IsAffineHom I.X.hom ∧ ∀ s : S, ConnectedSpace (ExposeVIB.fibre I.X s).left) := by
  have := hQ.smooth
  obtain ⟨I, t, ht, hs, e⟩ := exists_invariants a hQ.isMultiplicativeType
  refine ⟨I, t, ht, hs, e, fun hA hH ↦ ⟨?_, connectedSpace_fibre_invariants a hQ hH t e⟩⟩
  rw [← Over.w t.hom.hom]
  infer_instance

end Fibres

end SGA.SGA3.ExposeXIX
