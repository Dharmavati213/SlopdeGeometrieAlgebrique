/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Group.MinimalAxioms
import SGA.Foundations.GroupScheme.Basic

/-!
# Group laws which depend on a parameter

Let `X` and `Q` be schemes over `S`. A `ParamLaw X Q` consists of a multiplication `X × X × Q ⟶ X`, a unit `Q ⟶ X` and an inverse
`X × Q ⟶ X`. If it satisfies the axioms of a group (`ParamLaw.IsGroup`), then for every point `p : T ⟶ Q` the set `T ⟶ X` is a group. This is
the same as a structure of group scheme over `Q` on the base change of `X` to `Q`:

* `ParamLaw.grpObj`: the group scheme defined by a law;
* `ParamLaw.ofGrp`: the law defined by a group scheme.

Here the base change is any cartesian square, not a chosen one. Group schemes are transported along limits of schemes in this form, because
the objects `X` and `S` do not change (see `GroupScheme/LimitModel.lean`).
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.GroupScheme

variable {S : Scheme.{u}}

/-- A multiplication, a unit and an inverse on `X` which depend on a point of `Q`. -/
structure ParamLaw (X Q : Over S) where
  /-- The multiplication. -/
  mul : (X ⊗ X) ⊗ Q ⟶ X
  /-- The unit. -/
  one : Q ⟶ X
  /-- The inverse. -/
  inv : X ⊗ Q ⟶ X

namespace ParamLaw

variable {X Q Q' T T' : Over S} (L : ParamLaw X Q)

/-- The product of two points. -/
noncomputable def mulPt (p : T ⟶ Q) (x y : T ⟶ X) : T ⟶ X := lift (lift x y) p ≫ L.mul

/-- The unit. -/
noncomputable def onePt (p : T ⟶ Q) : T ⟶ X := p ≫ L.one

/-- The inverse of a point. -/
noncomputable def invPt (p : T ⟶ Q) (x : T ⟶ X) : T ⟶ X := lift x p ≫ L.inv

lemma comp_mulPt (h : T' ⟶ T) (p : T ⟶ Q) (x y : T ⟶ X) : h ≫ L.mulPt p x y = L.mulPt (h ≫ p) (h ≫ x) (h ≫ y) := by
  rw [mulPt, mulPt, ← Category.assoc, comp_lift, comp_lift]

lemma comp_onePt (h : T' ⟶ T) (p : T ⟶ Q) : h ≫ L.onePt p = L.onePt (h ≫ p) := (Category.assoc _ _ _).symm

lemma comp_invPt (h : T' ⟶ T) (p : T ⟶ Q) (x : T ⟶ X) : h ≫ L.invPt p x = L.invPt (h ≫ p) (h ≫ x) := by
  rw [invPt, invPt, ← Category.assoc, comp_lift]

/-- The axioms of a group. -/
structure IsGroup : Prop where
  assoc : ∀ ⦃T : Over S⦄ (p : T ⟶ Q) (x y z : T ⟶ X), L.mulPt p (L.mulPt p x y) z = L.mulPt p x (L.mulPt p y z)
  one_mul : ∀ ⦃T : Over S⦄ (p : T ⟶ Q) (x : T ⟶ X), L.mulPt p (L.onePt p) x = x
  inv_mul : ∀ ⦃T : Over S⦄ (p : T ⟶ Q) (x : T ⟶ X), L.mulPt p (L.invPt p x) x = L.onePt p

/-- The restriction of a law along `g : Q' ⟶ Q`. -/
noncomputable def res (g : Q' ⟶ Q) : ParamLaw X Q' where
  mul := ((X ⊗ X) ◁ g) ≫ L.mul
  one := g ≫ L.one
  inv := (X ◁ g) ≫ L.inv

lemma res_mulPt (g : Q' ⟶ Q) (p : T ⟶ Q') (x y : T ⟶ X) : (L.res g).mulPt p x y = L.mulPt (p ≫ g) x y := by
  rw [mulPt, mulPt, res, ← Category.assoc, lift_whiskerLeft]

lemma res_onePt (g : Q' ⟶ Q) (p : T ⟶ Q') : (L.res g).onePt p = L.onePt (p ≫ g) := (Category.assoc _ _ _).symm

lemma res_invPt (g : Q' ⟶ Q) (p : T ⟶ Q') (x : T ⟶ X) : (L.res g).invPt p x = L.invPt (p ≫ g) x := by
  rw [invPt, invPt, res, ← Category.assoc, lift_whiskerLeft]

/-- The two sides of the associativity, for the universal points. -/
noncomputable def assocL : ((X ⊗ X) ⊗ X) ⊗ Q ⟶ X :=
  L.mulPt (snd _ _) (L.mulPt (snd _ _) (fst _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _ ≫ fst _ _ ≫ snd _ _)) (fst _ _ ≫ snd _ _)

/-- See `assocL`. -/
noncomputable def assocR : ((X ⊗ X) ⊗ X) ⊗ Q ⟶ X :=
  L.mulPt (snd _ _) (fst _ _ ≫ fst _ _ ≫ fst _ _) (L.mulPt (snd _ _) (fst _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _ ≫ snd _ _))

/-- The axioms can be checked on the universal points. -/
lemma isGroup_of_universal (h₁ : L.assocL = L.assocR) (h₂ : L.mulPt (snd X Q) (L.onePt (snd X Q)) (fst X Q) = fst X Q)
    (h₃ : L.mulPt (snd X Q) (L.invPt (snd X Q) (fst X Q)) (fst X Q) = L.onePt (snd X Q)) : L.IsGroup where
  assoc T p x y z := by
    have h := congrArg (lift (lift (lift x y) z) p ≫ ·) h₁
    simpa [assocL, assocR, comp_mulPt] using h
  one_mul T p x := by
    have h := congrArg (lift x p ≫ ·) h₂
    simpa [comp_mulPt, comp_onePt] using h
  inv_mul T p x := by
    have h := congrArg (lift x p ≫ ·) h₃
    simpa [comp_mulPt, comp_onePt, comp_invPt] using h

lemma IsGroup.res {L : ParamLaw X Q} (hL : L.IsGroup) (g : Q' ⟶ Q) : (L.res g).IsGroup where
  assoc T p x y z := by simp only [res_mulPt, hL.assoc]
  one_mul T p x := by rw [res_mulPt, res_onePt, hL.one_mul]
  inv_mul T p x := by rw [res_mulPt, res_invPt, res_onePt, hL.inv_mul]

variable {L}

/-- The points of `X` over a point of `Q`. -/
def Points (_ : L.IsGroup) (_ : T ⟶ Q) : Type u := T ⟶ X

noncomputable instance (hL : L.IsGroup) (p : T ⟶ Q) : Group (Points hL p) :=
  letI : Mul (Points hL p) := ⟨fun x y ↦ L.mulPt p x y⟩
  letI : One (Points hL p) := ⟨L.onePt p⟩
  letI : Inv (Points hL p) := ⟨fun x ↦ L.invPt p x⟩
  Group.ofLeftAxioms (hL.assoc p) (hL.one_mul p) (hL.inv_mul p)

end ParamLaw

section Square

variable {P : Scheme.{u}} {q : P ⟶ S} {X : Over S} {G : Over P} {r : G.left ⟶ X.left} (hr : IsPullback r G.hom X.hom q)
  {T T' : Over S}

/-- A point of `X` over a point of `Q` is a point of the base change `G`. -/
noncomputable def squareUp (p : T ⟶ Over.mk q) (x : T ⟶ X) : Over.mk p.left ⟶ G :=
  Over.homMk (hr.lift x.left p.left ((Over.w x).trans (Over.w p).symm)) (hr.lift_snd _ _ _)

include hr in
/-- A point of the base change `G` is a point of `X`. -/
noncomputable def squareDown (p : T ⟶ Over.mk q) (a : Over.mk p.left ⟶ G) : T ⟶ X :=
  Over.homMk (a.left ≫ r) (by
    have h : a.left ≫ G.hom = p.left := Over.w a
    rw [Category.assoc, hr.w, reassoc_of% h]
    exact Over.w p)

lemma squareUp_left_comp (p : T ⟶ Over.mk q) (x : T ⟶ X) : (squareUp hr p x).left ≫ r = x.left := hr.lift_fst _ _ _

lemma squareDown_squareUp (p : T ⟶ Over.mk q) (x : T ⟶ X) : squareDown hr p (squareUp hr p x) = x :=
  Over.OverMorphism.ext (hr.lift_fst _ _ _)

lemma squareUp_squareDown (p : T ⟶ Over.mk q) (a : Over.mk p.left ⟶ G) : squareUp hr p (squareDown hr p a) = a := by
  refine Over.OverMorphism.ext (hr.hom_ext ((hr.lift_fst _ _ _).trans rfl) ((hr.lift_snd _ _ _).trans ?_))
  exact (Over.w a).symm

/-- The map of schemes over `P` defined by a map over `S`. -/
noncomputable def squareMap {p : T ⟶ Over.mk q} {p' : T' ⟶ Over.mk q} (h : T' ⟶ T) (e : h ≫ p = p') : Over.mk p'.left ⟶ Over.mk p.left :=
  Over.homMk h.left (congrArg (·.left) e)

lemma squareMap_comp_squareUp {p : T ⟶ Over.mk q} {p' : T' ⟶ Over.mk q} (h : T' ⟶ T) (e : h ≫ p = p') (x : T ⟶ X) :
    squareMap h e ≫ squareUp hr p x = squareUp hr p' (h ≫ x) := by
  subst e
  refine Over.OverMorphism.ext (hr.hom_ext ?_ ?_)
  · change (h.left ≫ hr.lift _ _ _) ≫ r = hr.lift _ _ _ ≫ r
    rw [Category.assoc, hr.lift_fst, hr.lift_fst, Over.comp_left]
  · change (h.left ≫ hr.lift _ _ _) ≫ G.hom = hr.lift _ _ _ ≫ G.hom
    rw [Category.assoc, hr.lift_snd, hr.lift_snd, Over.comp_left]

lemma comp_squareDown {p : T ⟶ Over.mk q} {p' : T' ⟶ Over.mk q} (h : T' ⟶ T) (e : h ≫ p = p') (a : Over.mk p.left ⟶ G) :
    h ≫ squareDown hr p a = squareDown hr p' (squareMap h e ≫ a) :=
  Over.OverMorphism.ext (Category.assoc _ _ _).symm

variable [GrpObj G]

/-- The law defined by a structure of group scheme on the base change of `X`. -/
noncomputable def ParamLaw.ofGrp : ParamLaw X (Over.mk q) where
  mul := squareDown hr (snd (X ⊗ X) (Over.mk q)) (squareUp hr (snd _ _) (fst _ _ ≫ fst _ _) * squareUp hr (snd _ _) (fst _ _ ≫ snd _ _))
  one := squareDown hr (𝟙 _) 1
  inv := squareDown hr (snd X (Over.mk q)) (squareUp hr (snd _ _) (fst _ _))⁻¹

lemma ParamLaw.ofGrp_mulPt (p : T ⟶ Over.mk q) (x y : T ⟶ X) :
    (ParamLaw.ofGrp hr).mulPt p x y = squareDown hr p (squareUp hr p x * squareUp hr p y) := by
  rw [ParamLaw.mulPt, ofGrp, comp_squareDown hr _ (lift_snd _ _), MonObj.comp_mul, squareMap_comp_squareUp, squareMap_comp_squareUp,
    lift_fst_assoc, lift_fst_assoc, lift_fst, lift_snd]

lemma ParamLaw.ofGrp_onePt (p : T ⟶ Over.mk q) : (ParamLaw.ofGrp hr).onePt p = squareDown hr p 1 := by
  rw [ParamLaw.onePt, ofGrp, comp_squareDown hr _ (Category.comp_id _), MonObj.comp_one]

lemma ParamLaw.ofGrp_invPt (p : T ⟶ Over.mk q) (x : T ⟶ X) :
    (ParamLaw.ofGrp hr).invPt p x = squareDown hr p (squareUp hr p x)⁻¹ := by
  rw [ParamLaw.invPt, ofGrp, comp_squareDown hr _ (lift_snd _ _), GrpObj.comp_inv, squareMap_comp_squareUp, lift_fst]

lemma ParamLaw.isGroup_ofGrp : (ParamLaw.ofGrp hr).IsGroup where
  assoc T p x y z := by simp only [ofGrp_mulPt, squareUp_squareDown, _root_.mul_assoc]
  one_mul T p x := by rw [ofGrp_mulPt, ofGrp_onePt, squareUp_squareDown, _root_.one_mul, squareDown_squareUp]
  inv_mul T p x := by rw [ofGrp_mulPt, ofGrp_invPt, squareUp_squareDown, inv_mul_cancel, ofGrp_onePt]

end Square

section Grp

variable {P : Scheme.{u}} {q : P ⟶ S} {X : Over S} {G : Over P} {r : G.left ⟶ X.left} (hr : IsPullback r G.hom X.hom q)
  {L : ParamLaw X (Over.mk q)} (hL : L.IsGroup)

/-- The structure map to `P`. -/
noncomputable abbrev mapPt (q : P ⟶ S) (T : Over P) : (Over.map q).obj T ⟶ Over.mk q := Over.homMk T.hom

lemma map_mapPt {T T' : Over P} (h : T' ⟶ T) : (Over.map q).map h ≫ mapPt q T = mapPt q T' := Over.OverMorphism.ext (Over.w h)

/-- The functor of points of the group scheme defined by a law. -/
noncomputable def ParamLaw.functor : (Over P)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Points hL (mapPt q T.unop))
  map {T T'} h := GrpCat.ofHom (X := Points hL (mapPt q T.unop)) (Y := Points hL (mapPt q T'.unop))
    (MonoidHom.mk' (fun x ↦ (Over.map q).map h.unop ≫ x) fun x y ↦ by
      refine (L.comp_mulPt ((Over.map q).map h.unop) (mapPt q T.unop) x y).trans ?_
      rw [map_mapPt]
      rfl)
  map_id T := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
    exact Over.OverMorphism.ext (Category.id_comp _)
  map_comp f g := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
    exact Over.OverMorphism.ext (Category.assoc _ _ _)

include hr in
/-- The base change of `X` represents the functor of points. -/
noncomputable def ParamLaw.representableBy : (ParamLaw.functor hL ⋙ forget _).RepresentableBy G where
  homEquiv {T} :=
    { toFun := fun a ↦ (Over.homMk (a.left ≫ r) (by rw [Category.assoc, hr.w, reassoc_of% (Over.w a)]; rfl) : (Over.map q).obj T ⟶ X)
      invFun := fun x : (Over.map q).obj T ⟶ X ↦ Over.homMk (hr.lift x.left T.hom (Over.w x)) (hr.lift_snd _ _ _)
      left_inv := fun a ↦ Over.OverMorphism.ext (hr.hom_ext (hr.lift_fst _ _ _) ((hr.lift_snd _ _ _).trans (Over.w a).symm))
      right_inv := fun _ ↦ Over.OverMorphism.ext (hr.lift_fst _ _ _) }
  homEquiv_comp h a := Over.OverMorphism.ext (Category.assoc _ _ _)

/-- The group scheme defined by a law. -/
@[instance_reducible]
noncomputable def ParamLaw.grpObj : GrpObj G := GrpObj.ofRepresentableBy G _ (ParamLaw.representableBy hr hL)

/-- The product of two points of the group scheme defined by a law. -/
lemma ParamLaw.grpObj_mul {T : Over P} (a b : T ⟶ G) : letI := ParamLaw.grpObj hr hL
    (a * b).left ≫ r = (L.mulPt (mapPt q T) (Over.homMk (a.left ≫ r) (by rw [Category.assoc, hr.w, reassoc_of% (Over.w a)]; rfl))
      (Over.homMk (b.left ≫ r) (by rw [Category.assoc, hr.w, reassoc_of% (Over.w b)]; rfl))).left := by
  let _ := ParamLaw.grpObj hr hL
  have h := map_mul (((yonedaGrpObjIsoOfRepresentableBy G _ (ParamLaw.representableBy hr hL)).hom.app (op T)).hom) a b
  exact congrArg (fun z : (Over.map q).obj T ⟶ X ↦ z.left) h

end Grp

end AlgebraicGeometry.GroupScheme
