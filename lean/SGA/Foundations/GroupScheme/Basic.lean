/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Over
import Mathlib.CategoryTheory.Monoidal.CommMon_
import StacksFrontier.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Group schemes: the four spellings, and base change

A group scheme over `S` is a group object of `Over S`. Mathlib, the Stacks Project in Lean and
this repository write it in four ways:

1. `G : Over S` with `[GrpObj G]` (the spelling used in this repository);
2. bundled, `G : Grp (Over S)`, with underlying object `G.X`;
3. a morphism `f : X ⟶ S` with `[GrpObj (Over.mk f)]`;
4. `X : Scheme` with `[X.Over S] [GrpObj (X.asOver S)]`.

They agree definitionally: for `G : Over S`, both `Over.mk G.hom` and `G.left.asOver S` are `G`.
The abbreviations `GroupScheme.grpObjOverMk` and `GroupScheme.grpObjAsOver` give the group
structure in spellings 3 and 4 from spelling 1; for spelling 2 use `Grp.mk G` and the instance
`G.grp`. The converse directions need nothing.

Base change along `f : S' ⟶ S` is `(Over.pullback f).obj G` with Stacks' group structure
`GroupScheme.grpObjPullbackObj`, and the functor `GroupScheme.baseChange f : Grp (Over S) ⥤
Grp (Over S')`. We add:

* `GroupScheme.isMonHom_pullback_map`, `GroupScheme.isCommMonObj_pullback_obj`;
* `GroupScheme.pointsMulEquiv_comp`, `GroupScheme.yonedaGrpObjPullbackIso`: the functor of points
  of `G_{S'}` is the restriction of that of `G` to `S'`-schemes (SGA 3 I 1.6, 2.1);
* `GroupScheme.baseChangeId`, `GroupScheme.baseChangeComp`: base change is transitive.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.GroupScheme

variable {S S' S'' : Scheme.{u}}

section Spellings

lemma overMk_hom (G : Over S) : Over.mk G.hom = G := rfl

lemma left_asOver (G : Over S) : G.left.asOver S = G := rfl

/-- A group scheme `G : Over S` in the spelling `GrpObj (Over.mk f)`, with `f = G.hom`. -/
abbrev grpObjOverMk (G : Over S) [GrpObj G] : GrpObj (Over.mk G.hom) := ‹GrpObj G›

/-- A group scheme `G : Over S` in the spelling `GrpObj (X.asOver S)`, with `X = G.left`. -/
abbrev grpObjAsOver (G : Over S) [GrpObj G] : GrpObj (G.left.asOver S) := ‹GrpObj G›

/-- A commutative group scheme, in the spelling `IsCommMonObj (Over.mk f)`. -/
lemma isCommMonObj_overMk (G : Over S) [GrpObj G] [IsCommMonObj G] :
    letI := grpObjOverMk G
    IsCommMonObj (Over.mk G.hom) := ‹IsCommMonObj G›

/-- The `T`-points of the bundled group scheme are those of `G`, as a group. -/
noncomputable def pointsBundledMulEquiv (G : Over S) [GrpObj G] (T : Over S) :
    (T ⟶ (Grp.mk G).X) ≃* (T ⟶ G) := MulEquiv.refl _

end Spellings

section BaseChange

variable (f : S' ⟶ S) (g : S'' ⟶ S')

/-- The base change of a homomorphism of group schemes is a homomorphism. -/
instance isMonHom_pullback_map {G H : Over S} [GrpObj G] [GrpObj H] (u : G ⟶ H) [IsMonHom u] :
    IsMonHom ((Over.pullback f).map u) :=
  open scoped Obj in Functor.map.instIsMonHom (F := Over.pullback f) (f := u)

/-- The base change of a commutative group scheme is commutative. -/
instance isCommMonObj_pullback_obj (G : Over S) [GrpObj G] [IsCommMonObj G] :
    IsCommMonObj ((Over.pullback f).obj G) :=
  open scoped Obj in Functor.isCommMonObj_obj (F := Over.pullback f) (M := G)

variable (G : Over S) [GrpObj G]

/-- The identification `G_{S'}(T) = G(T)` is natural in the `S'`-scheme `T`. -/
lemma pointsMulEquiv_comp {T T' : Over S'} (h : T' ⟶ T) (a : T ⟶ (Over.pullback f).obj G) :
    pointsMulEquiv f G T' (h ≫ a) = (Over.map f).map h ≫ pointsMulEquiv f G T a := by
  ext
  simp

/-- The functor of points of the base change `G_{S'}` of a group scheme is the restriction to
`S'`-schemes of the functor of points of `G` (SGA 3 I 1.6, 2.1). -/
noncomputable def yonedaGrpObjPullbackIso :
    yonedaGrpObj ((Over.pullback f).obj G) ≅ (Over.map f).op ⋙ yonedaGrpObj G :=
  NatIso.ofComponents (fun T ↦ (pointsMulEquiv f G T.unop).toGrpIso) fun h ↦ by
    ext a
    exact pointsMulEquiv_comp f G h.unop a

/-- Base change along the identity. -/
noncomputable def baseChangeId (A : Grp (Over S)) : (baseChange (𝟙 S)).obj A ≅ A :=
  yonedaGrpFullyFaithful.preimageIso (yonedaGrpObjPullbackIso (𝟙 S) A.X ≪≫
    Functor.isoWhiskerRight (NatIso.op (Over.mapId S)).symm (yonedaGrpObj A.X) ≪≫
    Functor.leftUnitor _)

/-- Base change is transitive: `G_{S''} ≅ (G_{S'})_{S''}`. -/
noncomputable def baseChangeComp (A : Grp (Over S)) :
    (baseChange (g ≫ f)).obj A ≅ (baseChange g).obj ((baseChange f).obj A) :=
  yonedaGrpFullyFaithful.preimageIso (yonedaGrpObjPullbackIso (g ≫ f) A.X ≪≫
    Functor.isoWhiskerRight (NatIso.op (Over.mapComp g f)).symm (yonedaGrpObj A.X) ≪≫
    Functor.associator (Over.map g).op (Over.map f).op (yonedaGrpObj A.X) ≪≫
    Functor.isoWhiskerLeft (Over.map g).op (yonedaGrpObjPullbackIso f A.X).symm ≪≫
    (yonedaGrpObjPullbackIso g ((Over.pullback f).obj A.X)).symm)

end BaseChange

end AlgebraicGeometry.GroupScheme
