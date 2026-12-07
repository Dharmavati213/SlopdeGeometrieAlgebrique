/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Basic
import SGA.Foundations.GroupScheme.Quotient

/-!
# Transitivity of base change for group schemes

The isomorphism `G_{S''} ≅ (G_{S'})_{S''}` is compatible with the projections to `G`
(`GroupScheme.baseChangeComp_hom_left_fst`) and functorial in `G`
(`GroupScheme.baseChangeComp_naturality`).
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.GroupScheme

variable {S S' S'' : Scheme.{u}} (f : S' ⟶ S) (g : S'' ⟶ S') (A B : Grp (Over S))

lemma pointsMulEquiv_baseChangeComp {X : Over S''} (x : X ⟶ ((baseChange (g ≫ f)).obj A).X) :
    (pointsMulEquiv f A.X _ (pointsMulEquiv g ((Over.pullback f).obj A.X) X
      (x ≫ (baseChangeComp f g A).hom.hom.hom))).left = (pointsMulEquiv (g ≫ f) A.X X x).left := by
  have h := yonedaGrpFullyFaithful.map_preimage (X := (baseChange (g ≫ f)).obj A)
    (Y := (baseChange g).obj ((baseChange f).obj A)) (yonedaGrpObjPullbackIso (g ≫ f) A.X ≪≫
    Functor.isoWhiskerRight (NatIso.op (Over.mapComp g f)).symm (yonedaGrpObj A.X) ≪≫
    Functor.associator (Over.map g).op (Over.map f).op (yonedaGrpObj A.X) ≪≫
    Functor.isoWhiskerLeft (Over.map g).op (yonedaGrpObjPullbackIso f A.X).symm ≪≫
    (yonedaGrpObjPullbackIso g ((Over.pullback f).obj A.X)).symm).hom
  have h' := congr(($(h).app (op X)).hom x)
  have h1 := congrArg (pointsMulEquiv g ((Over.pullback f).obj A.X) X) h'
  have h2 := h1.trans (MulEquiv.apply_symm_apply (pointsMulEquiv g ((Over.pullback f).obj A.X) X) _)
  have h3 := (congrArg (pointsMulEquiv f A.X _) h2).trans
    (MulEquiv.apply_symm_apply (pointsMulEquiv f A.X _) _)
  refine (congrArg CommaMorphism.left h3).trans ?_
  exact Category.id_comp _

/-- The transitivity of base change is compatible with the projections. -/
lemma baseChangeComp_hom_left_fst : (baseChangeComp f g A).hom.hom.hom.left ≫
    pullback.fst ((Over.pullback f).obj A.X).hom g ≫ pullback.fst A.X.hom f =
      pullback.fst A.X.hom (g ≫ f) := by
  have h := pointsMulEquiv_baseChangeComp f g A (𝟙 _)
  rw [pointsMulEquiv_apply_left, pointsMulEquiv_apply_left] at h
  have h1 := pointsMulEquiv_apply_left g ((Over.pullback f).obj A.X) _
    (𝟙 _ ≫ (baseChangeComp f g A).hom.hom.hom)
  have h2 := (congrArg (· ≫ pullback.fst A.X.hom f) h1).symm.trans h
  have h3 : (𝟙 ((baseChange (g ≫ f)).obj A).X ≫ (baseChangeComp f g A).hom.hom.hom) =
    (baseChangeComp f g A).hom.hom.hom := Category.id_comp _
  have h4 := congrArg (fun k : ((baseChange (g ≫ f)).obj A).X ⟶ _ ↦
    (CommaMorphism.left k ≫ pullback.fst ((Over.pullback f).obj A.X).hom g) ≫
      pullback.fst A.X.hom f) h3
  exact (Category.assoc _ _ _).symm.trans (h4.symm.trans (h2.trans (Category.id_comp _)))

/-- Transitivity of base change is functorial. -/
@[reassoc]
lemma baseChangeComp_naturality {A B : Grp (Over S)} (u : A ⟶ B) :
    (baseChange (g ≫ f)).map u ≫ (baseChangeComp f g B).hom =
      (baseChangeComp f g A).hom ≫ (baseChange g).map ((baseChange f).map u) := by
  refine Grp.hom_ext _ _ (Over.OverMorphism.ext ?_)
  have hA := baseChangeComp_hom_left_fst f g A
  have hB := baseChangeComp_hom_left_fst f g B
  have e1 := (isPullback_pullback_map_left (g ≫ f) u.hom.hom).w
  have e2 := (isPullback_pullback_map_left g ((Over.pullback f).map u.hom.hom)).w
  have e3 := (isPullback_pullback_map_left f u.hom.hom).w
  let a : pullback A.X.hom (g ≫ f) ⟶ pullback B.X.hom (g ≫ f) :=
    ((Over.pullback (g ≫ f)).map u.hom.hom).left
  let b : pullback B.X.hom (g ≫ f) ⟶ pullback (pullback.snd B.X.hom f) g :=
    (baseChangeComp f g B).hom.hom.hom.left
  let c : pullback A.X.hom (g ≫ f) ⟶ pullback (pullback.snd A.X.hom f) g :=
    (baseChangeComp f g A).hom.hom.hom.left
  let d : pullback (pullback.snd A.X.hom f) g ⟶ pullback (pullback.snd B.X.hom f) g :=
    ((Over.pullback g).map ((Over.pullback f).map u.hom.hom)).left
  let k : pullback A.X.hom f ⟶ pullback B.X.hom f := ((Over.pullback f).map u.hom.hom).left
  have wa : a ≫ pullback.snd _ _ = pullback.snd _ _ := Over.w ((Over.pullback (g ≫ f)).map u.hom.hom)
  have wb : b ≫ pullback.snd _ _ = pullback.snd _ _ := Over.w (baseChangeComp f g B).hom.hom.hom
  have wc : c ≫ pullback.snd _ _ = pullback.snd _ _ := Over.w (baseChangeComp f g A).hom.hom.hom
  have wd : d ≫ pullback.snd _ _ = pullback.snd _ _ :=
    Over.w ((Over.pullback g).map ((Over.pullback f).map u.hom.hom))
  have wk : k ≫ pullback.snd _ _ = pullback.snd _ _ := Over.w ((Over.pullback f).map u.hom.hom)
  change c ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _ at hA
  change b ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _ at hB
  change pullback.fst A.X.hom (g ≫ f) ≫ u.hom.hom.left = a ≫ pullback.fst B.X.hom (g ≫ f) at e1
  change pullback.fst (pullback.snd A.X.hom f) g ≫ k = d ≫ pullback.fst (pullback.snd B.X.hom f) g at e2
  change pullback.fst A.X.hom f ≫ u.hom.hom.left = k ≫ pullback.fst B.X.hom f at e3
  change a ≫ b = c ≫ d
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [Category.assoc]
    rw [hB, ← e1, ← reassoc_of% e2, ← e3, ← hA]
    simp only [Category.assoc]
  · simp only [Category.assoc]
    rw [pullback.condition, reassoc_of% wb, reassoc_of% wa, reassoc_of% wd, reassoc_of% wc]
  · simp only [Category.assoc]
    rw [wb, wa, wd, wc]

end AlgebraicGeometry.GroupScheme
