/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorH1Product
import SGA.SGA1.ExposeXI.GroupSchemeSequence

/-!
# SGA 1, Exposé XI, text after XI.4.4: `H¹(S, -)` commutes with products

SGA says that `H¹(S, G)` is a functor in the affine `S`-group `G`, and that it commutes with finite
products. The functoriality is `H1.map` (see `AssociatedBundle`). Here we prove
`H¹(S, G × H) ≅ H¹(S, G) × H¹(S, H)` (`bijective_h1_tensorObj`). The groups need not be affine, because `H¹` is
defined with torsors of the fpqc site.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite

namespace SGA.SGA1.ExposeXI

variable {S : Scheme.{u}} (G H : Over S) [GrpObj G] [GrpObj H]

/-- The points of a product of two group schemes are the pairs of points. -/
noncomputable def yonedaGrpObjTensorIso :
    yonedaGrpObj (G ⊗ H) ≅ PresheafOfGroups.prod (yonedaGrpObj G) (yonedaGrpObj H) :=
  NatIso.ofComponents
    (fun T ↦ MulEquiv.toGrpIso
      { toFun x := (x ≫ fst G H, x ≫ snd G H)
        invFun x := lift x.1 x.2
        left_inv x := by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
        right_inv x := _root_.Prod.ext (lift_fst _ _) (lift_snd _ _)
        map_mul' x y := _root_.Prod.ext (map_mul (IsMonHom.monoidHom (fst G H) T.unop) x y)
          (map_mul (IsMonHom.monoidHom (snd G H) T.unop) x y) })
    fun f ↦ by
      ext x
      exact _root_.Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

lemma yonedaGrpObjTensorIso_hom_fst :
    (yonedaGrpObjTensorIso G H).hom ≫ PresheafOfGroups.prodFst _ _ = yonedaGrpObjMap (fst G H) :=
  rfl

lemma yonedaGrpObjTensorIso_hom_snd :
    (yonedaGrpObjTensorIso G H).hom ≫ PresheafOfGroups.prodSnd _ _ = yonedaGrpObjMap (snd G H) :=
  rfl

/-- An isomorphism of sheaves of groups gives a bijection of the sets `H¹`. -/
noncomputable def h1EquivOfIso {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {A B : Cᵒᵖ ⥤ GrpCat.{u}} (e : A ≅ B)
    (hA : Presieve.IsSheaf J (A ⋙ CategoryTheory.forget GrpCat))
    (hB : Presieve.IsSheaf J (B ⋙ CategoryTheory.forget GrpCat)) :
    CategoryTheory.H1 J A ≃ CategoryTheory.H1 J B where
  toFun := CategoryTheory.H1.map e.hom hB
  invFun := CategoryTheory.H1.map e.inv hA
  left_inv c := by
    rw [CategoryTheory.H1.map_map, e.hom_inv_id, CategoryTheory.H1.map_id]
  right_inv c := by
    rw [CategoryTheory.H1.map_map, e.inv_hom_id, CategoryTheory.H1.map_id]

/-- XI.4.4 (text): `H¹(S, G × H) ≅ H¹(S, G) × H¹(S, H)`, through the two projections. -/
theorem bijective_h1_tensorObj :
    Function.Bijective fun c : CategoryTheory.H1 (fpqc S) (yonedaGrpObj (G ⊗ H)) ↦
      (CategoryTheory.H1.map (yonedaGrpObjMap (fst G H)) (isSheaf_yonedaGrpObj G) c,
        CategoryTheory.H1.map (yonedaGrpObjMap (snd G H)) (isSheaf_yonedaGrpObj H) c) := by
  have hprod := PresheafOfGroups.isSheaf_prod (J := fpqc S) (isSheaf_yonedaGrpObj G)
    (isSheaf_yonedaGrpObj H)
  have h := (CategoryTheory.H1.bijective_map_fst_map_snd (J := fpqc S) (isSheaf_yonedaGrpObj G)
    (isSheaf_yonedaGrpObj H)).comp (h1EquivOfIso (yonedaGrpObjTensorIso G H)
      (isSheaf_yonedaGrpObj (G ⊗ H)) hprod).bijective
  refine Eq.mp (congrArg Function.Bijective (funext fun c ↦ ?_)) h
  refine _root_.Prod.ext ?_ ?_
  · refine (CategoryTheory.H1.map_map (yonedaGrpObjTensorIso G H).hom hprod
      (PresheafOfGroups.prodFst _ _) (isSheaf_yonedaGrpObj G) c).trans ?_
    rw [yonedaGrpObjTensorIso_hom_fst]
  · refine (CategoryTheory.H1.map_map (yonedaGrpObjTensorIso G H).hom hprod
      (PresheafOfGroups.prodSnd _ _) (isSheaf_yonedaGrpObj H) c).trans ?_
    rw [yonedaGrpObjTensorIso_hom_snd]

end SGA.SGA1.ExposeXI
