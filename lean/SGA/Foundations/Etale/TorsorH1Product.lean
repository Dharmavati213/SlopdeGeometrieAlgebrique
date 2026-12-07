/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorProduct

/-!
# `H¹` of a product of two sheaves of groups

Let `G` and `H` be sheaves of groups on a site. The two projections of `G × H` give a map
`H¹(G × H) ⟶ H¹(G) × H¹(H)`. It is bijective (`H1.bijective_map_fst_map_snd`): its inverse sends the classes of
a `G`-torsor `P` and an `H`-torsor `Q` to the class of `P × Q`.

## References

* [J. Giraud, *Cohomologie non abélienne*, III 2.4][giraud1971]
-/

universe w v u

open CategoryTheory Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G H : Cᵒᵖ ⥤ GrpCat.{w}}

namespace PresheafOfGroups

variable (G H) in
/-- The first projection `G × H ⟶ G`. -/
def prodFst : prod G H ⟶ G where
  app U := GrpCat.ofHom (MonoidHom.fst (G.obj U) (H.obj U))

variable (G H) in
/-- The second projection `G × H ⟶ H`. -/
def prodSnd : prod G H ⟶ H where
  app U := GrpCat.ofHom (MonoidHom.snd (G.obj U) (H.obj U))

end PresheafOfGroups

namespace Torsor

open PresheafOfGroups

/-- The first projection of a product of torsors. -/
def prodFstHomOver (P : Torsor J G) (Q : Torsor J H) : HomOver (prodFst G H) (P.prod Q) P where
  hom := { app U := ↾fun (x : P.obj.obj U × Q.obj.obj U) ↦ x.1 }
  map_smul _ _ _ := rfl

/-- The second projection of a product of torsors. -/
def prodSndHomOver (P : Torsor J G) (Q : Torsor J H) : HomOver (prodSnd G H) (P.prod Q) Q where
  hom := { app U := ↾fun (x : P.obj.obj U × Q.obj.obj U) ↦ x.2 }
  map_smul _ _ _ := rfl

/-- A morphism from a `G × H`-torsor `R` to a product, from its two components. -/
def homProd {R : Torsor J (PresheafOfGroups.prod G H)} {P : Torsor J G} {Q : Torsor J H}
    (a : HomOver (prodFst G H) R P) (b : HomOver (prodSnd G H) R Q) : R ⟶ P.prod Q :=
  HomOver.toHom
    { hom :=
        { app U := ↾fun (x : R.obj.obj U) ↦
            ((a.hom.app U x, b.hom.app U x) : P.obj.obj U × Q.obj.obj U)
          naturality U V f := by
            ext (x : R.obj.obj U)
            change ((a.hom.app V (R.obj.map f x), b.hom.app V (R.obj.map f x)) :
              P.obj.obj V × Q.obj.obj V) = (P.obj.map f (a.hom.app U x), Q.obj.map f (b.hom.app U x))
            rw [NatTrans.naturality_apply, NatTrans.naturality_apply] }
      map_smul U g x := _root_.Prod.ext (a.map_smul U g x) (b.map_smul U g x) }

end Torsor

namespace H1

open PresheafOfGroups

/-- `H¹` commutes with products of two sheaves of groups. -/
theorem bijective_map_fst_map_snd
    (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat))
    (hH : Presieve.IsSheaf J (H ⋙ CategoryTheory.forget GrpCat)) :
    Function.Bijective fun c : H1 J (PresheafOfGroups.prod G H) ↦
      (map (prodFst G H) hG c, map (prodSnd G H) hH c) := by
  constructor
  · intro c c' h
    obtain ⟨R, rfl⟩ := mk_surjective c
    obtain ⟨R', rfl⟩ := mk_surjective c'
    obtain ⟨h₁, h₂⟩ := _root_.Prod.ext_iff.1 h
    obtain ⟨P, hP⟩ := mk_surjective (map (prodFst G H) hG R'.class)
    obtain ⟨Q, hQ⟩ := mk_surjective (map (prodSnd G H) hH R'.class)
    obtain ⟨a⟩ := (map_class_eq_class_iff _ hG R P).1 (h₁.trans hP.symm)
    obtain ⟨b⟩ := (map_class_eq_class_iff _ hH R Q).1 (h₂.trans hQ.symm)
    obtain ⟨a'⟩ := (map_class_eq_class_iff _ hG R' P).1 hP.symm
    obtain ⟨b'⟩ := (map_class_eq_class_iff _ hH R' Q).1 hQ.symm
    exact (Torsor.class_eq_class_iff R R').2
      ⟨asIso (Torsor.homProd a b) ≪≫ (asIso (Torsor.homProd a' b')).symm⟩
  · rintro ⟨c, d⟩
    obtain ⟨P, rfl⟩ := mk_surjective c
    obtain ⟨Q, rfl⟩ := mk_surjective d
    exact ⟨(P.prod Q).class, _root_.Prod.ext
      ((map_class_eq_class_iff _ hG _ _).2 ⟨Torsor.prodFstHomOver P Q⟩)
      ((map_class_eq_class_iff _ hH _ _).2 ⟨Torsor.prodSndHomOver P Q⟩)⟩

end H1

end CategoryTheory
