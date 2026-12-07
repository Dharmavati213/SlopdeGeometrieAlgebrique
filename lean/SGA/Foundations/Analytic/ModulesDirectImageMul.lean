/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHom
import SGA.Foundations.Analytic.ModulesDirectImageComparison

/-!
# The multiplication of a direct image `q_* 𝒪_Y` as a morphism `q_* 𝒪_Y → ℋom(q_* 𝒪_Y, q_* 𝒪_Y)`

For a morphism `q : Y → X` of locally ringed spaces, the products of sections of `q_* 𝒪_Y` form a
morphism of `𝒪_X`-modules `directImageMul q : q_* 𝒪_Y ⟶ ℋom(q_* 𝒪_Y, q_* 𝒪_Y)`. It is used to move
the algebra structure of `q_* 𝒪_Y` through an equivalence of categories of modules (GAGA; SGA 1
XII.4.6).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

open SheafOfModules

variable {X Y : LocallyRingedSpace.{u}} (q : Y ⟶ X)

/-- Restriction of sections of `q_* 𝒪_Y`, as a ring map. -/
abbrev directImageRes {V W : Opens X} (h : W ≤ V) :
    Y.presheaf.obj (op ((Opens.map q.base).obj V)) →+*
      Y.presheaf.obj (op ((Opens.map q.base).obj W)) :=
  (Y.presheaf.map ((Opens.map q.base).map (homOfLE h)).op).hom

lemma directImageRes_res {U V W : Opens X} (h : V ≤ U) (h' : W ≤ V)
    (s : Y.presheaf.obj (op ((Opens.map q.base).obj U))) :
    directImageRes q h' (directImageRes q h s) = directImageRes q (h'.trans h) s := by
  change (Y.presheaf.map _ ≫ Y.presheaf.map _).hom s = _
  rw [← Functor.map_comp]
  rfl

/-- The structure map `Γ(V, 𝒪_X) → Γ(V, q_* 𝒪_Y)`. -/
abbrev directImageStructure (V : Opens X) :
    X.presheaf.obj (op V) →+* Y.presheaf.obj (op ((Opens.map q.base).obj V)) :=
  (q.c.app (op V)).hom

lemma directImageRes_structure {V W : Opens X} (h : W ≤ V) (a : X.presheaf.obj (op V)) :
    directImageRes q h (directImageStructure q V a) =
      directImageStructure q W (X.presheaf.map (homOfLE h).op a) :=
  (congrArg (fun k ↦ k.hom a) (q.c.naturality (homOfLE h).op)).symm

/-- Multiplication by a section `a` over `V`, as a linear endomorphism of `(q_* 𝒪_Y)|_V`. -/
def directImageMulHomOn {V : Opens X} (a : Y.presheaf.obj (op ((Opens.map q.base).obj V))) :
    HomOn ((pushforward q).obj (unit Y.ringCatSheaf)) ((pushforward q).obj (unit Y.ringCatSheaf))
      V where
  app W hW :=
    { toFun x := directImageRes q hW a *
        (show Y.presheaf.obj (op ((Opens.map q.base).obj W)) from x)
      map_add' x y := mul_add (directImageRes q hW a) _ _
      map_smul' f x := by
        change directImageRes q hW a * (directImageStructure q W f *
          (show Y.presheaf.obj (op ((Opens.map q.base).obj W)) from x)) =
          directImageStructure q W f * (directImageRes q hW a *
            (show Y.presheaf.obj (op ((Opens.map q.base).obj W)) from x))
        exact mul_left_comm _ _ _ }
  naturality {W W'} hW'W hW x := by
    change directImageRes q (hW'W.trans hW) a * directImageRes q hW'W _ =
      directImageRes q hW'W (directImageRes q hW a * _)
    rw [map_mul, directImageRes_res]

lemma directImageMulHomOn_app {V : Opens X} (a : Y.presheaf.obj (op ((Opens.map q.base).obj V)))
    (W : Opens X) (hW : W ≤ V) (x : Y.presheaf.obj (op ((Opens.map q.base).obj W))) :
    (directImageMulHomOn q a).app W hW x = directImageRes q hW a * x :=
  rfl

/-- The multiplication of `q_* 𝒪_Y`, as a morphism `q_* 𝒪_Y ⟶ ℋom(q_* 𝒪_Y, q_* 𝒪_Y)`. -/
def directImageMul : (pushforward q).obj (unit Y.ringCatSheaf) ⟶
    sheafHom ((pushforward q).obj (unit Y.ringCatSheaf))
      ((pushforward q).obj (unit Y.ringCatSheaf)) where
  val := PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun a := directImageMulHomOn q (V := V.unop) a
          map_zero' := by
            refine HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ ?_)
            change directImageRes q hW 0 * _ = 0
            rw [map_zero, zero_mul]
          map_add' a b := by
            refine HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ ?_)
            change directImageRes q hW (_ + _) * _ =
              directImageRes q hW _ * _ + directImageRes q hW _ * _
            rw [map_add, add_mul] }
      naturality V V' i := by
        refine AddCommGrpCat.ext fun a ↦ ?_
        refine HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ ?_)
        change directImageRes q hW (directImageRes q i.unop.le _) * _ =
          directImageRes q (hW.trans i.unop.le) _ * _
        rw [directImageRes_res] }
    fun V f a ↦ by
      refine HomOn.ext (funext fun W ↦ funext fun hW ↦ LinearMap.ext fun x ↦ ?_)
      change directImageRes q hW (directImageStructure q V.unop f *
          (show Y.presheaf.obj (op ((Opens.map q.base).obj V.unop)) from a)) * _ =
        directImageStructure q W (X.presheaf.map (homOfLE hW).op f) * (directImageRes q hW _ * _)
      rw [map_mul, directImageRes_structure, mul_assoc]

lemma directImageMul_val_app_app (V : Opens X)
    (a b : Y.presheaf.obj (op ((Opens.map q.base).obj V))) :
    HomOn.app (M := (pushforward q).obj (unit Y.ringCatSheaf))
      (N := (pushforward q).obj (unit Y.ringCatSheaf)) ((directImageMul q).val.app (op V) a) V
      le_rfl b = a * b := by
  change directImageRes q le_rfl a * b = a * b
  congr 1
  exact congrArg (fun k ↦ k.hom a) (Y.presheaf.map_id _)

end AlgebraicGeometry.LocallyRingedSpace.Modules
