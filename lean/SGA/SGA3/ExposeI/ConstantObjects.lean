/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Comma.Over.Basic


/-!
# SGA 3, Exposé I, 1.8: constant objects

Let `C` be a category with sums. For a set `E` and an object `S`:

* `constantObject E S`: **(1.8.1)**, `E_S`, the sum of copies of `S` indexed by `E`;
* `constantObjectHomEquiv`: **(1.8.2)**, `Hom(E_S, T) = Hom(E, Hom(S, T))`;
* `constantObjectProj`, `constantFunctor`: the projection `E_S → S`, and `E ↦ E_S` as a functor
  from sets to `C/S`;
* `constantFunctorAdj`: (1.8.2) in `C/S`: `E ↦ E_S` is left adjoint to the sections
  `T ↦ Hom_S(S, T)` (sets in the universe of the morphisms of `C`).

Missing: the base change formula `E_{S'} = (E_S)_{S'}` and `E_S ×_S F_S = (E × F)_S`, which need
sums that commute with base change (SGA's hypothesis on `C`); the condition `(*)` and constant
groups.
-/

universe w v u

open CategoryTheory Limits

namespace SGA.SGA3.ExposeI

variable {C : Type u} [Category.{v} C]

section Constant

variable (E : Type w) (S : C) [HasCoproduct fun _ : E ↦ S]

/-- **I 1.8 (1.8.1)**: the constant object `E_S`, the sum of copies of `S` indexed by `E`. -/
noncomputable abbrev constantObject : C := ∐ fun _ : E ↦ S

/-- **I 1.8 (1.8.2)**: `Hom(E_S, T) = Hom(E, Hom(S, T))`. -/
noncomputable def constantObjectHomEquiv (T : C) :
    (constantObject E S ⟶ T) ≃ (E → (S ⟶ T)) where
  toFun g e := Sigma.ι (fun _ : E ↦ S) e ≫ g
  invFun f := Sigma.desc f
  left_inv g := Sigma.hom_ext _ _ fun e ↦ by simp
  right_inv f := funext fun e ↦ Sigma.ι_desc f e

/-- **I 1.8**: the projection `E_S → S`. -/
noncomputable def constantObjectProj : constantObject E S ⟶ S := Sigma.desc fun _ ↦ 𝟙 S

@[reassoc (attr := simp)]
lemma ι_constantObjectProj (e : E) :
    Sigma.ι (fun _ : E ↦ S) e ≫ constantObjectProj E S = 𝟙 S :=
  Sigma.ι_desc _ e

end Constant

section Functor

variable (S : C) [HasCoproducts.{w} C]

/-- **I 1.8**: `E ↦ E_S` is a functor from sets to `C/S`. -/
noncomputable abbrev constantFunctor : Type w ⥤ Over S where
  obj E := Over.mk (constantObjectProj E S)
  map {E F} f := Over.homMk (Sigma.desc fun e ↦ Sigma.ι (fun _ : F ↦ S) (f e))
    (Sigma.hom_ext _ _ fun e ↦ by simp)
  map_id E := by
    ext
    exact Sigma.hom_ext _ _ fun e ↦ by simp
  map_comp f g := by
    ext
    exact Sigma.hom_ext _ _ fun e ↦ by simp

end Functor

section Adjunction

variable (S : C) [HasCoproducts.{v} C]

lemma constantFunctor_obj_hom (E : Type v) :
    ((constantFunctor.{v} S).obj E).hom = constantObjectProj E S := rfl

/-- **I 1.8 (1.8.2)** in `C/S`: `E ↦ E_S` is left adjoint to the functor of sections
`T ↦ Hom_S(S, T)`. -/
noncomputable def constantFunctorAdj :
    constantFunctor.{v} S ⊣ coyoneda.obj (Opposite.op (Over.mk (𝟙 S))) :=
  Adjunction.mkOfHomEquiv
    { homEquiv E T :=
        { toFun g := ↾fun e ↦ (Over.homMk (U := Over.mk (𝟙 S)) (V := T)
            (Sigma.ι (fun _ : E ↦ S) e ≫ g.left) (by
              have h : g.left ≫ T.hom = constantObjectProj E S := Over.w g
              rw [Category.assoc, h]
              exact ι_constantObjectProj E S e))
          invFun f := Over.homMk (U := (constantFunctor.{v} S).obj E) (V := T)
            (Sigma.desc fun e ↦ (f e).left) (Sigma.hom_ext _ _ fun e ↦ by
              have h : (f e).left ≫ T.hom = 𝟙 S := Over.w (f e)
              change Sigma.ι (fun _ : E ↦ S) e ≫ (Sigma.desc fun e ↦ (f e).left) ≫ T.hom =
                Sigma.ι (fun _ : E ↦ S) e ≫ constantObjectProj E S
              rw [Sigma.ι_desc_assoc, h]
              exact (ι_constantObjectProj E S e).symm)
          left_inv g := by
            ext
            exact Sigma.hom_ext _ _ fun e ↦ Sigma.ι_desc _ e
          right_inv f := by
            ext e
            exact Over.OverMorphism.ext (Sigma.ι_desc (fun e ↦ (f e).left) e) }
      homEquiv_naturality_left_symm f g := by
        ext
        exact Sigma.hom_ext _ _ fun e ↦ by simp [constantFunctor] }

end Adjunction

end SGA.SGA3.ExposeI
