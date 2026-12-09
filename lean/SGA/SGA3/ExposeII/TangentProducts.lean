/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.TangentFunctor
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes


/-!
# SGA 3, Exposé II, 3.8: tangent vectors of a product of functors

`LieProd.equiv` gives 3.8 for groups (`Lie(G × H) = Lie(G) × Lie(H)`). Here `X`, `Y` are any
functors and `X × Y` is mathlib's `FunctorToTypes.prod X Y`.

* (3.8.1) holds by definition: `(X × Y)(I_T(M)) = X(I_T(M)) × Y(I_T(M))`.
* `tangentAtFunctorProdEquiv`: **(3.8.2)**, `L^{(x,y)}_{X × Y}(M) ≅ L^x_X(M) × L^y_Y(M)`,
  functorial in `M` (`tangentAtFunctorProdEquiv_map`).
* `conditionE_prod`: **3.8 bis**, `X × Y` satisfies (E) if `X` and `Y` do.
* `tangentAtFunctorProdLinearEquiv`: then (3.8.2) is linear for the module structures of 3.5–3.6.
-/

universe s w v u

open CategoryTheory Opposite SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {X Y : Cᵒᵖ ⥤ Type s}

/-- **II 3.8 bis** for functors: the product of two functors that satisfy (E) satisfies (E). -/
instance conditionE_prod [ConditionE O X] [ConditionE O Y] :
    ConditionE O (FunctorToTypes.prod X Y) where
  ext {T M N _ _ _ _ _ _ _ _ x y} h₁ h₂ := by
    have p₁ := Prod.ext_iff.mp h₁
    have p₂ := Prod.ext_iff.mp h₂
    exact Prod.ext (ConditionE.ext (O := O) (X := X) p₁.1 p₂.1)
      (ConditionE.ext (O := O) (X := Y) p₁.2 p₂.2)
  exists_lift {T M N _ _ _ _ _ _ _ _} a b h := by
    have p := Prod.ext_iff.mp h
    obtain ⟨x, hx₁, hx₂⟩ := ConditionE.exists_lift (O := O) (X := X) a.1 b.1 p.1
    obtain ⟨y, hy₁, hy₂⟩ := ConditionE.exists_lift (O := O) (X := Y) a.2 b.2 p.2
    exact ⟨(x, y), Prod.ext hx₁ hy₁, Prod.ext hx₂ hy₂⟩

variable {T : C} (x : X.obj (op T)) (y : Y.obj (op T)) (M : Type w) [AddCommGroup M]
  [Module (O.obj (op T)) M]

/-- The point `(x, y)` of `X × Y`. -/
abbrev prodPoint : (FunctorToTypes.prod X Y).obj (op T) := (x, y)

/-- **II 3.8.2**: a tangent vector of `X × Y` at `(x, y)` is a pair of tangent vectors of `X` at
`x` and of `Y` at `y`. -/
def tangentAtFunctorProdEquiv :
    TangentAt O (FunctorToTypes.prod X Y) (prodPoint x y) M ≃
      TangentAt O X x M × TangentAt O Y y M where
  toFun v := (⟨v.1.1, congrArg Prod.fst v.2⟩, ⟨v.1.2, congrArg Prod.snd v.2⟩)
  invFun p := ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {x y M}

/-- **II 3.8.2** is functorial in `M`. -/
lemma tangentAtFunctorProdEquiv_map {N : Type w} [AddCommGroup N] [Module (O.obj (op T)) N]
    (g : M →ₗ[O.obj (op T)] N)
    (v : TangentAt O (FunctorToTypes.prod X Y) (prodPoint x y) M) :
    tangentAtFunctorProdEquiv x y N (TangentAt.map g v) =
      (TangentAt.map g (tangentAtFunctorProdEquiv x y M v).1,
        TangentAt.map g (tangentAtFunctorProdEquiv x y M v).2) := rfl

variable [ConditionE O X] [ConditionE O Y]

/-- The first component of `tangentAtFunctorProdEquiv` commutes with `pair`. -/
lemma tangentAtFunctorProdEquiv_pair_fst {N : Type w} [AddCommGroup N] [Module (O.obj (op T)) N]
    [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
    [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N]
    (v : TangentAt O (FunctorToTypes.prod X Y) (prodPoint x y) M)
    (w : TangentAt O (FunctorToTypes.prod X Y) (prodPoint x y) N) :
    (tangentAtFunctorProdEquiv x y (M × N) (TangentAt.pair O v w)).1 =
      TangentAt.pair O (tangentAtFunctorProdEquiv x y M v).1
        (tangentAtFunctorProdEquiv x y N w).1 := by
  refine TangentAt.ext_prod ?_ ?_
  · rw [TangentAt.map_fst_pair]
    exact congrArg (fun z ↦ (tangentAtFunctorProdEquiv x y M z).1)
      (TangentAt.map_fst_pair v w)
  · rw [TangentAt.map_snd_pair]
    exact congrArg (fun z ↦ (tangentAtFunctorProdEquiv x y N z).1)
      (TangentAt.map_snd_pair v w)

/-- The second component of `tangentAtFunctorProdEquiv` commutes with `pair`. -/
lemma tangentAtFunctorProdEquiv_pair_snd {N : Type w} [AddCommGroup N] [Module (O.obj (op T)) N]
    [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
    [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N]
    (v : TangentAt O (FunctorToTypes.prod X Y) (prodPoint x y) M)
    (w : TangentAt O (FunctorToTypes.prod X Y) (prodPoint x y) N) :
    (tangentAtFunctorProdEquiv x y (M × N) (TangentAt.pair O v w)).2 =
      TangentAt.pair O (tangentAtFunctorProdEquiv x y M v).2
        (tangentAtFunctorProdEquiv x y N w).2 := by
  refine TangentAt.ext_prod ?_ ?_
  · rw [TangentAt.map_fst_pair]
    exact congrArg (fun z ↦ (tangentAtFunctorProdEquiv x y M z).2)
      (TangentAt.map_fst_pair v w)
  · rw [TangentAt.map_snd_pair]
    exact congrArg (fun z ↦ (tangentAtFunctorProdEquiv x y N z).2)
      (TangentAt.map_snd_pair v w)

variable (x y M) [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]

/-- **II 3.8.2**, with the module structures of 3.5–3.6: for functors that satisfy (E),
`L^{(x,y)}_{X × Y}(M) ≅ L^x_X(M) × L^y_Y(M)` linearly. -/
noncomputable def tangentAtFunctorProdLinearEquiv :
    TangentAt O (FunctorToTypes.prod X Y) (prodPoint x y) M ≃ₗ[O.obj (op T)]
      TangentAt O X x M × TangentAt O Y y M where
  __ := tangentAtFunctorProdEquiv x y M
  map_add' v w := by
    change tangentAtFunctorProdEquiv x y M (TangentAt.map _ (TangentAt.pair O v w)) = _
    rw [tangentAtFunctorProdEquiv_map, tangentAtFunctorProdEquiv_pair_fst,
      tangentAtFunctorProdEquiv_pair_snd]
    rfl
  map_smul' a v := by
    change tangentAtFunctorProdEquiv x y M (TangentAt.map _ v) = _
    rw [tangentAtFunctorProdEquiv_map]
    rfl

end SGA.SGA3.ExposeII
