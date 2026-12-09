/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.TangentFunctor

/-!
# SGA 3, Exposé II, 2.2.1: tangent vectors with values in a free module

Let `X` be a functor satisfying condition (E) (II 3.5; schemes do, 3.5.1), and `x ∈ X(T)`.

* `tangentComponents_bijective`: **2.2.1**, a tangent vector at `x` with values in `O(T)^n` is the
  same as `n` tangent vectors with values in `O(T)`, by its components: `Hom_S(I_S(M), X)` is the
  `n`-fold product over `X` of `Hom_S(I_S, X)`. By induction from `R^(n+1) = R × R^n` and 2.2
  (`TangentAt.prodEquiv`).
-/

universe s w v u

open CategoryTheory Opposite

namespace SGA.SGA3.ExposeII

/-- `R^(n+1) = R × R^n`, linearly. -/
def finConsLinearEquiv (R : Type*) [CommRing R] (n : ℕ) :
    (Fin (n + 1) → R) ≃ₗ[R] R × (Fin n → R) where
  toFun f := (f 0, Fin.tail f)
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by simp

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {X : Cᵒᵖ ⥤ Type s} {T : C} {x : X.obj (op T)}

/-- The `n` components of a tangent vector with values in `O(T)^n`. -/
def tangentComponents (n : ℕ) (v : TangentAt O X x (Fin n → O.obj (op T))) :
    Fin n → TangentAt O X x (O.obj (op T)) :=
  fun i ↦ TangentAt.map (LinearMap.proj i) v

/-- `map e` is bijective for a linear equivalence `e`. -/
lemma map_bijective_of_equiv {M N : Type w} [AddCommGroup M] [Module (O.obj (op T)) M]
    [AddCommGroup N] [Module (O.obj (op T)) N] (e : M ≃ₗ[O.obj (op T)] N) :
    Function.Bijective (TangentAt.map (X := X) (x := x) (e : M →ₗ[O.obj (op T)] N)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨TangentAt.map (e.symm : N →ₗ[_] M), ?_, ?_⟩
  · intro v
    rw [← TangentAt.map_comp]
    simp [TangentAt.map_id]
  · intro v
    rw [← TangentAt.map_comp]
    simp [TangentAt.map_id]

/-- **II 2.2.1**: let `X` satisfy condition (E) (for example a scheme, 3.5.1). A tangent vector of
`X` at `x` with values in the free module `O(T)^n` is the same as `n` tangent vectors with values
in `O(T)`: `Hom_S(I_S(M), X)` is the `n`-fold product of `Hom_S(I_S, X)` over `X`. -/
theorem tangentComponents_bijective [ConditionE O X] (n : ℕ) :
    Function.Bijective (tangentComponents (O := O) (X := X) (x := x) n) := by
  induction n with
  | zero =>
    refine ⟨fun v w _ ↦ ?_, fun f ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    have h0 : (LinearMap.id : (Fin 0 → O.obj (op T)) →ₗ[O.obj (op T)] (Fin 0 → O.obj (op T))) =
        0 := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [← TangentAt.map_id v, ← TangentAt.map_id w, h0, TangentAt.map_zero_apply,
      TangentAt.map_zero_apply]
  | succ n ih =>
    let R := O.obj (op T)
    let e := finConsLinearEquiv R n
    have key : tangentComponents (O := O) (X := X) (x := x) (n + 1) =
        (Fin.consEquiv fun _ ↦ TangentAt O X x R) ∘ Prod.map id (tangentComponents n) ∘
          (TangentAt.prodEquiv (O := O) (X := X) (x := x) (M := R) (N := Fin n → R)) ∘
            TangentAt.map (e : (Fin (n + 1) → R) →ₗ[R] R × (Fin n → R)) := by
      funext v i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change TangentAt.map (LinearMap.proj 0) v =
          TangentAt.map (LinearMap.fst R R (Fin n → R)) (TangentAt.map (e : _ →ₗ[R] _) v)
        rw [← TangentAt.map_comp]
        rfl
      · change TangentAt.map (LinearMap.proj j.succ) v = TangentAt.map (LinearMap.proj j)
          (TangentAt.map (LinearMap.snd R R (Fin n → R)) (TangentAt.map (e : _ →ₗ[R] _) v))
        rw [← TangentAt.map_comp, ← TangentAt.map_comp]
        rfl
    rw [key]
    exact (Equiv.bijective _).comp ((Function.Bijective.prodMap Function.bijective_id ih).comp
      ((LinearEquiv.bijective _).comp (map_bijective_of_equiv e)))

end SGA.SGA3.ExposeII
