/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic


/-!
# SGA 3, Exposé VII_A, 3.1 and 4.1.4 d): the functor `Spec* U` of a coalgebra, and base change

Let `U` be a coalgebra over a commutative ring `R`. `Spec* U` is the functor which sends a
commutative `R`-algebra `T` to the group-like elements of the `T`-coalgebra `T ⊗ U`: the `x` with
`ε(x) = 1` and `Δ(x) = x ⊗ x`. Here `Δ(x)` and `x ⊗ x` are written in `T ⊗ (U ⊗ U)`
(`IsSpecStarPoint`, `specStar`).

* `isSpecStarPoint_baseChange_iff`: `Spec*` commutes with base change. For `R → R'` and an
  `R'`-algebra `T`, the points of `Spec*(R' ⊗ U)` (over `R'`) with values in `T` are the points of
  `Spec*(U)` with values in `T` seen as an `R`-algebra, through `T ⊗_{R'} (R' ⊗ U) ≅ T ⊗ U`.

* `isSpecStarPoint_frobTwist_iff`, **4.1.4 d)**: for `R` of characteristic `p` and `R' = R`
  through the Frobenius `π` (`FrobTwist`), this is `(Spec* U)^{(p)} ≅ Spec*(U^{(p)})`, with
  `U^{(p)} = R ⊗_{R,π} U`: `X^{(p)}(T) = X(T^π)`, where `T^π` (`AlgFrobTwist`) is `T` seen as an
  `R`-algebra through `π`.

Not done: the kernel of the Frobenius (the points `γ` with `(fr_T ⊗ U)(γ) = 1`), which is the
definition of a kernel once `Fr` is the map of points along `fr_T : T → T^π`.
-/

universe u

open TensorProduct CategoryTheory

namespace SGA.SGA3.ExposeVIIA

variable {R : Type u} [CommRing R] (U : Type u) [AddCommGroup U] [Module R U] [Coalgebra R U]
  (T : Type u) [CommRing T] [Algebra R T]

/-- The counit of `T ⊗ U`, with values in `T`: `t ⊗ u ↦ ε(u) t`. -/
noncomputable def counitT : T ⊗[R] U →ₗ[R] T :=
  (TensorProduct.rid R T).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := U)).lTensor T

/-- The comultiplication of `T ⊗ U`, with values in `T ⊗ (U ⊗ U)`: `t ⊗ u ↦ t ⊗ Δ u`. -/
noncomputable def comulT : T ⊗[R] U →ₗ[R] T ⊗[R] (U ⊗[R] U) :=
  (Coalgebra.comul (R := R) (A := U)).lTensor T

/-- The product `(t ⊗ u, t' ⊗ u') ↦ t t' ⊗ (u ⊗ u')`, `T ⊗ U × T ⊗ U → T ⊗ (U ⊗ U)`. -/
noncomputable def tmulT : T ⊗[R] U →ₗ[R] T ⊗[R] U →ₗ[R] T ⊗[R] (U ⊗[R] U) :=
  TensorProduct.curry ((LinearMap.mul' R T).rTensor (U ⊗[R] U) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R T U T U).toLinearMap)

omit [Coalgebra R U] in
lemma tmulT_tmul (t t' : T) (u u' : U) :
    tmulT U T (t ⊗ₜ[R] u) (t' ⊗ₜ[R] u') = (t * t') ⊗ₜ[R] (u ⊗ₜ[R] u') := rfl

/-- **VII_A 3.1**: the points of `Spec* U` with values in `T`: the elements `x` of `T ⊗ U` with
`ε(x) = 1` and `Δ(x) = x ⊗ x` (the group-like elements of the `T`-coalgebra `T ⊗ U`). -/
def IsSpecStarPoint (x : T ⊗[R] U) : Prop :=
  counitT U T x = 1 ∧ comulT U T x = tmulT U T x x

variable {U T} {T' : Type u} [CommRing T'] [Algebra R T']

lemma counitT_map (f : T →ₐ[R] T') (x : T ⊗[R] U) :
    counitT U T' (f.toLinearMap.rTensor U x) = f (counitT U T x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t u => simp [counitT]

lemma comulT_map (f : T →ₐ[R] T') (x : T ⊗[R] U) :
    comulT U T' (f.toLinearMap.rTensor U x) = f.toLinearMap.rTensor (U ⊗[R] U) (comulT U T x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t u => simp [comulT]

omit [Coalgebra R U] in
lemma tmulT_map (f : T →ₐ[R] T') (x y : T ⊗[R] U) :
    tmulT U T' (f.toLinearMap.rTensor U x) (f.toLinearMap.rTensor U y) =
      f.toLinearMap.rTensor (U ⊗[R] U) (tmulT U T x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul t u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t' u' => simp [tmulT_tmul]

lemma IsSpecStarPoint.map (f : T →ₐ[R] T') {x : T ⊗[R] U} (hx : IsSpecStarPoint U T x) :
    IsSpecStarPoint U T' (f.toLinearMap.rTensor U x) :=
  ⟨by rw [counitT_map, hx.1, map_one], by rw [comulT_map, tmulT_map, hx.2]⟩

variable (U) in
/-- **VII_A 3.1**: the functor `Spec* U` on commutative `R`-algebras: `T ↦` the group-like elements
of `T ⊗ U`. -/
noncomputable def specStar : CategoryTheory.Functor (CommAlgCat.{u} R) (Type u) where
  obj T := {x : T ⊗[R] U // IsSpecStarPoint U T x}
  map f := ↾fun x ↦ ⟨f.hom.toLinearMap.rTensor U x.1, x.2.map f.hom⟩
  map_id T := CategoryTheory.ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by simp)
  map_comp f g := CategoryTheory.ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
    change (g.hom.comp f.hom).toLinearMap.rTensor U x.1 =
      g.hom.toLinearMap.rTensor U (f.hom.toLinearMap.rTensor U x.1)
    rw [AlgHom.comp_toLinearMap, LinearMap.rTensor_comp, LinearMap.comp_apply])

section BaseChange

variable {R' : Type u} [CommRing R'] [Algebra R R'] {T : Type u} [CommRing T] [Algebra R' T]
  [Algebra R T] [IsScalarTower R R' T]

/-- `T ⊗_{R'} (R' ⊗_R U) ≅ T ⊗_R U`. -/
noncomputable abbrev specStarEquiv : T ⊗[R'] (R' ⊗[R] U) ≃ₗ[T] T ⊗[R] U :=
  AlgebraTensorModule.cancelBaseChange R R' T T U

/-- `T ⊗_{R'} ((R' ⊗ U) ⊗_{R'} (R' ⊗ U)) ≅ T ⊗_R (U ⊗ U)`. -/
noncomputable def specStarEquiv₂ :
    T ⊗[R'] ((R' ⊗[R] U) ⊗[R'] (R' ⊗[R] U)) →ₗ[R'] T ⊗[R] (U ⊗[R] U) :=
  ((AlgebraTensorModule.cancelBaseChange R R' T T (U ⊗[R] U)).toLinearMap.restrictScalars R') ∘ₗ
    ((AlgebraTensorModule.distribBaseChange R R' U U).symm.toLinearMap.lTensor T)

lemma counitT_baseChange (x : T ⊗[R'] (R' ⊗[R] U)) :
    counitT (R' ⊗[R] U) T x = counitT U T (specStarEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul r u =>
      show (Coalgebra.counit (R := R) u • r) • t = Coalgebra.counit (R := R) u • (r • t)
      exact smul_assoc _ _ _

lemma comulT_baseChange (x : T ⊗[R'] (R' ⊗[R] U)) :
    specStarEquiv₂ (comulT (R' ⊗[R] U) T x) = comulT U T (specStarEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul r u =>
      simp only [comulT, LinearMap.lTensor_tmul, TensorProduct.comul_tmul,
        CommSemiring.comul_apply, specStarEquiv, AlgebraTensorModule.cancelBaseChange_tmul]
      generalize Coalgebra.comul (R := R) u = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [tmul_add, map_add, hz, hz']
      | tmul a b => simp [specStarEquiv₂]

omit [Coalgebra R U] in
lemma tmulT_baseChange (x y : T ⊗[R'] (R' ⊗[R] U)) :
    specStarEquiv₂ (tmulT (R' ⊗[R] U) T x y) =
      tmulT U T (specStarEquiv x) (specStarEquiv y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul t a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t' b =>
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [tmul_add, map_add, LinearMap.add_apply, ha, ha']
      | tmul r u =>
        induction b using TensorProduct.induction_on with
        | zero => simp
        | add b b' hb hb' => simp only [tmul_add, map_add, hb, hb']
        | tmul r' u' =>
          simp [specStarEquiv₂, tmulT_tmul, mul_smul, smul_comm r r']

omit [Coalgebra R U] in
lemma specStarEquiv₂_injective :
    Function.Injective (specStarEquiv₂ (R := R) (U := U) (T := T) (R' := R')) := by
  have h₁ := (AlgebraTensorModule.cancelBaseChange R R' T T (U ⊗[R] U)).injective
  have h₂ := (LinearEquiv.lTensor T (AlgebraTensorModule.distribBaseChange R R' U U).symm).injective
  exact h₁.comp h₂

/-- **VII_A 3.1**, base change: for `R → R'` and an `R'`-algebra `T`, the points of `Spec*(R' ⊗ U)`
over `R'` with values in `T` are those of `Spec*(U)` over `R`, through
`T ⊗_{R'} (R' ⊗ U) ≅ T ⊗ U`. -/
theorem isSpecStarPoint_baseChange_iff (x : T ⊗[R'] (R' ⊗[R] U)) :
    IsSpecStarPoint (R' ⊗[R] U) T x ↔ IsSpecStarPoint U T (specStarEquiv x) := by
  unfold IsSpecStarPoint
  rw [counitT_baseChange, ← comulT_baseChange, ← tmulT_baseChange,
    specStarEquiv₂_injective.eq_iff]

end BaseChange

section Frobenius

variable (R : Type u) [CommRing R]

/-- `R` seen as an `R`-algebra through the Frobenius `π : r ↦ r ^ p`. -/
@[nolint unusedArguments]
def FrobTwist (_p : ℕ) : Type u := R

variable (p : ℕ)

instance : CommRing (FrobTwist R p) := inferInstanceAs (CommRing R)

variable [ExpChar R p]

instance : Algebra R (FrobTwist R p) := (frobenius R p).toAlgebra

variable {R} (T : Type u) [CommRing T] [Algebra R T]

/-- `T^π`: an `R`-algebra `T` seen as an `R`-algebra through the Frobenius of `R`. As an algebra
over `FrobTwist R p` (which is `R`), it is `T`. -/
@[nolint unusedArguments]
def AlgFrobTwist (_R : Type u) (_p : ℕ) (T : Type u) : Type u := T

instance : CommRing (AlgFrobTwist R p T) := inferInstanceAs (CommRing T)

instance : Algebra (FrobTwist R p) (AlgFrobTwist R p T) :=
  (algebraMap R T : FrobTwist R p →+* T).toAlgebra

instance : Algebra R (AlgFrobTwist R p T) :=
  ((algebraMap R T).comp (frobenius R p) : R →+* T).toAlgebra

instance : IsScalarTower R (FrobTwist R p) (AlgFrobTwist R p T) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

variable (U : Type u) [AddCommGroup U] [Module R U] [Coalgebra R U]

/-- **VII_A 4.1.4 d)**: `(Spec* U)^{(p)} ≅ Spec*(U^{(p)})`, with `U^{(p)} = R ⊗_{R,π} U`. The points
of `Spec*(U^{(p)})` with values in an `R`-algebra `T` are the points of `Spec* U` with values in
`T^π`, i.e. the points of `(Spec* U)^{(p)}` with values in `T`. -/
theorem isSpecStarPoint_frobTwist_iff (x : AlgFrobTwist R p T ⊗[FrobTwist R p]
      (FrobTwist R p ⊗[R] U)) :
    IsSpecStarPoint (FrobTwist R p ⊗[R] U) (AlgFrobTwist R p T) x ↔
      IsSpecStarPoint U (AlgFrobTwist R p T) (specStarEquiv x) :=
  isSpecStarPoint_baseChange_iff x

end Frobenius

end SGA.SGA3.ExposeVIIA
