/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Finiteness.Projective

/-!
# The dual of a finite projective Hopf algebra

Let `A` be a Hopf algebra over `R` which is a finite and projective `R`-module.

* `HopfDual R A`: the linear forms on `A`, with the convolution product `(f * g)(x) = ∑ f(x₁) g(x₂)`.
* It is a Hopf algebra: the comultiplication of `f` is the element of `HopfDual R A ⊗ HopfDual R A` with values `(x, y) ↦ f(x y)`, the counit of
  `f` is `f(1)`, the antipode is `f ↦ f ∘ S`.
* It is commutative if `A` is cocommutative (`HopfDual.instCommRing`), and cocommutative if `A` is commutative (`HopfDual.isCocomm`).
* `HopfDual.isGroupLikeElem_iff`: the group-like elements of the dual are the homomorphisms of algebras `A → R`.

## References

* SGA 3, Exposé VII_A, 3.1.1, 3.3.1.
-/

open TensorProduct Coalgebra WithConv

/-- The dual of a coalgebra, with the convolution product. -/
def HopfDual (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] : Type _ := WithConv (A →ₗ[R] R)

namespace HopfDual

variable {R A : Type*} [CommRing R]

section Algebra

variable [AddCommGroup A] [Module R A] [Coalgebra R A]

noncomputable instance : Ring (HopfDual R A) := inferInstanceAs (Ring (WithConv (A →ₗ[R] R)))

noncomputable instance : Algebra R (HopfDual R A) := inferInstanceAs (Algebra R (WithConv (A →ₗ[R] R)))

noncomputable instance instCommRing [IsCocomm R A] : CommRing (HopfDual R A) := inferInstanceAs (CommRing (WithConv (A →ₗ[R] R)))

/-- An element of the dual, as a linear form. -/
noncomputable def toDual : HopfDual R A ≃ₗ[R] Module.Dual R A :=
  { WithConv.equiv (A →ₗ[R] R) with
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

noncomputable instance : CoeFun (HopfDual R A) fun _ ↦ A → R := ⟨fun f ↦ toDual f⟩

@[ext]
lemma ext {f g : HopfDual R A} (h : ∀ x, f x = g x) : f = g := toDual.injective (LinearMap.ext h)

@[simp] lemma add_apply (f g : HopfDual R A) (x : A) : (f + g) x = f x + g x := rfl

@[simp] lemma smul_apply (r : R) (f : HopfDual R A) (x : A) : (r • f) x = r * f x := rfl

@[simp] lemma map_add (f : HopfDual R A) (x y : A) : f (x + y) = f x + f y := _root_.map_add (toDual f) x y

@[simp] lemma map_smul (f : HopfDual R A) (r : R) (x : A) : f (r • x) = r * f x := _root_.map_smul (toDual f) r x

@[simp] lemma one_apply (x : A) : (1 : HopfDual R A) x = counit (R := R) x := rfl

lemma mul_apply (f g : HopfDual R A) (x : A) : (f * g) x = LinearMap.mul' R R (TensorProduct.map (toDual f) (toDual g) (comul x)) := rfl

lemma mul_apply_repr (f g : HopfDual R A) {x : A} {ι : Type*} (r : Coalgebra.Repr R x ι) :
    (f * g) x = ∑ i ∈ r.index, f (r.left i) * g (r.right i) := by
  rw [mul_apply, ← r.eq, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]

@[simp] lemma algebraMap_apply (r : R) (x : A) : (algebraMap R (HopfDual R A) r) x = r * counit (R := R) x := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply]

/-- The evaluation at an element of `A`. -/
noncomputable def evalAt (x : A) : HopfDual R A →ₗ[R] R := (LinearMap.applyₗ x).comp toDual.toLinearMap

@[simp] lemma evalAt_apply (x : A) (f : HopfDual R A) : evalAt x f = f x := rfl

/-- The evaluation of the first factor of a tensor product. -/
noncomputable def contract (N : Type*) [AddCommGroup N] [Module R N] (x : A) : HopfDual R A ⊗[R] N →ₗ[R] N :=
  (TensorProduct.lid R N).toLinearMap.comp ((evalAt x).rTensor N)

@[simp] lemma contract_tmul {N : Type*} [AddCommGroup N] [Module R N] (x : A) (f : HopfDual R A) (n : N) : contract N x (f ⊗ₜ n) = f x • n := by
  simp [contract]

/-- The evaluation of an element of the tensor square. -/
noncomputable def eval₂ (x y : A) : HopfDual R A ⊗[R] HopfDual R A →ₗ[R] R := (evalAt y).comp (contract _ x)

@[simp] lemma eval₂_tmul (x y : A) (f g : HopfDual R A) : eval₂ x y (f ⊗ₜ g) = f x * g y := by
  simp [eval₂]

lemma eval₂_apply (x y : A) (z : HopfDual R A ⊗[R] HopfDual R A) : eval₂ x y z = contract _ x z y := rfl

end Algebra

section DualBasis

variable [AddCommGroup A] [Module R A] [Coalgebra R A] [Module.Finite R A] [Module.Projective R A]

variable (R A) in
/-- A finite and projective module has a "dual basis". -/
lemma exists_dualBasis : ∃ (n : ℕ) (a : Fin n → A) (φ : Fin n → HopfDual R A), ∀ x, ∑ i, φ i x • a i = x := by
  obtain ⟨n, f, g, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R A
  refine ⟨n, fun i ↦ f (Pi.single i 1), fun i ↦ toDual.symm ((LinearMap.proj i).comp g), fun x ↦ ?_⟩
  have h1 : f (g x) = x := LinearMap.congr_fun h x
  conv_rhs => rw [← h1, LinearMap.pi_apply_eq_sum_univ f (g x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : (toDual.symm ((LinearMap.proj i).comp g)) x = g x i := by
    change toDual (toDual.symm _) x = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have h3 : (Pi.single i 1 : Fin n → R) = fun j ↦ if i = j then 1 else 0 := by
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [h2]
  exact congrArg (fun v ↦ g x i • f v) h3

omit [Module.Finite R A] [Module.Projective R A] in
lemma eq_sum_of_dualBasis {n : ℕ} {a : Fin n → A} {φ : Fin n → HopfDual R A} (h : ∀ x, ∑ i, φ i x • a i = x) (f : HopfDual R A) :
    f = ∑ i, f (a i) • φ i := by
  ext x
  have h1 : (∑ i, f (a i) • φ i) x = ∑ i, f (a i) * φ i x := by
    change evalAt x (∑ i, f (a i) • φ i) = _
    rw [map_sum]
    rfl
  rw [h1]
  conv_lhs => rw [← h x]
  change toDual f (∑ i, φ i x • a i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (_root_.map_smul (toDual f) _ _).trans (mul_comm _ _)

/-- An element of `HopfDual R A ⊗ N` is determined by its values. -/
lemma ext_contract {N : Type*} [AddCommGroup N] [Module R N] {z w : HopfDual R A ⊗[R] N} (h : ∀ x, contract N x z = contract N x w) : z = w := by
  obtain ⟨n, a, φ, hφ⟩ := exists_dualBasis R A
  have key (z : HopfDual R A ⊗[R] N) : z = ∑ i, φ i ⊗ₜ contract N (a i) z := by
    induction z with
    | zero => simp
    | add z w hz hw =>
      conv_lhs => rw [hz, hw]
      simp only [_root_.map_add, tmul_add, Finset.sum_add_distrib]
    | tmul f m =>
      simp only [contract_tmul, tmul_smul, smul_tmul']
      rw [← sum_tmul, ← eq_sum_of_dualBasis hφ]
  rw [key z, key w]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h]

lemma ext₂ {z w : HopfDual R A ⊗[R] HopfDual R A} (h : ∀ x y, eval₂ x y z = eval₂ x y w) : z = w :=
  ext_contract fun x ↦ HopfDual.ext fun y ↦ h x y

lemma ext₃ {z w : HopfDual R A ⊗[R] (HopfDual R A ⊗[R] HopfDual R A)} (h : ∀ x y u, eval₂ y u (contract _ x z) = eval₂ y u (contract _ x w)) :
    z = w := ext_contract fun x ↦ ext₂ fun y u ↦ h x y u

end DualBasis

section Bialgebra

variable [Ring A] [Bialgebra R A] [Module.Finite R A] [Module.Projective R A]

/-- The linear form `f` gives an element of the tensor square with values `f (x * y)`. -/
lemma exists_comul : ∃ c : HopfDual R A →ₗ[R] HopfDual R A ⊗[R] HopfDual R A, ∀ f x y, eval₂ x y (c f) = f (x * y) := by
  obtain ⟨n, a, φ, hφ⟩ := exists_dualBasis R A
  refine ⟨∑ i, ∑ j, (evalAt (a i * a j)).smulRight (φ i ⊗ₜ φ j), fun f x y ↦ ?_⟩
  have h1 : f (x * y) = ∑ i, ∑ j, φ i x * φ j y * f (a i * a j) := by
    conv_lhs => rw [← hφ x, ← hφ y, Finset.sum_mul_sum]
    change toDual f _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm]
    exact _root_.map_smul (toDual f) _ _
  rw [h1]
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, _root_.map_smul, eval₂_tmul, evalAt_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

noncomputable instance : CoalgebraStruct R (HopfDual R A) where
  comul := exists_comul.choose
  counit := evalAt 1

lemma eval₂_comul (f : HopfDual R A) (x y : A) : eval₂ x y (comul (R := R) f) = f (x * y) := exists_comul.choose_spec f x y

lemma counit_apply (f : HopfDual R A) : counit (R := R) f = f 1 := rfl

omit [Module.Finite R A] [Module.Projective R A] in
lemma eval₂_contract_assoc (x y u : A) (z : HopfDual R A ⊗[R] HopfDual R A) (g : HopfDual R A) :
    eval₂ y u (contract _ x (TensorProduct.assoc R _ _ _ (z ⊗ₜ g))) = eval₂ x y z * g u := by
  induction z with
  | zero => simp
  | add z w hz hw => rw [add_tmul, _root_.map_add, _root_.map_add, _root_.map_add, hz, hw, _root_.map_add, add_mul]
  | tmul f f' => simp [mul_assoc]

lemma eval₂_contract_rTensor (x y u : A) (z : HopfDual R A ⊗[R] HopfDual R A) :
    eval₂ y u (contract _ x (TensorProduct.assoc R _ _ _ (comul.rTensor _ z))) = eval₂ (x * y) u z := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [_root_.map_add, hz, hw]
  | tmul f g => rw [LinearMap.rTensor_tmul, eval₂_contract_assoc, eval₂_comul, eval₂_tmul]

lemma eval₂_contract_lTensor (x y u : A) (z : HopfDual R A ⊗[R] HopfDual R A) :
    eval₂ y u (contract _ x (comul.lTensor _ z)) = eval₂ x (y * u) z := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [_root_.map_add, hz, hw]
  | tmul f g => rw [LinearMap.lTensor_tmul, contract_tmul, _root_.map_smul, eval₂_comul, eval₂_tmul, smul_eq_mul]

lemma lid_counit_rTensor (z : HopfDual R A ⊗[R] HopfDual R A) :
    TensorProduct.lid R _ (counit.rTensor _ z) = contract _ 1 z := rfl

lemma rid_counit_lTensor (z : HopfDual R A ⊗[R] HopfDual R A) (x : A) :
    (TensorProduct.rid R _ (counit.lTensor _ z)) x = eval₂ x 1 z := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [_root_.map_add, LinearMap.add_apply, hz, hw]
  | tmul f g => simp [counit_apply, mul_comm]

noncomputable instance : Coalgebra R (HopfDual R A) where
  coassoc := LinearMap.ext fun f ↦ ext₃ fun x y u ↦ by
    change eval₂ y u (contract _ x (TensorProduct.assoc R _ _ _ (comul.rTensor _ (comul f)))) = eval₂ y u (contract _ x (comul.lTensor _ (comul f)))
    rw [eval₂_contract_rTensor, eval₂_contract_lTensor, eval₂_comul, eval₂_comul, mul_assoc]
  rTensor_counit_comp_comul := LinearMap.ext fun f ↦ (TensorProduct.lid R _).injective (HopfDual.ext fun x ↦ by
    change (TensorProduct.lid R _ (counit.rTensor _ (comul f))) x = (TensorProduct.lid R _ (1 ⊗ₜ f)) x
    rw [lid_counit_rTensor, ← eval₂_apply, eval₂_comul, one_mul, TensorProduct.lid_tmul, one_smul])
  lTensor_counit_comp_comul := LinearMap.ext fun f ↦ (TensorProduct.rid R _).injective (HopfDual.ext fun x ↦ by
    change (TensorProduct.rid R _ (counit.lTensor _ (comul f))) x = (TensorProduct.rid R _ (f ⊗ₜ 1)) x
    rw [rid_counit_lTensor, eval₂_comul, mul_one, TensorProduct.rid_tmul, one_smul])

omit [Module.Finite R A] [Module.Projective R A] in
/-- The values of a product in the tensor square. -/
lemma eval₂_mul {x y : A} {ι κ : Type*} (r : Coalgebra.Repr R x ι) (r' : Coalgebra.Repr R y κ) (z w : HopfDual R A ⊗[R] HopfDual R A) :
    eval₂ x y (z * w) = ∑ i ∈ r.index, ∑ j ∈ r'.index, eval₂ (r.left i) (r'.left j) z * eval₂ (r.right i) (r'.right j) w := by
  induction z with
  | zero => simp
  | add z z' hz hz' =>
    rw [add_mul, _root_.map_add, hz, hz', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [_root_.map_add, add_mul]
  | tmul f g =>
    induction w with
    | zero => simp
    | add w w' hw hw' =>
      rw [mul_add, _root_.map_add, hw, hw', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [_root_.map_add, mul_add]
    | tmul f' g' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, eval₂_tmul, mul_apply_repr f f' r, mul_apply_repr g g' r', Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eval₂_tmul, eval₂_tmul]
      ring

/-- The representation of `Δ(x y)` as a product. -/
noncomputable def mulRepr {x y : A} {ι κ : Type*} (r : Coalgebra.Repr R x ι) (r' : Coalgebra.Repr R y κ) :
    Coalgebra.Repr R (x * y) (ι × κ) where
  index := r.index ×ˢ r'.index
  left p := r.left p.1 * r'.left p.2
  right p := r.right p.1 * r'.right p.2
  eq := by
    rw [Bialgebra.comul_mul, ← r.eq, ← r'.eq, Finset.sum_mul_sum, Finset.sum_product]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]

/-- The representation of `Δ(1)`. -/
noncomputable def oneRepr : Coalgebra.Repr R (1 : A) Unit where
  index := {()}
  left _ := 1
  right _ := 1
  eq := by rw [Finset.sum_singleton, Bialgebra.comul_one]; rfl

noncomputable instance : Bialgebra R (HopfDual R A) := Bialgebra.mk' R (HopfDual R A)
  (by rw [counit_apply, one_apply, Bialgebra.counit_one])
  (fun {f g} ↦ by
    rw [counit_apply, counit_apply, counit_apply, mul_apply_repr f g oneRepr]
    exact Finset.sum_singleton _ _)
  (ext₂ fun x y ↦ by
    rw [eval₂_comul, one_apply, Bialgebra.counit_mul, Algebra.TensorProduct.one_def, eval₂_tmul, one_apply, one_apply])
  (fun {f g} ↦ ext₂ fun x y ↦ by
    rw [eval₂_comul, mul_apply_repr f g (mulRepr (Repr.arbitrary R x) (Repr.arbitrary R y)), eval₂_mul (Repr.arbitrary R x) (Repr.arbitrary R y)]
    simp only [eval₂_comul]
    exact Finset.sum_product _ _ _)

/-- VII_A 3.1.1: the dual of a commutative algebra is cocommutative. -/
instance isCocomm {A : Type*} [CommRing A] [Bialgebra R A] [Module.Finite R A] [Module.Projective R A] : IsCocomm R (HopfDual R A) where
  comm_comp_comul := LinearMap.ext fun f ↦ ext₂ fun x y ↦ by
    have h (z : HopfDual R A ⊗[R] HopfDual R A) : eval₂ x y (TensorProduct.comm R _ _ z) = eval₂ y x z := by
      induction z with
      | zero => simp
      | add z w hz hw => simp only [_root_.map_add, hz, hw]
      | tmul f g => simp [mul_comm]
    exact (h _).trans (by rw [eval₂_comul, eval₂_comul, mul_comm])

/-- VII_A 3.1.2.1: the group-like elements of the dual are the homomorphisms of algebras. -/
theorem isGroupLikeElem_iff (f : HopfDual R A) : IsGroupLikeElem R f ↔ f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y := by
  refine ⟨fun h ↦ ⟨h.1, fun x y ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ext₂ fun x y ↦ ?_⟩⟩
  · rw [← eval₂_comul, h.2, eval₂_tmul]
  · rw [eval₂_comul, h2, eval₂_tmul]

end Bialgebra

section HopfAlgebra

variable [Ring A] [HopfAlgebra R A] [Module.Finite R A] [Module.Projective R A]

/-- The transpose of the antipode. -/
noncomputable def antipodeMap : HopfDual R A →ₗ[R] HopfDual R A :=
  toDual.symm.toLinearMap.comp ((LinearMap.lcomp R R (HopfAlgebra.antipode R)).comp toDual.toLinearMap)

omit [Module.Finite R A] [Module.Projective R A] in
@[simp] lemma antipodeMap_apply (f : HopfDual R A) (x : A) : antipodeMap f x = f (HopfAlgebra.antipode R x) := rfl

omit [Module.Finite R A] [Module.Projective R A] in
lemma mul'_antipode_rTensor {x : A} {ι : Type*} (r : Coalgebra.Repr R x ι) (z : HopfDual R A ⊗[R] HopfDual R A) :
    (LinearMap.mul' R (HopfDual R A) (antipodeMap.rTensor _ z)) x =
      ∑ i ∈ r.index, eval₂ (HopfAlgebra.antipode R (r.left i)) (r.right i) z := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [_root_.map_add, LinearMap.add_apply, hz, hw, Finset.sum_add_distrib]
  | tmul f g =>
    rw [LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_apply_repr _ _ r]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [antipodeMap_apply, eval₂_tmul]

omit [Module.Finite R A] [Module.Projective R A] in
lemma mul'_antipode_lTensor {x : A} {ι : Type*} (r : Coalgebra.Repr R x ι) (z : HopfDual R A ⊗[R] HopfDual R A) :
    (LinearMap.mul' R (HopfDual R A) (antipodeMap.lTensor _ z)) x =
      ∑ i ∈ r.index, eval₂ (r.left i) (HopfAlgebra.antipode R (r.right i)) z := by
  induction z with
  | zero => simp
  | add z w hz hw => simp only [_root_.map_add, LinearMap.add_apply, hz, hw, Finset.sum_add_distrib]
  | tmul f g =>
    rw [LinearMap.lTensor_tmul, LinearMap.mul'_apply, mul_apply_repr _ _ r]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [antipodeMap_apply, eval₂_tmul]

/-- VII_A 3.1.1, 3.3: the dual of a finite and projective Hopf algebra is a Hopf algebra. -/
noncomputable instance : HopfAlgebra R (HopfDual R A) where
  antipode := antipodeMap
  mul_antipode_rTensor_comul := LinearMap.ext fun f ↦ HopfDual.ext fun x ↦ by
    change (LinearMap.mul' R (HopfDual R A) (antipodeMap.rTensor _ (comul f))) x = (algebraMap R (HopfDual R A) (counit f)) x
    rw [mul'_antipode_rTensor (Repr.arbitrary R x), algebraMap_apply, counit_apply]
    simp only [eval₂_comul]
    rw [← map_sum, HopfAlgebra.sum_antipode_mul_eq_smul, _root_.map_smul, smul_eq_mul, mul_comm]
  mul_antipode_lTensor_comul := LinearMap.ext fun f ↦ HopfDual.ext fun x ↦ by
    change (LinearMap.mul' R (HopfDual R A) (antipodeMap.lTensor _ (comul f))) x = (algebraMap R (HopfDual R A) (counit f)) x
    rw [mul'_antipode_lTensor (Repr.arbitrary R x), algebraMap_apply, counit_apply]
    simp only [eval₂_comul]
    rw [← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul, _root_.map_smul, smul_eq_mul, mul_comm]

end HopfAlgebra

end HopfDual
