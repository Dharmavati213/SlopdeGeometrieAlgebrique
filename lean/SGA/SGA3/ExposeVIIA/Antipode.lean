/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import SGA.SGA3.ExposeVIIA.PrimitiveElements

/-!
# SGA 3, Exposé VII_A, 5.4: the antipode of the restricted enveloping algebra

* 5.4 b): `antipode`: the algebra homomorphism from `U_p(L)` to the opposite algebra, with `x ↦ -x` on `L`.
* 5.4, end: `hopfAlgebra`: with the comultiplication of `PrimitiveElements`, `U_p(L)` is a Hopf algebra (SGA: a coalgebra in groups). No basis of `L` is needed.
-/

open TensorProduct LieAlgebra MulOpposite

namespace SGA.SGA3.ExposeVIIA

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime] {L : Type*} [LieRing L] [LieAlgebra R L] (P : PStructure R p L)

/-- The map `x ↦ -x` from `L` to the opposite of the restricted enveloping algebra. -/
noncomputable def negOp : L →ₗ⁅R⁆ P.RestrictedEnvelopingAlgebraᵐᵒᵖ where
  toFun x := op (-P.j x)
  map_add' x y := by rw [map_add, neg_add, op_add]
  map_smul' c x := by rw [map_smul, ← smul_neg, op_smul, RingHom.id_apply]
  map_lie' := by
    intro x y
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, ← op_mul, ← op_mul, ← op_sub]
    congr 1
    rw [neg_mul_neg, neg_mul_neg, neg_sub]

lemma negOp_pow (x : L) : negOp P (P.pow x) = negOp P x ^ p := by
  change op (-P.j (P.pow x)) = op (-P.j x) ^ p
  have h1 : ((-1 : P.RestrictedEnvelopingAlgebra)) ^ p = -1 := by
    have h : ((-1 : R)) ^ p = -1 := neg_one_pow_char R p
    have := congrArg (algebraMap R P.RestrictedEnvelopingAlgebra) h
    rwa [map_pow, map_neg, map_one] at this
  rw [P.j_pow, ← op_pow, neg_pow (P.j x), h1, neg_one_mul]

/-- VII_A 5.4 b): the antipode, as a homomorphism to the opposite algebra. -/
noncomputable def antipodeOp : P.RestrictedEnvelopingAlgebra →ₐ[R] P.RestrictedEnvelopingAlgebraᵐᵒᵖ := P.lift (negOp P) (negOp_pow P)

/-- VII_A 5.4 b): the antipode of the restricted enveloping algebra. -/
noncomputable def antipode : P.RestrictedEnvelopingAlgebra →ₗ[R] P.RestrictedEnvelopingAlgebra :=
  (opLinearEquiv R).symm.toLinearMap ∘ₗ (antipodeOp P).toLinearMap

lemma antipode_j (x : L) : antipode P (P.j x) = -P.j x := by
  change unop (antipodeOp P (P.j x)) = _
  rw [antipodeOp, P.lift_j]
  rfl

lemma antipode_mul (u v : P.RestrictedEnvelopingAlgebra) : antipode P (u * v) = antipode P v * antipode P u := by
  change unop (antipodeOp P (u * v)) = unop (antipodeOp P v) * unop (antipodeOp P u)
  rw [map_mul, unop_mul]

lemma antipode_one : antipode P 1 = 1 := by
  change unop (antipodeOp P 1) = 1
  rw [map_one, unop_one]

/-- The map `u ⊗ v ↦ c(u) v`. -/
noncomputable def mulLeftAntipode : P.RestrictedEnvelopingAlgebra ⊗[R] P.RestrictedEnvelopingAlgebra →ₗ[R] P.RestrictedEnvelopingAlgebra :=
  LinearMap.mul' R _ ∘ₗ (antipode P).rTensor _

/-- The map `u ⊗ v ↦ u c(v)`. -/
noncomputable def mulRightAntipode : P.RestrictedEnvelopingAlgebra ⊗[R] P.RestrictedEnvelopingAlgebra →ₗ[R] P.RestrictedEnvelopingAlgebra :=
  LinearMap.mul' R _ ∘ₗ (antipode P).lTensor _

lemma mulLeftAntipode_diag_mul (x : L) (t : P.RestrictedEnvelopingAlgebra ⊗[R] P.RestrictedEnvelopingAlgebra) :
    mulLeftAntipode P ((P.j x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] P.j x) * t) = 0 := by
  induction t with
  | zero => rw [mul_zero, map_zero]
  | tmul u v =>
    rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, map_add]
    change antipode P (P.j x * u) * v + antipode P u * (P.j x * v) = 0
    rw [antipode_mul, antipode_j, mul_neg, neg_mul, mul_assoc, neg_add_cancel]
  | add a c ha hc => rw [mul_add, map_add, ha, hc, add_zero]

lemma mulRightAntipode_mul_diag (x : L) (t : P.RestrictedEnvelopingAlgebra ⊗[R] P.RestrictedEnvelopingAlgebra) :
    mulRightAntipode P (t * (P.j x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] P.j x)) = 0 := by
  induction t with
  | zero => rw [zero_mul, map_zero]
  | tmul u v =>
    rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, map_add]
    change u * P.j x * antipode P v + u * antipode P (v * P.j x) = 0
    rw [antipode_mul, antipode_j, neg_mul, mul_neg, mul_assoc, add_neg_cancel]
  | add a c ha hc => rw [add_mul, map_add, ha, hc, add_zero]

/-- A submodule of `U_p(L)` which contains `1`, and all products `x u` with `x` in `L`, is everything. -/
lemma mem_of_left {W : Submodule R P.RestrictedEnvelopingAlgebra} (h1 : 1 ∈ W) (hW : ∀ (x : L) (u), u ∈ W → P.j x * u ∈ W)
    (u : P.RestrictedEnvelopingAlgebra) : u ∈ W := by
  let A : Subalgebra R (UniversalEnvelopingAlgebra R L) :=
    { carrier := {a | ∀ u ∈ W, Ideal.Quotient.mk P.ideal a * u ∈ W}
      mul_mem' := fun {a c} ha hc u hu ↦ by rw [map_mul, mul_assoc]; exact ha _ (hc u hu)
      add_mem' := fun {a c} ha hc u hu ↦ by rw [map_add, add_mul]; exact add_mem (ha u hu) (hc u hu)
      algebraMap_mem' := fun c u hu ↦ by
        have e : Ideal.Quotient.mk P.ideal (algebraMap R _ c) * u = c • u := (Algebra.smul_def c u).symm
        rw [e]
        exact Submodule.smul_mem _ _ hu }
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  have := PStructure.mem_of_forall_ι_mem A (fun x u hu ↦ hW x u hu) a 1 h1
  rwa [mul_one] at this

/-- A submodule of `U_p(L)` which contains `1`, and all products `u x` with `x` in `L`, is everything. -/
lemma mem_of_right {W : Submodule R P.RestrictedEnvelopingAlgebra} (h1 : 1 ∈ W) (hW : ∀ (x : L) (u), u ∈ W → u * P.j x ∈ W)
    (u : P.RestrictedEnvelopingAlgebra) : u ∈ W := by
  let A : Subalgebra R (UniversalEnvelopingAlgebra R L) :=
    { carrier := {a | ∀ u ∈ W, u * Ideal.Quotient.mk P.ideal a ∈ W}
      mul_mem' := fun {a c} ha hc u hu ↦ by rw [map_mul, ← mul_assoc]; exact hc _ (ha u hu)
      add_mem' := fun {a c} ha hc u hu ↦ by rw [map_add, mul_add]; exact add_mem (ha u hu) (hc u hu)
      algebraMap_mem' := fun c u hu ↦ by
        have e : u * Ideal.Quotient.mk P.ideal (algebraMap R _ c) = c • u := ((Algebra.commutes c u).symm).trans (Algebra.smul_def c u).symm
        rw [e]
        exact Submodule.smul_mem _ _ hu }
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  have := PStructure.mem_of_forall_ι_mem A (fun x u hu ↦ hW x u hu) a 1 h1
  rwa [one_mul] at this

/-- VII_A 5.4: `∑ c(u₁) u₂ = ε(u)`, where `Δ(u) = ∑ u₁ ⊗ u₂`. -/
theorem mulLeftAntipode_comul (u : P.RestrictedEnvelopingAlgebra) : mulLeftAntipode P (comul P u) = algebraMap R _ (counit P u) := by
  let W : Submodule R P.RestrictedEnvelopingAlgebra :=
    LinearMap.eqLocus (mulLeftAntipode P ∘ₗ (comul P).toLinearMap) (Algebra.linearMap R _ ∘ₗ (counit P).toLinearMap)
  refine mem_of_left P (W := W) ?_ (fun x u _ ↦ ?_) u
  · change mulLeftAntipode P (comul P 1) = algebraMap R _ (counit P 1)
    rw [map_one (comul P), map_one (counit P), map_one (algebraMap R _)]
    change antipode P 1 * 1 = 1
    rw [antipode_one, one_mul]
  · change mulLeftAntipode P (comul P (P.j x * u)) = algebraMap R _ (counit P (P.j x * u))
    rw [map_mul, comul_j, mulLeftAntipode_diag_mul, map_mul, counit_j, zero_mul, map_zero]

/-- VII_A 5.4: `∑ u₁ c(u₂) = ε(u)`, where `Δ(u) = ∑ u₁ ⊗ u₂`. -/
theorem mulRightAntipode_comul (u : P.RestrictedEnvelopingAlgebra) : mulRightAntipode P (comul P u) = algebraMap R _ (counit P u) := by
  let W : Submodule R P.RestrictedEnvelopingAlgebra :=
    LinearMap.eqLocus (mulRightAntipode P ∘ₗ (comul P).toLinearMap) (Algebra.linearMap R _ ∘ₗ (counit P).toLinearMap)
  refine mem_of_right P (W := W) ?_ (fun x u _ ↦ ?_) u
  · change mulRightAntipode P (comul P 1) = algebraMap R _ (counit P 1)
    rw [map_one (comul P), map_one (counit P), map_one (algebraMap R _)]
    change 1 * antipode P 1 = 1
    rw [antipode_one, one_mul]
  · change mulRightAntipode P (comul P (u * P.j x)) = algebraMap R _ (counit P (u * P.j x))
    rw [map_mul, comul_j, mulRightAntipode_mul_diag, map_mul, counit_j, mul_zero, map_zero]

/-- VII_A 5.4: the restricted enveloping algebra is a Hopf algebra (in SGA: a coalgebra in groups). It is cocommutative by `comm_comul`. -/
@[instance_reducible] noncomputable def hopfAlgebra : HopfAlgebra R P.RestrictedEnvelopingAlgebra :=
  { bialgebra P with
    antipode := antipode P
    mul_antipode_rTensor_comul := LinearMap.ext (mulLeftAntipode_comul P)
    mul_antipode_lTensor_comul := LinearMap.ext (mulRightAntipode_comul P) }

end SGA.SGA3.ExposeVIIA
