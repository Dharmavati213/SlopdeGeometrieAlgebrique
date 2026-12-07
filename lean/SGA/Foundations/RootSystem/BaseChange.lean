/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Extension of scalars of root pairings

Let `P` be a root pairing over a domain `R`, between finite free modules `M` and `N`, and let `K` be
a field which contains `R`. We define the root pairing `P.extendScalars K` over `K`, between `K ⊗ M`
and `K ⊗ N`, with the same index set for the roots. For instance, a root datum (over `ℤ`) gives a
root pairing over `ℚ`.

## References

* SGA 3, Exposé XXI, 1.1.1 (the spaces `V = M ⊗ ℚ` and `V^* = M^* ⊗ ℚ`).
-/

set_option linter.unusedSectionVars false

open TensorProduct

namespace LinearMap

variable {R : Type*} (K : Type*) {M N : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The extension of scalars of a bilinear form on `M × N`, as a form on `(K ⊗ M) × (K ⊗ N)`. -/
noncomputable def extendScalarsPairing (p : M →ₗ[R] N →ₗ[R] R) :
    K ⊗[R] M →ₗ[K] K ⊗[R] N →ₗ[K] K :=
  LinearMap.liftBaseChange K
    (((LinearMap.llcomp K (K ⊗[R] N) (K ⊗[R] R) K
      (TensorProduct.AlgebraTensorModule.rid R K K).toLinearMap).restrictScalars R) ∘ₗ
        (LinearMap.baseChangeHom R K N R) ∘ₗ p)

variable {K}

@[simp]
lemma extendScalarsPairing_tmul_tmul (p : M →ₗ[R] N →ₗ[R] R) (a b : K) (m : M) (n : N) :
    extendScalarsPairing K p (a ⊗ₜ m) (b ⊗ₜ n) = a * (b * algebraMap R K (p m n)) := by
  simp [extendScalarsPairing, Algebra.smul_def, mul_comm]

variable (K) in
lemma flip_extendScalarsPairing (p : M →ₗ[R] N →ₗ[R] R) :
    (extendScalarsPairing K p).flip = extendScalarsPairing K p.flip := by
  ext n m
  simp

/-- If `p` is a perfect pairing of finite free modules, its extension of scalars has trivial left
kernel. -/
lemma extendScalarsPairing_injective (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] [Module.Free R M]
    [Module.Finite R M] : Function.Injective (extendScalarsPairing K p) := by
  classical
  let b := Module.Free.chooseBasis R M
  -- the dual basis
  have hsurj : Function.Surjective p.flip := LinearMap.IsPerfPair.bijective_right p |>.2
  choose n hn using fun i ↦ hsurj (b.coord i)
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  refine (b.baseChange K).ext_elem fun i ↦ ?_
  have key : ∀ y : K ⊗[R] M,
      extendScalarsPairing K p y (1 ⊗ₜ n i) = (b.baseChange K).repr y i := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, LinearMap.add_apply, hy, hz, map_add, Finsupp.add_apply]
    | tmul a m =>
      have e : p m (n i) = b.repr m i := DFunLike.congr_fun (hn i) m
      rw [extendScalarsPairing_tmul_tmul, e, Module.Basis.baseChange_repr_tmul, one_mul,
        Algebra.smul_def, mul_comm]
  rw [← key, hx]
  simp

end LinearMap

namespace RootPairing

variable {ι R M N : Type*} (K : Type*) [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Free R M] [Module.Finite R M]
  [Module.Free R N] [Module.Finite R N] (P : RootPairing ι R M N)

omit [Module.Finite R M] in
variable (R M) in
lemma one_tmul_injective : Function.Injective fun m : M ↦ (1 : K) ⊗ₜ[R] m := by
  intro m m' h
  let b := Module.Free.chooseBasis R M
  refine b.ext_elem fun i ↦ FaithfulSMul.algebraMap_injective R K ?_
  have := congrArg (fun x ↦ (b.baseChange K).repr x i) h
  simpa [Algebra.smul_def] using this

instance isPerfPair_extendScalarsPairing :
    (LinearMap.extendScalarsPairing K P.toLinearMap).IsPerfPair := by
  have : Module.Finite K (K ⊗[R] M) := Module.Finite.base_change R K M
  refine LinearMap.IsPerfPair.of_injective (LinearMap.extendScalarsPairing_injective _) ?_
  rw [LinearMap.flip_extendScalarsPairing]
  exact LinearMap.extendScalarsPairing_injective _

/-- The extension of scalars of a root pairing between finite free modules over `R` to a field `K`
which contains `R`. -/
noncomputable def extendScalars : RootPairing ι K (K ⊗[R] M) (K ⊗[R] N) where
  toLinearMap := LinearMap.extendScalarsPairing K P.toLinearMap
  isPerfPair_toLinearMap := isPerfPair_extendScalarsPairing K P
  root := ⟨fun i ↦ 1 ⊗ₜ P.root i, (one_tmul_injective R M K).comp P.root.injective⟩
  coroot := ⟨fun i ↦ 1 ⊗ₜ P.coroot i, (one_tmul_injective R N K).comp P.coroot.injective⟩
  root_coroot_two i := by
    have := P.root_coroot_two i
    simp [this, map_ofNat]
  reflectionPerm := P.reflectionPerm
  reflectionPerm_root i j := by
    have := P.reflectionPerm_root i j
    simp only [Function.Embedding.coeFn_mk, LinearMap.extendScalarsPairing_tmul_tmul, one_mul]
    rw [← this, tmul_sub, TensorProduct.tmul_smul, algebraMap_smul]
  reflectionPerm_coroot i j := by
    have := P.reflectionPerm_coroot i j
    simp only [Function.Embedding.coeFn_mk, LinearMap.extendScalarsPairing_tmul_tmul, one_mul]
    rw [← this, tmul_sub, TensorProduct.tmul_smul, algebraMap_smul]

@[simp]
lemma extendScalars_root (i : ι) : (P.extendScalars K).root i = 1 ⊗ₜ P.root i := rfl

@[simp]
lemma extendScalars_coroot (i : ι) : (P.extendScalars K).coroot i = 1 ⊗ₜ P.coroot i := rfl

lemma extendScalars_toLinearMap_tmul_tmul (a b : K) (m : M) (n : N) :
    (P.extendScalars K).toLinearMap (a ⊗ₜ m) (b ⊗ₜ n) =
      a * (b * algebraMap R K (P.toLinearMap m n)) :=
  LinearMap.extendScalarsPairing_tmul_tmul _ _ _ _ _

/-- The numbers `⟨αᵢ, αⱼ^*⟩` do not change. -/
lemma extendScalars_pairing (i j : ι) :
    (P.extendScalars K).pairing i j = algebraMap R K (P.pairing i j) := by
  have := P.extendScalars_toLinearMap_tmul_tmul K 1 1 (P.root i) (P.coroot j)
  rw [one_mul, one_mul] at this
  exact this

end RootPairing
