/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.HopfAlgebra.Basic


/-!
# The Hopf algebra of functions on a finite group

Let `Γ` be a finite group and `k` a commutative ring. The algebra of functions `Γ → k` is the
algebra of the constant group scheme `Γ_k`. Its comultiplication is `Δ(f)(x, y) = f(x y)`, its
counit is evaluation at `1`.

* `functionsCoalgebra`, `functionsBialgebra`: the structures. They are definitions, not instances:
  mathlib's instance `Pi.instCoalgebraStruct` on `Γ → k` is the other coalgebra structure, for
  which every `e_x` is group-like.
* `functionsComul_single`: `Δ(e_z) = Σ_x e_x ⊗ e_{x⁻¹ z}`, `e_z = δ_z`.
* `functionsComul_eq_sum`: `Δ(f) = Σ_y f(· y) ⊗ e_y`.
* `functionsHopfAlgebra`: with the antipode `S(f)(x) = f(x⁻¹)`, a Hopf algebra.
-/

open TensorProduct

namespace SGA.Foundations

variable (k : Type*) [CommRing k] (Γ : Type*) [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- The comultiplication of the functions on a finite group: `Δ(e_z) = Σ_x e_x ⊗ e_{x⁻¹ z}`, i.e.
`Δ(f)(x, y) = f(x y)`. -/
noncomputable def functionsComul : (Γ → k) →ₗ[k] (Γ → k) ⊗[k] (Γ → k) :=
  (Pi.basisFun k Γ).constr k fun z ↦ ∑ x, Pi.single x 1 ⊗ₜ Pi.single (x⁻¹ * z) 1

/-- The counit: evaluation at `1`. -/
noncomputable def functionsCounit : (Γ → k) →ₗ[k] k := LinearMap.proj 1

variable {k Γ}

lemma functionsComul_single (z : Γ) : functionsComul k Γ (Pi.single z 1) =
    ∑ x, Pi.single x 1 ⊗ₜ Pi.single (x⁻¹ * z) 1 := by
  rw [← Pi.basisFun_apply k Γ z, functionsComul, Module.Basis.constr_basis]

omit [Fintype Γ] in
lemma functionsCounit_single (z : Γ) : functionsCounit k Γ (Pi.single z 1) =
    if z = 1 then 1 else 0 := by
  by_cases h : z = 1
  · subst h; simp [functionsCounit]
  · simp [functionsCounit, h]

variable (k Γ) in
/-- The coalgebra of functions on a finite group. -/
@[instance_reducible]
noncomputable def functionsCoalgebra : Coalgebra k (Γ → k) where
  comul := functionsComul k Γ
  counit := functionsCounit k Γ
  coassoc := by
    refine (Pi.basisFun k Γ).ext fun z ↦ ?_
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, functionsComul_single,
      map_sum, LinearMap.rTensor_tmul, TensorProduct.sum_tmul, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun x ↦ ?_
    simp [mul_assoc]
  rTensor_counit_comp_comul := by
    refine (Pi.basisFun k Γ).ext fun z ↦ ?_
    simp [functionsComul_single, functionsCounit_single, TensorProduct.ite_tmul]
  lTensor_counit_comp_comul := by
    refine (Pi.basisFun k Γ).ext fun z ↦ ?_
    simp [functionsComul_single, functionsCounit_single, TensorProduct.tmul_ite, inv_mul_eq_one]

omit [Group Γ] [Fintype Γ] in
lemma single_mul_single (x y : Γ) : (Pi.single x 1 : Γ → k) * Pi.single y 1 =
    if x = y then Pi.single x 1 else 0 := by
  ext t
  simp only [Pi.mul_apply, Pi.single_apply]
  split_ifs <;> simp_all

variable (k Γ) in
/-- The bialgebra of functions on a finite group: the algebra of functions of the constant group
scheme `Γ_k`. -/
@[instance_reducible]
noncomputable def functionsBialgebra : Bialgebra k (Γ → k) :=
  letI := functionsCoalgebra k Γ
  Bialgebra.mk' k (Γ → k) (show functionsCounit k Γ 1 = 1 from rfl)
    (fun {a b} ↦ show functionsCounit k Γ (a * b) = functionsCounit k Γ a * functionsCounit k Γ b
      from rfl)
    (by
      change functionsComul k Γ 1 = 1
      have h1 : (1 : Γ → k) = ∑ z, Pi.single z 1 := by
        have := Finset.univ_sum_single (1 : Γ → k)
        simpa using this.symm
      have hsum (x : Γ) : ∑ z, (Pi.single (x⁻¹ * z) 1 : Γ → k) = 1 := by
        rw [h1]
        exact Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun z ↦ rfl
      rw [h1, map_sum]
      simp only [functionsComul_single]
      rw [Finset.sum_comm]
      simp only [← TensorProduct.tmul_sum, hsum, ← TensorProduct.sum_tmul]
      rw [← h1]
      rfl)
    (fun {a b} ↦ by
      change functionsComul k Γ (a * b) = functionsComul k Γ a * functionsComul k Γ b
      have key : (LinearMap.mul k (Γ → k)).compr₂ (functionsComul k Γ) =
          (LinearMap.mul k ((Γ → k) ⊗[k] (Γ → k))).compl₁₂ (functionsComul k Γ)
            (functionsComul k Γ) := by
        refine (Pi.basisFun k Γ).ext fun z ↦ (Pi.basisFun k Γ).ext fun w ↦ ?_
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          Pi.basisFun_apply, single_mul_single, functionsComul_single]
        rw [Finset.sum_mul_sum]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, single_mul_single]
        by_cases hzw : z = w
        · subst hzw
          simp only [↓reduceIte, functionsComul_single]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hyx
            simp [Ne.symm hyx]
          · simp
        · simp only [hzw, ↓reduceIte, map_zero]
          refine (Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_).symm
          by_cases hxy : x = y
          · subst hxy
            simp [hzw]
          · simp [hxy]
      exact congr($key a b))

/-- `Δ(f) = Σ_y f(· y) ⊗ e_y`: `Δ(f)(x, y) = f(x y)`. -/
lemma functionsComul_eq_sum (f : Γ → k) :
    functionsComul k Γ f = ∑ y, (fun x ↦ f (x * y)) ⊗ₜ[k] (Pi.single y 1 : Γ → k) := by
  let Φ : (Γ → k) →ₗ[k] (Γ → k) ⊗[k] (Γ → k) :=
    ∑ y, (TensorProduct.mk k (Γ → k) (Γ → k)).flip (Pi.single y 1) ∘ₗ
      LinearMap.funLeft k k (· * y)
  have h : functionsComul k Γ = Φ := by
    refine (Pi.basisFun k Γ).ext fun z ↦ ?_
    rw [Pi.basisFun_apply, functionsComul_single]
    have hshift (y : Γ) : (fun t ↦ (Pi.single z 1 : Γ → k) (t * y)) = Pi.single (z * y⁻¹) 1 := by
      funext t
      simp only [Pi.single_apply, eq_mul_inv_iff_mul_eq]
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply]
    refine Fintype.sum_equiv ((Equiv.inv Γ).trans (Equiv.mulRight z)) _ _ fun x ↦ ?_
    change _ = (fun t ↦ (Pi.single z 1 : Γ → k) (t * (x⁻¹ * z))) ⊗ₜ[k] _
    rw [hshift]
    simp
  rw [h]
  simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  rfl

variable (k Γ)

omit [Fintype Γ] in
lemma funLeft_inv_single (x : Γ) :
    LinearMap.funLeft k k (·⁻¹) (Pi.single x 1 : Γ → k) = Pi.single x⁻¹ 1 := by
  funext t
  simp only [LinearMap.funLeft_apply, Pi.single_apply, inv_eq_iff_eq_inv]

omit [Group Γ] in
lemma sum_single_one : ∑ x : Γ, (Pi.single x 1 : Γ → k) = 1 := by
  have := Finset.univ_sum_single (1 : Γ → k)
  simpa using this

/-- The Hopf algebra of functions on a finite group: the antipode is `S(f)(x) = f(x⁻¹)`. -/
@[instance_reducible]
noncomputable def functionsHopfAlgebra : HopfAlgebra k (Γ → k) :=
  { toBialgebra := functionsBialgebra k Γ
    antipode := LinearMap.funLeft k k (·⁻¹)
    mul_antipode_rTensor_comul := by
      refine (Pi.basisFun k Γ).ext fun z ↦ ?_
      change LinearMap.mul' k (Γ → k) ((LinearMap.funLeft k k (·⁻¹)).rTensor (Γ → k)
        (functionsComul k Γ (Pi.basisFun k Γ z))) =
        Algebra.linearMap k (Γ → k) (functionsCounit k Γ (Pi.basisFun k Γ z))
      simp only [Pi.basisFun_apply, functionsComul_single, map_sum, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, funLeft_inv_single, single_mul_single, functionsCounit_single,
        left_eq_mul]
      by_cases hz : z = 1
      · have hinv : ∑ x : Γ, (Pi.single x⁻¹ 1 : Γ → k) = 1 :=
          (Fintype.sum_equiv (Equiv.inv Γ) _ _ fun _ ↦ rfl).trans (sum_single_one k Γ)
        simp [hz, hinv]
      · simp [hz]
    mul_antipode_lTensor_comul := by
      refine (Pi.basisFun k Γ).ext fun z ↦ ?_
      change LinearMap.mul' k (Γ → k) ((LinearMap.funLeft k k (·⁻¹)).lTensor (Γ → k)
        (functionsComul k Γ (Pi.basisFun k Γ z))) =
        Algebra.linearMap k (Γ → k) (functionsCounit k Γ (Pi.basisFun k Γ z))
      simp only [Pi.basisFun_apply, functionsComul_single, map_sum, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, funLeft_inv_single, single_mul_single, functionsCounit_single,
        mul_inv_rev, inv_inv]
      by_cases hz : z = 1
      · simp [hz, sum_single_one]
      · simp [hz] }

end SGA.Foundations
