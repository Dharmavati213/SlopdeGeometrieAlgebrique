/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.AffineGroupModule
import Mathlib.RingTheory.Flat.Equalizer

/-!
# SGA 3, Exposé XVII, 3.1 i), ii): invariants are the kernel of `μ - (· ⊗ 1)`

Let `G = Spec A` be an affine group over `R` acting on `W(M)`, with comodule map
`μ : M → M ⊗ A` (I 4.7.2, `AffOver.comoduleEquiv`).

* `forall_act_eq_iff_coact_eq`: **3.1 i)**, `M^G(S) = Γ ker ν` with `ν(m) = μ(m) - m ⊗ 1`.
* `forall_act_baseMap_eq_iff`: **3.1 ii)**, over a field, `M^G = W(N)` with `N = ker ν`
  (`invariantsSubmodule`): the invariants in `B ⊗ M` are `B ⊗ N`. Invariance at the universal point
  over `B ⊗ A` is `(B ⊗ μ)(x) = (B ⊗ (· ⊗ 1))(x)` (through `tensorShuffle`), and `B` is flat
  (mathlib's `Module.Flat.eqLocus_lTensor_eq`).

3.1 iii) is `Comodule.exists_finiteDimensional_subcomodule` (VI_B 11.2).
-/

universe u

open CategoryTheory Opposite TensorProduct

namespace SGA.SGA3.ExposeXVII

variable {R A M : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M]

/-- **XVII 3.1 i)**: let the affine group `G = Spec A` act on `W(M)`, with comodule map
`μ : M → M ⊗ A` (I 4.7.2). An element `m` of `M` is invariant (every point of `G` with values in
an algebra `B` fixes `1 ⊗ m` in `B ⊗ M`) iff `μ(m) = m ⊗ 1`, that is, `ν(m) = 0` for
`ν = μ - (· ⊗ 1)`: `M^G(S) = Γ ker ν`. Take the universal point. -/
theorem forall_act_eq_iff_coact_eq (s : AffOver.WAction R A M) (m : M) :
    (∀ (U : (AffOver R)ᵒᵖ) (g : (AffOver.groupFunctor R A).obj U),
      s.act U g ((1 : AffOver.alg U) ⊗ₜ m) = 1 ⊗ₜ m) ↔ s.coact m = m ⊗ₜ 1 := by
  constructor
  · intro h
    have e := h (AffOver.spec R A) AffOver.WAction.univ
    rw [← s.comm_coact] at e
    apply (TensorProduct.comm R M A).injective
    rw [e]
    rfl
  · intro h U g
    rw [s.act_eq, AffOver.pointAct_tmul, one_smul, AffOver.orbit_apply, h]
    simp

/-- The submodule `ker ν` of `M`: the `m` with `μ(m) = m ⊗ 1`. -/
noncomputable def invariantsSubmodule (s : AffOver.WAction R A M) : Submodule R M :=
  LinearMap.eqLocus s.coact ((TensorProduct.mk R M A).flip 1)

/-- An element of `ker ν` is fixed by every point. -/
lemma act_tmul_of_mem (s : AffOver.WAction R A M) {m : M} (hm : m ∈ invariantsSubmodule s)
    (U : (AffOver R)ᵒᵖ) (g : (AffOver.groupFunctor R A).obj U) (c : AffOver.alg U) :
    s.act U g (c ⊗ₜ m) = c ⊗ₜ m := by
  have hm' : s.coact m = m ⊗ₜ 1 := hm
  rw [s.act_eq, AffOver.pointAct_tmul, AffOver.orbit_apply, hm']
  simp [smul_tmul', smul_eq_mul, mul_one]

/-- The identification `(B ⊗ A) ⊗ M ≅ B ⊗ (M ⊗ A)`. -/
noncomputable def tensorShuffle (B : Type u) [CommRing B] [Algebra R B] :
    (B ⊗[R] A) ⊗[R] M ≃ₗ[R] B ⊗[R] (M ⊗[R] A) :=
  (TensorProduct.assoc R B A M).trans ((TensorProduct.comm R A M).lTensor B)

/-- **XVII 3.1 ii)**: over a field `k`, `M^G = W(N)` with `N = ker ν`: for every `k`-algebra `B`
(an object `U`), an element `x` of `B ⊗ M` is invariant (fixed by every point of `G`, after every
base change) iff it lies in `B ⊗ N`. Invariance at the universal point over `B ⊗ A` says that
`(B ⊗ μ)(x) = (B ⊗ (· ⊗ 1))(x)`, and `B` is flat over `k`. -/
theorem forall_act_baseMap_eq_iff {k : Type u} [Field k] [HopfAlgebra k A] [Module k M]
    (s : AffOver.WAction k A M) (U : (AffOver k)ᵒᵖ) (x : AffOver.alg U ⊗[k] M) :
    (∀ (V : (AffOver k)ᵒᵖ) (f : U ⟶ V) (g : (AffOver.groupFunctor k A).obj V),
      s.act V g (AffOver.baseMap M (AffOver.algHom f) x) = AffOver.baseMap M (AffOver.algHom f) x) ↔
      x ∈ LinearMap.range ((invariantsSubmodule s).subtype.lTensor (AffOver.alg U)) := by
  constructor
  · intro h
    let B := AffOver.alg U
    let V : (AffOver k)ᵒᵖ := AffOver.spec k (B ⊗[k] A)
    let f : U ⟶ V := AffOver.specMap (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] A)
    let g : (AffOver.groupFunctor k A).obj V :=
      WithConv.toConv (Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A)
    have hf : ∀ b : B, AffOver.algHom f b = b ⊗ₜ[k] (1 : A) := fun _ ↦ rfl
    have hg : ∀ a : A, AffOver.pointHom g a = (1 : B) ⊗ₜ[k] a := fun _ ↦ rfl
    have h1 := congrArg (tensorShuffle B) (h V f g)
    rw [s.act_eq] at h1
    -- both sides, after the shuffle
    have e1 : ∀ y : B ⊗[k] M, tensorShuffle B (AffOver.baseMap M (AffOver.algHom f) y) =
        ((TensorProduct.mk k M A).flip 1).lTensor B y := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add, hy, hz, map_add]
      | tmul b m =>
        rw [AffOver.baseMap_tmul, hf]
        change (LinearEquiv.lTensor B (TensorProduct.comm k A M))
          (TensorProduct.assoc k B A M ((b ⊗ₜ[k] (1 : A)) ⊗ₜ[k] m)) = _
        rw [TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul, TensorProduct.comm_tmul]
        rfl
    have e2 : ∀ y : B ⊗[k] M, tensorShuffle B (AffOver.pointAct s.coact (AffOver.pointHom g)
        (AffOver.baseMap M (AffOver.algHom f) y)) = s.coact.lTensor B y := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, map_add]
      | tmul b m =>
        rw [AffOver.baseMap_tmul, AffOver.pointAct_tmul, AffOver.orbit_apply,
          LinearMap.lTensor_tmul]
        generalize s.coact m = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t t' ht ht' => rw [map_add, map_add, smul_add, map_add, ht, ht', tmul_add]
        | tmul m' a =>
          rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.comm_tmul, hf, hg]
          change (LinearEquiv.lTensor B (TensorProduct.comm k A M))
            (TensorProduct.assoc k B A M (((b ⊗ₜ[k] (1 : A)) • ((1 : B) ⊗ₜ[k] a)) ⊗ₜ[k] m')) = _
          rw [smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul, TensorProduct.comm_tmul]
    rw [e2, e1] at h1
    have hx : x ∈ LinearMap.eqLocus (TensorProduct.AlgebraTensorModule.lTensor B B s.coact)
        (TensorProduct.AlgebraTensorModule.lTensor B B ((TensorProduct.mk k M A).flip 1)) := h1
    rw [Module.Flat.eqLocus_lTensor_eq] at hx
    exact hx
  · rintro ⟨y, rfl⟩ V f g
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
    | tmul b n =>
      rw [LinearMap.lTensor_tmul, AffOver.baseMap_tmul]
      exact act_tmul_of_mem s n.2 V g _

end SGA.SGA3.ExposeXVII
