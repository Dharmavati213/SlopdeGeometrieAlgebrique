/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import SGA.Foundations.CommAlg.Comodule

/-!
# Comodules over a group algebra are graded modules

Let `R` be a commutative ring and `Γ` a set. The free module `R[Γ]` is a coalgebra with
`Δ(m) = m ⊗ m`.

* `Comodule.component c m`: the projectors `μₘ` of a comodule `M` over `R[Γ]`, defined by
  `μ(x) = ∑ₘ μₘ(x) ⊗ m`. They are orthogonal projectors with sum `1`.
* `Comodule.weight c m`: the submodule of the `x` such that `μ(x) = x ⊗ m`.
* `Comodule.gradingEquiv`: a comodule structure over `R[Γ]` on `M` is the same thing as a grading of
  `M` by `Γ` (SGA 3 I 4.7.3).
* `Comodule.map_weight_le_iff`: a linear map is a morphism of comodules iff it respects the
  gradings.
* `Comodule.retraction`: a comodule `M` over `R[Γ]` is a direct factor of the cofree comodule
  `M ⊗ R[Γ]`.
* `Comodule.exists_retraction`: a morphism of comodules over `R[Γ]` which has a linear retraction
  has a retraction which is a morphism of comodules (SGA 3 I 4.7.4).

## References

* SGA 3, Exposé I, 4.7.3, 4.7.4.
-/

open TensorProduct DirectSum

namespace Comodule

variable {R Γ M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section Expand

open scoped Classical in
variable (R Γ M) in
/-- The elements of `M ⊗ R[Γ]` are the finitely supported families of elements of `M`. -/
noncomputable def expand : M ⊗[R] MonoidAlgebra R Γ ≃ₗ[R] (Γ →₀ M) :=
  (LinearEquiv.lTensor M (MonoidAlgebra.coeffLinearEquiv R)).trans
    (TensorProduct.finsuppScalarRight R R M Γ)

@[simp]
lemma expand_tmul_single (x : M) (m : Γ) (r : R) :
    expand R Γ M (x ⊗ₜ MonoidAlgebra.single m r) = Finsupp.single m (r • x) := by
  ext n
  simp only [expand, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    TensorProduct.finsuppScalarRight_apply_tmul_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single]
  by_cases h : m = n
  · subst h
    simp
  · simp [h]

lemma expand_symm_single (x : M) (m : Γ) :
    (expand R Γ M).symm (Finsupp.single m x) = x ⊗ₜ MonoidAlgebra.single m 1 := by
  rw [LinearEquiv.symm_apply_eq, expand_tmul_single, one_smul]

lemma eq_sum_expand (t : M ⊗[R] MonoidAlgebra R Γ) :
    t = (expand R Γ M t).sum fun m x ↦ x ⊗ₜ MonoidAlgebra.single m 1 := by
  conv_lhs => rw [← (expand R Γ M).symm_apply_apply t, ← (expand R Γ M t).sum_single]
  rw [map_finsuppSum]
  simp only [expand_symm_single]

/-- Two elements of `M ⊗ R[Γ]` are equal if their components are. -/
lemma expand_ext {t t' : M ⊗[R] MonoidAlgebra R Γ}
    (h : ∀ m, expand R Γ M t m = expand R Γ M t' m) : t = t' :=
  (expand R Γ M).injective (Finsupp.ext h)

lemma expand_rTensor {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (t : M ⊗[R] MonoidAlgebra R Γ) (m : Γ) :
    expand R Γ N (f.rTensor _ t) m = f (expand R Γ M t m) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul x a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, Finsupp.add_apply, ha, hb]
    | single n r =>
      rw [LinearMap.rTensor_tmul, expand_tmul_single, expand_tmul_single, ← map_smul]
      by_cases h : n = m
      · subst h
        simp
      · simp [h]

end Expand

variable (c : Comodule R (MonoidAlgebra R Γ) M)

/-- The component `μₘ` of the coaction: `μ(x) = ∑ₘ μₘ(x) ⊗ m`. -/
noncomputable def component (m : Γ) : M →ₗ[R] M :=
  Finsupp.lapply m ∘ₗ (expand R Γ M).toLinearMap ∘ₗ c.coact

lemma component_apply (m : Γ) (x : M) : c.component m x = expand R Γ M (c.coact x) m := rfl

lemma coact_eq_sum (x : M) :
    c.coact x = (expand R Γ M (c.coact x)).sum fun m y ↦ y ⊗ₜ MonoidAlgebra.single m 1 :=
  eq_sum_expand _

/-- `μ(μₘ(x)) = μₘ(x) ⊗ m`. -/
lemma coact_component (m : Γ) (x : M) :
    c.coact (c.component m x) = c.component m x ⊗ₜ MonoidAlgebra.single m 1 := by
  have e : ∀ t : M ⊗[R] MonoidAlgebra R Γ,
      expand R Γ (M ⊗[R] MonoidAlgebra R Γ) ((TensorProduct.assoc R M _ _).symm
        ((Coalgebra.comul (R := R) (A := MonoidAlgebra R Γ)).lTensor M t)) m =
      (expand R Γ M t m) ⊗ₜ MonoidAlgebra.single m 1 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy, add_tmul]
    | tmul x a =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [tmul_add, map_add, Finsupp.add_apply, add_tmul, ha, hb]
      | single n r =>
        rw [LinearMap.lTensor_tmul, MonoidAlgebra.comul_single, CommSemiring.comul_apply,
          TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply, MonoidAlgebra.lsingle_apply,
          TensorProduct.assoc_symm_tmul, expand_tmul_single, expand_tmul_single]
        by_cases h : n = m
        · subst h
          rw [Finsupp.single_eq_same, Finsupp.single_eq_same, smul_tmul']
        · simp [h]
  have h := congrArg (TensorProduct.assoc R M _ _).symm (c.assoc_rTensor_coact x)
  rw [LinearEquiv.symm_apply_apply] at h
  have h' := congr(expand R Γ (M ⊗[R] MonoidAlgebra R Γ) $h m)
  rw [e, expand_rTensor] at h'
  exact h'

/-- `∑ₘ μₘ(x) = x`. -/
lemma sum_component (x : M) : (expand R Γ M (c.coact x)).sum (fun _ y ↦ y) = x := by
  conv_rhs => rw [← c.rid_lTensor_coact x, c.coact_eq_sum x]
  rw [map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  simp

/-- The projectors `μₘ` are orthogonal. -/
lemma component_component [DecidableEq Γ] (m n : Γ) (x : M) :
    c.component n (c.component m x) = if n = m then c.component m x else 0 := by
  rw [component_apply, coact_component, expand_tmul_single, one_smul, Finsupp.single_apply]
  simp only [eq_comm]

/-- The submodule of weight `m` of a comodule over `R[Γ]`. -/
noncomputable def weight (m : Γ) : Submodule R M where
  carrier := {x | c.coact x = x ⊗ₜ MonoidAlgebra.single m 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, map_add, hx, hy, add_tmul]
  smul_mem' r x hx := by
    rw [Set.mem_ofPred_eq, map_smul, hx, smul_tmul']

lemma mem_weight {m : Γ} {x : M} :
    x ∈ c.weight m ↔ c.coact x = x ⊗ₜ MonoidAlgebra.single m 1 := Iff.rfl

lemma component_mem (m : Γ) (x : M) : c.component m x ∈ c.weight m := c.coact_component m x

lemma component_of_mem {m : Γ} {x : M} (hx : x ∈ c.weight m) (n : Γ) :
    c.component n x = Finsupp.single m x n := by
  rw [component_apply, hx, expand_tmul_single, one_smul]

/-- A comodule over `R[Γ]` is the direct sum of its submodules of weight `m`. -/
theorem isInternal_weight [DecidableEq Γ] : DirectSum.IsInternal c.weight := by
  classical
  refine ⟨fun u v h ↦ ?_, fun x ↦ ?_⟩
  · have key : ∀ (w : ⨁ m, c.weight m) (n : Γ),
        c.component n (DirectSum.coeAddMonoidHom c.weight w) = (w n : M) := by
      intro w n
      induction w using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | of m y =>
        rw [DirectSum.coeAddMonoidHom_of, c.component_of_mem y.2, Finsupp.single_apply,
          DirectSum.of_apply]
        by_cases hm : m = n
        · subst hm
          simp
        · simp [hm]
    refine DFinsupp.ext fun n ↦ Subtype.ext ?_
    rw [← key u n, ← key v n, h]
  · refine ⟨∑ m ∈ (expand R Γ M (c.coact x)).support,
      DirectSum.of (fun m ↦ c.weight m) m ⟨c.component m x, c.component_mem m x⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact c.sum_component x

/-- The comodule structure over `R[Γ]` defined by a grading. -/
noncomputable def ofGrading [DecidableEq Γ] (𝓜 : Γ → Submodule R M)
    [DirectSum.Decomposition 𝓜] : Comodule R (MonoidAlgebra R Γ) M where
  coact := (DirectSum.toModule R Γ _ fun m ↦
    ((TensorProduct.mk R M (MonoidAlgebra R Γ)).flip (MonoidAlgebra.single m 1)) ∘ₗ
      (𝓜 m).subtype) ∘ₗ (DirectSum.decomposeLinearEquiv 𝓜).toLinearMap
  coassoc := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using DirectSum.Decomposition.inductionOn 𝓜 with
    | zero => simp
    | homogeneous y => simp [DirectSum.toModule_lof]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  counit := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using DirectSum.Decomposition.inductionOn 𝓜 with
    | zero => simp
    | homogeneous y => simp [DirectSum.toModule_lof]
    | add y z hy hz => rw [map_add, map_add, hy, hz]

lemma ofGrading_coact [DecidableEq Γ] (𝓜 : Γ → Submodule R M) [DirectSum.Decomposition 𝓜] {m : Γ}
    {x : M} (hx : x ∈ 𝓜 m) : (ofGrading 𝓜).coact x = x ⊗ₜ MonoidAlgebra.single m 1 := by
  lift x to 𝓜 m using hx
  simp [ofGrading, DirectSum.toModule_lof]

/-- The graded pieces of the comodule structure defined by a grading are the given ones. -/
lemma weight_ofGrading [DecidableEq Γ] (𝓜 : Γ → Submodule R M) [DirectSum.Decomposition 𝓜] :
    (ofGrading 𝓜).weight = 𝓜 := by
  classical
  funext m
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ofGrading_coact 𝓜 hx
  have h : (ofGrading 𝓜).component m x = x := by
    rw [component_of_mem _ hx, Finsupp.single_eq_same]
  rw [← h]
  have key : ∀ y : M, (ofGrading 𝓜).component m y ∈ 𝓜 m := by
    intro y
    induction y using DirectSum.Decomposition.inductionOn 𝓜 with
    | zero => rw [map_zero]; exact zero_mem _
    | @homogeneous n y =>
      rw [component_of_mem _ (ofGrading_coact 𝓜 y.2), Finsupp.single_apply]
      split_ifs with hn
      · subst hn
        exact y.2
      · exact zero_mem _
    | add y z hy hz => rw [map_add]; exact add_mem hy hz
  exact key x

lemma ext_of_weight_le [DecidableEq Γ] {c c' : Comodule R (MonoidAlgebra R Γ) M}
    (h : ∀ m, c.weight m ≤ c'.weight m) : c = c' := by
  have hc : c.coact = c'.coact := by
    refine LinearMap.ext fun x ↦ ?_
    rw [← c.sum_component x, map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun m _ ↦ ?_
    have hm := c.component_mem m x
    exact (c.mem_weight.mp hm).trans (c'.mem_weight.mp (h m hm)).symm
  cases c
  cases c'
  congr

/-- A comodule structure over `R[Γ]` on a module `M` is the same thing as a grading of `M` by `Γ`
(SGA 3 I 4.7.3, over an affine base). -/
noncomputable def gradingEquiv [DecidableEq Γ] :
    Comodule R (MonoidAlgebra R Γ) M ≃ {𝓜 : Γ → Submodule R M // DirectSum.IsInternal 𝓜} where
  toFun c := ⟨c.weight, c.isInternal_weight⟩
  invFun 𝓜 := letI := 𝓜.2.chooseDecomposition; ofGrading 𝓜.1
  left_inv c := letI := c.isInternal_weight.chooseDecomposition
    ext_of_weight_le fun _ ↦ (congrFun (weight_ofGrading c.weight) _).le
  right_inv 𝓜 := letI := 𝓜.2.chooseDecomposition
    Subtype.ext (weight_ofGrading 𝓜.1)

/-- A linear map between comodules over `R[Γ]` is a morphism of comodules iff it respects the
gradings (SGA 3 I 4.7.3). -/
lemma map_weight_le_iff {N : Type*} [AddCommGroup N] [Module R N]
    (c' : Comodule R (MonoidAlgebra R Γ) N) (f : M →ₗ[R] N) :
    (∀ x, c'.coact (f x) = f.rTensor _ (c.coact x)) ↔ ∀ m, (c.weight m).map f ≤ c'.weight m := by
  refine ⟨fun h m ↦ ?_, fun h x ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_weight, h, c.mem_weight.mp hx, LinearMap.rTensor_tmul]
  · rw [← c.sum_component x]
    simp only [map_finsuppSum]
    refine Finsupp.sum_congr fun m _ ↦ ?_
    have hm := c.component_mem m x
    have hm' := c'.mem_weight.mp (h m ⟨_, hm, rfl⟩)
    refine hm'.trans ?_
    rw [show c.coact ((expand R Γ M (c.coact x)) m) = _ from c.mem_weight.mp hm,
      LinearMap.rTensor_tmul]
    rfl

section Retraction

/-- The retraction `M ⊗ R[Γ] → M`, `∑ xₘ ⊗ m ↦ ∑ μₘ(xₘ)`, of the coaction of a comodule `M` over
`R[Γ]`. -/
noncomputable def retraction : M ⊗[R] MonoidAlgebra R Γ →ₗ[R] M :=
  (Finsupp.lsum R fun m ↦ c.component m) ∘ₗ (expand R Γ M).toLinearMap

@[simp]
lemma retraction_tmul_single (x : M) (m : Γ) (r : R) :
    c.retraction (x ⊗ₜ MonoidAlgebra.single m r) = r • c.component m x := by
  simp [retraction]

/-- The retraction is a left inverse of the coaction. -/
lemma retraction_coact (x : M) : c.retraction (c.coact x) = x := by
  conv_rhs => rw [← c.sum_component x]
  conv_lhs => rw [c.coact_eq_sum x]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [retraction_tmul_single, one_smul]
  have h := c.component_of_mem (c.component_mem m x) m
  rw [Finsupp.single_eq_same] at h
  exact h

/-- The retraction is a morphism of comodules from the cofree comodule `M ⊗ R[Γ]` to `M`. -/
lemma coact_retraction (t : M ⊗[R] MonoidAlgebra R Γ) :
    c.coact (c.retraction t) = c.retraction.rTensor _ ((cofree M).coact t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | single n r =>
      rw [retraction_tmul_single, map_smul, coact_component]
      simp only [cofree, LinearMap.comp_apply, LinearMap.lTensor_tmul, MonoidAlgebra.comul_single,
        CommSemiring.comul_apply, TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply,
        LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
        retraction_tmul_single, one_smul]
      rw [← TensorProduct.tmul_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- A morphism of comodules over `R[Γ]` which has a linear retraction has a retraction which is a
morphism of comodules (SGA 3 I 4.7.4, over an affine base). -/
theorem exists_retraction {N : Type*} [AddCommGroup N] [Module R N]
    (c' : Comodule R (MonoidAlgebra R Γ) N) (f : M →ₗ[R] N)
    (hf : ∀ x, c'.coact (f x) = f.rTensor _ (c.coact x)) (r : N →ₗ[R] M)
    (hr : r ∘ₗ f = LinearMap.id) :
    ∃ r' : N →ₗ[R] M, r' ∘ₗ f = LinearMap.id ∧
      ∀ y, c.coact (r' y) = r'.rTensor _ (c'.coact y) := by
  refine ⟨c.retraction ∘ₗ r.rTensor _ ∘ₗ c'.coact, LinearMap.ext fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [LinearMap.comp_apply, hf]
    rw [← LinearMap.comp_apply (r.rTensor _), ← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id]
    exact c.retraction_coact x
  · rw [LinearMap.comp_apply, coact_retraction, LinearMap.comp_apply]
    have h₁ : ∀ t : N ⊗[R] MonoidAlgebra R Γ, (cofree M).coact (r.rTensor _ t) =
        (r.rTensor (MonoidAlgebra R Γ)).rTensor _ ((cofree N).coact t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x a =>
        simp only [cofree, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          LinearEquiv.coe_coe]
        generalize Coalgebra.comul (R := R) a = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
        | tmul x y => simp
    have h₂ : (cofree (A := MonoidAlgebra R Γ) N).coact (c'.coact y) =
        c'.coact.rTensor _ (c'.coact y) := by
      refine (TensorProduct.assoc R N _ _).injective ?_
      rw [c'.assoc_rTensor_coact]
      exact LinearEquiv.apply_symm_apply _ _
    rw [h₁, h₂]
    simp only [LinearMap.rTensor_comp, LinearMap.comp_apply]

end Retraction

end Comodule
