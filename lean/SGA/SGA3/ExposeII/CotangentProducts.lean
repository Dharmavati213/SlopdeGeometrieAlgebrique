/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieCotangent
import Mathlib.RingTheory.Bialgebra.TensorProduct
import SGA.SGA3.ExposeI.VectorProducts


/-!
# SGA 3, Exposé II, 4.11.3: `ω` of a product of affine groups

For bialgebras `A`, `B` over `R` (affine groups `G = Spec A`, `H = Spec B` over `S = Spec R`, with
`G ×_S H = Spec (A ⊗_R B)`):

* `cotangentTensorEquiv`: `ω_{G ×_S H} ≅ ω_G × ω_H`, so `𝕃ie(G ×_S H) = V(ω_G × ω_H)` (SGA: the
  construction commutes with finite products). The maps are induced by `a ↦ a ⊗ 1`, `b ↦ 1 ⊗ b`
  and by `id ⊗ ε`, `ε ⊗ id`; the second identity holds because
  `x - (id ⊗ ε)(x) ⊗ 1 - 1 ⊗ (ε ⊗ id)(x) + ε(x)` lies in `I²` (`defectMap_mem`).

* `lieVectorFibrationProdIso`: so `𝕃ie(G ×_S H) ≅ 𝕃ie(G) ×_S 𝕃ie(H)`, with
  `ExposeI.vectorFibrationProdIso` (`V(M × N) = V(M) ×_S V(N)`).
-/

universe u

open TensorProduct

namespace SGA.SGA3.ExposeII

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]

/-- The counit of `A ⊗ B` is `ε(a) ε(b)`. -/
lemma counit_tmul' (a : A) (b : B) :
    Coalgebra.counit (R := R) (a ⊗ₜ[R] b) = Coalgebra.counit (R := R) a * Coalgebra.counit b := by
  rw [TensorProduct.counit_tmul, smul_eq_mul, mul_comm]

variable (R A B) in
/-- `a ↦ a ⊗ 1` sends `I_A` into `I_{A ⊗ B}`. -/
lemma augmentationIdeal_le_comap_includeLeft :
    augmentationIdeal R A ≤ (augmentationIdeal R (A ⊗[R] B)).comap
      (Algebra.TensorProduct.includeLeft (S := R)) := fun a ha ↦ by
  change Coalgebra.counit (R := R) (a ⊗ₜ[R] (1 : B)) = 0
  rw [counit_tmul', show Coalgebra.counit (R := R) a = 0 from ha, zero_mul]

variable (R A B) in
/-- `b ↦ 1 ⊗ b` sends `I_B` into `I_{A ⊗ B}`. -/
lemma augmentationIdeal_le_comap_includeRight :
    augmentationIdeal R B ≤ (augmentationIdeal R (A ⊗[R] B)).comap
      (Algebra.TensorProduct.includeRight) := fun b hb ↦ by
  change Coalgebra.counit (R := R) ((1 : A) ⊗ₜ[R] b) = 0
  rw [counit_tmul', show Coalgebra.counit (R := R) b = 0 from hb, mul_zero]

variable (R A B) in
/-- `ω_A × ω_B → ω_{A ⊗ B}`. -/
noncomputable def cotangentProdToTensor :
    (augmentationIdeal R A).Cotangent × (augmentationIdeal R B).Cotangent →ₗ[R]
      (augmentationIdeal R (A ⊗[R] B)).Cotangent :=
  LinearMap.coprod
    (Ideal.mapCotangent _ _ Algebra.TensorProduct.includeLeft
      (augmentationIdeal_le_comap_includeLeft R A B))
    (Ideal.mapCotangent _ _ Algebra.TensorProduct.includeRight
      (augmentationIdeal_le_comap_includeRight R A B))

variable (R A B) in
/-- `a ⊗ b ↦ a ε(b)`. -/
noncomputable def idCounit : A ⊗[R] B →ₐ[R] A :=
  Algebra.TensorProduct.lift (AlgHom.id R A) ((Algebra.ofId R A).comp (Bialgebra.counitAlgHom R B))
    fun _ _ ↦ Commute.all _ _

variable (R A B) in
/-- `a ⊗ b ↦ ε(a) b`. -/
noncomputable def counitId : A ⊗[R] B →ₐ[R] B :=
  Algebra.TensorProduct.lift ((Algebra.ofId R B).comp (Bialgebra.counitAlgHom R A)) (AlgHom.id R B)
    fun _ _ ↦ Commute.all _ _

variable (R A B) in
/-- `id ⊗ ε` sends `I_{A ⊗ B}` into `I_A`. -/
lemma le_comap_idCounit :
    augmentationIdeal R (A ⊗[R] B) ≤ (augmentationIdeal R A).comap (idCounit R A B) := by
  intro x hx
  change Coalgebra.counit (R := R) (idCounit R A B x) = 0
  have h : (Coalgebra.counit (R := R) (A := A)) ∘ₗ (idCounit R A B).toLinearMap =
      Coalgebra.counit (R := R) (A := A ⊗[R] B) := TensorProduct.ext' fun a b ↦ by
    change Coalgebra.counit (R := R) (a * algebraMap R A (Coalgebra.counit b)) = _
    rw [Bialgebra.counit_mul, Bialgebra.counit_algebraMap, counit_tmul']
  exact (congr($h x)).trans hx

variable (R A B) in
/-- `ε ⊗ id` sends `I_{A ⊗ B}` into `I_B`. -/
lemma le_comap_counitId :
    augmentationIdeal R (A ⊗[R] B) ≤ (augmentationIdeal R B).comap (counitId R A B) := by
  intro x hx
  change Coalgebra.counit (R := R) (counitId R A B x) = 0
  have h : (Coalgebra.counit (R := R) (A := B)) ∘ₗ (counitId R A B).toLinearMap =
      Coalgebra.counit (R := R) (A := A ⊗[R] B) := TensorProduct.ext' fun a b ↦ by
    change Coalgebra.counit (R := R) (algebraMap R B (Coalgebra.counit a) * b) = _
    rw [Bialgebra.counit_mul, Bialgebra.counit_algebraMap, counit_tmul']
  exact (congr($h x)).trans hx

variable (R A B) in
/-- `ω_{A ⊗ B} → ω_A × ω_B`. -/
noncomputable def cotangentTensorToProd :
    (augmentationIdeal R (A ⊗[R] B)).Cotangent →ₗ[R]
      (augmentationIdeal R A).Cotangent × (augmentationIdeal R B).Cotangent :=
  LinearMap.prod (Ideal.mapCotangent _ _ (idCounit R A B) (le_comap_idCounit R A B))
    (Ideal.mapCotangent _ _ (counitId R A B) (le_comap_counitId R A B))

variable (R A B) in
lemma cotangentTensorToProd_comp_cotangentProdToTensor :
    cotangentTensorToProd R A B ∘ₗ cotangentProdToTensor R A B = LinearMap.id := by
  refine LinearMap.prod_ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun y ↦ ?_)
  · obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
    simp only [cotangentTensorToProd, cotangentProdToTensor, LinearMap.comp_apply,
      LinearMap.coprod_apply, LinearMap.inl_apply, LinearMap.prod_apply, map_zero, add_zero,
      LinearMap.id_apply, Ideal.mapCotangent_toCotangent, Function.prod]
    refine Prod.ext ?_ ?_
    · change Ideal.toCotangent _ ⟨idCounit R A B ((x : A) ⊗ₜ[R] (1 : B)), _⟩ = _
      congr 1
      refine Subtype.ext ?_
      change (x : A) * algebraMap R A (Coalgebra.counit (1 : B)) = x
      rw [Bialgebra.counit_one, map_one, mul_one]
    · change Ideal.toCotangent _ ⟨counitId R A B ((x : A) ⊗ₜ[R] (1 : B)), _⟩ = 0
      rw [Ideal.toCotangent_eq_zero]
      change algebraMap R B (Coalgebra.counit (x : A)) * 1 ∈ _
      rw [show Coalgebra.counit (R := R) (x : A) = 0 from x.2, map_zero, zero_mul]
      exact zero_mem _
  · obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ y
    simp only [cotangentTensorToProd, cotangentProdToTensor, LinearMap.comp_apply,
      LinearMap.coprod_apply, LinearMap.inr_apply, LinearMap.prod_apply, map_zero, zero_add,
      LinearMap.id_apply, Ideal.mapCotangent_toCotangent, Function.prod]
    refine Prod.ext ?_ ?_
    · change Ideal.toCotangent _ ⟨idCounit R A B ((1 : A) ⊗ₜ[R] (y : B)), _⟩ = 0
      rw [Ideal.toCotangent_eq_zero]
      change 1 * algebraMap R A (Coalgebra.counit (y : B)) ∈ _
      rw [show Coalgebra.counit (R := R) (y : B) = 0 from y.2, map_zero, mul_zero]
      exact zero_mem _
    · change Ideal.toCotangent _ ⟨counitId R A B ((1 : A) ⊗ₜ[R] (y : B)), _⟩ = _
      congr 1
      refine Subtype.ext ?_
      change algebraMap R B (Coalgebra.counit (1 : A)) * y = y
      rw [Bialgebra.counit_one, map_one, one_mul]

variable (R A B) in
/-- `x - (id ⊗ ε)(x) ⊗ 1 - 1 ⊗ (ε ⊗ id)(x) + ε(x)`, which lies in `I²`. -/
noncomputable def defectMap : A ⊗[R] B →ₗ[R] A ⊗[R] B :=
  LinearMap.id - ((Algebra.TensorProduct.includeLeft (S := R) (A := A) (B := B)).toLinearMap ∘ₗ
    (idCounit R A B).toLinearMap + (Algebra.TensorProduct.includeRight).toLinearMap ∘ₗ
      (counitId R A B).toLinearMap) + Algebra.linearMap R (A ⊗[R] B) ∘ₗ
    Coalgebra.counit (R := R) (A := A ⊗[R] B)

/-- `(a - ε(a)) ⊗ 1 ∈ I_{A ⊗ B}`. -/
lemma includeLeft_subCounit_mem (a : A) :
    (Algebra.TensorProduct.includeLeft (S := R) (B := B) a -
      algebraMap R (A ⊗[R] B) (Coalgebra.counit (R := R) a)) ∈
      augmentationIdeal R (A ⊗[R] B) := by
  rw [mem_augmentationIdeal]
  rw [map_sub, Bialgebra.counit_algebraMap, Algebra.TensorProduct.includeLeft_apply, counit_tmul',
    Bialgebra.counit_one, mul_one, sub_self]

/-- `1 ⊗ (b - ε(b)) ∈ I_{A ⊗ B}`. -/
lemma includeRight_subCounit_mem (b : B) :
    (Algebra.TensorProduct.includeRight (R := R) (A := A) b -
      algebraMap R (A ⊗[R] B) (Coalgebra.counit (R := R) b)) ∈
      augmentationIdeal R (A ⊗[R] B) := by
  rw [mem_augmentationIdeal]
  rw [map_sub, Bialgebra.counit_algebraMap, Algebra.TensorProduct.includeRight_apply,
    counit_tmul', Bialgebra.counit_one, one_mul, sub_self]

variable (R A B) in
/-- The defect lies in `I²`: on `a ⊗ b` it is `((a - ε a) ⊗ 1)(1 ⊗ (b - ε b))`. -/
lemma defectMap_mem (x : A ⊗[R] B) :
    defectMap R A B x ∈ augmentationIdeal R (A ⊗[R] B) ^ 2 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul a b =>
    have h : defectMap R A B (a ⊗ₜ b) =
        (Algebra.TensorProduct.includeLeft (S := R) (B := B) a -
          algebraMap R (A ⊗[R] B) (Coalgebra.counit (R := R) a)) *
        (Algebra.TensorProduct.includeRight (R := R) (A := A) b -
          algebraMap R (A ⊗[R] B) (Coalgebra.counit (R := R) b)) := by
      have h1 : idCounit R A B (a ⊗ₜ b) = a * algebraMap R A (Coalgebra.counit (R := R) b) := rfl
      have h2 : counitId R A B (a ⊗ₜ b) = algebraMap R B (Coalgebra.counit (R := R) a) * b := rfl
      have h3 : a ⊗ₜ[R] b = Algebra.TensorProduct.includeLeft (S := R) (B := B) a *
          Algebra.TensorProduct.includeRight (R := R) (A := A) b := by
        simp
      simp only [defectMap, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply]
      rw [h1, h2, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, counit_tmul', map_mul, h3]
      ring
    rw [h, pow_two]
    exact Ideal.mul_mem_mul (includeLeft_subCounit_mem a) (includeRight_subCounit_mem b)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

variable (R A B) in
lemma cotangentProdToTensor_comp_cotangentTensorToProd :
    cotangentProdToTensor R A B ∘ₗ cotangentTensorToProd R A B = LinearMap.id := by
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ w
  simp only [cotangentTensorToProd, cotangentProdToTensor, LinearMap.comp_apply,
    LinearMap.prod_apply, Function.prod, LinearMap.coprod_apply, Ideal.mapCotangent_toCotangent,
    LinearMap.id_apply]
  rw [← map_add, Ideal.toCotangent_eq]
  have hx : Coalgebra.counit (R := R) (x : A ⊗[R] B) = 0 := x.2
  have h := neg_mem (defectMap_mem R A B x)
  convert h using 1
  simp only [defectMap, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, hx, map_zero, add_zero, Submodule.coe_add]
  abel

variable (R A B) in
/-- **II 4.11.3**, products, on Hopf algebras: `ω_{G ×_S H} ≅ ω_G × ω_H` for `G = Spec A`,
`H = Spec B` (`G ×_S H = Spec (A ⊗_R B)`), by `a ↦ a ⊗ 1`, `b ↦ 1 ⊗ b` and their retractions
`id ⊗ ε`, `ε ⊗ id`. -/
noncomputable def cotangentTensorEquiv :
    (augmentationIdeal R (A ⊗[R] B)).Cotangent ≃ₗ[R]
      (augmentationIdeal R A).Cotangent × (augmentationIdeal R B).Cotangent :=
  LinearEquiv.ofLinearMap (cotangentTensorToProd R A B) (cotangentProdToTensor R A B)
    (cotangentTensorToProd_comp_cotangentProdToTensor R A B)
    (cotangentProdToTensor_comp_cotangentTensorToProd R A B)

open CategoryTheory Limits in
variable (R A B) in
/-- **II 4.11.3**, products, for affine groups over `S = Spec R`:
`𝕃ie(G ×_S H) = V(ω_{G ×_S H}) ≅ V(ω_G) ×_S V(ω_H) = 𝕃ie(G) ×_S 𝕃ie(H)`. -/
noncomputable def lieVectorFibrationProdIso :
    (ExposeI.vectorFibration R (augmentationIdeal R (A ⊗[R] B)).Cotangent).left ≅
      pullback (ExposeI.vectorFibration R (augmentationIdeal R A).Cotangent).hom
        (ExposeI.vectorFibration R (augmentationIdeal R B).Cotangent).hom :=
  (Over.forget _).mapIso (ExposeI.vectorFibrationCongr R (cotangentTensorEquiv R A B)) ≪≫
    ExposeI.vectorFibrationProdIso R _ _

end SGA.SGA3.ExposeII
