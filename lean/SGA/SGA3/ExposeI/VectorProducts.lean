/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeI.VectorBaseChange


/-!
# SGA 3, Exposé I, 4.6.2: `V` sends products to fibre products

Over `S = Spec R`, for `R`-modules `M` and `N`:

* `symProdEquiv`: `Sym(M × N) ≅ Sym M ⊗ Sym N` (`(m, n) ↦ m ⊗ 1 + 1 ⊗ n`).
* `vectorFibrationProdIso`: `V(M × N) ≅ V(M) ×_S V(N)`, with projections `V(inl)` and `V(inr)`
  (`vectorFibrationProdIso_hom_fst`, `_hom_snd`).

With II's `cotangentTensorEquiv` this gives `𝕃ie(G ×_S H) ≅ 𝕃ie(G) ×_S 𝕃ie(H)` for affine groups
(II 4.11.3).
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Limits

namespace SGA.SGA3.ExposeI

variable (R : Type u) [CommRing R] (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- `Sym(M × N) → Sym M ⊗ Sym N`, `(m, n) ↦ m ⊗ 1 + 1 ⊗ n`. -/
noncomputable def symProdToTensor :
    SymmetricAlgebra R (M × N) →ₐ[R] SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R N :=
  SymmetricAlgebra.lift
    ((Algebra.TensorProduct.includeLeft (S := R)).toLinearMap ∘ₗ SymmetricAlgebra.ι R M ∘ₗ
        LinearMap.fst R M N +
      (Algebra.TensorProduct.includeRight).toLinearMap ∘ₗ SymmetricAlgebra.ι R N ∘ₗ
        LinearMap.snd R M N)

/-- `Sym M ⊗ Sym N → Sym(M × N)`. -/
noncomputable def symTensorToProd :
    SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R N →ₐ[R] SymmetricAlgebra R (M × N) :=
  Algebra.TensorProduct.lift (symMap R (LinearMap.inl R M N)) (symMap R (LinearMap.inr R M N))
    fun _ _ ↦ Commute.all _ _

/-- The composite `Sym(M × N) → Sym M ⊗ Sym N → Sym(M × N)` is the identity. -/
lemma symTensorToProd_comp_symProdToTensor :
    (symTensorToProd R M N).comp (symProdToTensor R M N) = AlgHom.id R _ := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun mn ↦ ?_)
  change symTensorToProd R M N (symProdToTensor R M N (SymmetricAlgebra.ι R (M × N) mn)) = _
  rw [symProdToTensor, SymmetricAlgebra.lift_ι_apply]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, map_add, symTensorToProd,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul, symMap_ι, LinearMap.inl_apply,
    LinearMap.inr_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rfl

/-- The composite `Sym M ⊗ Sym N → Sym(M × N) → Sym M ⊗ Sym N` is the identity. -/
lemma symProdToTensor_comp_symTensorToProd :
    (symProdToTensor R M N).comp (symTensorToProd R M N) = AlgHom.id R _ := by
  refine Algebra.TensorProduct.ext ?_ ?_
  · refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ ?_)
    change symProdToTensor R M N (symTensorToProd R M N (SymmetricAlgebra.ι R M m ⊗ₜ 1)) = _
    simp [symTensorToProd, symProdToTensor, symMap_ι]
  · refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun n ↦ ?_)
    change symProdToTensor R M N (symTensorToProd R M N (1 ⊗ₜ SymmetricAlgebra.ι R N n)) = _
    simp [symTensorToProd, symProdToTensor, symMap_ι]

/-- `Sym(M × N) ≅ Sym M ⊗ Sym N`. -/
noncomputable def symProdEquiv :
    SymmetricAlgebra R (M × N) ≃ₐ[R] SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R N :=
  AlgEquiv.ofAlgHom (symProdToTensor R M N) (symTensorToProd R M N)
    (symProdToTensor_comp_symTensorToProd R M N) (symTensorToProd_comp_symProdToTensor R M N)

/-- **I 4.6.2**, finite products, over an affine base: `V(M × N) ≅ V(M) ×_{Spec R} V(N)`. -/
noncomputable def vectorFibrationProdIso :
    (vectorFibration R (M × N)).left ≅
      pullback (vectorFibration R M).hom (vectorFibration R N).hom :=
  Scheme.Spec.mapIso (symProdEquiv R M N).symm.toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso R (SymmetricAlgebra R M) (SymmetricAlgebra R N)).symm

/-- The first projection of `V(M × N) ≅ V(M) ×_S V(N)` is `V(inl)`. -/
lemma vectorFibrationProdIso_hom_fst :
    (vectorFibrationProdIso R M N).hom ≫ pullback.fst _ _ =
      (vectorFibrationMap R (LinearMap.inl R M N)).left := by
  change Spec.map _ ≫ (pullbackSpecIso R _ _).inv ≫ pullback.fst _ _ = Spec.map _
  rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
  congr 1
  ext x
  change symTensorToProd R M N (x ⊗ₜ 1) = symMap R (LinearMap.inl R M N) x
  rw [symTensorToProd, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

/-- The second projection of `V(M × N) ≅ V(M) ×_S V(N)` is `V(inr)`. -/
lemma vectorFibrationProdIso_hom_snd :
    (vectorFibrationProdIso R M N).hom ≫ pullback.snd _ _ =
      (vectorFibrationMap R (LinearMap.inr R M N)).left := by
  change Spec.map _ ≫ (pullbackSpecIso R _ _).inv ≫ pullback.snd _ _ = Spec.map _
  rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
  congr 1
  ext x
  change symTensorToProd R M N (1 ⊗ₜ x) = symMap R (LinearMap.inr R M N) x
  rw [symTensorToProd, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end SGA.SGA3.ExposeI
