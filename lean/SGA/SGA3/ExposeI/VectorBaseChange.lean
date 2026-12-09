/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeI.VectorGroups
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# SGA 3, Exposé I, 4.6.2 (i) for `V`, over affine bases: base change

For a ring map `R → R'` and an `R`-module `M`:

* `symBaseChange`: `Sym_{R'}(R' ⊗_R M) ≅ R' ⊗_R Sym_R(M)` as `R'`-algebras (mathlib has the
  symmetric algebra, but not its base change).
* `vectorFibrationBaseChange`: **I 4.6.2 (i)** for `V`. `V(M) ×_{Spec R} Spec R' ≅ V(R' ⊗_R M)`
  over `Spec R'`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace SGA.SGA3.ExposeI

variable (R R' M : Type u) [CommRing R] [CommRing R'] [Algebra R R'] [AddCommGroup M] [Module R M]

/-- The map `Sym_{R'}(R' ⊗ M) → R' ⊗ Sym_R(M)`. -/
noncomputable def symBaseChangeHom :
    SymmetricAlgebra R' (R' ⊗[R] M) →ₐ[R'] R' ⊗[R] SymmetricAlgebra R M :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι R M).baseChange R')

/-- The map `R' ⊗ Sym_R(M) → Sym_{R'}(R' ⊗ M)`. -/
noncomputable def symBaseChangeInv :
    R' ⊗[R] SymmetricAlgebra R M →ₐ[R'] SymmetricAlgebra R' (R' ⊗[R] M) :=
  Algebra.TensorProduct.lift (Algebra.ofId R' _)
    ((SymmetricAlgebra.lift (((SymmetricAlgebra.ι R' (R' ⊗[R] M)).restrictScalars R).comp
      (TensorProduct.mk R R' M 1)))) fun _ _ ↦ Commute.all _ _

lemma symBaseChangeHom_ι (r : R') (m : M) :
    symBaseChangeHom R R' M (SymmetricAlgebra.ι R' _ (r ⊗ₜ m)) = r ⊗ₜ SymmetricAlgebra.ι R M m := by
  simp [symBaseChangeHom]

lemma symBaseChangeInv_tmul (r : R') (b : SymmetricAlgebra R M) :
    symBaseChangeInv R R' M (r ⊗ₜ b) = algebraMap R' _ r *
      SymmetricAlgebra.lift (((SymmetricAlgebra.ι R' (R' ⊗[R] M)).restrictScalars R).comp
        (TensorProduct.mk R R' M 1)) b := by
  simp [symBaseChangeInv, Algebra.TensorProduct.lift_tmul]

/-- **I 4.6.2 (i)** for `V`, on algebras: `Sym_{R'}(R' ⊗_R M) ≅ R' ⊗_R Sym_R(M)`. -/
noncomputable def symBaseChange :
    SymmetricAlgebra R' (R' ⊗[R] M) ≃ₐ[R'] R' ⊗[R] SymmetricAlgebra R M :=
  AlgEquiv.ofAlgHom (symBaseChangeHom R R' M) (symBaseChangeInv R R' M)
    (by
      refine Algebra.TensorProduct.ext' fun r b ↦ ?_
      rw [AlgHom.comp_apply, symBaseChangeInv_tmul, map_mul, AlgHom.commutes,
        AlgHom.id_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
      have h : symBaseChangeHom R R' M (SymmetricAlgebra.lift
          (((SymmetricAlgebra.ι R' (R' ⊗[R] M)).restrictScalars R).comp
            (TensorProduct.mk R R' M 1)) b) = 1 ⊗ₜ b := by
        induction b using SymmetricAlgebra.induction with
        | algebraMap a =>
          rw [AlgHom.commutes,
            IsScalarTower.algebraMap_apply R R' (SymmetricAlgebra R' (R' ⊗[R] M)), AlgHom.commutes,
            Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, Algebra.algebraMap_eq_smul_one (A := R') a, TensorProduct.smul_tmul,
            ← Algebra.algebraMap_eq_smul_one]
        | ι m =>
          rw [SymmetricAlgebra.lift_ι_apply]
          exact symBaseChangeHom_ι R R' M 1 m
        | mul a b ha hb => rw [map_mul, map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul,
            one_mul]
        | add a b ha hb => rw [map_add, map_add, ha, hb, TensorProduct.tmul_add]
      rw [h, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
    (by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ ?_)
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r m =>
        change symBaseChangeInv R R' M (symBaseChangeHom R R' M (SymmetricAlgebra.ι R' _ _)) =
          SymmetricAlgebra.ι R' _ (r ⊗ₜ m)
        rw [symBaseChangeHom_ι, symBaseChangeInv_tmul, SymmetricAlgebra.lift_ι_apply,
          ← Algebra.smul_def]
        change r • SymmetricAlgebra.ι R' _ ((1 : R') ⊗ₜ m) = _
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add x y hx hy => rw [map_add, map_add, hx, hy])

/-- The ring isomorphism `Sym_{R'}(R' ⊗ M) ≅ Sym_R(M) ⊗ R'`. -/
noncomputable def symBaseChangeRingIso :
    CommRingCat.of (SymmetricAlgebra R' (R' ⊗[R] M)) ≅
      CommRingCat.of (SymmetricAlgebra R M ⊗[R] R') :=
  ((symBaseChange R R' M).toRingEquiv.trans
    (Algebra.TensorProduct.comm R R' (SymmetricAlgebra R M)).toRingEquiv).toCommRingCatIso

lemma symBaseChangeRingIso_algebraMap (r : R') :
    (symBaseChangeRingIso R R' M).hom (algebraMap R' _ r) = (1 : SymmetricAlgebra R M) ⊗ₜ r := by
  change Algebra.TensorProduct.comm R R' _ (symBaseChange R R' M (algebraMap R' _ r)) = _
  rw [AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, Algebra.TensorProduct.comm_tmul]

/-- **I 4.6.2 (i)** for `V`, over affine bases: `V(M) ×_{Spec R} Spec R' ≅ V(R' ⊗_R M)` over
`Spec R'`. -/
noncomputable def vectorFibrationBaseChange :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R R')))).obj (vectorFibration R M) ≅
      vectorFibration R' (R' ⊗[R] M) :=
  Over.isoMk (pullbackSpecIso R (SymmetricAlgebra R M) R' ≪≫
    Scheme.Spec.mapIso (symBaseChangeRingIso R R' M).op) (by
      change (pullbackSpecIso R _ R').hom ≫ Spec.map (symBaseChangeRingIso R R' M).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R' _)) = pullback.snd _ _
      rw [← Spec.map_comp, ← pullbackSpecIso_hom_snd]
      congr 2
      ext r
      exact symBaseChangeRingIso_algebraMap R R' M r)

section Congr

variable {M} {M' : Type u} [AddCommGroup M'] [Module R M']

/-- `Sym_R` of a linear equivalence. -/
noncomputable def symCongr (e : M ≃ₗ[R] M') : SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R M' :=
  AlgEquiv.ofAlgHom (SymmetricAlgebra.lift (SymmetricAlgebra.ι R M' ∘ₗ e.toLinearMap))
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι R M ∘ₗ e.symm.toLinearMap))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ by simp))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ by simp))

/-- **I 4.6.1**: `V` of a linear equivalence: `V(M) ≅ V(M')` over `Spec R` for `M ≅ M'`. -/
noncomputable def vectorFibrationCongr (e : M ≃ₗ[R] M') :
    vectorFibration R M ≅ vectorFibration R M' :=
  Over.isoMk (Scheme.Spec.mapIso (symCongr R e).symm.toRingEquiv.toCommRingCatIso.op) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) =
      Spec.map (CommRingCat.ofHom (algebraMap R _))
    rw [← Spec.map_comp]
    congr 2
    ext r
    exact (symCongr R e).symm.commutes r)

variable {N : Type u} [AddCommGroup N] [Module R N]

/-- `Sym_R` of a linear map. -/
noncomputable def symMap (f : M →ₗ[R] N) : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι R N ∘ₗ f)

lemma symMap_ι (f : M →ₗ[R] N) (m : M) :
    symMap R f (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R N (f m) :=
  SymmetricAlgebra.lift_ι_apply _ m

/-- `Sym_R` of a surjective linear map is surjective. -/
lemma symMap_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (symMap R f) := by
  intro y
  induction y using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap R _ r, AlgHom.commutes _ r⟩
  | ι n =>
    obtain ⟨m, rfl⟩ := hf n
    exact ⟨SymmetricAlgebra.ι R M m, symMap_ι R f m⟩
  | mul a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' * b', map_mul _ a' b'⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ a' b'⟩

/-- **I 4.6.1**: `V` of a linear map `f : M → N` is `V(f) : V(N) → V(M)`. -/
noncomputable def vectorFibrationMap (f : M →ₗ[R] N) : vectorFibration R N ⟶ vectorFibration R M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (symMap R f).toRingHom)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) =
      Spec.map (CommRingCat.ofHom (algebraMap R _))
    rw [← Spec.map_comp]
    congr 2
    ext r
    exact (symMap R f).commutes r)

/-- If `f : M → N` is surjective, `V(f) : V(N) → V(M)` is a closed immersion (EGA II 1.7.11). -/
theorem isClosedImmersion_vectorFibrationMap {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    IsClosedImmersion (vectorFibrationMap R f).left :=
  IsClosedImmersion.spec_of_surjective _ (symMap_surjective R hf)

end Congr

end SGA.SGA3.ExposeI
