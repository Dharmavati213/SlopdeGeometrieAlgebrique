/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Hopf subalgebras of a commutative Hopf algebra over a field

* `HopfFlat.exists_hopfAlgebra_of_subalgebra`: a subalgebra `A` of `C` with `Δ(A) ⊆ A ⊗ A` and `S(A) ⊆ A` is a Hopf algebra.
* `HopfFlat.comul_mem_of_adjoin`, `antipode_mem_of_adjoin`: it is enough to check this on generators.
* `HopfFlat.exists_hopfAlgebra_of_primitive`: the polynomials in an element `a` with `Δ(a) = a ⊗ 1 + 1 ⊗ a` form a Hopf algebra.
-/

open TensorProduct Coalgebra

namespace HopfFlat

universe u

variable {k : Type*} {C : Type u} [Field k] [CommRing C] [HopfAlgebra k C]

/-- The image of `A ⊗ A` in `C ⊗ C`. -/
noncomputable abbrev tensorInclusion (A : Subalgebra k C) : A ⊗[k] A →ₐ[k] C ⊗[k] C := Algebra.TensorProduct.map A.val A.val

lemma tensorInclusion_injective (A : Subalgebra k C) : Function.Injective (tensorInclusion A) := by
  have h : Function.Injective (TensorProduct.map A.val.toLinearMap A.val.toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective
  exact h

/-- A subalgebra `A` of `C` with `Δ(A) ⊆ A ⊗ A` and `S(A) ⊆ A` is a Hopf algebra. -/
theorem exists_hopfAlgebra_of_subalgebra (A : Subalgebra k C) (hΔ : ∀ x ∈ A, comul (R := k) x ∈ (tensorInclusion A).range)
    (hS : ∀ x ∈ A, HopfAlgebra.antipode k x ∈ A) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (f : B →ₐc[k] C), Function.Injective f ∧ Set.range f = A := by
  let j := tensorInclusion A
  have hj : Function.Injective j := tensorInclusion_injective A
  let eq : (A ⊗[k] A) ≃ₐ[k] j.range := AlgEquiv.ofInjective j hj
  let δ : A →ₐ[k] A ⊗[k] A := (eq.symm : j.range →ₐ[k] A ⊗[k] A).comp (((Bialgebra.comulAlgHom k C).comp A.val).codRestrict j.range fun x ↦ hΔ x x.2)
  have hδ (x : A) : j (δ x) = comul (R := k) (x : C) := by
    have h1 := congrArg Subtype.val (eq.apply_symm_apply (((Bialgebra.comulAlgHom k C).comp A.val).codRestrict j.range (fun x ↦ hΔ x x.2) x))
    exact h1
  let ε : A →ₐ[k] k := (Bialgebra.counitAlgHom k C).comp A.val
  let S : A →ₐ[k] A := ((HopfAlgebra.antipodeAlgHom k C).comp A.val).codRestrict A fun x ↦ hS x x.2
  -- coassociativity, in `C ⊗ C ⊗ C`
  let j₃ : A ⊗[k] (A ⊗[k] A) →ₐ[k] C ⊗[k] (C ⊗[k] C) := Algebra.TensorProduct.map A.val j
  have hj₃ : Function.Injective j₃ := TensorProduct.map_injective_of_flat_flat A.val.toLinearMap j.toLinearMap Subtype.val_injective hj
  have hcoassoc : (Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp ((Algebra.TensorProduct.map δ (.id k A)).comp δ) =
      (Algebra.TensorProduct.map (.id k A) δ).comp δ := by
    refine AlgHom.ext fun x ↦ hj₃ ?_
    have h1 : j₃.comp ((Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp (Algebra.TensorProduct.map δ (.id k A))) =
        ((Algebra.TensorProduct.assoc k k k C C C).toAlgHom.comp (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k C) (.id k C))).comp j := by
      refine Algebra.TensorProduct.ext' fun a b ↦ ?_
      have h2 : j₃.comp (Algebra.TensorProduct.assoc k k k A A A).toAlgHom =
          (Algebra.TensorProduct.assoc k k k C C C).toAlgHom.comp (Algebra.TensorProduct.map j A.val) := by
        refine Algebra.TensorProduct.ext' fun a b ↦ ?_
        induction a using TensorProduct.induction_on with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
        | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
        | tmul x y => rfl
      have h3 := congrArg (fun F : (A ⊗[k] A) ⊗[k] A →ₐ[k] _ ↦ F (δ a ⊗ₜ[k] b)) h2
      refine h3.trans ?_
      change (Algebra.TensorProduct.assoc k k k C C C) (j (δ a) ⊗ₜ[k] (b : C)) = (Algebra.TensorProduct.assoc k k k C C C) (comul (R := k) (a : C) ⊗ₜ[k] (b : C))
      rw [hδ]
    have h2 : j₃.comp (Algebra.TensorProduct.map (.id k A) δ) = (Algebra.TensorProduct.map (.id k C) (Bialgebra.comulAlgHom k C)).comp j := by
      refine Algebra.TensorProduct.ext' fun a b ↦ ?_
      change (a : C) ⊗ₜ[k] j (δ b) = (a : C) ⊗ₜ[k] comul (R := k) (b : C)
      rw [hδ]
    have h3 := congrArg (fun F : A ⊗[k] A →ₐ[k] _ ↦ F (δ x)) h1
    have h4 := congrArg (fun F : A ⊗[k] A →ₐ[k] _ ↦ F (δ x)) h2
    refine h3.trans (Eq.trans ?_ h4.symm)
    change (Algebra.TensorProduct.assoc k k k C C C) (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k C) (.id k C) (j (δ x))) =
      Algebra.TensorProduct.map (.id k C) (Bialgebra.comulAlgHom k C) (j (δ x))
    rw [hδ]
    exact Coalgebra.coassoc_apply (R := k) (x : C)
  have hr : (Algebra.TensorProduct.map ε (.id k A)).comp δ = (Algebra.TensorProduct.lid k A).symm := by
    refine AlgHom.ext fun x ↦ ?_
    have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k k) A.val) :=
      TensorProduct.map_injective_of_flat_flat LinearMap.id A.val.toLinearMap Function.injective_id Subtype.val_injective
    refine hinj ?_
    have h1 : (Algebra.TensorProduct.map (AlgHom.id k k) A.val).comp (Algebra.TensorProduct.map ε (.id k A)) =
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k C) (.id k C)).comp j := Algebra.TensorProduct.ext' fun _ _ ↦ rfl
    have h2 := congrArg (fun F : A ⊗[k] A →ₐ[k] _ ↦ F (δ x)) h1
    refine h2.trans ?_
    change Algebra.TensorProduct.map (Bialgebra.counitAlgHom k C) (.id k C) (j (δ x)) = 1 ⊗ₜ[k] (x : C)
    rw [hδ]
    exact Coalgebra.rTensor_counit_comul (R := k) (x : C)
  have hl : (Algebra.TensorProduct.map (.id k A) ε).comp δ = (Algebra.TensorProduct.rid k k A).symm := by
    refine AlgHom.ext fun x ↦ ?_
    have hinj : Function.Injective (Algebra.TensorProduct.map A.val (AlgHom.id k k)) :=
      TensorProduct.map_injective_of_flat_flat A.val.toLinearMap LinearMap.id Subtype.val_injective Function.injective_id
    refine hinj ?_
    have h1 : (Algebra.TensorProduct.map A.val (AlgHom.id k k)).comp (Algebra.TensorProduct.map (.id k A) ε) =
        (Algebra.TensorProduct.map (.id k C) (Bialgebra.counitAlgHom k C)).comp j := Algebra.TensorProduct.ext' fun _ _ ↦ rfl
    have h2 := congrArg (fun F : A ⊗[k] A →ₐ[k] _ ↦ F (δ x)) h1
    refine h2.trans ?_
    change Algebra.TensorProduct.map (.id k C) (Bialgebra.counitAlgHom k C) (j (δ x)) = (x : C) ⊗ₜ[k] 1
    rw [hδ]
    exact Coalgebra.lTensor_counit_comul (R := k) (x : C)
  let inst : Bialgebra k A := Bialgebra.ofAlgHom δ ε hcoassoc hr hl
  have hcomul (x : A) : comul (R := k) x = δ x := rfl
  have hcounit (x : A) : counit (R := k) x = counit (R := k) (x : C) := rfl
  have hA₁ : LinearMap.mul' k A ∘ₗ S.toLinearMap.rTensor A ∘ₗ (comul (R := k) (A := A)) = Algebra.linearMap k A ∘ₗ (counit (R := k) (A := A)) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have h1 : A.val.toLinearMap ∘ₗ LinearMap.mul' k A ∘ₗ S.toLinearMap.rTensor A =
        LinearMap.mul' k C ∘ₗ (HopfAlgebra.antipode k).rTensor C ∘ₗ j.toLinearMap := TensorProduct.ext' fun _ _ ↦ rfl
    have h2 := LinearMap.congr_fun h1 (δ x)
    refine h2.trans ?_
    change LinearMap.mul' k C ((HopfAlgebra.antipode k).rTensor C (j (δ x))) = algebraMap k C (counit (R := k) (x : C))
    rw [hδ]
    exact HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) (x : C)
  have hA₂ : LinearMap.mul' k A ∘ₗ S.toLinearMap.lTensor A ∘ₗ (comul (R := k) (A := A)) = Algebra.linearMap k A ∘ₗ (counit (R := k) (A := A)) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have h1 : A.val.toLinearMap ∘ₗ LinearMap.mul' k A ∘ₗ S.toLinearMap.lTensor A =
        LinearMap.mul' k C ∘ₗ (HopfAlgebra.antipode k).lTensor C ∘ₗ j.toLinearMap := TensorProduct.ext' fun _ _ ↦ rfl
    have h2 := LinearMap.congr_fun h1 (δ x)
    refine h2.trans ?_
    change LinearMap.mul' k C ((HopfAlgebra.antipode k).lTensor C (j (δ x))) = algebraMap k C (counit (R := k) (x : C))
    rw [hδ]
    exact HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) (x : C)
  let inst' : HopfAlgebra k A := { inst with antipode := S.toLinearMap, mul_antipode_rTensor_comul := hA₁, mul_antipode_lTensor_comul := hA₂ }
  exact ⟨A, inferInstance, inst', BialgHom.ofAlgHom A.val (AlgHom.ext fun x ↦ rfl) (AlgHom.ext fun x ↦ hδ x), Subtype.val_injective, Subtype.range_coe⟩

/-- The condition on `Δ` can be checked on generators. -/
lemma comul_mem_of_adjoin {s : Set C} (hs : ∀ x ∈ s, comul (R := k) x ∈ (tensorInclusion (Algebra.adjoin k s)).range) (x : C) (hx : x ∈ Algebra.adjoin k s) :
    comul (R := k) x ∈ (tensorInclusion (Algebra.adjoin k s)).range := by
  have hle : Algebra.adjoin k s ≤ (tensorInclusion (Algebra.adjoin k s)).range.comap (Bialgebra.comulAlgHom k C) := Algebra.adjoin_le hs
  exact hle hx

/-- The condition on the antipode can be checked on generators. -/
lemma antipode_mem_of_adjoin {s : Set C} (hs : ∀ x ∈ s, HopfAlgebra.antipode k x ∈ Algebra.adjoin k s) (x : C) (hx : x ∈ Algebra.adjoin k s) :
    HopfAlgebra.antipode k x ∈ Algebra.adjoin k s := by
  have hle : Algebra.adjoin k s ≤ (Algebra.adjoin k s).comap (HopfAlgebra.antipodeAlgHom k C) := Algebra.adjoin_le hs
  exact hle hx

/-- The value of the counit and of the antipode on an element `a` with `Δ(a) = a ⊗ 1 + 1 ⊗ a`. -/
lemma counit_antipode_of_primitive {a : C} (ha : comul (R := k) a = a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a) :
    counit (R := k) a = 0 ∧ HopfAlgebra.antipode k a = -a := by
  have h1 : counit (R := k) a = 0 := by
    have h2 := Coalgebra.rTensor_counit_comul (R := k) a
    rw [ha, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Bialgebra.counit_one] at h2
    have h3 := congrArg (fun x ↦ counit (R := k) (TensorProduct.lid k C x)) h2
    simp only [map_add, TensorProduct.lid_tmul, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, one_mul] at h3
    exact add_eq_right.mp h3
  refine ⟨h1, ?_⟩
  have h2 := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) a
  rw [ha, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, HopfAlgebra.antipode_one, mul_one, one_mul,
    h1, map_zero] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- The polynomials in an element `a` with `Δ(a) = a ⊗ 1 + 1 ⊗ a` form a Hopf algebra. -/
theorem exists_hopfAlgebra_of_primitive {a : C} (ha : comul (R := k) a = a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (f : B →ₐc[k] C), Function.Injective f ∧ Set.range f = Algebra.adjoin k {a} := by
  have hmem : a ∈ Algebra.adjoin k {a} := Algebra.subset_adjoin rfl
  refine exists_hopfAlgebra_of_subalgebra _ (comul_mem_of_adjoin ?_) (antipode_mem_of_adjoin ?_)
  · rintro x (rfl : x = a)
    rw [ha]
    exact add_mem ⟨⟨x, hmem⟩ ⊗ₜ 1, rfl⟩ ⟨1 ⊗ₜ ⟨x, hmem⟩, rfl⟩
  · rintro x (rfl : x = a)
    rw [(counit_antipode_of_primitive ha).2]
    exact neg_mem hmem

end HopfFlat
