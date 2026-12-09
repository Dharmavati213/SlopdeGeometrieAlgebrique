/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.Examples
import Mathlib.LinearAlgebra.Contraction

/-!
# SGA 3, Exposé II, 5.1.1: the Lie algebra of a split torus

* `lieDiagonalizableEquivTensorDual`: **5.1.1**, for `M` free of finite type,
  `Lie(D_S(M)/S)(T) ≅ Γ(T, 𝒪_T) ⊗ M^∨`.
* `lieMultiplicativeEquiv`: **5.1.1**, `Lie(𝔾_m/S)(T) ≅ Γ(T, 𝒪_T)`.

Both come from 5.1 (`lieDiagonalizableEquiv`: `Lie(D_S(M)/S)(T) = Hom(M, Γ(T, 𝒪_T))`) and
`A ⊗ L^∨ ≅ Hom(L, A)` for `L` free of finite rank (`tensorDualEquiv`, from mathlib's
`dualTensorHomEquiv`). The isomorphisms of sheaves `𝓛ie` are in `DiagonalizableLieSheaf`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry SquareZero TensorProduct

namespace SGA.SGA3.ExposeII

section FreeDual

variable (A : Type*) [CommRing A] (L : Type*) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]

/-- `A ⊗ L^∨ ≅ Hom(L, A)`, `A`-linearly, for `L` free of finite rank over `ℤ`. -/
noncomputable def tensorDualEquiv : A ⊗[ℤ] Module.Dual ℤ L ≃ₗ[A] (L →+ A) :=
  let e₀ : A ⊗[ℤ] Module.Dual ℤ L ≃ₗ[ℤ] (L →ₗ[ℤ] A) :=
    (TensorProduct.comm ℤ A (Module.Dual ℤ L)).trans (dualTensorHomEquiv ℤ L A)
  have ht (a : A) (f : Module.Dual ℤ L) (m : L) : e₀ (a ⊗ₜ f) m = f m • a := rfl
  have hs (c : A) (x : A ⊗[ℤ] Module.Dual ℤ L) : e₀ (c • x) = c • e₀ x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul a f =>
      ext m
      rw [TensorProduct.smul_tmul', ht, LinearMap.smul_apply, ht, smul_eq_mul, smul_eq_mul,
        mul_smul_comm]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  let e : A ⊗[ℤ] Module.Dual ℤ L ≃ₗ[A] (L →ₗ[ℤ] A) := { e₀ with map_smul' := hs }
  e.trans (addMonoidHomLequivInt A).symm

/-- `Hom(ℤ, A) = A`, `A`-linearly (with `ℤ` written as `Additive (Multiplicative (ULift ℤ))`). -/
noncomputable def intHomEquiv :
    (Additive (Multiplicative (ULift.{u} ℤ)) →+ A) ≃ₗ[A] A where
  toFun φ := φ (Additive.ofMul (Multiplicative.ofAdd ⟨1⟩))
  invFun a := (zmultiplesHom A a).comp
    ((AddEquiv.ulift (α := ℤ)).toAddMonoidHom.comp
      (AddMonoidHom.id (Additive (Multiplicative (ULift.{u} ℤ)))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := by
    refine AddMonoidHom.ext fun n ↦ ?_
    let k : ℤ := (Multiplicative.toAdd (Additive.toMul n)).down
    have h1 : (⟨k⟩ : ULift.{u} ℤ) = k • (⟨1⟩ : ULift.{u} ℤ) :=
      ULift.ext _ _ (by rw [ULift.smul_down, smul_eq_mul, mul_one])
    have hn : n = k • Additive.ofMul (Multiplicative.ofAdd (⟨1⟩ : ULift.{u} ℤ)) := by
      change Additive.ofMul (Multiplicative.ofAdd (⟨k⟩ : ULift.{u} ℤ)) = _
      rw [h1]
      rfl
    conv_rhs => rw [hn, map_zsmul]
    rfl
  right_inv a := one_smul ℤ a

end FreeDual

section Diagonalizable

variable {S : Scheme.{u}} {M : Type u} [CommGroup M]

/-- **II 5.1.1**: if `M` is free of finite type (`D_S(M)` is a split torus),
`Lie(D_S(M)/S)(T) ≅ Γ(T, 𝒪_T) ⊗ M^∨`, where `M^∨` is the dual of the abelian group `M`. (SGA writes
`M^∨ ⊗ 𝒪_S`; the isomorphism of sheaves `𝓛ie` is `lieDiagonalizableModuleIsoTensor`.) -/
noncomputable def lieDiagonalizableEquivTensorDual [Module.Free ℤ (Additive M)]
    [Module.Finite ℤ (Additive M)] (T : Over S) :
    (structureRing S).obj (op T) ⊗[ℤ] Module.Dual ℤ (Additive M) ≃ₗ[(structureRing S).obj (op T)]
      Lie (structureRing S) (yonedaGrpObj (diagonalizableGroup S M)) T
        ((structureRing S).obj (op T)) :=
  (tensorDualEquiv _ (Additive M)).trans (lieDiagonalizableEquiv T).symm

/-- **II 5.1.1**: `Lie(𝔾_m/S)(T) ≅ Γ(T, 𝒪_T)`, for `𝔾_m = D_S(ℤ)`. -/
noncomputable def lieMultiplicativeEquiv (T : Over S) :
    (structureRing S).obj (op T) ≃ₗ[(structureRing S).obj (op T)]
      Lie (structureRing S) (yonedaGrpObj (diagonalizableGroup S (Multiplicative (ULift.{u} ℤ))))
        T ((structureRing S).obj (op T)) :=
  (intHomEquiv _).symm.trans (lieDiagonalizableEquiv T).symm

end Diagonalizable

end SGA.SGA3.ExposeII
