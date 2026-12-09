/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.InducedData

/-!
# SGA 3, Exposé XXI, 6.5.4: factoring a morphism of root data

* `exists_factor_equiv`: **6.5.4**. A morphism `f : Q ⟶ P` of root data factors as the projection
  onto a quotient datum of `Q`, an isomorphism, and the inclusion of the datum induced on a subgroup
  of the weights of `P`. Here `A = f(M₂)`; the map `M₂ ⟶ A` is onto, so its transpose
  `A^* ⟶ M₂^* = N₂` is injective, with image `B`, and the quotient datum is the datum induced on
  `B` by the dual of `Q`, dualized. The isomorphism is `A^* ≅ B` on coweights and
  `B^* ≅ A^{**} = A` on weights.
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M]
  {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [AddCommGroup N₂] {Q : RootDatum ι₂ M₂ N₂}
  [Finite ι₂] [Module.Free ℤ N₂] [Module.Finite ℤ N₂]

/-- **XXI.6.5.4**: a morphism `f : Q ⟶ P` of root data factors as the projection of `Q` onto a
quotient datum `Q^B` (the datum induced on a subgroup `B` of the coweights of `Q`, dually),
an isomorphism `Q^B ≅ P_A`, and the inclusion of the datum induced on the subgroup `A = f(M₂)` of
`M`. -/
theorem exists_factor_equiv (f : RootPairing.Hom Q P) :
    ∃ (A : Submodule ℤ M) (hA : P.rootSpan ℤ ≤ A) (B : Submodule ℤ N₂)
      (hB : Q.flip.rootSpan ℤ ≤ B)
      (e : RootPairing.Equiv (induced Q.flip B hB).flip (induced P A hA)),
      (inducedHom A hA).comp (e.toHom.comp (homFlip (inducedHom (P := Q.flip) B hB))) = f := by
  set A := LinearMap.range f.weightMap
  have hA : P.rootSpan ℤ ≤ A := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    refine ⟨Q.root (f.indexEquiv.symm i), ?_⟩
    rw [RootPairing.Hom.root_weightMap_apply, Equiv.apply_symm_apply])
  let φ : M₂ →ₗ[ℤ] A := f.weightMap.rangeRestrict
  have hφ : Function.Surjective φ := f.weightMap.surjective_rangeRestrict
  let g : Module.Dual ℤ A →ₗ[ℤ] N₂ := Q.flip.toPerfPair.symm.toLinearMap ∘ₗ φ.dualMap
  have hg (x : M₂) (n : Module.Dual ℤ A) : n (φ x) = Q.toLinearMap x (g n) := by
    have : Q.flip.toPerfPair (g n) = φ.dualMap n := by
      change Q.flip.toPerfPair (Q.flip.toPerfPair.symm _) = _
      rw [LinearEquiv.apply_symm_apply]
    exact (LinearMap.congr_fun this x).symm
  have hginj : Function.Injective g :=
    Q.flip.toPerfPair.symm.injective.comp (LinearMap.dualMap_injective_of_surjective hφ)
  have hcoroot (i : ι) : g ((induced P A hA).coroot i) = Q.coroot (f.indexEquiv.symm i) := by
    refine eq_of_toLinearMap_eq (P := Q) fun x ↦ ?_
    rw [← hg, ← RootPairing.Hom.coroot_coweightMap_apply, ← hom_transpose]
    rfl
  set B := LinearMap.range g
  have hB : Q.flip.rootSpan ℤ ≤ B := Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    refine ⟨(induced P A hA).coroot (f.indexEquiv j), ?_⟩
    rw [hcoroot, Equiv.symm_apply_apply]
    rfl)
  let gB : Module.Dual ℤ A ≃ₗ[ℤ] B := LinearEquiv.ofInjective g hginj
  let wE : Module.Dual ℤ B ≃ₗ[ℤ] A := gB.dualMap.trans (Module.evalEquiv ℤ A).symm
  have hw (ψ : Module.Dual ℤ A) (θ : Module.Dual ℤ B) : ψ (wE θ) = θ (gB ψ) := by
    have := (Module.evalEquiv ℤ A).apply_symm_apply (gB.dualMap θ)
    exact congrArg (fun Φ : Module.Dual ℤ (Module.Dual ℤ A) ↦ Φ ψ) this
  have hwE (θ : Module.Dual ℤ B) (a : A) (h : ∀ ψ : Module.Dual ℤ A, θ (gB ψ) = ψ a) :
      wE θ = a :=
    (Module.evalEquiv ℤ A).injective (LinearMap.ext fun ψ ↦ (hw ψ θ).trans (h ψ))
  let e : RootPairing.Equiv (induced Q.flip B hB).flip (induced P A hA) :=
    { weightMap := wE.toLinearMap
      coweightMap := gB.toLinearMap
      indexEquiv := f.indexEquiv
      weight_coweight_transpose := LinearMap.ext fun ψ ↦ LinearMap.ext fun θ ↦ hw ψ θ
      root_weightMap := funext fun i ↦ hwE _ _ fun ψ ↦ (hg _ ψ).symm.trans
        (congrArg ψ (Subtype.ext (RootPairing.Hom.root_weightMap_apply Q P i f)))
      coroot_coweightMap := funext fun j ↦ Subtype.ext (hcoroot j)
      bijective_weightMap := wE.bijective
      bijective_coweightMap := gB.bijective }
  refine ⟨A, hA, B, hB, e, RootPairing.Hom.ext ?_ ?_ ?_⟩
  · refine LinearMap.ext fun x ↦ ?_
    change ((wE (B.subtype.dualMap (Q.flip.flip.toPerfPair x)) : A) : M) = f.weightMap x
    rw [hwE _ (φ x) fun ψ ↦ (hg x ψ).symm]
    rfl
  · refine LinearMap.ext fun n ↦ eq_of_toLinearMap_eq (P := Q) fun x ↦ ?_
    change Q.toLinearMap x (g (A.subtype.dualMap (P.flip.toPerfPair n))) = _
    rw [← hg, ← hom_transpose]
    rfl
  · exact Equiv.ext fun i ↦ rfl

end SGA.SGA3.ExposeXXI
