/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.PurityAscent

/-!
# SGA 2, Exposé XII, 4.8: purity goes up along flat morphisms

* `isNormallyFlat_map_maximalIdeal`: for a flat local homomorphism `R → A`, the ring `A` is normally
  flat along `𝔪_R A`;
* `isPure_stalk_of_flat`: XII.4.8, pure case: if `f : X → Y` is a flat morphism of locally
  noetherian schemes and the local ring at `x` of the fibre through `x` is pure of depth `≥ 2`, then
  `𝒪_{X,x}` is pure.

The parafactorial case of XII.4.8 is not proved here.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeX

section NormallyFlat

variable {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A] [Module.Flat R A]

omit [IsLocalRing R] in
/-- `A ⊗_R Iⁿ ≅ (IA)ⁿ`, for `A` flat over `R`. -/
theorem nonempty_linearEquiv_pow_map (I : Ideal R) (n : ℕ) :
    Nonempty ((A ⊗[R] ↥(I ^ n)) ≃ₗ[A] ↥((I.map (algebraMap R A)) ^ n)) := by
  let φ : (A ⊗[R] ↥(I ^ n)) →ₗ[A] A :=
    (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap ∘ₗ
      TensorProduct.AlgebraTensorModule.lTensor A A (I ^ n).subtype
  have hφ (a : A) (x : ↥(I ^ n)) : φ (a ⊗ₜ x) = (x : R) • a := by simp [φ]
  have hinj : Function.Injective φ := by
    refine (TensorProduct.AlgebraTensorModule.rid R A A).injective.comp ?_
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := A) (I ^ n).subtype
      (Submodule.injective_subtype _)
  have hrange : LinearMap.range φ = (I.map (algebraMap R A)) ^ n := by
    rw [← Ideal.map_pow]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | tmul a x =>
        rw [hφ, Algebra.smul_def]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ x.2)
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨1 ⊗ₜ ⟨x, hx⟩, by rw [hφ, Algebra.smul_def, mul_one]⟩
  exact ⟨(LinearEquiv.ofInjective φ hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩

/-- For a flat homomorphism `R → A` of a local ring `R`, `A` is normally flat along `𝔪_R A`. -/
theorem isNormallyFlat_map_maximalIdeal :
    IsNormallyFlat A ((maximalIdeal R).map (algebraMap R A)) := by
  intro n
  set K := (maximalIdeal R).map (algebraMap R A) with hK
  obtain ⟨e⟩ := nonempty_linearEquiv_pow_map (A := A) (maximalIdeal R) n
  let k := R ⧸ maximalIdeal R
  let : Field k := Ideal.Quotient.field _
  let : Algebra k (A ⧸ K) :=
    (Ideal.Quotient.lift (maximalIdeal R) ((Ideal.Quotient.mk K).comp (algebraMap R A))
      fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)).toAlgebra
  have : IsScalarTower R k (A ⧸ K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- `(A/K) ⊗_k (k ⊗_R 𝔪ⁿ)` is flat over `A/K`
  have hflat : Module.Flat (A ⧸ K) ((A ⧸ K) ⊗[k] (k ⊗[R] ↥(maximalIdeal R ^ n))) := inferInstance
  let e1 : (A ⧸ K) ⊗[k] (k ⊗[R] ↥(maximalIdeal R ^ n)) ≃ₗ[A ⧸ K]
      (A ⧸ K) ⊗[R] ↥(maximalIdeal R ^ n) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R k (A ⧸ K) (A ⧸ K) _
  let e2 : (A ⧸ K) ⊗[A] (A ⊗[R] ↥(maximalIdeal R ^ n)) ≃ₗ[A ⧸ K]
      (A ⧸ K) ⊗[R] ↥(maximalIdeal R ^ n) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R A (A ⧸ K) (A ⧸ K) _
  let e3 : (A ⧸ K) ⊗[A] (A ⊗[R] ↥(maximalIdeal R ^ n)) ≃ₗ[A] (A ⧸ K) ⊗[A] ↥(K ^ n) :=
    LinearEquiv.lTensor (A ⧸ K) e
  let e4 : (A ⧸ K) ⊗[A] ↥(K ^ n) ≃ₗ[A] ↥(K ^ n) ⧸ K • (⊤ : Submodule A ↥(K ^ n)) :=
    TensorProduct.quotTensorEquivQuotSMul _ K
  have hs : Function.Surjective (algebraMap A (A ⧸ K)) := Ideal.Quotient.mk_surjective
  exact Module.Flat.of_linearEquiv
    ((LinearEquiv.extendScalarsOfSurjective hs (e3.trans e4)).symm.trans (e2.trans e1.symm))

end NormallyFlat

/-- **XII.4.8, pure case**: let `f : X → Y` be a flat morphism with `X` locally noetherian, `x ∈ X`
and `y = f(x)`. If the local ring `𝒪_{X_y,x}` of the fibre is pure and has depth `≥ 2`, then
`𝒪_{X,x}` is pure.

Compared with SGA: SGA assumes `Y` locally noetherian and depth `≥ 3`. The local ring of the fibre
is written `𝒪_{X,x}/𝔪_y 𝒪_{X,x}`. The parafactorial case is not proved. -/
theorem isPure_stalk_of_flat {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f : X ⟶ Y) [Flat f] (x : X)
    [Nontrivial (X.presheaf.stalk x ⧸
      (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)]
    (hdepth : 2 ≤ Module.depth
      (X.presheaf.stalk x ⧸ (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)
      (maximalIdeal (X.presheaf.stalk x ⧸
        (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom))
      (X.presheaf.stalk x ⧸ (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom))
    (hpure : IsPure
      (X.presheaf.stalk x ⧸ (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)) :
    IsPure (X.presheaf.stalk x) := by
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  exact isPure_of_isNormallyFlat (X.presheaf.stalk x)
    ((maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)
    (isNormallyFlat_map_maximalIdeal (R := Y.presheaf.stalk (f x))) hdepth hpure

end SGA.SGA2.ExposeXII
