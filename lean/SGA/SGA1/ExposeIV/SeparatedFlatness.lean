/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIV.LocalCriterion

/-!
# SGA 1, Exposé IV, the text before 5.6: flatness of separated modules

Let `A` be a noetherian ring, `I` an ideal and `M` an `A`-module. Condition (iv) of IV.5.6 says that
`M ⊗ A/Iⁿ` is flat over `A/Iⁿ` for every `n`. SGA says: if (iv) holds, and if `M ⊗ N` is separated for
the `I`-adic topology for every module `N` of finite type, then `M` is flat. It is enough to ask
this for the ideals `N` of `A` (`flat_of_forall_isHausdorff`).

The proof is the one of `flat_of_forall_flat_quotient_pow`, where the modules `M ⊗ N` are separated by
Krull's theorem.
-/

open Function LinearMap TensorProduct

namespace SGA.SGA1.ExposeIV

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] (I : Ideal A)

/-- IV.5.6, the text before it: let `A` be noetherian, and suppose that `J ⊗ M` is separated for the
`I`-adic topology, for every ideal `J` of `A`. If `M ⊗ A/Iⁿ` is flat over `A/Iⁿ` for every `n`, then
`M` is flat over `A`. -/
theorem flat_of_forall_isHausdorff [IsNoetherianRing A]
    (hsep : ∀ J : Ideal A, IsHausdorff I (J ⊗[A] M))
    (h : ∀ n, Module.Flat (A ⧸ I ^ n) ((A ⧸ I ^ n) ⊗[A] M)) : Module.Flat A M := by
  rw [Module.Flat.iff_rTensor_injective']
  intro J
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine (hsep J).haus x fun k ↦ ?_
  rw [SModEq.zero]
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (J : Submodule A A)
  set n := k + c
  -- `V = J ∩ I^n`, the kernel of `J → A/I^n`
  let g : J →ₗ[A] A ⧸ I ^ n := (I ^ n).mkQ ∘ₗ J.subtype
  let V := LinearMap.ker g
  let gbar : (J ⧸ V) →ₗ[A] A ⧸ I ^ n := V.liftQ g le_rfl
  have hgbar : Injective gbar := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  -- `J/V` and `A/I^n` are `A/I^n`-modules, and `M ⊗ A/I^n` is flat over `A/I^n`
  have htors : Module.IsTorsionBySet A (J ⧸ V) (I ^ n : Ideal A) := by
    rintro y ⟨a, ha⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective V y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    change (I ^ n).mkQ (a • (y : A)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ ha
  let := htors.module
  have := htors.isScalarTower (S := A)
  let gbar' : (J ⧸ V) →ₗ[A ⧸ I ^ n] A ⧸ I ^ n :=
    gbar.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have hinj : Injective ((gbar'.restrictScalars A).rTensor M) :=
    rTensor_injective_of_flat_baseChange (S := A ⧸ I ^ n) gbar' hgbar
  have hx' : V.mkQ.rTensor M x = 0 := by
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    change (g.rTensor M) x = 0
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply, hx, map_zero]
  obtain ⟨z, rfl⟩ := (_root_.rTensor_exact M (LinearMap.exact_subtype_mkQ V)
    (Submodule.mkQ_surjective V) x).1 hx'
  refine rTensor_subtype_mem_smul_top (I ^ k) V ?_ z
  -- Artin–Rees: `J ∩ I^n ⊆ I^k J`
  intro v hv
  have hv' : (v : A) ∈ I ^ n • (⊤ : Submodule A A) ⊓ J := by
    refine ⟨?_, v.2⟩
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    simpa [V, g, Ideal.Quotient.eq_zero_iff_mem] using hv
  rw [hc n (by omega), show n - c = k by omega] at hv'
  have hle : I ^ k • (I ^ c • (⊤ : Submodule A A) ⊓ J) ≤ I ^ k • J :=
    Submodule.smul_mono le_rfl inf_le_right
  have hmap : (I ^ k • (⊤ : Submodule A J)).map J.subtype = I ^ k • J := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  rw [← Submodule.comap_map_eq_of_injective J.injective_subtype (I ^ k • ⊤), hmap]
  exact hle hv'

end SGA.SGA1.ExposeIV
