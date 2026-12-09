/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# SGA 3, Exposé VIII, 7.1: the closure of a closed subscheme of the generic fibre, for affine schemes

Let `R` be a Dedekind domain (SGA: a discrete valuation ring), `A` an `R`-algebra, and `B` the algebra of its generic fibre (the localization at the nonzero elements of `R`).
Let `J` be an ideal of `B`, and `I` its inverse image in `A`.

* `flat_quotient_comap`: `A / I` is flat over `R`.
* `map_comap_eq`: the generic fibre of `A / I` is `B / J`.
* `le_comap_iff`: `I` is the largest ideal with a generic fibre that contains `J`: the closed subscheme of `I` is the smallest one.
* `eq_comap_of_flat`: an ideal `I'` such that `A / I'` is flat, with generic fibre `J`, is equal to `I`.
* `isHopfIdeal_comap`: if `J` is a subgroup of the generic fibre, then `I` is a subgroup.
* `productIdeal_eq_comap`: the product of two flat closed subschemes is flat, so it is the closure
  of its generic fibre: the closure commutes with products.
-/

open TensorProduct nonZeroDivisors

namespace SGA.SGA3.ExposeVIII

section Closure

variable {R A B : Type*} [CommRing R] [IsDedekindDomain R] [CommRing A] [Algebra R A] [CommRing B] [Algebra A B]
  [IsLocalization (Algebra.algebraMapSubmonoid A R⁰) B]

/-- Over a Dedekind domain, a module without torsion is flat. -/
lemma flat_of_forall_smul {M : Type*} [AddCommGroup M] [Module R M] (h : ∀ (r : R) (x : M), r ≠ 0 → r • x = 0 → x = 0) : Module.Flat R M := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  rintro x ⟨⟨r, hr⟩, hx⟩
  exact h r x (nonZeroDivisors.ne_zero hr) hx

/-- A flat module over a Dedekind domain has no torsion. -/
lemma eq_zero_of_smul {M : Type*} [AddCommGroup M] [Module R M] [Module.Flat R M] {r : R} {x : M} (hr : r ≠ 0) (hx : r • x = 0) : x = 0 := by
  have h := (IsDedekindDomain.flat_iff_torsion_eq_bot (R := R) (M := M)).mp inferInstance
  have h1 : x ∈ Submodule.torsion R M := ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, hx⟩
  rw [h] at h1
  exact (Submodule.mem_bot R).mp h1

variable (J : Ideal B)

omit [IsDedekindDomain R] in
/-- Nonzero elements of `R` can be cancelled in the closure. -/
lemma mem_comap_of_smul [IsDomain R] {r : R} (hr : r ≠ 0) {a : A} (h : r • a ∈ J.comap (algebraMap A B)) : a ∈ J.comap (algebraMap A B) := by
  have hu : IsUnit (algebraMap A B (algebraMap R A r)) :=
    IsLocalization.map_units (M := Algebra.algebraMapSubmonoid A R⁰) B ⟨algebraMap R A r, ⟨r, mem_nonZeroDivisors_of_ne_zero hr, rfl⟩⟩
  rw [Ideal.mem_comap, Algebra.smul_def, map_mul] at h
  exact (Ideal.unit_mul_mem_iff_mem J hu).mp h

/-- VIII 7.1, for affine schemes: the closure is flat. -/
theorem flat_quotient_comap : Module.Flat R (A ⧸ J.comap (algebraMap A B)) := by
  refine flat_of_forall_smul fun r x hr hx ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : r • a ∈ J.comap (algebraMap A B) := Ideal.Quotient.eq_zero_iff_mem.mp hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_comap_of_smul (R := R) J hr h1)

variable (R) in
include R in
omit [IsDedekindDomain R] in
/-- VIII 7.1, for affine schemes: the generic fibre of the closure is the given closed subscheme. -/
theorem map_comap_eq : (J.comap (algebraMap A B)).map (algebraMap A B) = J :=
  IsLocalization.map_under (Algebra.algebraMapSubmonoid A R⁰) B J

omit [IsDedekindDomain R] [IsLocalization (Algebra.algebraMapSubmonoid A R⁰) B] [Algebra R A] in
/-- VIII 7.1, for affine schemes: the closure is the smallest closed subscheme that contains the given closed subscheme of the generic fibre. -/
theorem le_comap_iff {I' : Ideal A} : I' ≤ J.comap (algebraMap A B) ↔ I'.map (algebraMap A B) ≤ J := Ideal.map_le_iff_le_comap.symm

/-- VIII 7.1, for affine schemes: the closure is the only flat closed subscheme with the given generic fibre. -/
theorem eq_comap_of_flat {I' : Ideal A} [Module.Flat R (A ⧸ I')] (h : I'.map (algebraMap A B) = J) : I' = J.comap (algebraMap A B) := by
  refine le_antisymm ((le_comap_iff J).mpr h.le) fun a ha ↦ ?_
  rw [Ideal.mem_comap, ← h, IsLocalization.mem_map_algebraMap_iff (Algebra.algebraMapSubmonoid A R⁰)] at ha
  obtain ⟨⟨⟨b, hb⟩, ⟨_, ⟨r, hr, rfl⟩⟩⟩, hab⟩ := ha
  rw [← map_mul] at hab
  obtain ⟨⟨_, ⟨s, hs, rfl⟩⟩, hc⟩ := (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid A R⁰) B).mp hab
  have h1 : (s * r) • a ∈ I' := by
    rw [Algebra.smul_def, map_mul, mul_assoc, mul_comm (algebraMap R A r)]
    have hc' : algebraMap R A s * (a * algebraMap R A r) = algebraMap R A s * b := hc
    rw [hc']
    exact I'.mul_mem_left _ hb
  have h2 : (s * r) • (Ideal.Quotient.mk I' a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_smul (mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero hr)) h2)

end Closure

section Groups

variable {R A B : Type*} [CommRing R] [IsDedekindDomain R] [CommRing A] [HopfAlgebra R A] [CommRing B] [Algebra A B]
  [IsLocalization (Algebra.algebraMapSubmonoid A R⁰) B] (J : Ideal B)

/-- VIII 7.1, last assertion, for affine groups: let `J` define a subgroup of the generic fibre. Then the closure is a subgroup. "Subgroup of the generic fibre" is stated in this way: for `a` in the
closure `I`, the element `Δ(a)` of `A / I ⊗ A / I`, the element `ε(a)` of `R` and the element `S(a)` of `A / I` become zero after multiplication by a nonzero element of `R`. (They are
zero in the generic fibre.) -/
theorem isHopfIdeal_comap
    (hΔ : ∀ a ∈ J.comap (algebraMap A B), ∃ r : R, r ≠ 0 ∧ r • TensorProduct.map ((J.comap (algebraMap A B)).restrictScalars R).mkQ
      ((J.comap (algebraMap A B)).restrictScalars R).mkQ (Coalgebra.comul (R := R) a) = 0)
    (hε : ∀ a ∈ J.comap (algebraMap A B), ∃ r : R, r ≠ 0 ∧ r * Coalgebra.counit (R := R) a = 0)
    (hS : ∀ a ∈ J.comap (algebraMap A B), ∃ r : R, r ≠ 0 ∧ r • HopfAlgebraStruct.antipode R a ∈ J.comap (algebraMap A B)) :
    (J.comap (algebraMap A B)).IsHopfIdeal R := by
  have hflat : Module.Flat R (A ⧸ (J.comap (algebraMap A B)).restrictScalars R) := flat_quotient_comap (R := R) J
  refine { counit_eq_zero := fun a ha ↦ ?_, map_mkQ_comul_eq_zero := fun a ha ↦ ?_, antipode_mem := fun a ha ↦ ?_ }
  · obtain ⟨r, hr, h⟩ := hε a ha
    exact (mul_eq_zero.mp h).resolve_left hr
  · obtain ⟨r, hr, h⟩ := hΔ a ha
    exact eq_zero_of_smul hr h
  · obtain ⟨r, hr, h⟩ := hS a ha
    exact mem_comap_of_smul (R := R) J hr h

end Groups

section Products

variable {R A₁ A₂ B : Type*} [CommRing R] [IsDedekindDomain R] [CommRing A₁] [CommRing A₂]
  [Algebra R A₁] [Algebra R A₂] [CommRing B] [Algebra (A₁ ⊗[R] A₂) B]
  [IsLocalization (Algebra.algebraMapSubmonoid (A₁ ⊗[R] A₂) R⁰) B]

/-- The ideal of the product of two closed subschemes: `I₁ ⊗ A₂ + A₁ ⊗ I₂`. -/
abbrev productIdeal (I₁ : Ideal A₁) (I₂ : Ideal A₂) : Ideal (A₁ ⊗[R] A₂) :=
  I₁.map (Algebra.TensorProduct.includeLeft : A₁ →ₐ[R] A₁ ⊗[R] A₂) ⊔
    I₂.map (Algebra.TensorProduct.includeRight : A₂ →ₐ[R] A₁ ⊗[R] A₂)

/-- The product of two closed subschemes is the tensor product of their algebras. -/
noncomputable def quotientProductIdealEquiv (I₁ : Ideal A₁) (I₂ : Ideal A₂) :
    ((A₁ ⊗[R] A₂) ⧸ productIdeal I₁ I₂) ≃ₐ[R] (A₁ ⧸ I₁) ⊗[R] (A₂ ⧸ I₂) := by
  let φ := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I₁) (Ideal.Quotient.mkₐ R I₂)
  have hφ : Function.Surjective φ := Algebra.TensorProduct.map_surjective _ _
    (Ideal.Quotient.mkₐ_surjective R I₁) (Ideal.Quotient.mkₐ_surjective R I₂)
  have hk : RingHom.ker φ = productIdeal I₁ I₂ := by
    rw [Algebra.TensorProduct.map_ker _ _ (Ideal.Quotient.mkₐ_surjective R I₁)
      (Ideal.Quotient.mkₐ_surjective R I₂)]
    have h1 : RingHom.ker (Ideal.Quotient.mkₐ R I₁) = I₁ := Ideal.Quotient.mkₐ_ker R I₁
    have h2 : RingHom.ker (Ideal.Quotient.mkₐ R I₂) = I₂ := Ideal.Quotient.mkₐ_ker R I₂
    rw [h1, h2]
  exact (Ideal.quotientEquivAlgOfEq R hk.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hφ)

/-- VIII 7.1, formation of the closure commutes with products, for affine schemes: if the closed
subschemes `I₁` of `A₁` and `I₂` of `A₂` are flat over `R` (for example closures,
`flat_quotient_comap`), their product is flat, hence is the closure of its generic fibre. -/
theorem productIdeal_eq_comap (I₁ : Ideal A₁) (I₂ : Ideal A₂) [Module.Flat R (A₁ ⧸ I₁)]
    [Module.Flat R (A₂ ⧸ I₂)] :
    productIdeal I₁ I₂ =
      ((productIdeal I₁ I₂).map (algebraMap (A₁ ⊗[R] A₂) B)).comap
        (algebraMap (A₁ ⊗[R] A₂) B) := by
  have : Module.Flat R ((A₁ ⊗[R] A₂) ⧸ productIdeal I₁ I₂) :=
    Module.Flat.of_linearEquiv (quotientProductIdealEquiv I₁ I₂).toLinearEquiv
  exact eq_comap_of_flat (R := R) _ rfl

end Products

end SGA.SGA3.ExposeVIII
