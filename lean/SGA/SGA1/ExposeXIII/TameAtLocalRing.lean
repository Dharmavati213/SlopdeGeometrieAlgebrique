/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameRamificationIndEtale
import SGA.SGA1.ExposeXIII.TameRamificationSeparable

/-!
# SGA 1, Exposé XIII, 2.0: tameness of an étale algebra at a local ring

Let `W` be an étale `B`-algebra and `g : B → R` a map to a local domain with fraction field `K`.
`IsTameAtLocalRing W g` says that the étale `K`-algebra `K ⊗_B W` is tamely ramified over `R`
(XIII 2.0). This file restates how tameness moves along a local homomorphism `f : R → R'`:

* `IsTameAtLocalRing.comp`: it passes from `R` to `R'`, for discrete valuation rings (XIII 2.0.2);
* `IsTameAtLocalRing.of_comp_of_formallySmooth`: it passes from `R'` to `R` if a uniformizer stays a
  uniformizer and the residue extension is separable (XIII 2.0.2, converse);
* `IsTameAtLocalRing.of_comp_of_radicial`: it passes from `R'` to `R` if every element of `R'` has a
  `pⁿ`-th power in `R`.
-/

universe u

open IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

variable {B : Type u} [CommRing B] (W : Type u) [CommRing W] [Algebra B W]

/-- XIII 2.0: the étale algebra `Frac R ⊗_B W` is tamely ramified over the local domain `R`. -/
def IsTameAtLocalRing {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] (g : B →+* R) : Prop :=
  letI : Algebra B (FractionRing R) := ((algebraMap R (FractionRing R)).comp g).toAlgebra
  IsTameAlgebra R (K := FractionRing R) (FractionRing R ⊗[B] W)

section

variable {R R' : Type u} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (f : R →+* R')
  (hf : Function.Injective f)

/-- The map of fraction fields. -/
noncomputable def fractionRingMap : FractionRing R →+* FractionRing R' :=
  IsFractionRing.lift (g := (algebraMap R' (FractionRing R')).comp f)
    ((IsFractionRing.injective R' (FractionRing R')).comp hf)

lemma fractionRingMap_algebraMap (x : R) : fractionRingMap f hf (algebraMap R _ x) =
    algebraMap R' (FractionRing R') (f x) :=
  IsFractionRing.lift_algebraMap (g := (algebraMap R' (FractionRing R')).comp f)
    ((IsFractionRing.injective R' (FractionRing R')).comp hf) x

end

section Transfer

variable [Algebra.Etale B W] {R R' : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
  [CommRing R'] [IsDomain R'] [IsLocalRing R'] {g : B →+* R} {f : R →+* R'} [IsLocalHom f]

set_option linter.overlappingInstances false in
/-- XIII 2.0.2: tameness passes from `R` to `R'`. -/
theorem IsTameAtLocalRing.comp [IsDiscreteValuationRing R] [IsDiscreteValuationRing R']
    (hf : Function.Injective f) (h : IsTameAtLocalRing W g) : IsTameAtLocalRing W (f.comp g) := by
  let K := FractionRing R
  let K' := FractionRing R'
  let _ : Algebra R R' := f.toAlgebra
  have : IsLocalHom (algebraMap R R') := ‹IsLocalHom f›
  let _ : Algebra K K' := (fractionRingMap f hf).toAlgebra
  have hst : IsScalarTower R R' K' := inferInstance
  have : IsScalarTower R K K' := .of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply R R' K' x).trans (fractionRingMap_algebraMap f hf x).symm
  let _ : Algebra B K := ((algebraMap R K).comp g).toAlgebra
  let _ : Algebra B K' := ((algebraMap R' K').comp (f.comp g)).toAlgebra
  have : IsScalarTower B K K' :=
    .of_algebraMap_eq fun x ↦ (fractionRingMap_algebraMap f hf (g x)).symm
  have h₁ : IsTameAlgebra R' (K := K') (K' ⊗[K] (K ⊗[B] W)) :=
    IsTameAlgebra.baseChange (R' := R') (K' := K') h
  exact IsTameAlgebra.of_surjective (R := R')
    (Algebra.TensorProduct.cancelBaseChange B K K' K' W).toAlgHom
    (Algebra.TensorProduct.cancelBaseChange B K K' K' W).surjective h₁

set_option linter.overlappingInstances false in
/-- XIII 2.0.2, converse direction: tameness passes from `R'` to `R` if the maximal ideal of `R`
generates that of `R'` and the residue extension is separable. -/
theorem IsTameAtLocalRing.of_comp_of_formallySmooth [IsDiscreteValuationRing R]
    [IsDiscreteValuationRing R'] (hf : Function.Injective f)
    (hm : (maximalIdeal R).map f = maximalIdeal R')
    (hs : (ResidueField.map f).FormallySmooth)
    (h : IsTameAtLocalRing W (f.comp g)) : IsTameAtLocalRing W g := by
  let K := FractionRing R
  let K' := FractionRing R'
  let _ : Algebra R R' := f.toAlgebra
  have : IsLocalHom (algebraMap R R') := ‹IsLocalHom f›
  let _ : Algebra K K' := (fractionRingMap f hf).toAlgebra
  have hst : IsScalarTower R R' K' := inferInstance
  have : IsScalarTower R K K' := .of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply R R' K' x).trans (fractionRingMap_algebraMap f hf x).symm
  let _ : Algebra B K := ((algebraMap R K).comp g).toAlgebra
  let _ : Algebra B K' := ((algebraMap R' K').comp (f.comp g)).toAlgebra
  have : IsScalarTower B K K' :=
    .of_algebraMap_eq fun x ↦ (fractionRingMap_algebraMap f hf (g x)).symm
  have hs' : Algebra.FormallySmooth (ResidueField R) (ResidueField R') := by
    have h₁ : algebraMap (ResidueField R) (ResidueField R') = ResidueField.map f := by
      refine RingHom.ext fun x ↦ ?_
      obtain ⟨x, rfl⟩ := residue_surjective x
      rfl
    rwa [← RingHom.formallySmooth_algebraMap, h₁]
  have h₁ : IsTameAlgebra R' (K := K') (K' ⊗[K] (K ⊗[B] W)) :=
    IsTameAlgebra.of_surjective (R := R')
      (Algebra.TensorProduct.cancelBaseChange B K K' K' W).symm.toAlgHom
      (Algebra.TensorProduct.cancelBaseChange B K K' K' W).symm.surjective h
  exact IsTameAlgebra.of_baseChange_of_formallySmooth (R' := R') (K' := K') hm h₁

/-- XIII 2.0: tameness descends along a radicial extension: every element of `R'` has a `pⁿ`-th power
in `R`. -/
theorem IsTameAtLocalRing.of_comp_of_radicial (hf : Function.Injective f) (r : ℕ) [ExpChar R r]
    (hrad : ∀ x, ∃ n : ℕ, x ^ r ^ n ∈ f.range) (h : IsTameAtLocalRing W (f.comp g)) :
    IsTameAtLocalRing W g := by
  let K := FractionRing R
  let K' := FractionRing R'
  let _ : Algebra R R' := f.toAlgebra
  have : IsLocalHom (algebraMap R R') := ‹IsLocalHom f›
  let _ : Algebra K K' := (fractionRingMap f hf).toAlgebra
  have hst : IsScalarTower R R' K' := inferInstance
  have : IsScalarTower R K K' := .of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply R R' K' x).trans (fractionRingMap_algebraMap f hf x).symm
  let _ : Algebra B K := ((algebraMap R K).comp g).toAlgebra
  let _ : Algebra B K' := ((algebraMap R' K').comp (f.comp g)).toAlgebra
  have : IsScalarTower B K K' :=
    .of_algebraMap_eq fun x ↦ (fractionRingMap_algebraMap f hf (g x)).symm
  have : ExpChar K r := expChar_of_injective_algebraMap (IsFractionRing.injective R K) r
  have hint : Algebra.IsIntegral R R' := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨n, c, hc⟩ := hrad x
    refine IsIntegral.of_pow (pow_pos (expChar_pos R r) n) ?_
    rw [← hc]
    exact isIntegral_algebraMap (R := R) (A := R')
  have hins : IsPurelyInseparable K K' := by
    rw [isPurelyInseparable_iff_pow_mem K r]
    intro x
    obtain ⟨d₁, d₂, hd₂, rfl⟩ := IsFractionRing.div_surjective (A := R') x
    obtain ⟨n₁, c₁, hc₁⟩ := hrad d₁
    obtain ⟨n₂, c₂, hc₂⟩ := hrad d₂
    have h₁ : d₁ ^ r ^ (n₁ + n₂) = algebraMap R R' (c₁ ^ r ^ n₂) := by
      rw [map_pow]
      change _ = f c₁ ^ _
      rw [hc₁, ← pow_mul, ← pow_add]
    have h₂ : d₂ ^ r ^ (n₁ + n₂) = algebraMap R R' (c₂ ^ r ^ n₁) := by
      rw [map_pow]
      change _ = f c₂ ^ _
      rw [hc₂, ← pow_mul, ← pow_add, add_comm]
    refine ⟨n₁ + n₂, algebraMap R K (c₁ ^ r ^ n₂) / algebraMap R K (c₂ ^ r ^ n₁), ?_⟩
    rw [map_div₀, div_pow, ← map_pow, ← map_pow, h₁, h₂, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply R R' K',
      ← IsScalarTower.algebraMap_apply]
  exact IsTameAlgebra.of_algEquiv_tensorProduct_of_isPurelyInseparable (R' := R') (K' := K')
    (Algebra.TensorProduct.cancelBaseChange B K K' K' W).symm h

end Transfer

end SGA.SGA1.ExposeXIII
