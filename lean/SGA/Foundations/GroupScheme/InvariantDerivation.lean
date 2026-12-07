/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Derivation.Lie

/-!
# Derivations at the unit and right invariant derivations of a bialgebra

Let `A` be a commutative bialgebra over `R`, with counit `ε` and comultiplication `Δ`. (If `A` is
the ring of functions of an affine group, `ε` is the value at `1` and `Δ` is the group law.)

* `pointDerivations R A B`: the linear maps `D : A → B` with `D(ab) = ε(a) D(b) + ε(b) D(a)`, for an
  `R`-algebra `B`. These are the derivations at the unit with values in `B`.
* `rightInvariantDerivations R A`: the derivations `E` of `A` with `Δ ∘ E = (E ⊗ 1) ∘ Δ`. They form
  a Lie subalgebra of the derivations of `A`. For functions on a group, they are the derivations
  that commute with right translations.
* `pointDerivationEquiv R A`: a derivation `D` at the unit with values in `R` defines the right
  invariant derivation `d_D = (D ⊗ 1) ∘ Δ`, and this is a bijection; the inverse is `E ↦ ε ∘ E`.
* `pointDerivationEquiv_comp`: `d_D ∘ d_E = d_{E * D}`, where `E * D` is the convolution product. So
  `D ↦ -d_D` sends `D * E - E * D` to the bracket of derivations
  (`neg_pointDerivationEquiv_convolution`).

## References

* SGA 3, Exposé II, 4.11.
-/

universe u v w

open Coalgebra TensorProduct WithConv

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Bialgebra R A]

section PointDerivations

variable (B : Type w) [CommRing B] [Algebra R B]

/-- The derivations at the unit of the bialgebra `A` with values in `B`: the linear maps `D : A → B`
with `D(ab) = ε(a) D(b) + ε(b) D(a)`. -/
def pointDerivations : Submodule B (A →ₗ[R] B) where
  carrier := {D | ∀ a b, D (a * b) = algebraMap R B (counit a) * D b +
    algebraMap R B (counit b) * D a}
  add_mem' {D E} hD hE a b := by
    simp only [LinearMap.add_apply, hD a b, hE a b]
    ring
  zero_mem' a b := by simp
  smul_mem' c D hD a b := by
    simp only [LinearMap.smul_apply, hD a b, smul_eq_mul]
    ring

variable {R A B}

lemma mem_pointDerivations {D : A →ₗ[R] B} : D ∈ pointDerivations R A B ↔
    ∀ a b, D (a * b) = algebraMap R B (counit a) * D b + algebraMap R B (counit b) * D a := Iff.rfl

end PointDerivations

section Invariant

/-- The right invariant derivations of `A`: those with `Δ ∘ E = (E ⊗ 1) ∘ Δ`. -/
def rightInvariantDerivations : LieSubalgebra R (Derivation R A A) where
  carrier := {E | comul ∘ₗ (E : A →ₗ[R] A) = (E : A →ₗ[R] A).rTensor A ∘ₗ comul}
  add_mem' {E F} hE hF := by
    simp only [Set.mem_ofPred_eq, Derivation.coe_add_linearMap, LinearMap.comp_add,
      LinearMap.rTensor_add, LinearMap.add_comp] at hE hF ⊢
    rw [hE, hF]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Derivation.coe_zero_linearMap, LinearMap.comp_zero,
      LinearMap.rTensor_zero, LinearMap.zero_comp]
  smul_mem' c E hE := by
    simp only [Set.mem_ofPred_eq, Derivation.coe_smul_linearMap, LinearMap.comp_smul,
      LinearMap.rTensor_smul, LinearMap.smul_comp] at hE ⊢
    rw [hE]
  lie_mem' {E F} hE hF := by
    have e : ((⁅E, F⁆ : Derivation R A A) : A →ₗ[R] A) =
        (E : A →ₗ[R] A) ∘ₗ (F : A →ₗ[R] A) - (F : A →ₗ[R] A) ∘ₗ (E : A →ₗ[R] A) := by
      ext a
      exact Derivation.commutator_apply ..
    simp only [Set.mem_ofPred_eq] at hE hF ⊢
    rw [e, LinearMap.comp_sub, LinearMap.rTensor_sub, LinearMap.sub_comp, LinearMap.rTensor_comp,
      LinearMap.rTensor_comp, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hE, hF,
      LinearMap.comp_assoc, LinearMap.comp_assoc, hE, hF, LinearMap.comp_assoc,
      LinearMap.comp_assoc]

variable {R A}

lemma mem_rightInvariantDerivations {E : Derivation R A A} :
    E ∈ rightInvariantDerivations R A ↔
      comul ∘ₗ (E : A →ₗ[R] A) = (E : A →ₗ[R] A).rTensor A ∘ₗ comul := Iff.rfl

/-- The linear map `d_D = (D ⊗ 1) ∘ Δ : A → A` defined by a linear map `D : A → R`. -/
noncomputable def convolveLeft (D : A →ₗ[R] R) : A →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ D.rTensor A ∘ₗ comul

lemma convolveLeft_apply (D : A →ₗ[R] R) {a : A} {ι : Type*} (r : Repr R a ι) :
    convolveLeft D a = ∑ i ∈ r.index, D (r.left i) • r.right i := by
  simp only [convolveLeft, LinearMap.comp_apply, ← r.eq, map_sum, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul]

/-- `d_D` is the sum over `Δ(a)` of `D(a₁) a₂`; composing with a linear map. -/
lemma map_convolveLeft (D E : A →ₗ[R] R) :
    E ∘ₗ convolveLeft D = (toConv D * toConv E).ofConv := by
  ext a
  let r := Coalgebra.Repr.arbitrary R a
  have h := r.convMul_apply (toConv D) (toConv E)
  rw [LinearMap.comp_apply, convolveLeft_apply D r, map_sum]
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

lemma comul_convolveLeft (D : A →ₗ[R] R) :
    comul ∘ₗ convolveLeft D = (convolveLeft D).rTensor A ∘ₗ comul := by
  ext a
  have hc := Coalgebra.coassoc_apply (R := R) a
  have key (x : A ⊗[R] A) : comul (R := R) ((TensorProduct.lid R A) (D.rTensor A x)) =
      (TensorProduct.lid R (A ⊗[R] A)) (D.rTensor (A ⊗[R] A)
        ((comul (R := R)).lTensor A x)) := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  have key' (x : A ⊗[R] A) : (convolveLeft D).rTensor A x =
      (TensorProduct.lid R (A ⊗[R] A)) (D.rTensor (A ⊗[R] A)
        (TensorProduct.assoc R A A A ((comul (R := R)).rTensor A x))) := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      let r := Coalgebra.Repr.arbitrary R x
      rw [LinearMap.rTensor_tmul, convolveLeft_apply D r, LinearMap.rTensor_tmul, ← r.eq,
        TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [TensorProduct.smul_tmul']
  change comul ((TensorProduct.lid R A) (D.rTensor A (comul a))) =
    (convolveLeft D).rTensor A (comul a)
  rw [key, key', hc]

lemma convolveLeft_mul {D : A →ₗ[R] R} (hD : D ∈ pointDerivations R A R) (a b : A) :
    convolveLeft D (a * b) = a * convolveLeft D b + b * convolveLeft D a := by
  have key (x y : A ⊗[R] A) : (TensorProduct.lid R A) (D.rTensor A (x * y)) =
      (TensorProduct.lid R A) ((counit (R := R)).rTensor A x) *
        (TensorProduct.lid R A) (D.rTensor A y) +
      (TensorProduct.lid R A) ((counit (R := R)).rTensor A y) *
        (TensorProduct.lid R A) (D.rTensor A x) := by
    induction x with
    | zero => simp
    | add x x' hx hx' =>
      simp only [add_mul, map_add, hx, hx', mul_add]
      ring
    | tmul x x' =>
      induction y with
      | zero => simp
      | add y y' hy hy' =>
        simp only [add_mul, map_add, hy, hy', mul_add]
        ring
      | tmul y y' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, hD x y, Algebra.algebraMap_self, RingHom.id_apply, add_smul,
          smul_mul_smul_comm]
        rw [mul_comm x' y']
  have hε (a : A) : (TensorProduct.lid R A) ((counit (R := R)).rTensor A (comul a)) = a := by
    rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  change (TensorProduct.lid R A) (D.rTensor A (comul (a * b))) = _
  rw [Bialgebra.comul_mul, key, hε, hε]
  rfl

/-- The right invariant derivation `d_D` defined by a derivation `D` at the unit. -/
noncomputable def invariantDerivation (D : pointDerivations R A R) : Derivation R A A :=
  Derivation.mk' (convolveLeft D.1) fun a b ↦ by
    rw [convolveLeft_mul D.2, smul_eq_mul, smul_eq_mul]

lemma invariantDerivation_coe (D : pointDerivations R A R) :
    (invariantDerivation D : A →ₗ[R] A) = convolveLeft D.1 := rfl

lemma counit_comp_convolveLeft (D : A →ₗ[R] R) : counit ∘ₗ convolveLeft D = D := by
  rw [map_convolveLeft]
  have : toConv D * toConv (counit : A →ₗ[R] R) = toConv D := by
    have h : toConv (counit : A →ₗ[R] R) = 1 := by
      rw [LinearMap.convOne_def]
      rfl
    rw [h, mul_one]
  rw [this]

/-- Derivations at the unit with values in `R` are the same as right invariant derivations of `A`
(SGA 3 II 4.11): `D` corresponds to `d_D = (D ⊗ 1) ∘ Δ`, and `E` to `ε ∘ E`. -/
noncomputable def pointDerivationEquiv :
    pointDerivations R A R ≃ₗ[R] rightInvariantDerivations R A where
  toFun D := ⟨invariantDerivation D, comul_convolveLeft D.1⟩
  map_add' D E := Subtype.ext (Derivation.ext fun a ↦ by
    change convolveLeft (D.1 + E.1) a = convolveLeft D.1 a + convolveLeft E.1 a
    simp [convolveLeft, LinearMap.rTensor_add])
  map_smul' c D := Subtype.ext (Derivation.ext fun a ↦ by
    change convolveLeft (c • D.1) a = c • convolveLeft D.1 a
    simp [convolveLeft, LinearMap.rTensor_smul])
  invFun E := ⟨counit ∘ₗ (E.1 : A →ₗ[R] A), fun a b ↦ by
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
      map_add, Bialgebra.counit_mul, Algebra.algebraMap_self, RingHom.id_apply]⟩
  left_inv D := Subtype.ext (counit_comp_convolveLeft D.1)
  right_inv E := Subtype.ext (Derivation.ext fun a ↦ by
    have h := congr($(E.2) a)
    change comul (E.1 a) = (E.1 : A →ₗ[R] A).rTensor A (comul a) at h
    change (TensorProduct.lid R A) ((counit ∘ₗ (E.1 : A →ₗ[R] A)).rTensor A (comul a)) = E.1 a
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply, ← h, Coalgebra.rTensor_counit_comul,
      TensorProduct.lid_tmul, one_smul])

lemma coe_pointDerivationEquiv (D : pointDerivations R A R) :
    ((pointDerivationEquiv D).1 : A →ₗ[R] A) = convolveLeft D.1 := rfl

/-- `d_D ∘ d_E = d_{E * D}` for the convolution product. -/
lemma convolveLeft_comp (D E : A →ₗ[R] R) :
    convolveLeft D ∘ₗ convolveLeft E = convolveLeft (toConv E * toConv D).ofConv := by
  rw [← map_convolveLeft]
  conv_lhs => rw [convolveLeft]
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, comul_convolveLeft]
  change _ = (TensorProduct.lid R A).toLinearMap ∘ₗ (D ∘ₗ convolveLeft E).rTensor A ∘ₗ comul
  rw [LinearMap.rTensor_comp, LinearMap.comp_assoc]

/-- If `F = D * E - E * D` in the convolution ring, then `-d_F = [-d_D, -d_E]` (SGA 3 II 4.11). -/
lemma neg_pointDerivationEquiv_convolution {D E F : pointDerivations R A R}
    (h : F.1 = (toConv D.1 * toConv E.1 - toConv E.1 * toConv D.1).ofConv) :
    -pointDerivationEquiv F = ⁅-pointDerivationEquiv D, -pointDerivationEquiv E⁆ := by
  refine Subtype.ext (Derivation.ext fun a ↦ ?_)
  have h₁ := congr($(convolveLeft_comp D.1 E.1) a)
  have h₂ := congr($(convolveLeft_comp E.1 D.1) a)
  change -convolveLeft F.1 a = (⁅(-(pointDerivationEquiv D).1), (-(pointDerivationEquiv E).1)⁆ :
    Derivation R A A) a
  rw [Derivation.commutator_apply]
  change -convolveLeft F.1 a = -convolveLeft D.1 (-convolveLeft E.1 a) -
    -convolveLeft E.1 (-convolveLeft D.1 a)
  rw [map_neg, map_neg, neg_neg, neg_neg]
  refine Eq.trans ?_ (congrArg₂ (· - ·) h₁.symm h₂.symm)
  rw [h, neg_eq_iff_eq_neg, neg_sub]
  have e (x y : WithConv (A →ₗ[R] R)) :
      convolveLeft (x - y).ofConv a = convolveLeft x.ofConv a - convolveLeft y.ofConv a := by
    change convolveLeft (x.ofConv - y.ofConv) a = _
    simp [convolveLeft, LinearMap.rTensor_sub]
  exact e _ _

end Invariant
