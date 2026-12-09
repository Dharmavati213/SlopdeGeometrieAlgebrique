/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.InvariantOperators


/-!
# SGA 3, Exposé VII_A, 2.4 (i) for affine groups: right-invariant differential operators

`InvariantOperators` proves 2.4 (ii), for the operators `(id ⊗ d) ∘ Δ` that commute with the left
translations. Here is 2.4 (i), the same on the other side: for the affine group `G = Spec H`,

* `toOperatorRight d = (d ⊗ id) ∘ Δ`, a right-invariant operator
  (`isRightInvariant_toOperatorRight`), of order `< n` if `d` is (`isDeviation_toOperatorRight`);
* `rightInvariantEquiv`: `d ↦ (d ⊗ id) ∘ Δ` is a bijection of `U(G)` (filtered by the orders) with
  the right-invariant differential operators, with inverse `D ↦ ε ∘ D`;
* `toOperatorRight_conv`: `T'_{d e} = T'_e T'_d`, so the bijection is an anti-isomorphism, as SGA
  (corrected by the editors) says.
-/

open TensorProduct

namespace SGA.SGA3.ExposeVIIA

variable {R : Type*} [CommRing R] {H : Type*} [CommRing H] [Bialgebra R H]

/-- VII_A.2.4 (i): the operator `(d ⊗ id) ∘ Δ` defined by a linear form. -/
noncomputable def toOperatorRight (d : H →ₗ[R] R) : H →ₗ[R] H :=
  (TensorProduct.lid R H).toLinearMap ∘ₗ d.rTensor H ∘ₗ Coalgebra.comul

lemma toOperatorRight_eq_sum (d : H →ₗ[R] R) (a : H) {κ : Type*} (𝓡 : Coalgebra.Repr R a κ) :
    toOperatorRight d a = ∑ i ∈ 𝓡.index, d (𝓡.left i) • 𝓡.right i := by
  rw [toOperatorRight, LinearMap.comp_apply, LinearMap.comp_apply, ← 𝓡.eq, map_sum, map_sum]
  rfl

lemma toOperatorRight_counit : toOperatorRight (Coalgebra.counit : H →ₗ[R] R) = LinearMap.id := by
  refine LinearMap.ext fun a ↦ ?_
  rw [toOperatorRight, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [Coalgebra.rTensor_counit_comul]
  exact (TensorProduct.lid_tmul a (1 : R)).trans (one_smul R a)

/-- `∑ ε(a₂) a₁ = a`. -/
lemma sum_counit_right_smul (a : H) {κ : Type*} (𝓡 : Coalgebra.Repr R a κ) :
    ∑ i ∈ 𝓡.index, Coalgebra.counit (R := R) (𝓡.right i) • 𝓡.left i = a := by
  have h := congrArg (TensorProduct.rid R H) (Coalgebra.lTensor_counit_comul (R := R) a)
  rw [← 𝓡.eq, map_sum, map_sum] at h
  refine Eq.trans ?_ (h.trans ((TensorProduct.rid_tmul a (1 : R)).trans (one_smul R a)))
  rfl

lemma counit_toOperatorRight (d : H →ₗ[R] R) : Coalgebra.counit ∘ₗ toOperatorRight d = d := by
  refine LinearMap.ext fun a ↦ ?_
  let 𝓡 := Coalgebra.Repr.arbitrary R a
  rw [LinearMap.comp_apply, toOperatorRight_eq_sum d a 𝓡, map_sum]
  conv_rhs => rw [← sum_counit_right_smul a 𝓡, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- A linear operator `D` on `H` is right-invariant if `Δ ∘ D = (D ⊗ id) ∘ Δ`, i.e. if it commutes
with the right translations. -/
def IsRightInvariant (D : H →ₗ[R] H) : Prop :=
  Coalgebra.comul ∘ₗ D = D.rTensor H ∘ₗ Coalgebra.comul

lemma isRightInvariant_toOperatorRight (d : H →ₗ[R] R) :
    IsRightInvariant (toOperatorRight d) := by
  refine LinearMap.ext fun a ↦ ?_
  have h := Coalgebra.coassoc_apply (R := R) a
  let Ψ : (H ⊗[R] H) ⊗[R] H →ₗ[R] H ⊗[R] H :=
    ((TensorProduct.lid R H).toLinearMap ∘ₗ d.rTensor H).rTensor H
  have e₁ (t : H ⊗[R] H) : Ψ ((TensorProduct.assoc R H H H).symm
      ((Coalgebra.comul (R := R)).lTensor H t)) =
      Coalgebra.comul (R := R) ((TensorProduct.lid R H) (d.rTensor H t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
      generalize Coalgebra.comul (R := R) y = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => rw [TensorProduct.tmul_add, map_add, map_add, hz, hz', smul_add]
      | tmul z z' =>
        change (d x • z) ⊗ₜ[R] z' = d x • z ⊗ₜ[R] z'
        rw [TensorProduct.smul_tmul']
  have e₂ (t : H ⊗[R] H) :
      Ψ ((Coalgebra.comul (R := R)).rTensor H t) = (toOperatorRight d).rTensor H t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  have h' : (Coalgebra.comul (R := R)).rTensor H (Coalgebra.comul (R := R) a) =
      (TensorProduct.assoc R H H H).symm ((Coalgebra.comul (R := R)).lTensor H
        (Coalgebra.comul (R := R) a)) := by
    rw [← h, LinearEquiv.symm_apply_apply]
  change Coalgebra.comul (R := R) ((TensorProduct.lid R H) (d.rTensor H
    (Coalgebra.comul (R := R) a))) = (toOperatorRight d).rTensor H (Coalgebra.comul (R := R) a)
  rw [← e₁, ← h', e₂]

lemma toOperatorRight_counit_comp {D : H →ₗ[R] H} (hD : IsRightInvariant D) :
    toOperatorRight (Coalgebra.counit ∘ₗ D) = D := by
  refine LinearMap.ext fun a ↦ ?_
  have h := congr((Coalgebra.counit (R := R) (A := H)).rTensor H ($hD a))
  rw [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, LinearMap.comp_apply,
    ← LinearMap.rTensor_comp_apply] at h
  rw [toOperatorRight, LinearMap.comp_apply, LinearMap.comp_apply, ← h]
  exact (TensorProduct.lid_tmul (D a) (1 : R)).trans (one_smul R _)

/-- VII_A.2.4 (i): the right operators multiply in the opposite order, `T'_{d e} = T'_e T'_d`. -/
theorem toOperatorRight_conv (d e : H →ₗ[R] R) :
    toOperatorRight (conv d e) = toOperatorRight e ∘ₗ toOperatorRight d := by
  have hinv : IsRightInvariant (toOperatorRight e ∘ₗ toOperatorRight d) := by
    have hd : Coalgebra.comul ∘ₗ toOperatorRight d =
        (toOperatorRight d).rTensor H ∘ₗ Coalgebra.comul := isRightInvariant_toOperatorRight d
    have he : Coalgebra.comul ∘ₗ toOperatorRight e =
        (toOperatorRight e).rTensor H ∘ₗ Coalgebra.comul := isRightInvariant_toOperatorRight e
    change Coalgebra.comul ∘ₗ toOperatorRight e ∘ₗ toOperatorRight d = _
    rw [← LinearMap.comp_assoc, he, LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc,
      LinearMap.rTensor_comp]
  rw [← toOperatorRight_counit_comp hinv]
  congr 1
  rw [← LinearMap.comp_assoc, counit_toOperatorRight]
  refine LinearMap.ext fun a ↦ ?_
  let 𝓡 := Coalgebra.Repr.arbitrary R a
  rw [conv_eq_sum d e a 𝓡, LinearMap.comp_apply, toOperatorRight_eq_sum d a 𝓡, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

/-- The commutator of a right-invariant operator with a function:
`[T'_d, a] = ∑ a₂ T'_{[d, a₁]}`. -/
lemma ad_toOperatorRight (d : H →ₗ[R] R) (a : H) {κ : Type*} (𝓡 : Coalgebra.Repr R a κ) :
    ad (AlgHom.id R H) (toOperatorRight d) a =
      ∑ i ∈ 𝓡.index, 𝓡.right i • toOperatorRight (ad (eps R H) d (𝓡.left i)) := by
  refine LinearMap.ext fun x ↦ ?_
  let 𝓢 := Coalgebra.Repr.arbitrary R x
  have hax : toOperatorRight d (a * x) = ∑ i ∈ 𝓡.index, ∑ j ∈ 𝓢.index,
      d (𝓡.left i * 𝓢.left j) • (𝓡.right i * 𝓢.right j) := by
    rw [toOperatorRight, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comul_mul, ← 𝓡.eq,
      ← 𝓢.eq, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum]
    rfl
  have hcounit : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := R) (𝓡.left i) • 𝓡.right i = a :=
    Coalgebra.sum_counit_smul 𝓡
  rw [ad_apply, hax, LinearMap.sum_apply, AlgHom.id_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, toOperatorRight_eq_sum _ x 𝓢, ad_apply]
  have e₁ : a * ∑ j ∈ 𝓢.index, d (𝓢.left j) • 𝓢.right j =
      ∑ i ∈ 𝓡.index, 𝓡.right i *
        ∑ j ∈ 𝓢.index, (eps R H (𝓡.left i) * d (𝓢.left j)) • 𝓢.right j := by
    conv_lhs => rw [← hcounit, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, ← mul_smul_comm, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]; rfl
  rw [e₁, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, mul_sub, mul_smul_comm, mul_smul_comm]

/-- VII_A.2.4 (i): the right operator of a deviation of the origin of order `< n` is a differential
operator of order `< n`. -/
theorem isDeviation_toOperatorRight {n : ℕ} {d : H →ₗ[R] R} (hd : IsDeviation (eps R H) n d) :
    IsDeviation (AlgHom.id R H) n (toOperatorRight d) := by
  induction n generalizing d with
  | zero =>
    have hd' : d = 0 := hd
    rw [hd', toOperatorRight, LinearMap.rTensor_zero, LinearMap.zero_comp, LinearMap.comp_zero]
    rfl
  | succ n ih =>
    intro a
    rw [ad_toOperatorRight d a (Coalgebra.Repr.arbitrary R a)]
    exact IsDeviation.sum _ fun i _ ↦ (ih (hd _)).smul _

/-- **VII_A.2.4 (i)** for affine groups: the map `d ↦ (d ⊗ id) ∘ Δ` is a bijection of the deviations
of the origin of order `< n` with the differential operators of order `< n` which commute with the
right translations, with inverse `D ↦ ε ∘ D`. By `toOperatorRight_conv` it reverses products: it is
an anti-isomorphism of `U(G)` with the right-invariant operators. -/
noncomputable def rightInvariantEquiv (n : ℕ) : {d : H →ₗ[R] R // IsDeviation (eps R H) n d} ≃
    {D : H →ₗ[R] H // IsRightInvariant D ∧ IsDeviation (AlgHom.id R H) n D} where
  toFun d := ⟨toOperatorRight d.1, isRightInvariant_toOperatorRight d.1,
    isDeviation_toOperatorRight d.2⟩
  invFun D := ⟨Coalgebra.counit ∘ₗ D.1, isDeviation_counit_comp D.2.2⟩
  left_inv d := Subtype.ext (counit_toOperatorRight d.1)
  right_inv D := Subtype.ext (toOperatorRight_counit_comp D.2.1)

end SGA.SGA3.ExposeVIIA
