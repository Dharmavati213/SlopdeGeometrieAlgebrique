/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.InvariantIntegral
import SGA.Foundations.GroupScheme.AffineGroupCohomology

/-!
# The cohomology of an affine group with an invariant integral

Let `A` be a commutative Hopf algebra over `R` with an invariant integral `I : A → R`, and let `M` be an `A`-comodule with
coaction `m ↦ ∑ m₀ ⊗ m₁`. The map `M ⊗ A → M`, `m ⊗ a ↦ ∑ I(S(m₁) a) m₀`, is a morphism of comodules from the cofree comodule
`M ⊗ A`, and a retraction of the coaction. So the cohomology of `Spec A` with values in `M` vanishes in positive degrees.

* `Comodule.integralRetraction`: this map.
* `ComodCat.isZero_cohomology_of_isInvariantIntegral`: the vanishing.

## References

* SGA 3, Exposé I, 5.3.2, 5.3.3; Exposé IX, 3.1.
-/

universe u

open TensorProduct CategoryTheory Limits

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] (I : A →ₗ[R] R)

namespace IsInvariantIntegral

/-- The map `b ⊗ a ↦ I(S(b) a)`. -/
noncomputable def pairing : A ⊗[R] A →ₗ[R] R :=
  I ∘ₗ LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R (A := A)).rTensor A

@[simp]
lemma pairing_tmul (b a : A) : pairing I (b ⊗ₜ a) = I (HopfAlgebra.antipode R b * a) := rfl

/-- The map `b ⊗ a ↦ ∑ I(S(b₂) a) b₁`. -/
noncomputable def leftAvg : A ⊗[R] A →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ (pairing I).lTensor A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
    (Coalgebra.comul (R := R) (A := A)).rTensor A

/-- The map `b ⊗ a ↦ ∑ I(S(b) a₁) a₂`. -/
noncomputable def rightAvg : A ⊗[R] A →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ (pairing I).rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
    (Coalgebra.comul (R := R) (A := A)).lTensor A

section Shear

open Algebra.TensorProduct

/-- The point `includeLeft` of `Spec A` with values in `A ⊗ A`. -/
noncomputable abbrev ptL : WithConv (A →ₐ[R] A ⊗[R] A) := WithConv.toConv includeLeft

/-- The point `includeRight` of `Spec A` with values in `A ⊗ A`. -/
noncomputable abbrev ptR : WithConv (A →ₐ[R] A ⊗[R] A) := WithConv.toConv includeRight

lemma ptL_mul_ptR : (ptL * ptR : WithConv (A →ₐ[R] A ⊗[R] A)).ofConv = Bialgebra.comulAlgHom R A := by
  refine AlgHom.ext fun a ↦ ?_
  refine (AlgHom.convMul_apply ptL ptR a).trans ?_
  have h : Algebra.TensorProduct.lift (includeLeft : A →ₐ[R] A ⊗[R] A) includeRight (fun _ _ ↦ Commute.all _ _) =
      AlgHom.id R _ := by ext <;> simp
  exact congr($h (Coalgebra.comul (R := R) a))

/-- The homomorphism `A ⊗ A → B` defined by two points. -/
noncomputable abbrev ptLift {B : Type u} [CommRing B] [Algebra R B] (x y : WithConv (A →ₐ[R] B)) : A ⊗[R] A →ₐ[R] B :=
  Algebra.TensorProduct.lift x.ofConv y.ofConv fun _ _ ↦ Commute.all _ _

lemma ptLift_comp_L {B : Type u} [CommRing B] [Algebra R B] (x y : WithConv (A →ₐ[R] B)) :
    WithConv.toConv ((ptLift x y).comp includeLeft) = x := by
  refine congrArg WithConv.toConv (AlgHom.ext fun a ↦ ?_)
  simp [ptLift]

lemma ptLift_comp_R {B : Type u} [CommRing B] [Algebra R B] (x y : WithConv (A →ₐ[R] B)) :
    WithConv.toConv ((ptLift x y).comp includeRight) = y := by
  refine congrArg WithConv.toConv (AlgHom.ext fun a ↦ ?_)
  simp [ptLift]

lemma comp_mul {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B'] (φ : B →ₐ[R] B')
    (x y : WithConv (A →ₐ[R] B)) : WithConv.toConv (φ.comp (x * y).ofConv) =
      WithConv.toConv (φ.comp x.ofConv) * WithConv.toConv (φ.comp y.ofConv) :=
  congrArg WithConv.toConv (AlgHom.comp_convMul_distrib φ x y)

attribute [local instance] AffOver.pointsGroup

lemma comp_inv {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B'] (φ : B →ₐ[R] B')
    (x : WithConv (A →ₐ[R] B)) : WithConv.toConv (φ.comp (x⁻¹).ofConv) = (WithConv.toConv (φ.comp x.ofConv))⁻¹ := rfl

/-- The map `(x, y) ↦ (x y, y)`. -/
noncomputable def shear : A ⊗[R] A →ₐ[R] A ⊗[R] A := ptLift (ptL * ptR) ptR

/-- The map `(x, y) ↦ (x y⁻¹, y)`. -/
noncomputable def shearInv : A ⊗[R] A →ₐ[R] A ⊗[R] A := ptLift (ptL * ptR⁻¹) ptR

/-- The map `(x, y) ↦ (x⁻¹, x y)`. -/
noncomputable def twist : A ⊗[R] A →ₐ[R] A ⊗[R] A := ptLift ptL⁻¹ (ptL * ptR)

lemma ptLift_ext {B : Type u} [CommRing B] [Algebra R B] {φ : A ⊗[R] A →ₐ[R] B} {x y : WithConv (A →ₐ[R] B)}
    (hx : WithConv.toConv (φ.comp includeLeft) = x) (hy : WithConv.toConv (φ.comp includeRight) = y) :
    φ = ptLift x y := by
  subst hx hy
  ext <;> simp [ptLift]

lemma comp_ptLift {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B'] (φ : B →ₐ[R] B')
    (x y : WithConv (A →ₐ[R] B)) : φ.comp (ptLift x y) =
      ptLift (WithConv.toConv (φ.comp x.ofConv)) (WithConv.toConv (φ.comp y.ofConv)) := by
  ext <;> simp [ptLift]

lemma ptLift_ptL_ptR : ptLift (ptL : WithConv (A →ₐ[R] A ⊗[R] A)) ptR = AlgHom.id R _ := by
  ext <;> simp [ptLift]

lemma shear_comp_shearInv : (shear (R := R) (A := A)).comp shearInv = AlgHom.id R _ := by
  rw [shearInv, comp_ptLift, ← ptLift_ptL_ptR, comp_mul, comp_inv]
  have h1 : WithConv.toConv ((shear (R := R) (A := A)).comp (ptL).ofConv) = ptL * ptR := ptLift_comp_L _ _
  have h2 : WithConv.toConv ((shear (R := R) (A := A)).comp (ptR).ofConv) = ptR := ptLift_comp_R _ _
  rw [h1, h2, mul_inv_cancel_right]

lemma shearInv_comp_shear : (shearInv (R := R) (A := A)).comp shear = AlgHom.id R _ := by
  rw [shear, comp_ptLift, ← ptLift_ptL_ptR, comp_mul]
  have h1 : WithConv.toConv ((shearInv (R := R) (A := A)).comp (ptL).ofConv) = ptL * ptR⁻¹ := ptLift_comp_L _ _
  have h2 : WithConv.toConv ((shearInv (R := R) (A := A)).comp (ptR).ofConv) = ptR := ptLift_comp_R _ _
  rw [h1, h2, inv_mul_cancel_right]

lemma twist_comp_shear : (twist (R := R) (A := A)).comp shear = ptLift ptR (ptL * ptR) := by
  rw [shear, comp_ptLift, comp_mul]
  have h1 : WithConv.toConv ((twist (R := R) (A := A)).comp (ptL).ofConv) = ptL⁻¹ := ptLift_comp_L _ _
  have h2 : WithConv.toConv ((twist (R := R) (A := A)).comp (ptR).ofConv) = ptL * ptR := ptLift_comp_R _ _
  rw [h1, h2, inv_mul_cancel_left]

lemma leftAvg_eq (z : A ⊗[R] A) : leftAvg I z = TensorProduct.rid R A (I.lTensor A (shearInv z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a =>
    have h : shearInv (R := R) (b ⊗ₜ a) = (HopfAlgebra.antipode R (A := A)).lTensor A (Coalgebra.comul (R := R) b) *
        (1 ⊗ₜ a) := by
      refine (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) b a).trans (congrArg (· * _) ?_)
      refine (AlgHom.convMul_apply (ptL : WithConv (A →ₐ[R] A ⊗[R] A)) ptR⁻¹ b).trans ?_
      generalize Coalgebra.comul (R := R) b = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        rw [Algebra.TensorProduct.lift_tmul, LinearMap.lTensor_tmul]
        change (x ⊗ₜ[R] (1 : A)) * ((1 : A) ⊗ₜ[R] HopfAlgebra.antipode R y) = _
        rw [tmul_mul_tmul, mul_one, one_mul]
    rw [h]
    simp only [leftAvg, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
    generalize Coalgebra.comul (R := R) b = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
    | tmul x y => simp

lemma rightAvg_eq (z : A ⊗[R] A) : rightAvg I z = TensorProduct.lid R A (I.rTensor A (twist z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a =>
    have h : twist (R := R) (b ⊗ₜ a) = (HopfAlgebra.antipode R b ⊗ₜ 1) * Coalgebra.comul (R := R) a := by
      refine (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) b a).trans ?_
      rw [ptL_mul_ptR]
      rfl
    rw [h]
    simp only [rightAvg, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    generalize Coalgebra.comul (R := R) a = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
    | tmul x y => simp

end Shear

variable {I}

/-- The exchange formula `∑ I(S(b₂) a) b₁ = ∑ I(S(b) a₁) a₂`. -/
lemma leftAvg_eq_rightAvg (hI : IsInvariantIntegral I) : leftAvg I = rightAvg I := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨w, rfl⟩ : ∃ w, shear w = z := ⟨shearInv z, congr($shear_comp_shearInv z)⟩
  rw [leftAvg_eq, rightAvg_eq]
  have h1 : shearInv (R := R) (A := A) (shear w) = w := congr($shearInv_comp_shear w)
  have h2 : twist (R := R) (A := A) (shear w) = ptLift ptR (ptL * ptR) w := congr($twist_comp_shear w)
  rw [h1, h2]
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    have e (f : A ⊗[R] A →ₐ[R] A ⊗[R] A) : f (x + y) = f x + f y := map_add f x y
    simp only [map_add]
    rw [hx (congr($shearInv_comp_shear x)) (congr($twist_comp_shear x)),
      hy (congr($shearInv_comp_shear y)) (congr($twist_comp_shear y))]
  | tmul b c =>
    have h3 : ptLift (ptR : WithConv (A →ₐ[R] A ⊗[R] A)) (ptL * ptR) (b ⊗ₜ c) =
        (1 ⊗ₜ b) * Coalgebra.comul (R := R) c := by
      refine (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) b c).trans ?_
      rw [ptL_mul_ptR]
      rfl
    have h4 (t : A ⊗[R] A) : TensorProduct.lid R A (I.rTensor A ((1 ⊗ₜ b) * t)) =
        b * TensorProduct.lid R A (I.rTensor A t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul x y => simp
    rw [h3, h4, hI.right]
    simp [Algebra.smul_def, mul_comm]

end IsInvariantIntegral

namespace Comodule

open IsInvariantIntegral

variable {I} {M : Type u} [AddCommGroup M] [Module R M] (c : Comodule R A M)

variable (I) in
/-- The map `m ⊗ a ↦ ∑ I(S(m₁) a) m₀`, where `∑ m₀ ⊗ m₁` is the coaction of `m`. -/
noncomputable def integralRetraction : M ⊗[R] A →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap ∘ₗ (pairing I).lTensor M ∘ₗ (TensorProduct.assoc R M A A).toLinearMap ∘ₗ
    c.coact.rTensor A

lemma integralRetraction_tmul (m : M) (a : A) : c.integralRetraction I (m ⊗ₜ a) =
    TensorProduct.rid R M ((pairing I).lTensor M (TensorProduct.assoc R M A A (c.coact m ⊗ₜ a))) := rfl

/-- The map `integralRetraction` is a retraction of the coaction. -/
lemma integralRetraction_coact (hI : IsInvariantIntegral I) (m : M) : c.integralRetraction I (c.coact m) = m := by
  have h1 : c.integralRetraction I (c.coact m) = TensorProduct.rid R M ((pairing I).lTensor M
      ((Coalgebra.comul (R := R) (A := A)).lTensor M (c.coact m))) := by
    rw [← c.assoc_rTensor_coact]
    rfl
  have h2 : pairing I ∘ₗ Coalgebra.comul (R := R) (A := A) = Coalgebra.counit (R := R) (A := A) := by
    refine LinearMap.ext fun a ↦ ?_
    change I (LinearMap.mul' R A ((HopfAlgebra.antipode R (A := A)).rTensor A (Coalgebra.comul (R := R) a))) = _
    rw [HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul, hI.apply_one,
      smul_eq_mul, mul_one]
  rw [h1, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h2, c.rid_lTensor_coact]

/-- The map `integralRetraction` is a morphism of comodules from the cofree comodule. -/
lemma coact_integralRetraction (hI : IsInvariantIntegral I) (t : M ⊗[R] A) :
    c.coact (c.integralRetraction I t) = (c.integralRetraction I).rTensor A ((cofree M).coact t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m a =>
    -- both sides are the images of `m₀ ⊗ (m₁ ⊗ a)` under `M ⊗ leftAvg` and `M ⊗ rightAvg`
    have hl : c.coact (c.integralRetraction I (m ⊗ₜ a)) =
        (leftAvg I).lTensor M (TensorProduct.assoc R M A A (c.coact m ⊗ₜ a)) := by
      let q : A →ₗ[R] R := pairing I ∘ₗ (TensorProduct.mk R A A).flip a
      have e₁ (w : M ⊗[R] A) : c.coact (TensorProduct.rid R M ((pairing I).lTensor M
            (TensorProduct.assoc R M A A (w ⊗ₜ a)))) =
          TensorProduct.rid R (M ⊗[R] A) (q.lTensor (M ⊗[R] A) (c.coact.rTensor A w)) := by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
        | tmul x y => simp [q]
      have e₂ (w : M ⊗[R] A) : TensorProduct.rid R (M ⊗[R] A) (q.lTensor (M ⊗[R] A)
          ((TensorProduct.assoc R M A A).symm ((Coalgebra.comul (R := R) (A := A)).lTensor M w))) =
            (leftAvg I).lTensor M (TensorProduct.assoc R M A A (w ⊗ₜ a)) := by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
        | tmul x y =>
          rw [LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
          simp only [leftAvg, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
          generalize Coalgebra.comul (R := R) y = w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [add_tmul, tmul_add, map_add, hx, hy]
          | tmul y z => simp [q]
      rw [integralRetraction_tmul, e₁, ← e₂, ← c.assoc_rTensor_coact, LinearEquiv.symm_apply_apply]
    have hr : (c.integralRetraction I).rTensor A ((cofree M).coact (m ⊗ₜ a)) =
        (rightAvg I).lTensor M (TensorProduct.assoc R M A A (c.coact m ⊗ₜ a)) := by
      change (c.integralRetraction I).rTensor A ((TensorProduct.assoc R M A A).symm (m ⊗ₜ Coalgebra.comul (R := R) a)) = _
      have e (w : M ⊗[R] A) (z : A ⊗[R] A) : ((TensorProduct.rid R M).toLinearMap ∘ₗ (pairing I).lTensor M ∘ₗ
          (TensorProduct.assoc R M A A).toLinearMap).rTensor A ((TensorProduct.assoc R (M ⊗[R] A) A A).symm (w ⊗ₜ z)) =
          ((TensorProduct.lid R A).toLinearMap ∘ₗ (pairing I).rTensor A ∘ₗ
            (TensorProduct.assoc R A A A).symm.toLinearMap).lTensor M (TensorProduct.assoc R M A (A ⊗[R] A) (w ⊗ₜ z)) := by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
        | tmul x y =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
          | tmul u v => simp [smul_tmul]
      have e' (w : M ⊗[R] A) : (rightAvg I).lTensor M (TensorProduct.assoc R M A A (w ⊗ₜ a)) =
          ((TensorProduct.lid R A).toLinearMap ∘ₗ (pairing I).rTensor A ∘ₗ
            (TensorProduct.assoc R A A A).symm.toLinearMap).lTensor M (TensorProduct.assoc R M A (A ⊗[R] A)
              (w ⊗ₜ Coalgebra.comul (R := R) a)) := by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
        | tmul x y =>
          rw [TensorProduct.assoc_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
          rfl
      rw [e', ← e]
      generalize Coalgebra.comul (R := R) a = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul u v =>
        rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          integralRetraction_tmul]
        rfl
    rw [hl, hr, leftAvg_eq_rightAvg hI]

end Comodule

namespace ComodCat

/-- Let `A` be a commutative Hopf algebra with an invariant integral. The cohomology of the affine group `Spec A` with values
in any comodule vanishes in positive degrees (SGA 3 I 5.3.2, 5.3.3 and IX 3.1). -/
theorem isZero_cohomology_of_isInvariantIntegral {I : A →ₗ[R] R} (hI : IsInvariantIntegral I) (M : ComodCat R A)
    (n : ℕ) : IsZero ((cohomology R A (n + 1)).obj M) := by
  let r : (cofree R A).obj M.A ⟶ M :=
    { f := ModuleCat.ofHom (M.comodule.integralRetraction I)
      h := by
        ext : 1
        exact LinearMap.ext fun t ↦ (M.comodule.coact_integralRetraction hI t).symm }
  refine isZero_cohomology_of_retract M M.A r (unit M) (Comonad.Coalgebra.Hom.ext ?_) n
  change (unit M).f ≫ ModuleCat.ofHom (M.comodule.integralRetraction I) = 𝟙 _
  rw [unit_f]
  ext : 1
  exact LinearMap.ext fun x ↦ M.comodule.integralRetraction_coact hI x

end ComodCat
