/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.CoadjointComodule

/-!
# SGA 3, Exposé II, 4.11.5: `ω_{G/S}` is the module of invariant differentials

`G = Spec A` with `A` a commutative Hopf algebra over `R`, and `ω = I/I²` with `I` the augmentation
ideal.

* `coact`: the coaction `λ : Ω_{A/R} → A ⊗_R Ω_{A/R}` of left translations,
  `λ(a db) = ∑ a₁ b₁ ⊗ a₂ db₂`. This is the pullback of forms along `μ : G × G → G`, relative to the
  first factor. Here `A` acts on `A ⊗ Ω` through `Δ` (`TwTensor`), with `A ⊗ A` acting factorwise
  (`act`).
* `invariantForms`: the left-invariant forms, those with `λ(w) = 1 ⊗ w`.
* `omegaEquivInvariantForms`: **4.11.5**, `ω` is isomorphic to the left-invariant forms. The map
  is `j : [c] ↦ ∑ S(c₁) dc₂` (`omegaToKaehler`); its inverse `e` restricts a form to the unit
  section (`kaehlerToOmega`). The proof uses three identities:
  * `psi_coact`: `ψ ∘ λ = j ∘ e`, where `ψ(x ⊗ w) = S(x) w`;
  * `kaehlerToOmega_omegaToKaehler`: `e ∘ j = id`;
  * `coact_invForm`: `λ(∑ S(c₁) dc₂) = 1 ⊗ ∑ S(c₁) dc₂`, from coassociativity and
    `Δ ∘ S = (S ⊗ S) τ Δ` (`comul_comp_antipode`).

Differences from SGA:
* SGA takes the right-invariant forms; the right-invariant case is the same with the opposite group.
* SGA works with the sheaf `π^G_*(Ω¹_{G/S})` over any base. Here `G` is affine over an affine base.
* SGA deduces 4.11.5 from 4.11.4 a) and I 6.8.3. Here it is proved directly.

SGA notes (footnote (89)) that 4.11.5 is not used later.
-/

universe u

open TensorProduct KaehlerDifferential

namespace SGA.SGA3.ExposeII.InvariantForms

variable (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- `p` acting on the first factor of `A ⊗ Ω_{A/R}`. -/
noncomputable def actL : A →ₐ[R] Module.End R (A ⊗[R] Ω[A⁄R]) :=
  (Module.End.rTensorAlgHom R A Ω[A⁄R]).comp (Algebra.lsmul R R A)

/-- `q` acting on the second factor of `A ⊗ Ω_{A/R}`. -/
noncomputable def actR : A →ₐ[R] Module.End R (A ⊗[R] Ω[A⁄R]) :=
  (Module.End.lTensorAlgHom R Ω[A⁄R] A).comp (Algebra.lsmul R R Ω[A⁄R])

variable {R A} in
lemma actL_tmul (p x : A) (w : Ω[A⁄R]) : actL R A p (x ⊗ₜ w) = (p * x) ⊗ₜ w := rfl

variable {R A} in
lemma actR_tmul (q x : A) (w : Ω[A⁄R]) : actR R A q (x ⊗ₜ w) = x ⊗ₜ (q • w) := rfl

/-- `A ⊗ A` acting factorwise on `A ⊗ Ω_{A/R}`: `(p ⊗ q) (x ⊗ w) = p x ⊗ q w`. -/
noncomputable def act : A ⊗[R] A →ₐ[R] Module.End R (A ⊗[R] Ω[A⁄R]) :=
  Algebra.TensorProduct.lift (actL R A) (actR R A) fun p q ↦ by
    change actL R A p * actR R A q = actR R A q * actL R A p
    exact TensorProduct.ext' fun x w ↦ by
      rw [Module.End.mul_apply, Module.End.mul_apply, actR_tmul, actL_tmul, actL_tmul, actR_tmul]

variable {R A} in
lemma act_tmul (p q x : A) (w : Ω[A⁄R]) :
    act R A (p ⊗ₜ q) (x ⊗ₜ w) = (p * x) ⊗ₜ (q • w) := by
  rw [act, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply, actR_tmul, actL_tmul]

/-- `A ⊗ Ω_{A/R}` as an `A`-module through `Δ`: `a (x ⊗ w) = ∑ a₁ x ⊗ a₂ w`. -/
def TwTensor : Type u := A ⊗[R] Ω[A⁄R]

noncomputable instance : AddCommGroup (TwTensor R A) :=
  inferInstanceAs (AddCommGroup (A ⊗[R] Ω[A⁄R]))

noncomputable instance : Module R (TwTensor R A) := inferInstanceAs (Module R (A ⊗[R] Ω[A⁄R]))

noncomputable instance : Module A (TwTensor R A) :=
  Module.compHom (A ⊗[R] Ω[A⁄R])
    ((act R A).toRingHom.comp (Bialgebra.comulAlgHom R A).toRingHom)

/-- The identity `TwTensor R A ≃ A ⊗ Ω`. -/
noncomputable def untw : TwTensor R A ≃ₗ[R] A ⊗[R] Ω[A⁄R] := LinearEquiv.refl R _

variable {R A} in
lemma tw_smul_def (a : A) (m : TwTensor R A) :
    untw R A (a • m) = act R A (Coalgebra.comul (R := R) a) (untw R A m) := rfl

instance : IsScalarTower R A (TwTensor R A) where
  smul_assoc r a m := by
    apply (untw R A).injective
    rw [tw_smul_def, LinearEquiv.map_smul, tw_smul_def, map_smul, map_smul]
    rfl

variable {R A} in
/-- `1 ⊗ D` on `A ⊗ A` is a derivation for the factorwise action. -/
lemma lTensor_D_mul (X Y : A ⊗[R] A) :
    (D R A).toLinearMap.lTensor A (X * Y) =
      act R A X ((D R A).toLinearMap.lTensor A Y) +
        act R A Y ((D R A).toLinearMap.lTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X X' hX hX' =>
    simp only [add_mul, map_add, LinearMap.add_apply, hX, hX']
    abel
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' hY hY' =>
      simp only [mul_add, map_add, LinearMap.add_apply, hY, hY']
      abel
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, act_tmul, act_tmul]
      simp only [Derivation.coeFn_coe, Derivation.leibniz, tmul_add, mul_comm c a]

/-- The derivation `b ↦ ∑ b₁ ⊗ d b₂` into `A ⊗ Ω` (with `A` acting through `Δ`). -/
noncomputable def coactDer : Derivation R A (TwTensor R A) where
  toLinearMap := ((D R A).toLinearMap.lTensor A ∘ₗ Coalgebra.comul : A →ₗ[R] A ⊗[R] Ω[A⁄R])
  map_one_eq_zero' := by
    change (D R A).toLinearMap.lTensor A (Coalgebra.comul (1 : A)) = 0
    rw [show Coalgebra.comul (R := R) (1 : A) = 1 from (Bialgebra.comulAlgHom R A).map_one,
      Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, Derivation.coeFn_coe,
      Derivation.map_one_eq_zero, tmul_zero]
  leibniz' a b := by
    change (D R A).toLinearMap.lTensor A (Coalgebra.comul (a * b)) =
      act R A (Coalgebra.comul a) ((D R A).toLinearMap.lTensor A (Coalgebra.comul b)) +
        act R A (Coalgebra.comul b) ((D R A).toLinearMap.lTensor A (Coalgebra.comul a))
    rw [show Coalgebra.comul (R := R) (a * b) = Coalgebra.comul a * Coalgebra.comul b from
      (Bialgebra.comulAlgHom R A).map_mul a b, lTensor_D_mul]

/-- The coaction `λ : Ω_{A/R} → A ⊗ Ω_{A/R}` of left translations, `λ(a db) = ∑ a₁ b₁ ⊗ a₂ db₂`. -/
noncomputable def coact : Ω[A⁄R] →ₗ[A] TwTensor R A := (coactDer R A).liftKaehlerDifferential

variable {R A} in
lemma coact_D (b : A) :
    untw R A (coact R A (D R A b)) = (D R A).toLinearMap.lTensor A (Coalgebra.comul b) :=
  congrArg (untw R A) ((coactDer R A).liftKaehlerDifferential_comp_D b)


open Coadjoint

/-- `x ⊗ y ↦ S(x) dy`. -/
noncomputable def antipodeD : A ⊗[R] A →ₗ[R] Ω[A⁄R] :=
  TensorProduct.lift (((Algebra.lsmul R R Ω[A⁄R]).toLinearMap.compl₂ (D R A).toLinearMap) ∘ₗ
    HopfAlgebra.antipode R)

variable {R A} in
lemma antipodeD_tmul (x y : A) : antipodeD R A (x ⊗ₜ y) = HopfAlgebra.antipode R x • D R A y := rfl

/-- `x ⊗ y ↦ S(x) y`. -/
noncomputable def antipodeMul : A ⊗[R] A →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).rTensor A

variable {R A} in
lemma antipodeMul_tmul (x y : A) : antipodeMul R A (x ⊗ₜ y) = HopfAlgebra.antipode R x * y := rfl

variable {R A} in
lemma antipodeMul_comul (a : A) :
    antipodeMul R A (Coalgebra.comul a) = algebraMap R A (Coalgebra.counit a) :=
  HopfAlgebra.mul_antipode_rTensor_comul_apply a

variable {R A} in
lemma antipodeD_mul (X Y : A ⊗[R] A) : antipodeD R A (X * Y) =
    antipodeMul R A X • antipodeD R A Y + antipodeMul R A Y • antipodeD R A X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X X' hX hX' =>
    simp only [add_mul, map_add, add_smul, smul_add, hX, hX']
    abel
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' hY hY' =>
      simp only [mul_add, map_add, add_smul, smul_add, hY, hY']
      abel
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, antipodeD_tmul, antipodeD_tmul, antipodeD_tmul,
        antipodeMul_tmul, antipodeMul_tmul, Derivation.leibniz,
        HopfAlgebra.antipode_mul_antidistrib]
      simp only [smul_add, smul_smul]
      congr 1 <;> congr 1 <;> ring

/-- The left-invariant form `∑ S(c₁) dc₂` of `c`. -/
noncomputable def invForm : A →ₗ[R] Ω[A⁄R] := antipodeD R A ∘ₗ Coalgebra.comul

variable {R A} in
lemma invForm_mul (x y : A) : invForm R A (x * y) =
    Coalgebra.counit (R := R) x • invForm R A y + Coalgebra.counit (R := R) y • invForm R A x := by
  rw [invForm, LinearMap.comp_apply, show Coalgebra.comul (R := R) (x * y) =
      Coalgebra.comul x * Coalgebra.comul y from (Bialgebra.comulAlgHom R A).map_mul x y,
    antipodeD_mul, antipodeMul_comul, antipodeMul_comul, algebraMap_smul, algebraMap_smul]
  rfl

variable {R A} in
lemma invForm_one : invForm R A 1 = 0 := by
  rw [invForm, LinearMap.comp_apply, show Coalgebra.comul (R := R) (1 : A) = 1 from
      (Bialgebra.comulAlgHom R A).map_one, Algebra.TensorProduct.one_def, antipodeD_tmul,
    Derivation.map_one_eq_zero, smul_zero]

/-- `j : ω → Ω_{A/R}`, `[c] ↦ ∑ S(c₁) dc₂`. -/
noncomputable def omegaToKaehler : (augmentationIdeal R A).Cotangent →ₗ[R] Ω[A⁄R] :=
  Ideal.Cotangent.lift (invForm R A ∘ₗ (augmentationIdeal R A).subtype.restrictScalars R)
    fun x y ↦ by
      change invForm R A (x * y) = 0
      rw [invForm_mul, mem_augmentationIdeal.mp x.2, mem_augmentationIdeal.mp y.2, zero_smul,
        zero_smul, add_zero]

variable {R A} in
lemma omegaToKaehler_toOmega (c : A) : omegaToKaehler R A (toOmega R A c) = invForm R A c := by
  change invForm R A (c - algebraMap R A (Coalgebra.counit (R := R) c)) = _
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, invForm_one, smul_zero, sub_zero]

variable {R A} in
/-- On `ω = I/I²`, `A` acts through `ε`. -/
lemma smul_cotangent (a : A) (t : (augmentationIdeal R A).Cotangent) :
    a • t = Coalgebra.counit (R := R) a • t := by
  obtain ⟨x, rfl⟩ := (augmentationIdeal R A).toCotangent_surjective t
  rw [← map_smul, ← LinearMap.map_smul_of_tower, ← sub_eq_zero, ← map_sub,
    Ideal.toCotangent_eq_zero, pow_two]
  have : ((a • x - Coalgebra.counit (R := R) a • x : augmentationIdeal R A) : A) =
      (a - algebraMap R A (Coalgebra.counit (R := R) a)) * x := by
    simp [sub_mul, Algebra.smul_def]
  rw [this]
  exact Ideal.mul_mem_mul (subCounit (R := R) a).2 x.2

/-- The derivation `a ↦ [a - ε(a)]`, restriction to the unit section. -/
noncomputable def toOmegaDer : Derivation R A (augmentationIdeal R A).Cotangent where
  toLinearMap := toOmega R A
  map_one_eq_zero' := toOmega_one
  leibniz' a b := by
    change toOmega R A (a * b) = a • toOmega R A b + b • toOmega R A a
    rw [toOmega_mul, smul_cotangent a, smul_cotangent b]

/-- `e : Ω_{A/R} → ω`, the restriction of forms to the unit section, `db ↦ [b - ε(b)]`. -/
noncomputable def kaehlerToOmega : Ω[A⁄R] →ₗ[A] (augmentationIdeal R A).Cotangent :=
  (toOmegaDer R A).liftKaehlerDifferential

variable {R A} in
lemma kaehlerToOmega_D (b : A) : kaehlerToOmega R A (D R A b) = toOmega R A b :=
  (toOmegaDer R A).liftKaehlerDifferential_comp_D b

/-- `ψ : A ⊗ Ω → Ω`, `x ⊗ w ↦ S(x) w`. -/
noncomputable def psi : A ⊗[R] Ω[A⁄R] →ₗ[R] Ω[A⁄R] :=
  TensorProduct.lift ((Algebra.lsmul R R Ω[A⁄R]).toLinearMap ∘ₗ HopfAlgebra.antipode R)

variable {R A} in
lemma psi_tmul (x : A) (w : Ω[A⁄R]) : psi R A (x ⊗ₜ w) = HopfAlgebra.antipode R x • w := rfl

variable {R A} in
lemma psi_act (X : A ⊗[R] A) (m : A ⊗[R] Ω[A⁄R]) :
    psi R A (act R A X m) = antipodeMul R A X • psi R A m := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX', add_smul]
  | tmul p q =>
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add m m' hm hm' => simp only [map_add, hm, hm', smul_add]
    | tmul x w =>
      rw [act_tmul, psi_tmul, psi_tmul, antipodeMul_tmul, HopfAlgebra.antipode_mul_antidistrib,
        smul_smul, smul_smul]
      congr 1
      ring

variable {R A} in
lemma psi_smul (a : A) (m : TwTensor R A) :
    psi R A (untw R A (a • m)) = Coalgebra.counit (R := R) a • psi R A (untw R A m) := by
  rw [tw_smul_def, psi_act, antipodeMul_comul, algebraMap_smul]

variable {R A} in
lemma psi_one_tmul (w : Ω[A⁄R]) : psi R A (1 ⊗ₜ w) = w := by
  rw [psi_tmul, HopfAlgebra.antipode_one, one_smul]

variable {R A} in
/-- `ψ ∘ λ = j ∘ e`. -/
theorem psi_coact (w : Ω[A⁄R]) :
    psi R A (untw R A (coact R A w)) =
      omegaToKaehler R A (kaehlerToOmega R A w) := by
  have hw : w ∈ Submodule.span A (Set.range (D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b, rfl⟩ := hw
    rw [coact_D, kaehlerToOmega_D, omegaToKaehler_toOmega]
    have h : psi R A ∘ₗ (D R A).toLinearMap.lTensor A = antipodeD R A :=
      TensorProduct.ext' fun x y ↦ rfl
    exact LinearMap.congr_fun h _
  | zero => simp
  | add w w' _ _ hw hw' => rw [map_add, map_add, map_add, map_add, map_add, hw, hw']
  | smul a w _ hw =>
    rw [map_smul, psi_smul, hw, map_smul, smul_cotangent, LinearMap.map_smul_of_tower]

variable {R A} in
/-- `e ∘ j = id`. -/
theorem kaehlerToOmega_omegaToKaehler (t : (augmentationIdeal R A).Cotangent) :
    kaehlerToOmega R A (omegaToKaehler R A t) = t := by
  obtain ⟨c, rfl⟩ := toOmega_surjective (R := R) (A := A) t
  rw [omegaToKaehler_toOmega, invForm, LinearMap.comp_apply]
  have key (X : A ⊗[R] A) : kaehlerToOmega R A (antipodeD R A X) =
      TensorProduct.lid R _ ((toOmega R A).lTensor R
        ((Coalgebra.counit (R := R) (A := A)).rTensor A X)) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, hX, hX']
    | tmul x y =>
      rw [antipodeD_tmul, map_smul, kaehlerToOmega_D, smul_cotangent, HopfAlgebra.counit_antipode,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.lid_tmul]
  rw [key, Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul, TensorProduct.lid_tmul,
    one_smul]


section Invariance

/-- `1 ⊗ d : A ⊗ A → A ⊗ Ω`. -/
noncomputable def dR : A ⊗[R] A →ₗ[R] A ⊗[R] Ω[A⁄R] := (D R A).toLinearMap.lTensor A

variable {R A} in
lemma dR_tmul (x y : A) : dR R A (x ⊗ₜ y) = x ⊗ₜ D R A y := rfl

variable {R A} in
lemma comul_antipode_apply (p : A) : Coalgebra.comul (R := R) (HopfAlgebra.antipode R p) =
    Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R A) (HopfAlgebra.antipodeAlgHom R A)
      (Algebra.TensorProduct.comm R A A (Coalgebra.comul p)) :=
  congr($(comul_comp_antipode R A) p)

/-- `(Y ⊗ r) ↦ (S ⊗ S)(τ Y) · (1 ⊗ d)(Δ r)`. -/
noncomputable def auxB : (A ⊗[R] A) ⊗[R] A →ₗ[R] A ⊗[R] Ω[A⁄R] :=
  TensorProduct.lift (((act R A).toLinearMap ∘ₗ
    ((Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R A)
      (HopfAlgebra.antipodeAlgHom R A)).toLinearMap ∘ₗ
      (Algebra.TensorProduct.comm R A A).toLinearMap)).compl₂ (dR R A ∘ₗ Coalgebra.comul))

variable {R A} in
lemma auxB_tmul (Y : A ⊗[R] A) (r : A) : auxB R A (Y ⊗ₜ r) =
    act R A (Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R A)
      (HopfAlgebra.antipodeAlgHom R A) (Algebra.TensorProduct.comm R A A Y))
      (dR R A (Coalgebra.comul r)) := rfl

/-- `q ⊗ Z ↦ (S(q) ⊗ 1) · (1 ⊗ d)(Z)`. -/
noncomputable def auxH : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] Ω[A⁄R] :=
  TensorProduct.lift (((act R A).toLinearMap ∘ₗ
    ((TensorProduct.mk R A A).flip 1 ∘ₗ HopfAlgebra.antipode R)).compl₂ (dR R A))

variable {R A} in
lemma auxH_tmul (q : A) (Z : A ⊗[R] A) :
    auxH R A (q ⊗ₜ Z) = act R A (HopfAlgebra.antipode R q ⊗ₜ 1) (dR R A Z) := rfl

variable {R A} in
lemma auxH_assoc (X : A ⊗[R] A) (t : A) :
    auxH R A (TensorProduct.assoc R A A A (X ⊗ₜ t)) = antipodeMul R A X ⊗ₜ D R A t := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X X' hX hX' => rw [add_tmul, map_add, map_add, hX, hX', map_add, add_tmul]
  | tmul p q =>
    rw [TensorProduct.assoc_tmul, auxH_tmul, dR_tmul, act_tmul, one_smul, antipodeMul_tmul]

variable {R A} in
/-- `∑ S(y₁) y₂ ⊗ d y₃ = 1 ⊗ dy`. -/
lemma auxH_lTensor_comul (y : A) :
    auxH R A ((Coalgebra.comul (R := R)).lTensor A (Coalgebra.comul y)) = 1 ⊗ₜ D R A y := by
  rw [← Coalgebra.coassoc_apply]
  have key (Z : A ⊗[R] A) : auxH R A (TensorProduct.assoc R A A A
      ((Coalgebra.comul (R := R)).rTensor A Z)) =
      1 ⊗ₜ D R A (TensorProduct.lid R A ((Coalgebra.counit (R := R) (A := A)).rTensor A Z)) := by
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add Z Z' hZ hZ' => simp only [map_add, hZ, hZ', tmul_add]
    | tmul x t =>
      rw [LinearMap.rTensor_tmul, auxH_assoc, antipodeMul_comul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, Derivation.map_smul, tmul_smul, Algebra.algebraMap_eq_smul_one,
        smul_tmul']
  rw [key, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

variable {R A} in
lemma auxB_assoc_symm (p : A) (Y : A ⊗[R] A) :
    auxB R A ((TensorProduct.assoc R A A A).symm (p ⊗ₜ Y)) =
      act R A (1 ⊗ₜ HopfAlgebra.antipode R p)
        (auxH R A ((Coalgebra.comul (R := R)).lTensor A Y)) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add Y Y' hY hY' => simp only [map_add, tmul_add, hY, hY']
  | tmul q r =>
    rw [TensorProduct.assoc_symm_tmul, auxB_tmul, LinearMap.lTensor_tmul, auxH_tmul,
      ← Module.End.mul_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul]
    rfl

variable {R A} in
/-- **The left-invariant forms are invariant**: `λ(∑ S(c₁) dc₂) = 1 ⊗ ∑ S(c₁) dc₂`. -/
theorem coact_invForm (c : A) : untw R A (coact R A (invForm R A c)) = 1 ⊗ₜ invForm R A c := by
  have h₁ (X : A ⊗[R] A) : untw R A (coact R A (antipodeD R A X)) =
      auxB R A ((Coalgebra.comul (R := R)).rTensor A X) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, hX, hX']
    | tmul p r =>
      rw [antipodeD_tmul, map_smul, tw_smul_def, coact_D, LinearMap.rTensor_tmul, auxB_tmul,
        comul_antipode_apply]
      rfl
  have h₂ (W : A ⊗[R] A) : auxB R A ((TensorProduct.assoc R A A A).symm
      ((Coalgebra.comul (R := R)).lTensor A W)) = 1 ⊗ₜ antipodeD R A W := by
    induction W using TensorProduct.induction_on with
    | zero => simp
    | add W W' hW hW' => simp only [map_add, hW, hW', tmul_add]
    | tmul p r =>
      rw [LinearMap.lTensor_tmul, auxB_assoc_symm, auxH_lTensor_comul, act_tmul, one_mul,
        antipodeD_tmul]
  rw [invForm, LinearMap.comp_apply, h₁, ← Coalgebra.coassoc_symm_apply, h₂]

end Invariance

/-- The left-invariant forms: the `w` with `λ(w) = 1 ⊗ w`. -/
noncomputable def invariantForms : Submodule R Ω[A⁄R] :=
  LinearMap.eqLocus ((untw R A).toLinearMap ∘ₗ (coact R A).restrictScalars R)
    (TensorProduct.mk R A Ω[A⁄R] 1)

variable {R A} in
lemma mem_invariantForms {w : Ω[A⁄R]} :
    w ∈ invariantForms R A ↔ untw R A (coact R A w) = 1 ⊗ₜ w := Iff.rfl

variable {R A} in
/-- A left-invariant form is `j` of its value at the unit. -/
theorem omegaToKaehler_kaehlerToOmega {w : Ω[A⁄R]} (hw : w ∈ invariantForms R A) :
    omegaToKaehler R A (kaehlerToOmega R A w) = w := by
  rw [← psi_coact, mem_invariantForms.mp hw, psi_one_tmul]

variable {R A} in
theorem omegaToKaehler_mem (t : (augmentationIdeal R A).Cotangent) :
    omegaToKaehler R A t ∈ invariantForms R A := by
  obtain ⟨c, rfl⟩ := toOmega_surjective (R := R) (A := A) t
  rw [mem_invariantForms, omegaToKaehler_toOmega, coact_invForm]

/-- **II 4.11.5**, left-invariant version: `ω_{G/S}` is the module of left-invariant differentials
of `G`. The isomorphism sends `[c]` to `∑ S(c₁) dc₂`; its inverse restricts a form to the unit
section. -/
noncomputable def omegaEquivInvariantForms :
    (augmentationIdeal R A).Cotangent ≃ₗ[R] invariantForms R A :=
  LinearEquiv.ofLinearMap ((omegaToKaehler R A).codRestrict _ omegaToKaehler_mem)
    ((kaehlerToOmega R A).restrictScalars R ∘ₗ (invariantForms R A).subtype)
    (LinearMap.ext fun w ↦ Subtype.ext (omegaToKaehler_kaehlerToOmega w.2))
    (LinearMap.ext kaehlerToOmega_omegaToKaehler)

variable {R A} in
@[simp]
lemma omegaEquivInvariantForms_apply (t : (augmentationIdeal R A).Cotangent) :
    (omegaEquivInvariantForms R A t : Ω[A⁄R]) = omegaToKaehler R A t := rfl

variable {R A} in
@[simp]
lemma omegaEquivInvariantForms_symm_apply (w : invariantForms R A) :
    (omegaEquivInvariantForms R A).symm w = kaehlerToOmega R A w := rfl

end SGA.SGA3.ExposeII.InvariantForms
