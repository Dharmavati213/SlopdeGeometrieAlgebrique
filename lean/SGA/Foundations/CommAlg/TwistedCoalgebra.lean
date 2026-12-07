/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Twisting a bialgebra by a cocycle

Let `B` be a commutative and cocommutative Hopf algebra over `R`. A symmetric cocycle is an element `V` of `B ⊗ B` that
satisfies the conditions in `IsTwist`.

* The map `b ↦ V · Δ(b)` is also a coalgebra structure on `B` (`TwistedBialgebra`).
* `IsTwist.DualAlg`: the dual of this coalgebra, if `B` is finite and free. It is a finite free algebra `R'` over `R`.
* `IsTwist.evPoint_mul_evPoint`: there is an element `w` of `R' ⊗ B` such that `w(χ) w(χ') = V(χ, χ') w(χ χ')` for all points
  `χ`, `χ'` of `B` with values in an `R'`-algebra. So the cocycle `V` becomes trivial over `R'`.
* `isTwist_smul`: a symmetric cocycle can be normalized.

This is the algebraic part of the fact that every extension of a finite commutative group scheme by `𝔾_m` splits locally
(SGA 7, Exposé VIII, 3.3.1).
-/

open TensorProduct Coalgebra Bialgebra

universe u

variable {R B : Type u} [CommRing R] [CommRing B]

/-- A symmetric normalized 2-cocycle of a bialgebra. -/
structure IsTwist [Bialgebra R B] (V : B ⊗[R] B) : Prop where
  cocycle : Algebra.TensorProduct.assoc R R R B B B ((V ⊗ₜ 1) * Algebra.TensorProduct.map (comulAlgHom R B) (.id R B) V) =
    (1 ⊗ₜ V) * Algebra.TensorProduct.map (.id R B) (comulAlgHom R B) V
  symm : Algebra.TensorProduct.comm R B B V = V
  counit_left : Algebra.TensorProduct.map (counitAlgHom R B) (.id R B) V = 1
  counit_right : Algebra.TensorProduct.map (.id R B) (counitAlgHom R B) V = 1

namespace IsTwist

section Coalgebra

variable [Bialgebra R B] {V : B ⊗[R] B}

/-- The new comultiplication `b ↦ V · Δ(b)`. -/
noncomputable def twistedComul (V : B ⊗[R] B) : B →ₗ[R] B ⊗[R] B := LinearMap.mulLeft R V ∘ₗ comul

lemma twistedComul_apply (b : B) : twistedComul V b = V * comul b := rfl

lemma rTensor_twistedComul (x : B ⊗[R] B) : (twistedComul V).rTensor B x =
    (V ⊗ₜ[R] (1 : B)) * Algebra.TensorProduct.map (comulAlgHom R B) (.id R B) x := by
  induction x with
  | zero => simp
  | tmul a b => simp [twistedComul_apply, Algebra.TensorProduct.tmul_mul_tmul]
  | add a b ha hb => rw [map_add, ha, hb, map_add, mul_add]

lemma lTensor_twistedComul (x : B ⊗[R] B) : (twistedComul V).lTensor B x =
    ((1 : B) ⊗ₜ[R] V) * Algebra.TensorProduct.map (.id R B) (comulAlgHom R B) x := by
  induction x with
  | zero => simp
  | tmul a b => simp [twistedComul_apply, Algebra.TensorProduct.tmul_mul_tmul]
  | add a b ha hb => rw [map_add, ha, hb, map_add, mul_add]

lemma map_comul_comul (b : B) : Algebra.TensorProduct.assoc R R R B B B
    (Algebra.TensorProduct.map (comulAlgHom R B) (.id R B) (comul b)) =
    Algebra.TensorProduct.map (.id R B) (comulAlgHom R B) (comul b) :=
  coassoc_apply b

variable (hV : IsTwist V)

include hV in
lemma twisted_coassoc (b : B) : TensorProduct.assoc R B B B ((twistedComul V).rTensor B (twistedComul V b)) =
    (twistedComul V).lTensor B (twistedComul V b) := by
  rw [rTensor_twistedComul, lTensor_twistedComul, twistedComul_apply]
  have h₁ : Algebra.TensorProduct.map (comulAlgHom R B) (.id R B) (V * comul b) =
      Algebra.TensorProduct.map (comulAlgHom R B) (.id R B) V *
        Algebra.TensorProduct.map (comulAlgHom R B) (.id R B) (comul b) := map_mul _ _ _
  have h₂ : Algebra.TensorProduct.map (.id R B) (comulAlgHom R B) (V * comul b) =
      Algebra.TensorProduct.map (.id R B) (comulAlgHom R B) V *
        Algebra.TensorProduct.map (.id R B) (comulAlgHom R B) (comul b) := map_mul _ _ _
  rw [h₁, h₂, ← mul_assoc, ← mul_assoc]
  refine (map_mul (Algebra.TensorProduct.assoc R R R B B B) _ _).trans ?_
  rw [hV.cocycle, map_comul_comul]

include hV in
lemma twisted_counit_left (b : B) : (counit (R := R) (A := B)).rTensor B (twistedComul V b) = 1 ⊗ₜ b := by
  have h (x : B ⊗[R] B) : (counit (R := R) (A := B)).rTensor B x =
      Algebra.TensorProduct.map (counitAlgHom R B) (.id R B) x := by
    induction x with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => rw [map_add, ha, hb, map_add]
  rw [h, twistedComul_apply, map_mul, hV.counit_left, one_mul, ← h]
  exact rTensor_counit_comul b

include hV in
lemma twisted_counit_right (b : B) : (counit (R := R) (A := B)).lTensor B (twistedComul V b) = b ⊗ₜ 1 := by
  have h (x : B ⊗[R] B) : (counit (R := R) (A := B)).lTensor B x =
      Algebra.TensorProduct.map (.id R B) (counitAlgHom R B) x := by
    induction x with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => rw [map_add, ha, hb, map_add]
  rw [h, twistedComul_apply, map_mul, hV.counit_right, one_mul, ← h]
  exact lTensor_counit_comul b

/-- The type `B`, with another coalgebra structure. -/
def TwistedBialgebra (_ : IsTwist V) : Type u := B

instance : AddCommGroup hV.TwistedBialgebra := inferInstanceAs (AddCommGroup B)
instance : Module R hV.TwistedBialgebra := inferInstanceAs (Module R B)

/-- The coalgebra structure `b ↦ V · Δ(b)`. -/
noncomputable instance : Coalgebra R hV.TwistedBialgebra where
  comul := (twistedComul V : B →ₗ[R] B ⊗[R] B)
  counit := (counit : B →ₗ[R] R)
  coassoc := LinearMap.ext fun b ↦ hV.twisted_coassoc b
  rTensor_counit_comp_comul := LinearMap.ext fun b ↦ hV.twisted_counit_left b
  lTensor_counit_comp_comul := LinearMap.ext fun b ↦ hV.twisted_counit_right b

instance [IsCocomm R B] : IsCocomm R hV.TwistedBialgebra where
  comm_comp_comul := LinearMap.ext fun (b : B) ↦ by
    change TensorProduct.comm R B B (V * comul b) = V * comul b
    have h (x : B ⊗[R] B) : TensorProduct.comm R B B x = Algebra.TensorProduct.comm R B B x := rfl
    rw [h, map_mul, hV.symm, ← h, comm_comul]

end Coalgebra

section Splitting

variable [Bialgebra R B] [IsCocomm R B] {V : B ⊗[R] B} (hV : IsTwist V)

/-- The dual of `B`, for the new coalgebra structure. -/
def DualAlg : Type u := WithConv (hV.TwistedBialgebra →ₗ[R] R)

noncomputable instance : CommRing hV.DualAlg := inferInstanceAs (CommRing (WithConv (hV.TwistedBialgebra →ₗ[R] R)))

noncomputable instance : Algebra R hV.DualAlg := inferInstanceAs (Algebra R (WithConv (hV.TwistedBialgebra →ₗ[R] R)))

/-- The elements of the dual are the linear forms on `B`. -/
noncomputable def dualEquiv : hV.DualAlg ≃ₗ[R] Module.Dual R B :=
  WithConv.linearEquiv R (hV.TwistedBialgebra →ₗ[R] R)

lemma dualEquiv_mul (φ ψ : hV.DualAlg) (b : B) : hV.dualEquiv (φ * ψ) b =
    LinearMap.mul' R R (TensorProduct.map (hV.dualEquiv φ) (hV.dualEquiv ψ) (V * comul b)) := rfl

lemma dualEquiv_one (b : B) : hV.dualEquiv 1 b = counit (R := R) b := rfl

variable [Module.Finite R B] [Module.Free R B]

instance : Module.Free R hV.DualAlg := Module.Free.of_equiv hV.dualEquiv.symm

instance : Module.Finite R hV.DualAlg := Module.Finite.equiv hV.dualEquiv.symm

end Splitting

section Splitting'

variable [HopfAlgebra R B] [IsCocomm R B] [Module.Finite R B] [Module.Free R B] {V : B ⊗[R] B} (hV : IsTwist V)

/-- The value at a point of an element of `R' ⊗ B`. -/
noncomputable def evPoint {R' R'' : Type u} [CommRing R'] [Algebra R R'] [CommRing R''] [Algebra R R''] [Algebra R' R'']
    [IsScalarTower R R' R''] (w : R' ⊗[R] B) (χ : B →ₐ[R] R'') : R'' :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R R' R'') χ (fun _ _ ↦ Commute.all _ _) w

/-- The product of two points of a bialgebra. -/
noncomputable def mulPoint {R'' : Type u} [CommRing R''] [Algebra R R''] (χ χ' : B →ₐ[R] R'') : B →ₐ[R] R'' :=
  (Algebra.TensorProduct.lift χ χ' fun _ _ ↦ Commute.all _ _).comp (comulAlgHom R B)

/-- The universal element of `R' ⊗ B`, where `R'` is the dual algebra. -/
noncomputable def universalElement : hV.DualAlg ⊗[R] B :=
  ∑ i, hV.dualEquiv.symm ((Module.Free.chooseBasis R B).coord i) ⊗ₜ Module.Free.chooseBasis R B i

variable {R'' : Type u} [CommRing R''] [Algebra R R''] [Algebra hV.DualAlg R''] [IsScalarTower R hV.DualAlg R'']

lemma evPoint_universalElement (χ : B →ₐ[R] R'') : evPoint hV.universalElement χ =
    ∑ i, algebraMap hV.DualAlg R'' (hV.dualEquiv.symm ((Module.Free.chooseBasis R B).coord i)) *
      χ (Module.Free.chooseBasis R B i) := by
  rw [evPoint, universalElement, map_sum]
  rfl

/-- A linear form, as an element of the dual algebra, in terms of the dual basis. -/
lemma sum_smul_coord (φ : hV.DualAlg) : ∑ i, hV.dualEquiv φ (Module.Free.chooseBasis R B i) •
    hV.dualEquiv.symm ((Module.Free.chooseBasis R B).coord i) = φ := by
  apply hV.dualEquiv.injective
  rw [map_sum]
  refine (Module.Free.chooseBasis R B).ext fun j ↦ ?_
  simp only [map_smul, LinearEquiv.apply_symm_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [Finsupp.single_eq_of_ne hij, mul_zero]) (by simp)]
  simp

omit hV [IsCocomm R B] in
lemma lift_apply_eq_sum (χ χ' : B →ₐ[R] R'') (x : B ⊗[R] B) :
    Algebra.TensorProduct.lift χ χ' (fun _ _ ↦ Commute.all _ _) x = ∑ i, ∑ j,
      LinearMap.mul' R R (TensorProduct.map ((Module.Free.chooseBasis R B).coord i)
        ((Module.Free.chooseBasis R B).coord j) x) • (χ (Module.Free.chooseBasis R B i) *
          χ' (Module.Free.chooseBasis R B j)) := by
  induction x with
  | zero => simp
  | tmul a b =>
    conv_lhs => rw [← (Module.Free.chooseBasis R B).sum_repr a, ← (Module.Free.chooseBasis R B).sum_repr b]
    simp only [Algebra.TensorProduct.lift_tmul, map_sum, map_smul, Finset.sum_mul_sum, TensorProduct.map_tmul,
      LinearMap.mul'_apply, Module.Basis.coord_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm]
  | add a b ha hb => simp only [map_add, ha, hb, add_smul, Finset.sum_add_distrib]

/-- The universal element trivializes the cocycle. -/
theorem evPoint_mul_evPoint (χ χ' : B →ₐ[R] R'') : evPoint hV.universalElement χ * evPoint hV.universalElement χ' =
    Algebra.TensorProduct.lift χ χ' (fun _ _ ↦ Commute.all _ _) V * evPoint hV.universalElement (mulPoint χ χ') := by
  set b := Module.Free.chooseBasis R B
  let e (i) : hV.DualAlg := hV.dualEquiv.symm (b.coord i)
  have hmul (i j) : e i * e j = ∑ k, LinearMap.mul' R R (TensorProduct.map (b.coord i) (b.coord j) (V * comul (b k))) • e k := by
    conv_lhs => rw [← hV.sum_smul_coord (e i * e j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dualEquiv_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hr (k) : Algebra.TensorProduct.lift χ χ' (fun _ _ ↦ Commute.all _ _) V * mulPoint χ χ' (b k) =
      ∑ i, ∑ j, LinearMap.mul' R R (TensorProduct.map (b.coord i) (b.coord j) (V * comul (b k))) • (χ (b i) * χ' (b j)) := by
    rw [← lift_apply_eq_sum, map_mul]
    rfl
  rw [evPoint_universalElement, evPoint_universalElement, evPoint_universalElement, Finset.sum_mul_sum, Finset.mul_sum]
  have h₁ : ∀ k, Algebra.TensorProduct.lift χ χ' (fun _ _ ↦ Commute.all _ _) V *
      (algebraMap hV.DualAlg R'' (e k) * mulPoint χ χ' (b k)) = ∑ i, ∑ j, algebraMap hV.DualAlg R'' (e k) *
      (LinearMap.mul' R R (TensorProduct.map (b.coord i) (b.coord j) (V * comul (b k))) • (χ (b i) * χ' (b j))) := by
    intro k
    rw [mul_left_comm, hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl fun k _ ↦ h₁ k]
  refine Eq.trans ?_ (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm)).symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change algebraMap hV.DualAlg R'' (e i) * χ (b i) * (algebraMap hV.DualAlg R'' (e j) * χ' (b j)) = _
  rw [mul_mul_mul_comm, ← map_mul, hmul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def (R := R) (A := hV.DualAlg), map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
  ring

/-- The universal element is invertible at each point. -/
theorem isUnit_evPoint (hVu : IsUnit V) (χ : B →ₐ[R] R'') : IsUnit (evPoint hV.universalElement χ) := by
  let χ' : B →ₐ[R] R'' := χ.comp (HopfAlgebra.antipodeAlgHom R B)
  have h₁ : mulPoint χ χ' = (Algebra.ofId R R'').comp (counitAlgHom R B) := by
    refine AlgHom.ext fun b ↦ ?_
    have h (x : B ⊗[R] B) : Algebra.TensorProduct.lift χ χ' (fun _ _ ↦ Commute.all _ _) x =
        χ (LinearMap.mul' R B ((HopfAlgebra.antipode R (A := B)).lTensor B x)) := by
      induction x with
      | zero => simp
      | tmul a b => simp [χ']
      | add a b ha hb => simp only [map_add, ha, hb]
    change Algebra.TensorProduct.lift χ χ' (fun _ _ ↦ Commute.all _ _) (comul b) = _
    rw [h, HopfAlgebra.mul_antipode_lTensor_comul_apply]
    simp [Algebra.ofId_apply]
  have h₂ : evPoint hV.universalElement ((Algebra.ofId R R'').comp (counitAlgHom R B)) = 1 := by
    rw [evPoint_universalElement]
    have h := congrArg (algebraMap hV.DualAlg R'') (hV.sum_smul_coord 1)
    rw [map_sum, RingHom.map_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualEquiv_one, Algebra.smul_def (R := R) (A := hV.DualAlg), map_mul, ← IsScalarTower.algebraMap_apply, mul_comm]
    rfl
  have h := hV.evPoint_mul_evPoint χ χ'
  rw [h₁, h₂, mul_one] at h
  refine isUnit_of_mul_isUnit_left (y := evPoint hV.universalElement χ') ?_
  rw [h]
  exact hVu.map _

omit [Module.Finite R B] [Module.Free R B] in
lemma nontrivial_dualAlg [Nontrivial R] : Nontrivial hV.DualAlg := by
  refine ⟨1, 0, fun h ↦ one_ne_zero (α := R) ?_⟩
  have := congrArg (fun φ ↦ hV.dualEquiv φ 1) h
  simp [dualEquiv_one] at this

end Splitting'

end IsTwist

/-- A symmetric cocycle can be normalized. -/
theorem isTwist_smul [Bialgebra R B] {V : B ⊗[R] B} (hVu : IsUnit V)
    (h : Algebra.TensorProduct.assoc R R R B B B ((V ⊗ₜ 1) * Algebra.TensorProduct.map (comulAlgHom R B) (.id R B) V) =
      (1 ⊗ₜ V) * Algebra.TensorProduct.map (.id R B) (comulAlgHom R B) V)
    (hs : Algebra.TensorProduct.comm R B B V = V) : ∃ c : Rˣ, IsTwist (c • V) := by
  -- the value at the pair of unit points
  let ε₂ : B ⊗[R] B →ₐ[R] R := Algebra.TensorProduct.lift (counitAlgHom R B) (counitAlgHom R B) fun _ _ ↦ Commute.all _ _
  let ℓ : B ⊗[R] B →ₐ[R] B := Algebra.TensorProduct.lift ((Algebra.ofId R B).comp (counitAlgHom R B)) (.id R B)
    fun _ _ ↦ Commute.all _ _
  let ℓ₃ : B ⊗[R] (B ⊗[R] B) →ₐ[R] B := Algebra.TensorProduct.lift ((Algebra.ofId R B).comp (counitAlgHom R B)) ℓ
    fun _ _ ↦ Commute.all _ _
  have hcounit (b : B) : ℓ (comul b) = b := by
    have e (x : B ⊗[R] B) : ℓ x = Algebra.TensorProduct.lid R B ((counit (R := R) (A := B)).rTensor B x) := by
      induction x with
      | zero => simp
      | tmul a c => simp [ℓ, Algebra.ofId_apply, Algebra.smul_def]
      | add a c ha hc => rw [map_add, ha, hc, map_add, map_add]
    rw [e, rTensor_counit_comul]
    simp
  have e₁ : ℓ₃ (Algebra.TensorProduct.assoc R R R B B B (V ⊗ₜ 1)) = algebraMap R B (ε₂ V) := by
    have e (x : B ⊗[R] B) : ℓ₃ (Algebra.TensorProduct.assoc R R R B B B (x ⊗ₜ 1)) = algebraMap R B (ε₂ x) := by
      induction x with
      | zero => simp
      | tmul a c => simp [ℓ₃, ℓ, ε₂, Algebra.ofId_apply]
      | add a c ha hc => rw [TensorProduct.add_tmul, map_add, map_add, map_add, ha, hc, map_add]
    exact e V
  have e₂ : ℓ₃ (Algebra.TensorProduct.assoc R R R B B B (Algebra.TensorProduct.map (comulAlgHom R B) (.id R B) V)) = ℓ V := by
    have e (x : B ⊗[R] B) : ℓ₃ (Algebra.TensorProduct.assoc R R R B B B
        (Algebra.TensorProduct.map (comulAlgHom R B) (.id R B) x)) = ℓ x := by
      induction x with
      | zero => simp
      | tmul a c =>
        have e' (y : B ⊗[R] B) : ℓ₃ (Algebra.TensorProduct.assoc R R R B B B (y ⊗ₜ c)) = ℓ (ℓ y ⊗ₜ c) := by
          induction y with
          | zero => simp
          | tmul a' c' => simp [ℓ₃, ℓ, Algebra.ofId_apply, mul_assoc]
          | add a' c' ha hc => rw [TensorProduct.add_tmul, map_add, map_add, ha, hc, map_add, TensorProduct.add_tmul, map_add]
        simp only [Algebra.TensorProduct.map_tmul, comulAlgHom_apply, AlgHom.id_apply]
        rw [e', hcounit]
      | add a c ha hc => rw [map_add, map_add, map_add, ha, hc, map_add]
    exact e V
  have e₃ : ℓ₃ (1 ⊗ₜ V) = ℓ V := by simp [ℓ₃]
  have e₄ : ℓ₃ (Algebra.TensorProduct.map (.id R B) (comulAlgHom R B) V) = ℓ V := by
    have e (x : B ⊗[R] B) : ℓ₃ (Algebra.TensorProduct.map (.id R B) (comulAlgHom R B) x) = ℓ x := by
      induction x with
      | zero => simp
      | tmul a c =>
        simp only [Algebra.TensorProduct.map_tmul, comulAlgHom_apply, AlgHom.id_apply]
        simp [ℓ₃, hcounit, ℓ, Algebra.ofId_apply]
      | add a c ha hc => rw [map_add, map_add, ha, hc, map_add]
    exact e V
  have hℓu : IsUnit (ℓ V) := hVu.map ℓ
  have hℓ : ℓ V = algebraMap R B (ε₂ V) := by
    have := congrArg ℓ₃ h
    rw [map_mul, map_mul, map_mul, e₁, e₂, e₃, e₄] at this
    exact (hℓu.mul_right_cancel this).symm
  have hcu : IsUnit (ε₂ V) := hVu.map ε₂
  obtain ⟨c, hc⟩ := hcu
  have hmap (x : B ⊗[R] B) : Algebra.TensorProduct.map (counitAlgHom R B) (.id R B) x = 1 ⊗ₜ ℓ x := by
    induction x with
    | zero => simp
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, counitAlgHom_apply, AlgHom.id_apply, ℓ, Algebra.TensorProduct.lift_tmul,
        AlgHom.comp_apply, Algebra.ofId_apply]
      rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add a b ha hb => rw [map_add, ha, hb, map_add, TensorProduct.tmul_add]
  have hleft : Algebra.TensorProduct.map (counitAlgHom R B) (.id R B) ((c⁻¹ : Rˣ) • V) = 1 := by
    have e : (c⁻¹ : Rˣ) • V = ((c⁻¹ : Rˣ) : R) • V := rfl
    rw [e, map_smul, hmap, hℓ, ← hc, ← TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one, smul_smul, Units.inv_mul,
      one_smul]
    rfl
  have hsymm : Algebra.TensorProduct.comm R B B ((c⁻¹ : Rˣ) • V) = (c⁻¹ : Rˣ) • V := by
    have e : (c⁻¹ : Rˣ) • V = ((c⁻¹ : Rˣ) : R) • V := rfl
    rw [e, map_smul, hs]
  refine ⟨c⁻¹, ?_, hsymm, hleft, ?_⟩
  · have e : (c⁻¹ : Rˣ) • V = ((c⁻¹ : Rˣ) : R) • V := rfl
    rw [e, map_smul, map_smul, ← TensorProduct.smul_tmul', smul_mul_smul_comm, map_smul, h, TensorProduct.tmul_smul,
      smul_mul_smul_comm]
  · have e (x : B ⊗[R] B) : Algebra.TensorProduct.map (.id R B) (counitAlgHom R B) (Algebra.TensorProduct.comm R B B x) =
        Algebra.TensorProduct.comm R R B (Algebra.TensorProduct.map (counitAlgHom R B) (.id R B) x) := by
      induction x with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    rw [← hsymm, e, hleft, map_one]
