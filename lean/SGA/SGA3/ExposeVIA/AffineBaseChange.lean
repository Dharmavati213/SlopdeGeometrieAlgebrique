/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import SGA.SGA3.ExposeIX.Infinitesimal

/-!
# The base change of an affine group scheme, as the spectrum of a Hopf algebra

* `baseChangeSpecGrp`: the base change to `R'` of the spectrum of a Hopf algebra `C` over `R` is the spectrum of the Hopf algebra `R' ⊗ C` over `R'`.

SGA 3 uses this everywhere, for example in Exposés VI_A, VI_B and XVII.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj TensorProduct GroupPoints
open SGA.SGA3.ExposeIX

namespace SGA.SGA3.ExposeVIA

variable (R R' C : Type u) [CommRing R] [CommRing R'] [Algebra R R'] [CommRing C] [HopfAlgebra R C]

/-- The point of the base change with values in `R' ⊗ C`. -/
noncomputable def baseChangePoint : (specGrp R' (R' ⊗[R] C)).X ⟶ ((GroupScheme.baseChange (specBase R R')).obj (specGrp R C)).X :=
  groupBasePoints (R' := R') (specGrp R C) (R' ⊗[R] C) (specPt (Algebra.TensorProduct.includeRight : C →ₐ[R] R' ⊗[R] C))

lemma isMonHom_baseChangePoint : IsMonHom (baseChangePoint R R' C) := by
  refine isMonHom_of_pt_comul _ ?_
  let i : C →ₐ[R] R' ⊗[R] C := Algebra.TensorProduct.includeRight
  let B := (R' ⊗[R] C) ⊗[R'] (R' ⊗[R] C)
  let iL : R' ⊗[R] C →ₐ[R'] B := Algebra.TensorProduct.includeLeft
  let iR : R' ⊗[R] C →ₐ[R'] B := Algebra.TensorProduct.includeRight
  have h1 : pt (algPoints _) (Bialgebra.comulAlgHom R' (R' ⊗[R] C)) (baseChangePoint R R' C) =
      groupBasePoints (R' := R') (specGrp R C) B (specPt (((Bialgebra.comulAlgHom R' (R' ⊗[R] C)).restrictScalars R).comp i)) := by
    rw [← pt_specPt, groupBasePoints_pt]
    rfl
  have h2 : pt (algPoints _) iL (baseChangePoint R R' C) = groupBasePoints (R' := R') (specGrp R C) B (specPt ((iL.restrictScalars R).comp i)) := by
    rw [← pt_specPt, groupBasePoints_pt]
    rfl
  have h3 : pt (algPoints _) iR (baseChangePoint R R' C) = groupBasePoints (R' := R') (specGrp R C) B (specPt ((iR.restrictScalars R).comp i)) := by
    rw [← pt_specPt, groupBasePoints_pt]
    rfl
  refine h1.trans (Eq.trans ?_ (congrArg₂ _ h2 h3).symm)
  refine Eq.trans ?_ (map_mul (groupBasePoints (R' := R') (specGrp R C) B) _ _)
  refine congrArg _ ?_
  have h4 : (specPt ((iL.restrictScalars R).comp i) : Pt (algPoints (specGrp R C).X) B) * specPt ((iR.restrictScalars R).comp i) =
      specPt (Algebra.TensorProduct.lift ((iL.restrictScalars R).comp i) ((iR.restrictScalars R).comp i) (fun _ _ ↦ Commute.all _ _) |>.comp
        (Bialgebra.comulAlgHom R C)) := by
    refine (map_mul (Spec.mapMulEquiv (R := R) (S := C) (T := B)) (WithConv.toConv ((iL.restrictScalars R).comp i))
      (WithConv.toConv ((iR.restrictScalars R).comp i))).symm.trans ?_
    refine congrArg _ (WithConv.ofConv_injective (AlgHom.ext fun c ↦ ?_))
    exact AlgHom.convMul_apply _ _ c
  rw [h4]
  refine congrArg _ (AlgHom.ext fun c ↦ ?_)
  change Coalgebra.comul (R := R') ((1 : R') ⊗ₜ[R] c) =
    Algebra.TensorProduct.lift ((iL.restrictScalars R).comp i) ((iR.restrictScalars R).comp i) (fun _ _ ↦ Commute.all _ _) (Coalgebra.comul (R := R) c)
  rw [TensorProduct.comul_tmul]
  have h5 (z : C ⊗[R] C) : TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R' R R' R' R' C C (Coalgebra.comul (R := R') (1 : R') ⊗ₜ[R] z) =
      Algebra.TensorProduct.lift ((iL.restrictScalars R).comp i) ((iR.restrictScalars R).comp i) (fun _ _ ↦ Commute.all _ _) z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul]
      change _ = (((1 : R') ⊗ₜ[R] a) ⊗ₜ[R'] (1 : R' ⊗[R] C)) * ((1 : R' ⊗[R] C) ⊗ₜ[R'] ((1 : R') ⊗ₜ[R] b))
      rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul, Bialgebra.comul_one]
      rfl
  exact h5 _

lemma isIso_baseChangePoint_left : IsIso (baseChangePoint R R' C).left := by
  let a : CommRingCat.of R ⟶ .of R' := CommRingCat.ofHom (algebraMap R R')
  let b : CommRingCat.of R ⟶ .of C := CommRingCat.ofHom (algebraMap R C)
  let c : CommRingCat.of R' ⟶ .of (R' ⊗[R] C) := CommRingCat.ofHom (algebraMap R' _)
  let d : CommRingCat.of C ⟶ .of (R' ⊗[R] C) := CommRingCat.ofHom (Algebra.TensorProduct.includeRight : C →ₐ[R] R' ⊗[R] C).toRingHom
  have h : IsPushout a b c d := CommRingCat.isPushout_tensorProduct R R' C
  have h' : IsPullback (Spec.map d) (Spec.map c) (Spec.map b) (Spec.map a) := (isPullback_SpecMap_of_isPushout _ _ _ _ h).flip
  have e : (baseChangePoint R R' C).left = h'.isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · refine (groupBasePoints_left_fst (R' := R') (specGrp R C) _).trans ?_
      exact h'.isoPullback_hom_fst.symm
    · refine (Over.w (baseChangePoint R R' C)).trans ?_
      exact h'.isoPullback_hom_snd.symm
  rw [e]
  infer_instance

/-- The base change to `R'` of the spectrum of a Hopf algebra `C` over `R` is the spectrum of the Hopf algebra `R' ⊗ C` over `R'`. -/
noncomputable def baseChangeSpecGrp : specGrp R' (R' ⊗[R] C) ≅ (GroupScheme.baseChange (specBase R R')).obj (specGrp R C) := by
  have i1 : IsIso ((Over.forget _).map (baseChangePoint R R' C)) := isIso_baseChangePoint_left R R' C
  have i2 : IsIso (baseChangePoint R R' C) := isIso_of_reflects_iso _ (Over.forget _)
  have i3 := isMonHom_baseChangePoint R R' C
  exact Grp.mkIso (asIso (baseChangePoint R R' C)) i3.one_hom i3.mul_hom

end SGA.SGA3.ExposeVIA
