/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.PlaneModelCurve
import SGA.SGA1.ExposeX.SteinEtale
import SGA.SGA1.ExposeXI.ProjectiveSpaceSimplyConnected

/-!
# Projective space over a ring

Let `R` be a ring and `σ` a finite set. The structure morphism `Proj R[σ] ⟶ Spec R`:

* commutes with base change (`isPullback_projToSpec`);
* is proper (`isProper_projToSpec`), and separable if `R` is an algebra over an algebraically closed
  field (`isSeparable_projToSpec`);
* has simply connected geometric fibres if `σ` has at least two elements
  (`isSimplyConnected_pullback_projToSpec`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
  AlgebraicGeometry.IndexedProjectiveSpace

namespace SGA.SGA1.ExposeXI.ProjectiveSpace

variable (σ : Type u) {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')

variable {σ} in
lemma awayC_eq_mk {t : MvPolynomial σ R} (ht : t ∈ grading σ R 1) (r : R) :
    awayC t r = Away.mk (grading σ R) ht 0 (C r)
      (show C r ∈ grading σ R (0 • 1) from zero_smul ℕ 1 ▸ isHomogeneous_C σ r) := by
  apply val_injective
  refine (val_awayC r).trans (Eq.trans ?_ (Away.val_mk _ _ _ _ _).symm)
  rw [← Localization.mk_one_eq_algebraMap]
  congr 1

variable {σ} in
lemma awayMap_awayC (i : σ) (r : R) : Away.map (gradingMap σ φ) (X i) (awayC (X i) r) =
    awayC (gradingMap σ φ (X i)) (φ r) := by
  refine (congrArg _ (awayC_eq_mk (X_mem_grading i) r)).trans ((Away.map_mk _ _ _ _ _ _).trans
    (Eq.trans ?_ (awayC_eq_mk ((gradingMap σ φ).2 (X_mem_grading i)) (φ r)).symm))
  apply val_injective
  refine (Away.val_mk _ _ _ _ _).trans (Eq.trans ?_ (Away.val_mk _ _ _ _ _).symm)
  congr 1
  exact map_C φ r

variable {σ} in
lemma awayι_projMap_projToSpec (i : σ) :
    Proj.awayι (grading σ R') (gradingMap σ φ (X i)) ((gradingMap σ φ).2 (X_mem_grading i)) one_pos ≫
      Proj.map (gradingMap σ φ) (irrelevant_le_map φ) ≫ projToSpec σ R =
    Proj.awayι (grading σ R') (gradingMap σ φ (X i)) ((gradingMap σ φ).2 (X_mem_grading i)) one_pos ≫
      projToSpec σ R' ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [Proj.awayι_comp_map_assoc (gradingMap σ φ) _ one_pos (X i) (X_mem_grading i),
    awayι_projToSpec (X_mem_grading i), ← Category.assoc, awayι_projToSpec, ← Spec.map_comp,
    ← Spec.map_comp]
  have h : (Away.map (gradingMap σ φ) (X i)).comp (awayC (X i)) =
      (awayC (gradingMap σ φ (X i))).comp φ := RingHom.ext fun r ↦ awayMap_awayC φ i r
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) h

lemma projMap_projToSpec : Proj.map (gradingMap σ φ) (irrelevant_le_map φ) ≫ projToSpec σ R =
    projToSpec σ R' ≫ Spec.map (CommRingCat.ofHom φ) := by
  refine ((Proj.affineOpenCoverOfIrrelevantLESpan (grading σ R') (fun i ↦ gradingMap σ φ (X i))
    (fun i ↦ (gradingMap σ φ).2 (X_mem_grading i)) (fun _ ↦ one_pos) ?_).openCover).hom_ext _ _
      fun i ↦ awayι_projMap_projToSpec φ i
  refine (irrelevant_le_span_X σ R').trans (Ideal.span_mono ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨j, map_X_eq j φ⟩

lemma projToProjInt_comp : Proj.map (gradingMap σ φ) (irrelevant_le_map φ) ≫ projToProjInt σ R =
    projToProjInt σ R' := by
  have h : (gradingMap σ φ).comp (gradingMap σ (intCast R)) = gradingMap σ (intCast R') := by
    apply DFunLike.ext
    intro p
    change MvPolynomial.map φ (MvPolynomial.map (intCast R) p) = MvPolynomial.map (intCast R') p
    rw [MvPolynomial.map_map]
    have hz : φ.comp (intCast R) = intCast R' := RingHom.ext fun z ↦ by simp [intCast]
    rw [hz]
  rw [projToProjInt, projToProjInt, ← Proj.map_comp]
  congr 1

/-- EGA II 4.1.1: projective space commutes with base change. -/
theorem isPullback_projToSpec : IsPullback (Proj.map (gradingMap σ φ) (irrelevant_le_map φ))
    (projToSpec σ R') (projToSpec σ R) (Spec.map (CommRingCat.ofHom φ)) := by
  refine IsPullback.of_right (h₁₂ := projToProjInt σ R) (v₁₃ := terminal.from _)
    (h₂₂ := terminal.from _) ?_ (projMap_projToSpec σ φ) isPullback_proj
  rw [projToProjInt_comp, terminal.comp_from]
  exact isPullback_proj

instance isProper_projToSpec [Finite σ] : IsProper (projToSpec σ R) :=
  MorphismProperty.of_isPullback (P := @IsProper) (isPullback_proj (σ := σ) (R := R)) inferInstance

/-- Projective space over an algebra over an algebraically closed field is separable (X.1.1). -/
theorem isSeparable_projToSpec (k : Type u) [Field k] [IsAlgClosed k] [Algebra k R] :
    ExposeX.IsSeparable (projToSpec σ R) := by
  have : AlgebraicGeometry.IsReduced (Proj (grading σ k)) :=
    Proj.isReduced_of_isDomain (grading σ k)
  have : ExposeX.IsSeparable (projToSpec σ k) :=
    (ExposeX.isSeparable_iff_of_field _).mpr (GeometricallyReduced.of_perfectField _)
  have H := isPullback_projToSpec σ (algebraMap k R)
  have : Flat (projToSpec σ R) := MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyReduced (projToSpec σ R) := MorphismProperty.of_isPullback H inferInstance
  exact ⟨⟩

/-- XI.1.1: the geometric fibres of projective space are simply connected. -/
theorem isSimplyConnected_pullback_projToSpec [Finite σ] [Nontrivial σ] (K : Type u) [Field K]
    [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of R)) :
    IsSimplyConnected (pullback (projToSpec σ R) t) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  let e := (isPullback_projToSpec σ φ.hom).isoPullback
  exact isSimplyConnected_of_iso e (isSimplyConnected_proj K σ)

end SGA.SGA1.ExposeXI.ProjectiveSpace
