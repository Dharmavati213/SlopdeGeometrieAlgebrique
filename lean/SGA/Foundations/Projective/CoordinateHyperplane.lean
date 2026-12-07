/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.PlaneModelFamily
import SGA.Foundations.Projective.ProjectiveSpaceSpec

/-!
# The last coordinate hyperplane of projective space

Let `R` be a ring. The map `R[x₀, …, x_{r+1}] ⟶ R[x₀, …, x_r]` that sends `x_{r+1}` to `0` gives a closed immersion
`Proj R[x₀, …, x_r] ⟶ Proj R[x₀, …, x_{r+1}]` over `Spec R` (`coordinateHyperplane`). Its image contains the complement
of `D₊(x_{r+1})` (`compl_basicOpen_subset_range`).
-/

noncomputable section

open CategoryTheory MvPolynomial HomogeneousLocalization

namespace AlgebraicGeometry.IndexedProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable (r : ℕ) (R : Type) [CommRing R]

/-- The last coordinate is sent to `0`, the others to themselves. -/
def hyperplaneVar : Fin (r + 2) → MvPolynomial (Fin (r + 1)) R := Fin.snoc X 0

lemma hyperplaneVar_castSucc (i : Fin (r + 1)) : hyperplaneVar r R i.castSucc = X i := by
  simp [hyperplaneVar]

lemma hyperplaneVar_last : hyperplaneVar r R (Fin.last (r + 1)) = 0 := by
  simp [hyperplaneVar]

lemma hyperplaneVar_mem (i : Fin (r + 2)) : (hyperplaneVar r R i).IsHomogeneous 1 := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rw [hyperplaneVar_last]
    exact isHomogeneous_zero _ _ _
  · rw [hyperplaneVar_castSucc]
    exact isHomogeneous_X _ _

/-- The graded map `R[x₀, …, x_{r+1}] ⟶ R[x₀, …, x_r]`, `x_{r+1} ↦ 0`. -/
def hyperplaneMap : grading (Fin (r + 2)) R →+*ᵍ grading (Fin (r + 1)) R where
  toRingHom := (aeval (hyperplaneVar r R)).toRingHom
  map_mem {n p} hp := by
    have h := (mem_grading.mp hp).aeval (hyperplaneVar r R) (hyperplaneVar_mem r R)
    rw [one_mul] at h
    exact mem_grading.mpr h

lemma hyperplaneMap_apply (p : MvPolynomial (Fin (r + 2)) R) :
    hyperplaneMap r R p = aeval (hyperplaneVar r R) p :=
  rfl

/-- The inclusion `R[x₀, …, x_r] ⟶ R[x₀, …, x_{r+1}]`. -/
def hyperplaneSection : grading (Fin (r + 1)) R →+*ᵍ grading (Fin (r + 2)) R where
  toRingHom := (rename Fin.castSucc).toRingHom
  map_mem hp := mem_grading.mpr ((mem_grading.mp hp).rename_isHomogeneous)

lemma hyperplaneSection_apply (p : MvPolynomial (Fin (r + 1)) R) :
    hyperplaneSection r R p = rename Fin.castSucc p :=
  rfl

lemma hyperplaneMap_hyperplaneSection (p : MvPolynomial (Fin (r + 1)) R) :
    hyperplaneMap r R (hyperplaneSection r R p) = p := by
  rw [hyperplaneMap_apply, hyperplaneSection_apply, aeval_rename]
  have h : hyperplaneVar r R ∘ Fin.castSucc = X := funext (hyperplaneVar_castSucc r R)
  rw [h, aeval_X_left_apply]

/-- A polynomial differs from its restriction to the hyperplane by a multiple of the last coordinate. -/
lemma sub_hyperplaneSection_mem (p : MvPolynomial (Fin (r + 2)) R) :
    p - hyperplaneSection r R (hyperplaneMap r R p) ∈ Ideal.span {X (Fin.last (r + 1))} := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have h : (Ideal.Quotient.mkₐ R (Ideal.span {(X (Fin.last (r + 1)) : MvPolynomial (Fin (r + 2)) R)})) =
      ((Ideal.Quotient.mkₐ R _).comp ((rename Fin.castSucc).comp (aeval (hyperplaneVar r R)))) := by
    refine algHom_ext fun i ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [AlgHom.comp_apply, aeval_X, hyperplaneVar_last, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    · simp only [AlgHom.comp_apply, aeval_X, hyperplaneVar_castSucc, rename_X]
  exact congrArg (fun f ↦ f p) h

lemma irrelevant_le_map_hyperplaneMap :
    HomogeneousIdeal.irrelevant (grading (Fin (r + 1)) R) ≤
      (HomogeneousIdeal.irrelevant (grading (Fin (r + 2)) R)).map (hyperplaneMap r R) := by
  rw [← toIdeal_le_toIdeal_iff]
  refine (irrelevant_le_span_X (Fin (r + 1)) R).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  have h : X j = hyperplaneMap r R (X j.castSucc) := by
    rw [hyperplaneMap_apply, aeval_X, hyperplaneVar_castSucc]
  rw [h]
  exact Ideal.mem_map_of_mem _ (X_mem_irrelevant _ R _)

/-- The last coordinate hyperplane `Proj R[x₀, …, x_r] ⟶ Proj R[x₀, …, x_{r+1}]`. -/
def coordinateHyperplane : Proj (grading (Fin (r + 1)) R) ⟶ Proj (grading (Fin (r + 2)) R) :=
  Proj.map (hyperplaneMap r R) (irrelevant_le_map_hyperplaneMap r R)

instance isClosedImmersion_coordinateHyperplane : IsClosedImmersion (coordinateHyperplane r R) :=
  Proj.isClosedImmersion_map' _ (fun p ↦ ⟨_, hyperplaneMap_hyperplaneSection r R p⟩) _

/-- The image of the hyperplane contains the complement of `D₊(x_{r+1})`. -/
theorem compl_basicOpen_subset_range :
    ((Proj.basicOpen (grading (Fin (r + 2)) R) (X (Fin.last (r + 1))) : (Proj (grading (Fin (r + 2)) R)).Opens) :
      Set (Proj (grading (Fin (r + 2)) R)))ᶜ ⊆ Set.range (coordinateHyperplane r R) := by
  intro p hp
  let q : ProjectiveSpectrum (grading (Fin (r + 2)) R) := p
  have hX : X (Fin.last (r + 1)) ∈ q.asHomogeneousIdeal := by
    by_contra h
    exact hp h
  have hspan (a : MvPolynomial (Fin (r + 2)) R) (ha : a ∈ Ideal.span {X (Fin.last (r + 1))}) :
      a ∈ q.asHomogeneousIdeal :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX)) ha
  have key (a : MvPolynomial (Fin (r + 2)) R) :
      hyperplaneSection r R (hyperplaneMap r R a) ∈ q.asHomogeneousIdeal ↔ a ∈ q.asHomogeneousIdeal := by
    have h : a - hyperplaneSection r R (hyperplaneMap r R a) ∈ q.asHomogeneousIdeal.toIdeal :=
      hspan _ (sub_hyperplaneSection_mem r R a)
    constructor
    · intro h'
      have := q.asHomogeneousIdeal.toIdeal.add_mem h h'
      rwa [sub_add_cancel] at this
    · intro h'
      have := q.asHomogeneousIdeal.toIdeal.sub_mem h' h
      rwa [sub_sub_cancel] at this
  have hprime := q.isPrime
  let q' : ProjectiveSpectrum (grading (Fin (r + 1)) R) :=
    { asHomogeneousIdeal := q.asHomogeneousIdeal.comap (hyperplaneSection r R)
      isPrime := inferInstance
      not_irrelevant_le := fun hle ↦ q.not_irrelevant_le (by
        rw [← toIdeal_le_toIdeal_iff]
        refine (irrelevant_le_span_X (Fin (r + 2)) R).trans (Ideal.span_le.mpr ?_)
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · exact hX
        · have h := hle (X_mem_irrelevant _ R i)
          have h' : hyperplaneSection r R (X i) ∈ q.asHomogeneousIdeal := h
          rwa [hyperplaneSection_apply, rename_X] at h') }
  refine ⟨q', ?_⟩
  refine ProjectiveSpectrum.ext (HomogeneousIdeal.ext' fun i a _ ↦ ?_)
  exact key a

variable {R} in
lemma hyperplane_awayC_eq_mk {n : ℕ} {t : MvPolynomial (Fin n) R} (ht : t ∈ grading (Fin n) R 1) (a : R) :
    awayC t a = Away.mk (grading (Fin n) R) ht 0 (C a)
      (show C a ∈ grading (Fin n) R (0 • 1) from zero_smul ℕ 1 ▸ isHomogeneous_C (Fin n) a) := by
  apply val_injective
  refine (val_awayC a).trans (Eq.trans ?_ (Away.val_mk _ _ _ _ _).symm)
  rw [← Localization.mk_one_eq_algebraMap]
  congr 1

lemma hyperplane_map_awayC (i : Fin (r + 2)) (a : R) :
    Away.map (hyperplaneMap r R) (X i) (awayC (X i) a) = awayC (hyperplaneMap r R (X i)) a := by
  refine (congrArg _ (hyperplane_awayC_eq_mk (X_mem_grading i) a)).trans ((Away.map_mk _ _ _ _ _ _).trans
    (Eq.trans ?_ (hyperplane_awayC_eq_mk ((hyperplaneMap r R).2 (X_mem_grading i)) a).symm))
  apply val_injective
  refine (Away.val_mk _ _ _ _ _).trans (Eq.trans ?_ (Away.val_mk _ _ _ _ _).symm)
  congr 1
  exact aeval_C _ a

lemma awayι_coordinateHyperplane_projToSpec (i : Fin (r + 2)) :
    Proj.awayι (grading (Fin (r + 1)) R) (hyperplaneMap r R (X i)) ((hyperplaneMap r R).2 (X_mem_grading i)) one_pos ≫
      coordinateHyperplane r R ≫ projToSpec (Fin (r + 2)) R =
    Proj.awayι (grading (Fin (r + 1)) R) (hyperplaneMap r R (X i)) ((hyperplaneMap r R).2 (X_mem_grading i)) one_pos ≫
      projToSpec (Fin (r + 1)) R := by
  rw [coordinateHyperplane, Proj.awayι_comp_map_assoc (hyperplaneMap r R) _ one_pos (X i) (X_mem_grading i),
    awayι_projToSpec (X_mem_grading i), awayι_projToSpec, ← Spec.map_comp]
  have h : (Away.map (hyperplaneMap r R) (X i)).comp (awayC (X i)) = awayC (hyperplaneMap r R (X i)) :=
    RingHom.ext fun a ↦ hyperplane_map_awayC r R i a
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) h

/-- The hyperplane is compatible with the projections to `Spec R`. -/
theorem coordinateHyperplane_projToSpec :
    coordinateHyperplane r R ≫ projToSpec (Fin (r + 2)) R = projToSpec (Fin (r + 1)) R := by
  refine ((Proj.affineOpenCoverOfIrrelevantLESpan (grading (Fin (r + 1)) R) (fun i ↦ hyperplaneMap r R (X i))
    (fun i ↦ (hyperplaneMap r R).2 (X_mem_grading i)) (fun _ ↦ one_pos) ?_).openCover).hom_ext _ _
      fun i ↦ awayι_coordinateHyperplane_projToSpec r R i
  refine (irrelevant_le_span_X (Fin (r + 1)) R).trans (Ideal.span_mono ?_)
  rintro _ ⟨j, rfl⟩
  refine ⟨j.castSucc, ?_⟩
  change hyperplaneMap r R (X j.castSucc) = X j
  rw [hyperplaneMap_apply, aeval_X, hyperplaneVar_castSucc]

end AlgebraicGeometry.IndexedProjectiveSpace
