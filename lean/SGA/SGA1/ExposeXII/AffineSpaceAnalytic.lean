/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GrauertRemmertAlgebraicRamified
import SGA.SGA1.ExposeXII.AnalyticUniversal

/-!
# The analytic space of affine space

The analytic space of `𝔸ⁿ = Spec ℂ[x₁, …, xₙ]` is `ℂⁿ`, the local model without equations.

* `AffineSpace.iso`: the isomorphism.
* `AffineSpace.mem_basicOpen_iff`: a point `z ∈ ℂⁿ` goes to the open subset `f ≠ 0` of `𝔸ⁿ` if and only if `f(z) ≠ 0`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII.AffineSpace

open AnalyticGluing AffineAnalytification

/-- The polynomial ring. -/
abbrev Poly (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

/-- No equations. -/
abbrev noEq (n : ℕ) : Fin 0 → Poly n := Fin.elim0

/-- The analytic space `ℂⁿ`. -/
abbrev model (n : ℕ) : LocalModelData ℂ (Fin n → ℂ) := polynomialModel (noEq n)

lemma mem_zeroSet (n : ℕ) (z : Fin n → ℂ) : z ∈ (model n).zeroSet := by
  rw [polynomialModel_zeroSet]
  exact fun i ↦ i.elim0

/-- The points of `ℂⁿ`. -/
def point {n : ℕ} (z : Fin n → ℂ) : (model n).zeroSet := ⟨z, mem_zeroSet n z⟩

/-- Affine space. -/
abbrev space (n : ℕ) : Scheme.{0} := Spec (.of (Poly n))

instance overSpec (n : ℕ) : (space n).Over (Spec (.of ℂ)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly n)))⟩

instance (n : ℕ) : LocallyOfFiniteType (space n ↘ Spec (.of ℂ)) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType ℂ (MvPolynomial (Fin n) ℂ))))

instance (n : ℕ) : IsSeparated (space n ↘ Spec (.of ℂ)) :=
  inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly n)))))

instance (n : ℕ) : IsNormal (space n) := by
  have : IsIntegrallyClosed (Poly n) := inferInstance
  exact isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed (Poly n))

lemma span_range_noEq (n : ℕ) : Ideal.span (Set.range (noEq n)) = ⊥ := by
  rw [Set.range_eq_empty, Ideal.span_empty]

/-- The presentation without equations. -/
def presentation (n : ℕ) : PresentedAlgebra (noEq n) ≃ₐ[ℂ] Poly n :=
  (Ideal.quotientEquivAlgOfEq ℂ (span_range_noEq n)).trans (AlgEquiv.quotientBot ℂ (Poly n))

lemma presentation_mk (n : ℕ) (f : Poly n) : presentation n (Ideal.Quotient.mk _ f) = f := rfl

lemma presentation_symm (n : ℕ) (f : Poly n) : (presentation n).symm f = Ideal.Quotient.mk _ f := by
  rw [AlgEquiv.symm_apply_eq, presentation_mk]

instance (n : ℕ) : Algebra.FinitePresentation ℂ (Poly n) :=
  inferInstanceAs (Algebra.FinitePresentation ℂ (MvPolynomial (Fin n) ℂ))

/-- The analytic space of affine space is `ℂⁿ`. -/
def iso (n : ℕ) : (model n).toLocallyRingedSpace ≅ analyticSpace (space n) :=
  (affineAnalytificationIso ℂ (Poly n) (noEq n) (presentation n)).symm ≪≫
    (representsAnalytic_affineToSpec ℂ (Poly n)).iso (representsAnalytic_toScheme (X := space n))

lemma iso_hom_toScheme (n : ℕ) : (iso n).hom ≫ toScheme (space n) =
    toSpec (noEq n) ≫ Spec.locallyRingedSpaceMap (CommRingCat.ofHom (presentation n).symm.toRingHom) := by
  have h1 := (representsAnalytic_affineToSpec ℂ (Poly n)).iso_hom_comp (representsAnalytic_toScheme (X := space n))
  have h2 := affineAnalytificationIso_hom_comp_toSpec ℂ (Poly n) (noEq n) (presentation n)
  rw [iso, Iso.trans_hom, Category.assoc, Iso.symm_hom]
  refine (congrArg ((affineAnalytificationIso ℂ (Poly n) (noEq n) (presentation n)).inv ≫ ·) h1).trans ?_
  rw [← h2, Iso.inv_hom_id_assoc]

/-- The isomorphism is an isomorphism over `ℂ`. -/
lemma iso_hom_structureMorphism (n : ℕ) : (iso n).hom ≫ structureMorphism (space n) = (model n).toSpecField := by
  have h1 : (iso n).hom ≫ structureMorphism (space n) = ((iso n).hom ≫ toScheme (space n)) ≫ overLRS (space n) :=
    (Category.assoc _ _ _).symm
  have h2 : CommRingCat.ofHom (algebraMap ℂ (Poly n)) ≫ CommRingCat.ofHom (presentation n).symm.toRingHom =
      CommRingCat.ofHom (algebraMap ℂ (PresentedAlgebra (noEq n))) :=
    CommRingCat.hom_ext (RingHom.ext fun c ↦ (presentation n).symm.commutes c)
  refine h1.trans ((congrArg (· ≫ overLRS (space n)) (iso_hom_toScheme n)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (toSpec_comp_algebraMap ℂ (noEq n)))
  exact congrArg (toSpec (noEq n) ≫ ·) ((Spec.locallyRingedSpaceMap_comp _ _).symm.trans (congrArg _ h2))

/-- A point of `ℂⁿ` goes to the open subset `f ≠ 0` if and only if `f` is not zero there. -/
lemma mem_basicOpen_iff {n : ℕ} (z : Fin n → ℂ) (f : Poly n) :
    (toScheme (space n)).base ((iso n).hom.base (point z)) ∈ PrimeSpectrum.basicOpen f ↔ MvPolynomial.eval z f ≠ 0 := by
  have h1 : (toScheme (space n)).base ((iso n).hom.base (point z)) =
      PrimeSpectrum.comap (presentation n).symm.toRingHom ((toSpec (noEq n)).base (point z)) :=
    congrArg (fun m : (model n).toLocallyRingedSpace ⟶ (space n).toLocallyRingedSpace ↦ m.base (point z)) (iso_hom_toScheme n)
  have h2 : f ∈ (PrimeSpectrum.comap (presentation n).symm.toRingHom ((toSpec (noEq n)).base (point z))).asIdeal ↔
      (presentation n).symm f ∈ ((toSpec (noEq n)).base (point z)).asIdeal := Iff.rfl
  have h3 : f ∈ (PrimeSpectrum.comap (presentation n).symm.toRingHom ((toSpec (noEq n)).base (point z))).asIdeal ↔
      MvPolynomial.eval z f = 0 := by
    rw [h2, toSpec_base_asIdeal, RingHom.mem_ker, presentation_symm, evalPoint_mk]
    rfl
  exact (iff_of_eq (congrArg (fun y : space n ↦ y ∈ PrimeSpectrum.basicOpen f) h1)).trans (not_congr h3)

end SGA.SGA1.ExposeXII.AffineSpace
