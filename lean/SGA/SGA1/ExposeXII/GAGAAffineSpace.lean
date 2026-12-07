/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAAffineSpaceModel
import SGA.SGA1.ExposeXII.MorphismComparisonScheme

/-!
# SGA 1, Exposé XII, 1.1: the analytic space of affine space is `𝕜^τ`

Let `A` be a finitely presented `𝕜`-algebra with an isomorphism `E : 𝕜[x_t, t ∈ τ] ≃ A` (`τ`
finite). Then the analytic space `Spec(A)^an` (`affineAnalytification 𝕜 A`) is the normed space
`𝕜^τ` with its sheaf of analytic functions (`AffineAnalytification.affineSpaceIso`): we use the
presentation of `A` with no equations (`affineSpacePresentation`), the independence of the
presentation (`affineAnalytificationIso`) and the description of a local model whose zero set is
the whole space (`modelSpaceIso`, `GAGAAffineSpaceModel.lean`).

Under this isomorphism:
* the point `z ∈ 𝕜^τ` is the `𝕜`-point `a ↦ (E⁻¹ a)(z)` of `A` (`affineSpaceIso_hom_base`), so
  that `φ : Spec(A)^an → Spec A` sends `z` to the maximal ideal of the functions vanishing at `z`
  (`affineToSpec_base_affineSpaceIso_hom`);
* a section of `𝒪_{Spec(A)^an}` becomes the analytic function of its values
  (`affineSpaceIso_hom_c_app_apply`).

This is the affine input for the charts `φ⁻¹(D₊(xᵢ)) ≅ ℂⁿ` of `(ℙⁿ)^an` used in Serre's GAGA
(XII.4.3 on `ℙⁿ`, `GAGAProjectiveChart.lean`).
-/

noncomputable section

open CategoryTheory Topology TopologicalSpace Opposite AnalyticGeometry AlgebraicGeometry

namespace SGA.SGA1.ExposeXII

namespace AffineAnalytification

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The empty family of equations in `m` variables. -/
def noEquations (m : ℕ) : Fin 0 → MvPolynomial (Fin m) 𝕜 := Fin.elim0

lemma mem_zeroSet_noEquations (m : ℕ) (x : Fin m → 𝕜) :
    x ∈ (polynomialModel (noEquations (𝕜 := 𝕜) m)).zeroSet := by
  rw [polynomialModel_zeroSet]
  exact fun i ↦ i.elim0

lemma span_range_noEquations (m : ℕ) :
    Ideal.span (Set.range (noEquations (𝕜 := 𝕜) m)) = ⊥ := by
  rw [Set.range_eq_empty, Ideal.span_empty]

variable {τ : Type} [Fintype τ] {A : Type} [CommRing A] [Algebra 𝕜 A]
  (E : MvPolynomial τ 𝕜 ≃ₐ[𝕜] A)

/-- The presentation `𝕜[x₁, …, x_m]/(∅) ≃ A` (`m = |τ|`) of `A ≅ 𝕜[x_t, t ∈ τ]` with no
equations. -/
def affineSpacePresentation :
    PresentedAlgebra (noEquations (𝕜 := 𝕜) (Fintype.card τ)) ≃ₐ[𝕜] A :=
  (Ideal.quotientEquivAlgOfEq 𝕜 (span_range_noEquations _)).trans
    ((AlgEquiv.quotientBot 𝕜 _).trans
      ((MvPolynomial.renameEquiv 𝕜 (Fintype.equivFin τ).symm).trans E))

lemma affineSpacePresentation_mk (p : MvPolynomial (Fin (Fintype.card τ)) 𝕜) :
    affineSpacePresentation E (Ideal.Quotient.mk _ p) =
      E (MvPolynomial.rename (Fintype.equivFin τ).symm p) := by
  simp [affineSpacePresentation, Ideal.quotientEquivAlgOfEq_mk]

variable (𝕜 τ) in
/-- The reindexing `𝕜^τ ≃ 𝕜^m`, `z ↦ z ∘ e⁻¹`, along `e = Fintype.equivFin τ`. -/
def reindexEquiv [CompleteSpace 𝕜] : (τ → 𝕜) ≃L[𝕜] (Fin (Fintype.card τ) → 𝕜) :=
  (LinearEquiv.funCongrLeft 𝕜 𝕜 (Fintype.equivFin τ).symm).toContinuousLinearEquiv

omit [Fintype τ] in
@[simp] lemma reindexEquiv_apply [CompleteSpace 𝕜] [Fintype τ] (z : τ → 𝕜) :
    reindexEquiv 𝕜 τ z = z ∘ (Fintype.equivFin τ).symm := rfl

/-- The `𝕜`-point `a ↦ (E⁻¹ a)(z)` of `A ≅ 𝕜[x_t, t ∈ τ]` at `z ∈ 𝕜^τ`. -/
def affineSpacePoint (z : τ → 𝕜) : Points 𝕜 A :=
  Points.ofAlgHom ((MvPolynomial.aeval z).comp E.symm.toAlgHom)

omit [Fintype τ] in
@[simp] lemma affineSpacePoint_apply (z : τ → 𝕜) (a : A) :
    affineSpacePoint E z a = MvPolynomial.eval z (E.symm a) := by
  simp [affineSpacePoint]

lemma eval_reindexEquiv [CompleteSpace 𝕜] (z : τ → 𝕜)
    (q : MvPolynomial (Fin (Fintype.card τ)) 𝕜) :
    MvPolynomial.eval (reindexEquiv 𝕜 τ z) q =
      affineSpacePoint E z (affineSpacePresentation E (Ideal.Quotient.mk _ q)) := by
  rw [affineSpacePoint_apply, affineSpacePresentation_mk, AlgEquiv.symm_apply_apply,
    MvPolynomial.eval_rename, reindexEquiv_apply]

variable [CompleteSpace 𝕜] [Algebra.FinitePresentation 𝕜 A]

/-- XII.1.1: the analytic space of `Spec A`, `A ≅ 𝕜[x_t, t ∈ τ]`, is the normed space `𝕜^τ` with
its sheaf of analytic functions. -/
def affineSpaceIso : modelSpace 𝕜 (τ → 𝕜) ≅ affineAnalytification 𝕜 A :=
  modelSpaceIso (polynomialModel (noEquations (𝕜 := 𝕜) (Fintype.card τ)))
      (mem_zeroSet_noEquations _) (reindexEquiv 𝕜 τ) ≪≫
    (affineAnalytificationIso 𝕜 A _ (affineSpacePresentation E)).symm

/-- XII.1.1: the point `z ∈ 𝕜^τ` of `Spec(A)^an` is the `𝕜`-point `a ↦ (E⁻¹ a)(z)` of `A`. -/
theorem affineSpaceIso_hom_base (z : τ → 𝕜) :
    (affineSpaceIso E).hom.base z = affinePointsHomeomorph 𝕜 A (affineSpacePoint E z) := by
  have h₁ : ((affineSpaceIso E).hom.base z : (polynomialModel (presentationPolys 𝕜 A)).zeroSet).1 =
      fun k ↦ MvPolynomial.eval (reindexEquiv 𝕜 τ z) (liftPoly ((presentationEquiv 𝕜 A).trans
        (affineSpacePresentation E).symm).toAlgHom k) := by
    rfl
  refine Subtype.ext (h₁.trans (funext fun k ↦ ?_))
  change _ = (pointsHomeomorph (presentationPolys 𝕜 A) (Points.homeomorph (presentationEquiv 𝕜 A)
    (affineSpacePoint E z)) : Fin _ → 𝕜) k
  rw [coe_pointsHomeomorph (presentationPolys 𝕜 A), eval_reindexEquiv E, mk_liftPoly]
  change _ = affineSpacePoint E z (presentationEquiv 𝕜 A (Ideal.Quotient.mk _ (MvPolynomial.X k)))
  simp

/-- XII.1.1: `φ : Spec(A)^an → Spec A` sends `z ∈ 𝕜^τ` to the maximal ideal
`{a | (E⁻¹ a)(z) = 0}`. -/
theorem affineToSpec_base_affineSpaceIso_hom (z : τ → 𝕜) :
    ((affineToSpec 𝕜 A).base ((affineSpaceIso E).hom.base z)).asIdeal =
      RingHom.ker (affineSpacePoint E z) := by
  rw [affineSpaceIso_hom_base, affineToSpec_base_affinePointsHomeomorph]
  rfl

/-- XII.1.1: under `affineSpaceIso`, a section of `𝒪_{Spec(A)^an}` is the analytic function of its
values. -/
theorem affineSpaceIso_hom_c_app_apply (W : Opens (affineAnalytification 𝕜 A))
    (t : (affineAnalytification 𝕜 A).presheaf.obj (op W)) (z : τ → 𝕜)
    (hz : (affineSpaceIso E).hom.base z ∈ W) :
    ((affineSpaceIso E).hom.c.app (op W) t).1 ⟨z, hz⟩ =
      (polynomialModel (presentationPolys 𝕜 A)).evalFiber _ (t.1 ⟨_, hz⟩) :=
  LocalModelData.AnalyticMap.evalFiber_fiberMap _ _ _

end AffineAnalytification

end SGA.SGA1.ExposeXII
