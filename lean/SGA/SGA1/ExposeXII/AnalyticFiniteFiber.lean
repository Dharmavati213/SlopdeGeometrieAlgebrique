/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.AnalyticAffine
import SGA.Foundations.Analytic.AnalytificationFiniteFiber

/-!
# SGA 1, Exposé XII, 4.6: the stalks of the direct image along `f^an`, `f` finite, affine case

For a finite homomorphism `e : A → B` of finitely presented `𝕜`-algebras (`𝕜 = ℂ`, or any
algebraically closed complete nontrivially normed field), with `Spec(e)^an : Spec(B)^an →
Spec(A)^an` (`AffineAnalytification.affineAnalytificationMap`), at every point `x` of
`Spec(A)^an` the fibre of `Spec(e)^an` is finite and
`𝒪_{A^an,x} ⊗_A B ≅ ∏_{y ↦ x} 𝒪_{B^an,y}`
(`AffineAnalytification.isFiberPushout_affineAnalytificationMap`). This is the stalk form, over
an affine open `Spec A` of `X`, of the comparison `(f_* 𝒪_{X'})^an ≅ (f^an)_* 𝒪_{X'^an}` for a
finite morphism `f : X' → X`, used in SGA's proof of XII.4.6 (finite case): `(f_* 𝒪_{X'})^an` has
stalk `𝒪_{X^an,x} ⊗_A B` at `x` (quasi-coherence), `(f^an)_* 𝒪_{X'^an}` has stalk
`∏_{y ↦ x} 𝒪_{X'^an,y}` (`TopCat.Presheaf.stalkPushforwardPiEquiv`, `f^an` finite).

It is `AnalyticGeometry.hasFiberPushouts_of_finite` (Weierstrass division) read through the
chosen presentations of `A` and `B`.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AffineAnalytification

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {A B : Type} [CommRing A] [Algebra 𝕜 A] [Algebra.FinitePresentation 𝕜 A]
  [CommRing B] [Algebra 𝕜 B] [Algebra.FinitePresentation 𝕜 B]

variable (𝕜 A) in
/-- The homomorphism `A → Γ(Spec(A)^an, 𝒪)`. -/
def affineSections : A →+* (affineAnalytification 𝕜 A).presheaf.obj (op ⊤) :=
  (algebraToSections (presentationPolys 𝕜 A)).comp (presentationEquiv 𝕜 A).symm.toRingHom

omit [CompleteSpace 𝕜] in
lemma finite_presentedHom {e : A →ₐ[𝕜] B} (he : e.Finite) : (presentedHom e).Finite := by
  have h₁ : (presentationEquiv 𝕜 A).toAlgHom.Finite :=
    AlgHom.Finite.of_surjective _ (presentationEquiv 𝕜 A).surjective
  have h₂ : (presentationEquiv 𝕜 B).symm.toAlgHom.Finite :=
    AlgHom.Finite.of_surjective _ (presentationEquiv 𝕜 B).symm.surjective
  exact AlgHom.Finite.comp (AlgHom.Finite.comp h₂ he) h₁

/-- **XII.4.6, finite case, the stalks of the direct image (affine case)**: for a finite
homomorphism `e : A → B` of finitely presented `𝕜`-algebras, `𝕜` algebraically closed (e.g.
`ℂ`), at every point `x` of `Spec(A)^an` the fibre of `Spec(e)^an : Spec(B)^an → Spec(A)^an` is
finite and `𝒪_{A^an,x} ⊗_A B ≅ ∏_{y ↦ x} 𝒪_{B^an,y}` (`LocallyRingedSpace.IsFiberPushout`). -/
theorem isFiberPushout_affineAnalytificationMap [IsAlgClosed 𝕜] (e : A →ₐ[𝕜] B) (he : e.Finite)
    (x : affineAnalytification 𝕜 A) :
    LocallyRingedSpace.IsFiberPushout (affineAnalytificationMap e) (CommRingCat.ofHom e.toRingHom)
      (CommRingCat.ofHom (affineSections 𝕜 A)) (CommRingCat.ofHom (affineSections 𝕜 B)) x := by
  have h := hasFiberPushouts_of_finite _ _ (presentedHom e) (finite_presentedHom he) x
  refine ⟨h.finite, h.isPushout.of_iso (presentationEquiv 𝕜 A).toRingEquiv.toCommRingCatIso
    (presentationEquiv 𝕜 B).toRingEquiv.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · refine CommRingCat.hom_ext (RingHom.ext fun p ↦ ?_)
    simp [presentedHom]
  · refine CommRingCat.hom_ext (RingHom.ext fun p ↦ ?_)
    change (affineAnalytification 𝕜 A).presheaf.germ ⊤ x trivial
        (algebraToSections (presentationPolys 𝕜 A) p) =
      (affineAnalytification 𝕜 A).presheaf.germ ⊤ x trivial
        (algebraToSections (presentationPolys 𝕜 A)
          ((presentationEquiv 𝕜 A).symm (presentationEquiv 𝕜 A p)))
    rw [AlgEquiv.symm_apply_apply]
  · refine CommRingCat.hom_ext (RingHom.ext fun p ↦ funext fun y ↦ ?_)
    change (affineAnalytification 𝕜 B).presheaf.germ ⊤ y.1 trivial
        (algebraToSections (presentationPolys 𝕜 B) p) =
      (affineAnalytification 𝕜 B).presheaf.germ ⊤ y.1 trivial
        (algebraToSections (presentationPolys 𝕜 B)
          ((presentationEquiv 𝕜 B).symm (presentationEquiv 𝕜 B p)))
    rw [AlgEquiv.symm_apply_apply]
  · exact Category.comp_id _

end AffineAnalytification

end SGA.SGA1.ExposeXII
