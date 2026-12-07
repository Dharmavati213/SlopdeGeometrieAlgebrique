/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.ProjectiveConeBlowup
import StacksFrontier.AlgebraicGeometry.Blowup.ProjectiveSpaceEmbedding

/-!
# A pencil and its resolution by a blow-up (XI.3, Serre's example)

Serre's example in XI.3 uses a rational function `f` on a surface whose zeros and poles meet at
one point `a`. Near `a`, `f` is a unit times `(x₀/x₁)ⁿ`, where `x₀, x₁` generate the ideal of `a`.
Blowing up `a` turns `f` into a morphism to `ℙ¹`. This file proves the key step: the pencil
`(x₀ : x₁)` becomes a morphism on the blow-up. It does so for any number of functions.

Let `R` be a ring and `x₀, …, x_{m-1}` elements that generate an ideal `I`. Off `V(I)` the
functions define a morphism to `ℙ^{m-1}_R`: on `D(xⱼ)` it is the point `(x₀/xⱼ : … : x_{m-1}/xⱼ)`.
Stacks gives the morphism `Stacks.Blowup.blowUpSpecToProjSpace` from the blow-up of `Spec R` in
`I` to `ℙ^{m-1}_R`. We show that it extends the first one:

* `Pencil.pencilChart`: over `D(xⱼ)`, a section `Spec R_{xⱼ} ⟶ Bl_I(Spec R)` of the blow-up
  (`Pencil.pencilChart_toSpec`); the blow-up is an isomorphism there, so this is its inverse.
* `Pencil.pencilChart_toProjSpace`: composed with `blowUpSpecToProjSpace`, it is the point
  `(x₀/xⱼ : … : x_{m-1}/xⱼ)` of `ℙ^{m-1}_R` (`Pencil.pencilPoint`).

For `m = 2` this is the resolution of the pencil `(x₀ : x₁)` by the blow-up of `(x₀, x₁)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization Stacks.Blowup

namespace SGA.SGA1.ExposeXI.Pencil

open Cone (eq_awayLift awayLift_mk_mul_pow awayLift_fromZeroRingHom)

attribute [local instance] Stacks.Blowup.instGradedAlgebraMvPolynomialFin

variable {R : Type u} [CommRing R] (I : Ideal R) {m : ℕ} (x : Fin m → R) (hx : ∀ i, x i ∈ I)

/-- Evaluation at `T = 1` on the Rees algebra `⊕ Iⁿ Tⁿ ⊆ R[T]`. -/
noncomputable def reesEvalAtOne : reesAlgebra I →+* R :=
  (Polynomial.evalRingHom 1).comp (reesAlgebra I).val.toRingHom

lemma reesEvalAtOne_apply (p : reesAlgebra I) : reesEvalAtOne I p = (p : Polynomial R).eval 1 :=
  rfl

/-- `xⱼ T` in degree one of the Rees algebra. -/
lemma reesPresentation_X_mem (j : Fin m) :
    reesPresentation I x hx (MvPolynomial.X j) ∈ reesGrading I 1 :=
  (reesPresentation I x hx).map_mem
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X R j))

lemma reesEvalAtOne_reesPresentation {n : ℕ} {p : MvPolynomial (Fin m) R}
    (hp : p.IsHomogeneous n) :
    reesEvalAtOne I (reesPresentation I x hx p) = MvPolynomial.eval x p := by
  rw [reesEvalAtOne_apply, coe_reesPresentation_apply I x hx hp, Polynomial.eval_monomial, one_pow,
    mul_one]

lemma reesEvalAtOne_reesPresentation_X (j : Fin m) :
    reesEvalAtOne I (reesPresentation I x hx (MvPolynomial.X j)) = x j := by
  rw [reesEvalAtOne_reesPresentation I x hx (MvPolynomial.isHomogeneous_X R j), MvPolynomial.eval_X]

/-- `Rees_(xⱼ T) → R_{xⱼ}`, `a Tⁿ / (xⱼ T)ⁿ ↦ a / xⱼⁿ`. -/
noncomputable def pencilRing (j : Fin m) :
    Away (reesGrading I) (reesPresentation I x hx (MvPolynomial.X j)) →+* Localization.Away (x j) :=
  awayLift ((algebraMap R (Localization.Away (x j))).comp (reesEvalAtOne I)) (by
    rw [RingHom.comp_apply, reesEvalAtOne_reesPresentation_X]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (x j)) (x j))

/-- The section `Spec R_{xⱼ} ⟶ Bl_I(Spec R)` of the blow-up over `D(xⱼ)`: it lands in the chart
`D₊(xⱼ T)`. -/
noncomputable def pencilChart (j : Fin m) : Spec (.of (Localization.Away (x j))) ⟶ blowUpSpec I :=
  Spec.map (CommRingCat.ofHom (pencilRing I x hx j)) ≫
    Proj.awayι (reesGrading I) _ (reesPresentation_X_mem I x hx j) one_pos

/-- The chart is a section of the blow-up over `D(xⱼ)`. -/
theorem pencilChart_toSpec (j : Fin m) :
    pencilChart I x hx j ≫ toSpec I =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (x j)))) := by
  have h : Proj.awayι (reesGrading I) _ (reesPresentation_X_mem I x hx j) one_pos ≫ toSpec I =
      Spec.map (CommRingCat.ofHom ((fromZeroRingHom _ _).comp
        (reesGradingZeroEquiv I).toRingHom)) := by
    change Proj.awayι _ _ _ _ ≫ (Proj.toSpecZero _ ≫ _) = _
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  refine (Category.assoc (Spec.map (CommRingCat.ofHom (pencilRing I x hx j))) _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom (pencilRing I x hx j)) ≫ ·) h).trans ?_
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun r ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, pencilRing, awayLift_fromZeroRingHom,
    RingHom.comp_apply, reesEvalAtOne_apply]
  have hz : ((reesGradingZeroEquiv I).toRingHom r : reesAlgebra I) = algebraMap R _ r :=
    SetLike.GradeZero.coe_algebraMap (reesGrading I) r
  rw [hz]
  simp

/-- The point `(x₀/xⱼ : … : x_{m-1}/xⱼ)` of `ℙ^{m-1}_R`, over `D(xⱼ)`: the ring map
`R[T]_(Tⱼ) → R_{xⱼ}`, `p / Tⱼⁿ ↦ p(x) / xⱼⁿ`. -/
noncomputable def pencilPointRing (j : Fin m) :
    Away (MvPolynomial.homogeneousSubmodule (Fin m) R) (MvPolynomial.X j) →+*
      Localization.Away (x j) :=
  awayLift ((algebraMap R (Localization.Away (x j))).comp (MvPolynomial.eval x)) (by
    rw [RingHom.comp_apply, MvPolynomial.eval_X]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (x j)) (x j))

/-- The point `(x₀/xⱼ : … : x_{m-1}/xⱼ)` of `ℙ^{m-1}_R` with values in `R_{xⱼ}`. -/
noncomputable def pencilPoint (j : Fin m) :
    Spec (.of (Localization.Away (x j))) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin m) R) :=
  Spec.map (CommRingCat.ofHom (pencilPointRing x j)) ≫
    Proj.awayι _ (MvPolynomial.X j)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X R j)) one_pos

lemma pencilRing_comp_awayMap (j : Fin m) :
    (pencilRing I x hx j).comp (Away.map (reesPresentation I x hx) (MvPolynomial.X j)) =
      pencilPointRing x j := by
  refine eq_awayLift ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (MvPolynomial.isHomogeneous_X R j)) _ _ _ fun n p hp ↦ ?_
  rw [RingHom.comp_apply, Away.map_mk]
  have hp' : p.IsHomogeneous (n • 1) := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hp
  have := awayLift_mk_mul_pow (reesPresentation_X_mem I x hx j)
    ((algebraMap R (Localization.Away (x j))).comp (reesEvalAtOne I))
    (by
      rw [RingHom.comp_apply, reesEvalAtOne_reesPresentation_X]
      exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (x j)) (x j))
    n (reesPresentation I x hx p) ((reesPresentation I x hx).map_mem hp)
  simp only [RingHom.comp_apply, reesEvalAtOne_reesPresentation_X,
    reesEvalAtOne_reesPresentation I x hx hp'] at this
  simp only [RingHom.comp_apply, MvPolynomial.eval_X] at this ⊢
  exact this

/-- **The blow-up resolves the pencil.** Over `D(xⱼ)`, where the blow-up of `Spec R` in
`I = (x₀, …, x_{m-1})` is an isomorphism with inverse `pencilChart`, the morphism
`blowUpSpecToProjSpace` from the blow-up to `ℙ^{m-1}_R` is the point `(x₀/xⱼ : … : x_{m-1}/xⱼ)`.
So the rational map `(x₀ : … : x_{m-1})`, defined off `V(I)`, extends to the blow-up. -/
theorem pencilChart_toProjSpace (hspan : I = Ideal.span (Set.range x)) (j : Fin m) :
    pencilChart I x hx j ≫ blowUpSpecToProjSpace I x hx hspan = pencilPoint x j := by
  have h := Proj.awayι_comp_map (reesPresentation I x hx)
    (Proj.irrelevant_le_map_of_surjective _ (surjective_reesPresentation I x hx hspan)) one_pos
    (MvPolynomial.X j)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X R j))
  refine (Category.assoc (Spec.map (CommRingCat.ofHom (pencilRing I x hx j))) _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom (pencilRing I x hx j)) ≫ ·) h).trans ?_
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, pencilRing_comp_awayMap,
    pencilPoint]

end SGA.SGA1.ExposeXI.Pencil
