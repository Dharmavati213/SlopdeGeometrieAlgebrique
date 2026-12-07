/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.Presentation

/-!
# Analytification of a surjection of finitely presented algebras

Let `e : 𝕜[x]/(g) → 𝕜[x']/(g')` be a surjective homomorphism of finitely presented algebras, i.e. a
closed immersion `Spec(𝕜[x']/(g')) → Spec(𝕜[x]/(g))`. The induced morphism of local models
`analytificationMap g g' e : Z(g') → Z(g)` is surjective on the stalks of the structure sheaves
(`surjective_stalkMap_analytificationMap`): the analytification of a closed immersion is a closed
immersion of analytic spaces ([SGA 1, XII.3.2]; [Serre, *GAGA*, §2]).

Proof: `analytificationMap g g' e` is given by polynomials `P` lifting `e`, and by surjectivity
each coordinate `x'ⱼ` is congruent modulo `(g')` to `qⱼ(P)` for polynomials `qⱼ`. A germ `G` at a
point of `Z(g')` is then congruent modulo `(g')` to the pullback of the germ `G ∘ q` along `P`, by
Hadamard's lemma (`LocalModelData.classOf_comp_eq_of_sub_mem`,
`surjective_fiberMap_polyAnalyticMap`).
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry Filter

namespace AnalyticGeometry

namespace LocalModelData.AnalyticMap

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E E' : Type u}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {D' : LocalModelData 𝕜 E'} {D : LocalModelData 𝕜 E}

/-- The stalk map at `y` of the morphism of local models induced by `Φ` is surjective as soon as
the pullback `𝒪_{E,Φ(y)}/(f) → 𝒪_{E',y}/(f')` is (the stalks are these quotients,
`LocalModelData.stalkIso`). -/
theorem surjective_stalkMap_toHom (Φ : AnalyticMap D' D) (y : D'.zeroSet)
    (h : Function.Surjective (Φ.fiberMap y)) :
    Function.Surjective (Φ.toHom.stalkMap y).hom := by
  intro u
  obtain ⟨w, hw⟩ := h (D'.stalkToFiber y u)
  obtain ⟨t, rfl⟩ := D.stalkToFiber_surjective (Φ.pointMap y) w
  exact ⟨t, D'.stalkToFiber_injective y ((Φ.stalkToFiber_stalkMap y t).trans hw)⟩

end LocalModelData.AnalyticMap

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {n k n' k' : ℕ}
  {g : Fin k → MvPolynomial (Fin n) 𝕜} {g' : Fin k' → MvPolynomial (Fin n') 𝕜}

/-- Let `P` be polynomials defining a map `Z(g') → Z(g)`. If every coordinate `x'ⱼ` is congruent
modulo `(g')` to a polynomial `qⱼ(P)` in the components of `P`, then the pullback
`𝒪_{𝕜ⁿ,P(y)}/(g) → 𝒪_{𝕜^{n'},y}/(g')` is surjective at every point `y ∈ Z(g')`: the class of a
germ `G` at `y` is the pullback of the class of `G ∘ q` (Hadamard's lemma). -/
theorem surjective_fiberMap_polyAnalyticMap (P : Fin n → MvPolynomial (Fin n') 𝕜)
    (hP : ∀ i, MvPolynomial.aeval P (g i) ∈ Ideal.span (Set.range g'))
    (q : Fin n' → MvPolynomial (Fin n) 𝕜)
    (hq : ∀ j, MvPolynomial.aeval P (q j) - MvPolynomial.X j ∈ Ideal.span (Set.range g'))
    (y : (polynomialModel g').zeroSet) :
    Function.Surjective ((polyAnalyticMap g g' P hP).fiberMap y) := by
  intro t
  obtain ⟨G, hG, rfl⟩ := (polynomialModel g').classOf_surjective y t
  -- `Q = q ∘ P` is congruent to the identity modulo `(g')`
  let Q : (Fin n' → 𝕜) → Fin n' → 𝕜 := fun z j ↦
    MvPolynomial.eval z (MvPolynomial.aeval P (q j))
  have hQ : AnalyticAt 𝕜 Q (y : Fin n' → 𝕜) :=
    AnalyticAt.pi fun j ↦ analyticAt_eval_mvPolynomial _ _
  have hid : AnalyticAt 𝕜 (fun z : Fin n' → 𝕜 ↦ z) (y : Fin n' → 𝕜) := analyticAt_id
  have hsub : ∀ j, germOf (fun z ↦ Q z j - z j)
      ((LocalModelData.analyticAt_apply_comp hQ j).sub
        (LocalModelData.analyticAt_apply_comp hid j)) ∈
        (polynomialModel g').ideal y ((polynomialModel g').mem_U y) := by
    intro j
    have e : (fun z ↦ Q z j - z j) = fun z ↦
        MvPolynomial.eval z (MvPolynomial.aeval P (q j) - MvPolynomial.X j) := by
      funext z
      simp [Q]
    rw [germOf_congr _ (EventuallyEq.of_eq e)]
    exact germOf_eval_mem_ideal g' y (hq j)
  have hQy : Q y = y := by
    funext j
    have h := (mem_maximalIdeal_stalk_iff _).mp
      ((polynomialModel g').ideal_le_maximalIdeal y (hsub j))
    rw [evalStalk_germOf, sub_eq_zero] at h
    exact h
  -- the germ `G ∘ q` at `P(y)`
  let R : (Fin n → 𝕜) → Fin n' → 𝕜 := fun w j ↦ MvPolynomial.eval w (q j)
  have hRQ : ∀ z, R ((polyAnalyticMap g g' P hP).toFun z) = Q z := fun z ↦ by
    funext j
    simp only [R, Q, polyAnalyticMap, eval_aeval_mvPolynomial]
  have hR : AnalyticAt 𝕜 R ((polyAnalyticMap g g' P hP).toFun y) :=
    AnalyticAt.pi fun j ↦ analyticAt_eval_mvPolynomial _ _
  have hGQ : AnalyticAt 𝕜 G (Q y) := by
    rw [hQy]
    exact hG
  have hGR : AnalyticAt 𝕜 (fun w ↦ G (R w)) ((polyAnalyticMap g g' P hP).toFun y) := by
    refine AnalyticAt.comp ?_ hR
    rw [hRQ]
    exact hGQ
  refine ⟨(polynomialModel g).classOf ((polyAnalyticMap g g' P hP).pointMap y)
    (fun w ↦ G (R w)) hGR, ?_⟩
  rw [LocalModelData.AnalyticMap.fiberMap_classOf]
  calc _ = (polynomialModel g').classOf y (fun z ↦ G (Q z)) (hGQ.comp hQ) :=
        (polynomialModel g').classOf_congr _ (Eventually.of_forall fun z ↦ by
          simp only [hRQ])
    _ = (polynomialModel g').classOf y (fun z ↦ G z)
          (AnalyticAt.comp (g := G) (f := fun z : Fin n' → 𝕜 ↦ z) hG hid) :=
        LocalModelData.classOf_comp_eq_of_sub_mem _ y hQ hid hsub hGQ hG
    _ = _ := rfl

omit [CompleteSpace 𝕜] in
/-- If `e : 𝕜[x]/(g) → 𝕜[x']/(g')` is surjective, every coordinate `x'ⱼ` is congruent modulo `(g')`
to a polynomial in the polynomials `liftPoly e` lifting `e`. -/
lemma exists_aeval_liftPoly_sub_X_mem (e : PresentedAlgebra g →ₐ[𝕜] PresentedAlgebra g')
    (he : Function.Surjective e) (j : Fin n') :
    ∃ q : MvPolynomial (Fin n) 𝕜,
      MvPolynomial.aeval (liftPoly e) q - MvPolynomial.X j ∈ Ideal.span (Set.range g') := by
  obtain ⟨a, ha⟩ := he (Ideal.Quotient.mk _ (MvPolynomial.X j))
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨q, ?_⟩
  rw [← Ideal.Quotient.eq, mk_aeval_liftPoly, ha]

/-- **The analytification of a closed immersion of affine schemes is a closed immersion of
analytic spaces** ([SGA 1, XII.3.2]; [Serre, *GAGA*, §2]), affine case: for a surjective
homomorphism `e : 𝕜[x]/(g) → 𝕜[x']/(g')`, the stalk maps of
`analytificationMap g g' e : Z(g') → Z(g)` are surjective. -/
theorem surjective_stalkMap_analytificationMap
    (e : PresentedAlgebra g →ₐ[𝕜] PresentedAlgebra g') (he : Function.Surjective e)
    (y : analytification g') :
    Function.Surjective ((analytificationMap g g' e).stalkMap y).hom := by
  choose q hq using exists_aeval_liftPoly_sub_X_mem e he
  exact LocalModelData.AnalyticMap.surjective_stalkMap_toHom _ y
    (surjective_fiberMap_polyAnalyticMap _ _ q hq y)

end AnalyticGeometry
