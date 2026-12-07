/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LawDeformation

/-!
# SGA 3, Exposé III, §3: infinitesimal extensions of group laws

The base is `S = Spec R`, with ideals `J ⊇ 𝔞` and `J 𝔞 = 0` (SGA's `𝓘` and `𝓙`). `X = Spec B` is a smooth affine scheme over `S` with a group
law over `R / 𝔞` (`law`). A group law on `X` is a group structure on `Hom(B, C)` for every flat `R`-algebra `C`, compatible with
homomorphisms. This is enough, because `B` is flat.

* 3.1 (ii): `law_cohomologyEquiv`.
* 3.2: `isAdmissible_of_lifts`, `lawOfComul`.
* 3.3: `groupLawOfAssoc` (an associative law which induces the given group law is a group law).
* 3.4: `autEquiv`.
* 3.5, 3.7: `exists_groupLaw_iff`, `exists_equiv_of_isZero`.

Lemma 3.1 (i) of SGA says that for a flat `X` every map `Xⁿ → M` factors uniquely through `Yⁿ`, where `Y` is the functor
`C ↦ X(C / 𝔞 C)` on flat schemes. Here this is proved for smooth affine `X`. Uniqueness is false for flat `X`. Counterexample: `R = k[ε]` with `k`
of characteristic 2, `J = 𝔞 = (ε)`, and `X = α₂ = Spec R[x] / (x ^ 2)`. Then `M(C) = C / ε C`, and `Y(C)` is the set of the `c ∈ C / ε C` with
`c ^ 2 = 0`. Let `c' ∈ C` be a lift of `c ∈ Y(C)`. Then `c' ^ 2 = ε d` for a unique `d ∈ C / ε C`, and `d` depends only on `c`. The map
`c ↦ d` is zero on the image of `X`. It is not zero for `C = k[t] / (t ^ 4)`, `ε = t ^ 2`, `c = t`. The gap does not matter for 3.5: replace
`Y` by the image of `X`.
-/

universe u

open CategoryTheory Limits Opposite TensorProduct AffOver GroupPoints GroupPoints.LawDeformation

namespace SGA.SGA3.ExposeIII

variable {R : Type u} [CommRing R] {𝔞 J : Ideal R} {B : Type u} [CommRing B] [Algebra R B] [Algebra.FormallySmooth R B]
  [Module.Flat R B] (law : LawLiftingData.GroupLaw (incl 𝔞 ⋙ homFun B)) {V : Type u} [AddCommGroup V] [Module R V]
  (T : ThickeningModule ⊥ 𝔞 J V)

omit [Module.Flat R B] in
/-- III.3.1 (i) for a smooth affine scheme `X`: the condition `(+)ₙ`. -/
theorem factors (n : ℕ) : (lawData law T).Factors n := (lawData law T).factors_of_surjective (pF_surjective T) n

/-- III.3.1 (ii) for a smooth affine scheme `X`: `Hⁿ(X₀, L₀) ≃ Hⁿ(Y, M)` for `n > 0`. The first cohomology is computed on algebras over `R / J`,
the second on flat algebras over `R`. `L₀` is the functor `D ↦ Lie(X₀)(D, D ⊗ 𝔞)` with the adjoint action of `X₀`. -/
noncomputable def law_cohomologyEquiv (n : ℕ) :
    (GModule.cohomology _ _ (n + 1)).obj (lieModule₀ law T.le' V) ≃+
      (GModule.cohomology _ _ (n + 1)).obj (lieModuleFlat law T.le' V) :=
  GModuleComparison.cohomologyEquiv (comparison_isGood T) n

/-- III.0.8 and 3.2: every homomorphism `Δ : B → B ⊗ B` which lifts the group law over `R / 𝔞` is an admissible law on `X`. -/
noncomputable alias lawOfComul := GroupPoints.LawDeformation.lawOfComul

/-- A group law on `X` induces the given group law over `R / 𝔞`. -/
def InducesLaw (A : LawLiftingData.GroupLaw (homFlat (R := R) B)) : Prop :=
  ∀ (U : (flatAlg R).FullSubcategoryᵒᵖ) (x y : (homFlat B).obj U), pF law ((A.grp U).mul x y) = pF law x * pF law y

omit [Algebra.FormallySmooth R B] in
/-- III.3.2 for group laws on a flat affine scheme: a group law on `X` which induces the given group law over `R / 𝔞` is admissible. -/
theorem isAdmissible_of_lifts (A : LawLiftingData.GroupLaw (homFlat (R := R) B)) (hA : InducesLaw law A) :
    A.IsAdmissible (lawData law T) := by
  let U₀ : (flatAlg R).FullSubcategoryᵒᵖ := op ⟨op (CommAlgCat.of R (B ⊗[R] B)), inferInstanceAs (Module.Flat R (B ⊗[R] B))⟩
  let i₁ : (homFlat B).obj U₀ := (show B →ₐ[R] B ⊗[R] B from Algebra.TensorProduct.includeLeft)
  let i₂ : (homFlat B).obj U₀ := (show B →ₐ[R] B ⊗[R] B from Algebra.TensorProduct.includeRight)
  let Δ : B →ₐ[R] B ⊗[R] B := xval ((A.grp U₀).mul i₁ i₂)
  have hΔ : Lifts law Δ := lifts_of_red (congrArg (hom (hD := killed_quot 𝔞 (B ⊗[R] B))) (hA U₀ i₁ i₂)).symm
  have key (U : (flatAlg R).FullSubcategoryᵒᵖ) (x y : (homFlat B).obj U) :
      xval ((A.grp U).mul x y) = comulOp Δ (xval x) (xval y) := by
    let f : U₀ ⟶ U := (ObjectProperty.homMk (CommAlgCat.ofHom (pairLift (xval x) (xval y))).op).op
    have h := A.map_mul f i₁ i₂
    have e₁ : (homFlat B).map f i₁ = x := AlgHom.ext fun b ↦ by
      refine (pairLift_tmul (xval x) (xval y) b 1).trans ?_
      rw [map_one, mul_one]
      rfl
    have e₂ : (homFlat B).map f i₂ = y := AlgHom.ext fun b ↦ by
      refine (pairLift_tmul (xval x) (xval y) 1 b).trans ?_
      rw [map_one, one_mul]
      rfl
    rw [e₁, e₂] at h
    exact h.symm
  refine ⟨hA, fun U l l' x y ↦ xval_injective ?_⟩
  rw [key]
  refine (comulOp_act T hΔ (lval T l) (lval T l') (xval x) (xval y)).trans ?_
  rw [← key]
  rfl

/-- III.3.3 in the case of 3.5: an associative law on `X` which induces the given group law over `R / 𝔞` is a group law. -/
noncomputable def groupLawOfAssoc (P : (lawData law T).AdmissibleLaw) (hP : P.IsAssoc) : LawLiftingData.GroupLaw (homFlat (R := R) B) :=
  P.toGroupLaw hP (pF_surjective T)

omit [Module.Flat R B] in
lemma inducesLaw_groupLawOfAssoc (P : (lawData law T).AdmissibleLaw) (hP : P.IsAssoc) :
    InducesLaw law (groupLawOfAssoc law T P hP) := fun U x y ↦ P.p_op U x y

/-- III.3.4 for a smooth affine scheme `X`: the automorphisms of `X` (as a functor on flat algebras) over `Y` which commute with the action of `M`
are the maps `x ↦ h(p(x)) · x`, for a unique map `h : Y → M`. In SGA they are the automorphisms of `X` which induce the identity over
`R / 𝔞`. -/
noncomputable def autEquiv :
    GModule.globalMaps (groupPower (gfQuot law) 1) (lieModuleFlat law T.le' V).module ≃ (lawData law T).FibreAut :=
  LawLiftingData.autEquiv (factors law T 1)

omit [Module.Flat R B] in
/-- III.3.6: a smooth affine scheme `X` has an admissible law, i.e. condition (i₁) of 3.5 holds. -/
theorem exists_admissibleLaw : Nonempty (lawData law T).AdmissibleLaw := by
  obtain ⟨Δ, hΔ⟩ := exists_lifts (law := law) (LawDeformation.ThickeningModule.mul_self T)
  exact ⟨lawOfComul T hΔ⟩

/-- III.3.5 (i), 3.7 (ii): the obstruction in `H³(X₀, L₀)` to a group law on `X` which induces the given group law over `R / 𝔞`. -/
noncomputable def groupLawObstruction : (GModule.cohomology (intFunctor _) (gf₀ law T.le') 3).obj (lieModule₀ law T.le' V) :=
  (law_cohomologyEquiv law T 2).symm
    (LawLiftingData.AdmissibleLaw.obstruction (exists_admissibleLaw law T).some (factors law T 3) (factors law T 4).1)

/-- III.3.5 (i): the obstruction can be computed with any admissible law. -/
theorem groupLawObstruction_eq (P : (lawData law T).AdmissibleLaw) :
    groupLawObstruction law T = (law_cohomologyEquiv law T 2).symm (P.obstruction (factors law T 3) (factors law T 4).1) := by
  rw [groupLawObstruction, LawLiftingData.AdmissibleLaw.obstruction_eq _ P (factors law T 2)]

/-- III.3.5 (i), 3.7 (ii) for a smooth affine scheme `X` over `S = Spec R`, with a group law over `R / 𝔞`: there is a group law on `X` which induces
the given one if and only if the obstruction in `H³(X₀, L₀)` is zero. SGA 3.7 writes `Lie(X₀) ⊗ 𝔞` for `L₀`; here `L₀` is the functor
`D ↦ Lie(X₀)(D, D ⊗ 𝔞)`. -/
theorem exists_groupLaw_iff :
    (∃ A : LawLiftingData.GroupLaw (homFlat (R := R) B), InducesLaw law A) ↔ groupLawObstruction law T = 0 := by
  rw [groupLawObstruction, EmbeddingLike.map_eq_zero_iff,
    LawLiftingData.AdmissibleLaw.obstruction_eq_zero_iff _ (factors law T 2) (factors law T 3) (factors law T 4).1]
  constructor
  · rintro ⟨A, hA⟩
    have h := isAdmissible_of_lifts law T A hA
    exact ⟨A.toAdmissibleLaw h, A.isAssoc_toAdmissibleLaw h⟩
  · rintro ⟨P, hP⟩
    exact ⟨groupLawOfAssoc law T P hP, inducesLaw_groupLawOfAssoc law T P hP⟩

/-- III.3.8 (ii), one step: if `H³(X₀, L₀) = 0`, there is a group law on `X` which induces the given one over `R / 𝔞`. -/
theorem exists_groupLaw_of_isZero (h : IsZero ((GModule.cohomology _ _ 3).obj (lieModule₀ law T.le' V))) :
    ∃ A : LawLiftingData.GroupLaw (homFlat (R := R) B), InducesLaw law A := by
  rw [exists_groupLaw_iff law T]
  have : Subsingleton ((GModule.cohomology _ _ 3).obj (lieModule₀ law T.le' V)) := AddCommGrpCat.subsingleton_of_isZero h
  exact Subsingleton.elim _ _

/-- The difference in `H²(X₀, L₀)` of two group laws on `X` which induce the given one (III.3.5.1). -/
noncomputable def groupLawDiff (A A' : LawLiftingData.GroupLaw (homFlat (R := R) B)) (hA : InducesLaw law A) (hA' : InducesLaw law A') :
    (GModule.cohomology _ _ 2).obj (lieModule₀ law T.le' V) :=
  (law_cohomologyEquiv law T 1).symm ((lieModuleFlat law T.le' V).toCohomology 1 ⟨_,
    LawLiftingData.AdmissibleLaw.diff_mem_cocycles (factors law T 2) (factors law T 3)
      (A.isAssoc_toAdmissibleLaw (isAdmissible_of_lifts law T A hA))
      (A'.isAssoc_toAdmissibleLaw (isAdmissible_of_lifts law T A' hA'))⟩)

/-- III.3.5 (ii), 3.7 (i): the difference of two group laws is zero in `H²(X₀, L₀)` if and only if there is an automorphism of `X` over `Y`,
commuting with `M`, which carries one law to the other. -/
theorem groupLawDiff_eq_zero_iff (A A' : LawLiftingData.GroupLaw (homFlat (R := R) B)) (hA : InducesLaw law A)
    (hA' : InducesLaw law A') : groupLawDiff law T A A' hA hA' = 0 ↔
      ∃ w : (lawData law T).FibreAut, ∀ (U : (flatAlg R).FullSubcategoryᵒᵖ) (x y : (homFlat B).obj U),
        w.toFun U ((A'.grp U).mul x y) = (A.grp U).mul (w.toFun U x) (w.toFun U y) := by
  rw [groupLawDiff, EmbeddingLike.map_eq_zero_iff, LawLiftingData.AdmissibleLaw.toCohomology_diff_eq_zero_iff (factors law T 2)
    (factors law T 3) (A.isAssoc_toAdmissibleLaw (isAdmissible_of_lifts law T A hA))
    (A'.isAssoc_toAdmissibleLaw (isAdmissible_of_lifts law T A' hA'))]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨LawLiftingData.fibreAut h, fun U x y ↦ ?_⟩
    refine Eq.trans ?_ (LawLiftingData.AdmissibleLaw.fibreAut_transport_op
      (A.toAdmissibleLaw (isAdmissible_of_lifts law T A hA)) h U x y)
    rw [hh]
    rfl
  · rintro ⟨w, hw⟩
    obtain ⟨h, rfl⟩ := LawLiftingData.fibreAut_surjective (factors law T 1) w
    refine ⟨h, LawLiftingData.AdmissibleLaw.ext fun U x y ↦ ?_⟩
    have e := LawLiftingData.AdmissibleLaw.fibreAut_transport_op
      (A.toAdmissibleLaw (isAdmissible_of_lifts law T A hA)) h U x y
    have e' := e.trans (hw U x y).symm
    have e'' := congrArg ((LawLiftingData.fibreAut (-h) : (lawData law T).FibreAut).toFun U) e'
    rw [LawLiftingData.fibreAut_neg_fibreAut, LawLiftingData.fibreAut_neg_fibreAut] at e''
    exact e''

/-- III.3.5 (ii), 3.7 (i): every class in `H²(X₀, L₀)` is the difference of a given group law with another one. With
`groupLawDiff_eq_zero_iff`: the group laws on `X` which induce the given one, up to automorphisms, are empty or a principal
homogeneous set under `H²(X₀, L₀)`. -/
theorem exists_groupLawDiff_eq (A : LawLiftingData.GroupLaw (homFlat (R := R) B)) (hA : InducesLaw law A)
    (c : (GModule.cohomology _ _ 2).obj (lieModule₀ law T.le' V)) :
    ∃ (A' : LawLiftingData.GroupLaw (homFlat (R := R) B)) (hA' : InducesLaw law A'), groupLawDiff law T A A' hA hA' = c := by
  obtain ⟨P', hP', h⟩ := LawLiftingData.AdmissibleLaw.exists_toCohomology_diff (factors law T 2) (factors law T 3)
    (A.isAssoc_toAdmissibleLaw (isAdmissible_of_lifts law T A hA)) (law_cohomologyEquiv law T 1 c)
  refine ⟨groupLawOfAssoc law T P' hP', inducesLaw_groupLawOfAssoc law T P' hP', ?_⟩
  rw [groupLawDiff, AddEquiv.symm_apply_eq, ← h]
  rfl

/-- III.3.8 (i), one step: if `H²(X₀, L₀) = 0`, two group laws on `X` which induce the given one over `R / 𝔞` are isomorphic, by an automorphism of
`X` which induces the identity over `R / 𝔞`. -/
theorem exists_equiv_of_isZero (h : IsZero ((GModule.cohomology _ _ 2).obj (lieModule₀ law T.le' V)))
    (A A' : LawLiftingData.GroupLaw (homFlat (R := R) B)) (hA : InducesLaw law A) (hA' : InducesLaw law A') :
    ∃ w : (lawData law T).FibreAut, ∀ (U : (flatAlg R).FullSubcategoryᵒᵖ) (x y : (homFlat B).obj U),
      w.toFun U ((A'.grp U).mul x y) = (A.grp U).mul (w.toFun U x) (w.toFun U y) := by
  rw [← groupLawDiff_eq_zero_iff law T A A' hA hA']
  have : Subsingleton ((GModule.cohomology _ _ 2).obj (lieModule₀ law T.le' V)) := AddCommGrpCat.subsingleton_of_isZero h
  exact Subsingleton.elim _ _

end SGA.SGA3.ExposeIII
