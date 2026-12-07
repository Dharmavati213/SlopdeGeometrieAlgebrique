/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicityComparison
import SGA.Foundations.Smooth.GeometricallyReduced
import SGA.SGA1.ExposeIII.SmoothProjectiveLift
import SGA.SGA1.ExposeX.CurvePRank
import SGA.SGA1.ExposeX.SpecializationProper

/-!
# SGA 1, X.2.5: a smooth family where specialization is not an isomorphism

Let `R` be a principal ideal domain in which `3` is invertible, for example `ℤ[1/3]`. The cubic curve
`x³ + y³ + z³ = 0` over `R` is a smooth proper family of curves of genus `1` (`smooth_toSpec_cubic`,
`geometricallyConnected_toSpec_cubic`).

Let `p` be a prime number. Take a geometric point where `p` is zero and one where `p` is not zero, such that the
second one specializes to the first one. Then there is a continuous surjective specialization homomorphism between the
fundamental groups of the two fibres, and no such homomorphism is injective (`exists_specialization_not_injective_cubic`).

SGA takes an abelian scheme. The cubic curve is a family of elliptic curves, but its group law is not used here.
-/

universe u

open CategoryTheory Limits MvPolynomial AlgebraicGeometry IndexedProjectiveSpace
open ProjHypersurface (ideal coordRing toSpec)

noncomputable section

namespace SGA.SGA1.ExposeX.FermatCubic

open ExposeXI.FermatHypersurface ExposeXI.FermatDegeneration

/-- The polynomial `x³ + y³ + z³`. -/
def cubic (R : Type u) [CommRing R] : MvPolynomial (Var.{u} 3) R := ∑ i, X i ^ 3

section Ring

variable (R : Type u) [CommRing R]

lemma cubic_isHomogeneous : (cubic R).IsHomogeneous 3 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (isHomogeneous_X R i).pow 3

variable {R} in
lemma map_cubic {K : Type u} [Field K] (φ : R →+* K) : map φ (cubic R) = eqn K 3 3 := by
  simp [cubic, eqn]

/-- The point `(1 : -1 : 0)` lies on the cubic. -/
lemma eval_cubic : eval (fun i : Var.{u} 3 ↦ (![1, -1, 0] : Fin 3 → R) i.down) (cubic R) = 0 := by
  have h : ∑ i : Var.{u} 3, (![1, -1, 0] : Fin 3 → R) i.down ^ 3 = ∑ i : Fin 3, (![1, -1, 0] : Fin 3 → R) i ^ 3 :=
    Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl
  simp only [cubic, map_sum, map_pow, eval_X]
  rw [h, Fin.sum_univ_three]
  simp
  ring

/-- The ring `R` is a subring of the homogeneous coordinate ring. -/
lemma algebraMap_injective :
    Function.Injective (algebraMap R (MvPolynomial (Var.{u} 3) R ⧸ (ideal (cubic R) (cubic_isHomogeneous R)).toIdeal)) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  have h : C r ∈ Ideal.span {cubic R} := Ideal.Quotient.eq_zero_iff_mem.1 hr
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 h
  have h' := congrArg (eval fun i : Var.{u} 3 ↦ (![1, -1, 0] : Fin 3 → R) i.down) hq
  rwa [map_mul, eval_cubic, zero_mul, eval_C] at h'

/-- The fibres of the family are the Fermat cubics. -/
lemma exists_iso {K : Type u} [Field K] (b : Spec (.of K) ⟶ Spec (.of R)) {Z : Scheme.{u}}
    {q₁ : Z ⟶ projHypersurface (cubic R) (cubic_isHomogeneous R)} {q₂ : Z ⟶ Spec (.of K)}
    (h : IsPullback q₁ q₂ (toSpec (cubic R) (cubic_isHomogeneous R)) b) :
    ∃ e : Z ≅ hypersurface K 3 3, e.hom ≫ toSpec (eqn K 3 3) (eqn_isHomogeneous K 3 3) = q₂ := by
  have key (G : MvPolynomial (Var.{u} 3) K) (hG : G.IsHomogeneous 3) (hGe : G = eqn K 3 3) :
      ∃ e : projHypersurface G hG ≅ hypersurface K 3 3,
        e.hom ≫ toSpec (eqn K 3 3) (eqn_isHomogeneous K 3 3) = toSpec G hG := by
    subst hGe
    exact ⟨Iso.refl _, Category.id_comp _⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  let _ := φ.hom.toAlgebra
  have h₂ := ProjHypersurface.isPullback_baseChange K (cubic R) (cubic_isHomogeneous R)
  obtain ⟨e, he⟩ := key (map (algebraMap R K) (cubic R))
    (ProjHypersurface.isHomogeneous_map (algebraMap R K) (cubic_isHomogeneous R)) (map_cubic (algebraMap R K))
  refine ⟨h.isoIsPullback _ _ h₂ ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he]
  exact h.isoIsPullback_hom_snd _ _ h₂

variable {R} in
/-- If `3` is invertible in `R`, it is not zero at a point of `Spec R`. -/
lemma three_ne_zero_of_point (h3 : IsUnit (3 : R)) {K : Type u} [Field K] (b : Spec (.of K) ⟶ Spec (.of R)) :
    (3 : K) ≠ 0 := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  have h := h3.map φ.hom
  rw [map_ofNat] at h
  exact h.ne_zero

end Ring

section Family

variable (R : Type u) [CommRing R]

variable {R} in
/-- The fibres of the family over fields are smooth. -/
lemma smooth_of_isPullback (h3 : IsUnit (3 : R)) {K : Type u} [Field K] (b : Spec (.of K) ⟶ Spec (.of R)) {Z : Scheme.{u}}
    {q₁ : Z ⟶ projHypersurface (cubic R) (cubic_isHomogeneous R)} {q₂ : Z ⟶ Spec (.of K)}
    (h : IsPullback q₁ q₂ (toSpec (cubic R) (cubic_isHomogeneous R)) b) : Smooth q₂ := by
  obtain ⟨e, rfl⟩ := exists_iso R b h
  have h3' : ((3 : ℕ) : K) ≠ 0 := by exact_mod_cast three_ne_zero_of_point h3 b
  have := smooth_toSpec.{u} (k := K) (M := 3) h3'
  infer_instance

variable {R} in
/-- The geometric fibres of the family are connected. -/
theorem geometricallyConnected_toSpec_cubic (h3 : IsUnit (3 : R)) :
    GeometricallyConnected (toSpec (cubic R) (cubic_isHomogeneous R)) := by
  refine Scheme.Hom.geometricallyConnected_of_forall_isAlgClosed _ fun K _ _ t _ ↦ ?_
  obtain ⟨e, -⟩ := exists_iso R t (IsPullback.of_hasPullback _ _)
  obtain ⟨-, hc, -⟩ := fermatCubic_properties K (three_ne_zero_of_point h3 t)
  exact (Scheme.homeoOfIso e).connectedSpace_iff.mpr hc

variable [IsDomain R]

variable {R} in
/-- The polynomial `x³ + y³ + z³` is irreducible. -/
lemma irreducible_cubic (h3 : IsUnit (3 : R)) : Irreducible (cubic R) := by
  classical
  let K := AlgebraicClosure (FractionRing R)
  let φ : R →+* K := (algebraMap (FractionRing R) K).comp (algebraMap R (FractionRing R))
  have hφ : Function.Injective φ := (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R _)
  have hirr : Irreducible (eqn K 3 3 : MvPolynomial (Var.{u} 3) K) := by
    have h3' : ((3 : ℕ) : K) ≠ 0 := by
      have h := h3.map φ
      rw [map_ofNat] at h
      exact_mod_cast h.ne_zero
    have h1 := irreducible_fermatPoly K (by norm_num : 2 ≤ 3) h3' 0
    rw [← rename_eqn.{u}] at h1
    exact (MulEquiv.irreducible_iff (renameEquiv K Equiv.ulift.{u}).toMulEquiv).1 h1
  -- a divisor that is constant over `K` is a unit
  have key (a b : MvPolynomial (Var.{u} 3) R) (hab : cubic R = a * b) (ha : IsUnit (map φ a)) : IsUnit a := by
    obtain ⟨c, -, hc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 ha
    have ha' : a = C (coeff 0 a) := by
      ext m
      rw [coeff_C]
      split_ifs with hm
      · rw [← hm]
      · apply hφ
        rw [← coeff_map, hc, coeff_C, ite_eq_right hm, map_zero]
    let m : Var.{u} 3 →₀ ℕ := Finsupp.single ⟨0⟩ 3
    have hm : coeff m (cubic R) = 1 := by
      have h0 (i : Var.{u} 3) : coeff m (X i ^ 3 : MvPolynomial (Var.{u} 3) R) = if i = ⟨0⟩ then 1 else 0 := by
        rw [coeff_X_pow]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h
          by_contra hne
          have h' := DFunLike.congr_fun h i
          simp [m, Ne.symm hne] at h'
        · rintro rfl
          rfl
      simp only [cubic, coeff_sum, h0]
      simp
    rw [hab, ha', coeff_C_mul] at hm
    rw [ha']
    exact (IsUnit.of_mul_eq_one _ hm).map C
  refine ⟨fun h ↦ hirr.not_isUnit (map_cubic φ ▸ h.map (map φ)), fun a b hab ↦ ?_⟩
  have h := congrArg (map φ) hab
  rw [map_cubic, map_mul] at h
  exact (hirr.isUnit_or_isUnit h).imp (key a b hab) (key b a (hab.trans (mul_comm a b)))

variable [IsPrincipalIdealRing R]

variable {R} in
/-- The family `x³ + y³ + z³ = 0` is smooth. -/
theorem smooth_toSpec_cubic (h3 : IsUnit (3 : R)) : Smooth (toSpec (cubic R) (cubic_isHomogeneous R)) := by
  have : IsNoetherianRing R := inferInstance
  have : IsLocallyNoetherian (Spec (.of R)) := inferInstance
  have : LocallyOfFinitePresentation (toSpec (cubic R) (cubic_isHomogeneous R)) :=
    ExposeIII.locallyOfFinitePresentation_of_isLocallyNoetherian _
  rw [ExposeII.smooth_iff_flat_and_smooth_fiber]
  refine ⟨?_, fun y ↦ ?_⟩
  · have hp : (ideal (cubic R) (cubic_isHomogeneous R)).toIdeal.IsPrime :=
      (Ideal.span_singleton_prime (irreducible_cubic h3).ne_zero).2 (irreducible_cubic h3).prime
    have : IsDomain (MvPolynomial (Var.{u} 3) R ⧸ (ideal (cubic R) (cubic_isHomogeneous R)).toIdeal) :=
      Ideal.Quotient.isDomain _
    exact ProjHypersurface.flat_toSpec _ _ (algebraMap_injective R)
  · exact smooth_of_isPullback (K := (Spec (.of R)).residueField y) h3 ((Spec (.of R)).fromSpecResidueField y)
      (IsPullback.of_hasPullback _ _)

variable {Ω₀ Ω₁ : Type u} [Field Ω₀] [IsAlgClosed Ω₀] [Field Ω₁] [IsAlgClosed Ω₁]

variable {R} in
omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- Let `p` be zero at `b₀` and not zero at `b₁`. The fundamental groups of the fibres of the cubic at `b₀` and `b₁` are not
isomorphic. -/
theorem isEmpty_fundamentalGroup_equiv_cubic (h3 : IsUnit (3 : R)) (b₀ : Spec (.of Ω₀) ⟶ Spec (.of R))
    (b₁ : Spec (.of Ω₁) ⟶ Spec (.of R)) (p : ℕ) (hp : p.Prime) (h₀ : (p : Ω₀) = 0) (h₁ : (p : Ω₁) ≠ 0)
    (a₀ : Spec (.of Ω₀) ⟶ pullback (toSpec (cubic R) (cubic_isHomogeneous R)) b₀)
    (a₁ : Spec (.of Ω₁) ⟶ pullback (toSpec (cubic R) (cubic_isHomogeneous R)) b₁) :
    IsEmpty (ExposeV.etaleFundamentalGroup Ω₁ a₁ ≃ₜ* ExposeV.etaleFundamentalGroup Ω₀ a₀) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω₀ p := (CharP.charP_iff_prime_eq_zero hp).2 h₀
  -- an isomorphism of schemes gives an isomorphism of fundamental groups
  have transport {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {Z Z' : Scheme.{u}} [ConnectedSpace Z'] (e : Z ≅ Z')
      (a : Spec (.of Ω) ⟶ Z) :
      Nonempty (ExposeV.etaleFundamentalGroup Ω a ≃ₜ* ExposeV.etaleFundamentalGroup Ω (a ≫ e.hom)) := by
    have : ConnectedSpace Z := (Scheme.homeoOfIso e).connectedSpace_iff.mpr inferInstance
    have hb : Function.Bijective (ExposeV.etaleFundamentalGroup.map Ω e.hom a) :=
      ExposeIX.bijective_etaleFundamentalGroup_map_of_isFinite e.hom Ω a
    have hφ : Continuous (ExposeV.etaleFundamentalGroup.map Ω e.hom a) :=
      ExposeV.etaleFundamentalGroup.continuous_map Ω e.hom a
    exact ⟨{ toMulEquiv := MulEquiv.ofBijective _ hb
             continuous_toFun := hφ
             continuous_invFun := (hφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)).symm.continuous }⟩
  obtain ⟨e₀, -⟩ := exists_iso R b₀ (IsPullback.of_hasPullback _ _)
  obtain ⟨e₁, -⟩ := exists_iso R b₁ (IsPullback.of_hasPullback _ _)
  have h30 := three_ne_zero_of_point h3 b₀
  have h31 := three_ne_zero_of_point h3 b₁
  obtain ⟨-, hc₀, -⟩ := fermatCubic_properties Ω₀ h30
  obtain ⟨-, hc₁, -⟩ := fermatCubic_properties Ω₁ h31
  obtain ⟨E₀⟩ := transport e₀ a₀
  obtain ⟨E₁⟩ := transport e₁ a₁
  exact ⟨fun E ↦ (isEmpty_fundamentalGroup_equiv_fermatCubic Ω₀ Ω₁ p h30 h31 h₁ (a₀ ≫ e₀.hom) (a₁ ≫ e₁.hom)).false
    ((E₁.symm.trans E).trans E₀)⟩

variable {R} in
/-- X.2.5, an explicit smooth family: the cubic `x³ + y³ + z³ = 0` over a principal ideal domain in which `3` is invertible.
Let `b₁` be a geometric point that specializes to `b₀`, such that the prime number `p` is zero at `b₀` and not at `b₁`. There
is a continuous surjective homomorphism from the fundamental group of the fibre at `b₁` to that of the fibre at `b₀`, and no
such homomorphism is injective. In particular the specialization homomorphism of X.2.4 is not an isomorphism. -/
theorem exists_specialization_not_injective_cubic (h3 : IsUnit (3 : R)) (b₀ : Spec (.of Ω₀) ⟶ Spec (.of R))
    (b₁ : Spec (.of Ω₁) ⟶ Spec (.of R)) (hb : b₁ (IsLocalRing.closedPoint Ω₁) ⤳ b₀ (IsLocalRing.closedPoint Ω₀)) (p : ℕ)
    (hp : p.Prime) (h₀ : (p : Ω₀) = 0) (h₁ : (p : Ω₁) ≠ 0)
    (a₀ : Spec (.of Ω₀) ⟶ pullback (toSpec (cubic R) (cubic_isHomogeneous R)) b₀)
    (a₁ : Spec (.of Ω₁) ⟶ pullback (toSpec (cubic R) (cubic_isHomogeneous R)) b₁) :
    (∃ sp : ExposeV.etaleFundamentalGroup Ω₁ a₁ →* ExposeV.etaleFundamentalGroup Ω₀ a₀,
      Continuous sp ∧ Function.Surjective sp) ∧
    ∀ sp : ExposeV.etaleFundamentalGroup Ω₁ a₁ →* ExposeV.etaleFundamentalGroup Ω₀ a₀,
      Continuous sp → Function.Surjective sp → ¬ Function.Injective sp := by
  have hsm := smooth_toSpec_cubic h3
  have hgc := geometricallyConnected_toSpec_cubic h3
  have hsep : IsSeparable (toSpec (cubic R) (cubic_isHomogeneous R)) :=
    (isSeparable_iff _).2 ⟨inferInstance, inferInstance⟩
  refine ⟨specializationSurjectiveStatement _ Ω₀ Ω₁ b₀ b₁ hb a₀ a₁, fun sp hsp hsurj hinj ↦ ?_⟩
  let E : ExposeV.etaleFundamentalGroup Ω₁ a₁ ≃* ExposeV.etaleFundamentalGroup Ω₀ a₀ :=
    MulEquiv.ofBijective sp ⟨hinj, hsurj⟩
  let H := Continuous.homeoOfEquivCompactToT2 (f := E.toEquiv) hsp
  exact (isEmpty_fundamentalGroup_equiv_cubic h3 b₀ b₁ p hp h₀ h₁ a₀ a₁).false
    { E with
      continuous_toFun := hsp
      continuous_invFun := H.symm.continuous }

end Family

end SGA.SGA1.ExposeX.FermatCubic
