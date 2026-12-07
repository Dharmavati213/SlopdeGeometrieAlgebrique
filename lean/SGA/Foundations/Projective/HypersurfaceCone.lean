/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.ConeGrading
import SGA.Foundations.Projective.PlaneModelFamily

/-!
# Hypersurfaces: scaling a variable, cones, flat families

We consider hypersurfaces `V₊(F)`, where `F` is a homogeneous polynomial in variables `xᵢ`, `i ∈ σ`,
and one more variable `z` (the variable `none` of `Option σ`).

* `AlgebraicGeometry.ProjHypersurface.scaleIso`: for a unit `a`, the hypersurfaces `F(x, z) = 0` and
  `F(x, a z) = 0` are isomorphic.
* `AlgebraicGeometry.ProjHypersurface.coneIso`: if `z` does not occur in `F`, then `V₊(F)` is the cone
  over the hypersurface `F(x) = 0`.
* `AlgebraicGeometry.ProjHypersurface.flat_toSpec_of_forall_prime`: a family of hypersurfaces over a
  principal ideal domain is flat if no equation vanishes modulo a prime element.
-/

universe u

open CategoryTheory MvPolynomial HomogeneousLocalization AlgebraicGeometry IndexedProjectiveSpace

noncomputable section

namespace AlgebraicGeometry.ProjHypersurface

/-- Equal equations have isomorphic hypersurfaces. -/
lemma nonempty_iso_of_eq {σ R : Type u} [CommRing R] {P P' : MvPolynomial σ R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hP' : P'.IsHomogeneous d) (h : P = P') :
    Nonempty (projHypersurface P hP ≅ projHypersurface P' hP') := by
  subst h
  exact ⟨Iso.refl _⟩

/-- A polynomial that is homogeneous of degree `n`, evaluated at elements of degree `1` of a graded
algebra, has degree `n`. -/
lemma aeval_mem_of_isHomogeneous {τ R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] (f : τ → B) (hf : ∀ i, f i ∈ ℬ 1)
    {Q : MvPolynomial τ R} {n : ℕ} (hQ : Q.IsHomogeneous n) : aeval f Q ∈ ℬ n := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h₁ : ∏ i ∈ m.support, f i ^ m i ∈ ℬ (∑ i ∈ m.support, m i • 1) :=
    SetLike.prod_mem_graded (A := ℬ) (fun i ↦ m i • 1) (fun i ↦ f i ^ m i) fun i _ ↦
      SetLike.pow_mem_graded (A := ℬ) (m i) (hf i)
  have h₂ : ∑ i ∈ m.support, m i • 1 = n := by
    have h := hQ (mem_support_iff.mp hm)
    rw [← h, Finsupp.weight_apply, Finsupp.sum]
    simp
  rwa [h₂] at h₁

section Scale

variable {σ R : Type u} [CommRing R]

variable (σ) in
/-- The substitution `z ↦ a z`. -/
def scale (a : R) : MvPolynomial (Option σ) R →ₐ[R] MvPolynomial (Option σ) R :=
  aeval fun o ↦ o.elim (C a * X none) fun i ↦ X (some i)

lemma scale_isHomogeneous (a : R) {F : MvPolynomial (Option σ) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (scale σ a F).IsHomogeneous d :=
  mem_grading.mp (aeval_mem_of_isHomogeneous (grading (Option σ) R) _
    (fun o ↦ by
      cases o with
      | none => exact mem_grading.mpr ((isHomogeneous_X R _).C_mul a)
      | some i => exact mem_grading.mpr (isHomogeneous_X R _)) hF)

lemma scale_scale (a b : R) (h : a * b = 1) (P : MvPolynomial (Option σ) R) :
    scale σ a (scale σ b P) = P := by
  have : (scale σ a).comp (scale σ b) = AlgHom.id R _ := by
    refine algHom_ext fun o ↦ ?_
    cases o with
    | none =>
      simp only [scale, AlgHom.comp_apply, aeval_X, Option.elim_none, map_mul, AlgHom.id_apply]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, ← mul_assoc,
        ← C_mul, mul_comm b a, h, C_1, one_mul]
    | some i => simp [scale]
  exact DFunLike.congr_fun this P

/-- The equation `F(x, z)` generates the same kind of ideal as `F(x, a z)`. -/
lemma nonempty_scaleIso (a b : R) (h : a * b = 1) {F : MvPolynomial (Option σ) R} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    Nonempty (projHypersurface F hF ≅ projHypersurface (scale σ a F) (scale_isHomogeneous a hF)) := by
  let I := (ideal F hF).toIdeal
  let J := (ideal (scale σ a F) (scale_isHomogeneous a hF)).toIdeal
  have hI : ∀ P ∈ I, scale σ a P ∈ J := by
    intro P hP
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hJ : ∀ P ∈ J, scale σ b P ∈ I := by
    intro P hP
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    rw [map_mul, scale_scale b a (by rw [mul_comm, h])]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  let φ : MvPolynomial (Option σ) R ⧸ J →+* MvPolynomial (Option σ) R ⧸ I :=
    Ideal.quotientMap I (scale σ b).toRingHom (fun P hP ↦ hJ P hP)
  let ψ : MvPolynomial (Option σ) R ⧸ I →+* MvPolynomial (Option σ) R ⧸ J :=
    Ideal.quotientMap J (scale σ a).toRingHom (fun P hP ↦ hI P hP)
  have h₁ : ∀ x, ψ (φ x) = x := by
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk J) (scale_scale a b h P)
  have h₂ : ∀ x, φ (ψ x) = x := by
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk I) (scale_scale b a (by rw [mul_comm, h]) P)
  let Φ : (ideal (scale σ a F) (scale_isHomogeneous a hF)).quotientGrading →+*ᵍ
      (ideal F hF).quotientGrading :=
    { toRingHom := φ
      map_mem := by
        rintro i _ ⟨P, hP, rfl⟩
        exact ⟨scale σ b P, mem_grading.mpr (scale_isHomogeneous b (mem_grading.mp hP)), rfl⟩ }
  have hb : Function.Bijective Φ := Function.bijective_iff_has_inverse.mpr ⟨ψ, h₁, h₂⟩
  have hirr := Proj.irrelevant_le_map_of_surjective' Φ hb
  have := Proj.isIso_map_of_bijective Φ hb hirr
  exact ⟨asIso (Proj.map Φ hirr)⟩

end Scale

section Cone

variable {σ R : Type u} [CommRing R] {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d)

/-- The homogeneous coordinate ring of the hypersurface `F(x) = 0`. -/
abbrev coordRing : Type u := MvPolynomial σ R ⧸ (ideal F hF).toIdeal

include hF in
/-- The equation `F(x) = 0`, as an equation in which `z` does not occur. -/
lemma rename_isHomogeneous : (rename some F : MvPolynomial (Option σ) R).IsHomogeneous d :=
  hF.rename_isHomogeneous

/-- The variables of `R[x, z]`, as elements of `S[z]`, where `S` is the coordinate ring of
`F(x) = 0`. -/
def coneVar (o : Option σ) : Polynomial (coordRing hF) :=
  o.elim Polynomial.X fun i ↦ Polynomial.C (Ideal.Quotient.mk _ (X i))

lemma aeval_coneVar_rename (P : MvPolynomial σ R) :
    aeval (coneVar hF) (rename some P) = Polynomial.C (Ideal.Quotient.mk (ideal F hF).toIdeal P) := by
  let g : MvPolynomial σ R →ₐ[R] Polynomial (coordRing hF) :=
    (Polynomial.CAlgHom (R := R) (A := coordRing hF)).comp (Ideal.Quotient.mkₐ R (ideal F hF).toIdeal)
  have : (aeval (coneVar hF)).comp (rename some) = g := by
    refine algHom_ext fun i ↦ ?_
    simp [g, coneVar]
    rfl
  exact DFunLike.congr_fun this P

/-- The homomorphism from the coordinate ring of `F(x) = 0` in the variables `x`, `z` to `S[z]`. -/
def coneHom : coordRing (rename_isHomogeneous hF) →ₐ[R] Polynomial (coordRing hF) :=
  Ideal.Quotient.liftₐ _ (aeval (coneVar hF)) fun P hP ↦ by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    rw [map_mul, aeval_coneVar_rename, Ideal.Quotient.eq_zero_iff_mem.mpr, map_zero, zero_mul]
    exact Ideal.mem_span_singleton_self F

lemma coneHom_mk (P : MvPolynomial (Option σ) R) :
    coneHom hF (Ideal.Quotient.mk _ P) = aeval (coneVar hF) P := rfl

/-- The inverse of `coneHom`, on the coefficients. -/
def coneInvCoeff : coordRing hF →ₐ[R] coordRing (rename_isHomogeneous hF) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ R _).comp (rename some)) fun P hP ↦ by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    rw [AlgHom.comp_apply, map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

/-- The inverse of `coneHom`. -/
def coneInv : Polynomial (coordRing hF) →+* coordRing (rename_isHomogeneous hF) :=
  Polynomial.eval₂RingHom (coneInvCoeff hF : coordRing hF →+* _) (Ideal.Quotient.mk _ (X none))

lemma coneInv_coneHom (x : coordRing (rename_isHomogeneous hF)) : coneInv hF (coneHom hF x) = x := by
  have : ((coneInv hF).comp (coneHom hF : _ →+* Polynomial (coordRing hF))).comp
      (Ideal.Quotient.mk (ideal (rename some F) (rename_isHomogeneous hF)).toIdeal) =
      Ideal.Quotient.mk _ := by
    refine ringHom_ext (fun r ↦ ?_) fun o ↦ ?_
    · change coneInv hF (aeval (coneVar hF) (C r)) = _
      rw [aeval_C, Polynomial.algebraMap_apply]
      change Polynomial.eval₂ _ _ (Polynomial.C _) = _
      rw [Polynomial.eval₂_C]
      exact (coneInvCoeff hF).commutes r
    · change coneInv hF (aeval (coneVar hF) (X o)) = _
      rw [aeval_X]
      cases o with
      | none => exact Polynomial.eval₂_X _ _
      | some i =>
        change Polynomial.eval₂ _ _ (Polynomial.C _) = _
        rw [Polynomial.eval₂_C]
        change Ideal.Quotient.mk _ (rename some (X i)) = _
        rw [rename_X]
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact RingHom.congr_fun this P

lemma coneHom_coneInv (p : Polynomial (coordRing hF)) : coneHom hF (coneInv hF p) = p := by
  have : (coneHom hF : coordRing (rename_isHomogeneous hF) →+* _).comp (coneInv hF) =
      RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun x ↦ ?_) ?_
    · obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      change coneHom hF (Polynomial.eval₂ _ _ (Polynomial.C _)) = _
      rw [Polynomial.eval₂_C]
      change aeval (coneVar hF) (rename some P) = _
      rw [aeval_coneVar_rename]
      rfl
    · change coneHom hF (Polynomial.eval₂ _ _ Polynomial.X) = _
      rw [Polynomial.eval₂_X, coneHom_mk, aeval_X]
      rfl
  exact RingHom.congr_fun this p

lemma coneVar_mem (o : Option σ) :
    coneVar hF o ∈ Polynomial.totalGrading (ideal F hF).quotientGrading 1 := by
  cases o with
  | none => exact Polynomial.X_mem_totalGrading
  | some i =>
    have h : Ideal.Quotient.mk (ideal F hF).toIdeal (X i) ∈ (ideal F hF).quotientGrading 1 :=
      HomogeneousIdeal.mk_mem_quotientGrading (X_mem_grading i)
    have := Polynomial.monomial_mem_totalGrading (𝒜 := (ideal F hF).quotientGrading) (add_zero 1) h
    rwa [Polynomial.monomial_zero_left] at this

/-- If `z` does not occur in the equation, the hypersurface is the cone over `F(x) = 0`. -/
lemma nonempty_coneIso : Nonempty
    (Proj (Polynomial.totalGrading (ideal F hF).quotientGrading) ≅
      projHypersurface (rename some F) (rename_isHomogeneous hF)) := by
  let Φ : (ideal (rename some F) (rename_isHomogeneous hF)).quotientGrading →+*ᵍ
      Polynomial.totalGrading (ideal F hF).quotientGrading :=
    { toRingHom := coneHom hF
      map_mem := by
        rintro i _ ⟨P, hP, rfl⟩
        exact aeval_mem_of_isHomogeneous _ _ (coneVar_mem hF) (mem_grading.mp hP) }
  have hb : Function.Bijective Φ :=
    Function.bijective_iff_has_inverse.mpr ⟨coneInv hF, coneInv_coneHom hF, coneHom_coneInv hF⟩
  have hirr := Proj.irrelevant_le_map_of_surjective' Φ hb
  have := Proj.isIso_map_of_bijective Φ hb hirr
  exact ⟨asIso (Proj.map Φ hirr)⟩

end Cone

section Flat

variable {σ R : Type u} [CommRing R] [IsDomain R] {G : MvPolynomial σ R} {d : ℕ}
  (hG : G.IsHomogeneous d)

/-- If `G` does not vanish modulo a prime element `p`, then `p` is not a zero divisor modulo `G`. -/
lemma mem_ideal_of_prime_mul {p : R} (hp : Prime p)
    (hGp : map (Ideal.Quotient.mk (Ideal.span {p})) G ≠ 0) {P : MvPolynomial σ R}
    (h : C p * P ∈ (ideal G hG).toIdeal) : P ∈ (ideal G hG).toIdeal := by
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp h
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have h₁ := congrArg (map (Ideal.Quotient.mk (Ideal.span {p}))) hQ
  have hp0 : Ideal.Quotient.mk (Ideal.span {p}) p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p)
  rw [map_mul, map_C, hp0, C_0, zero_mul, map_mul] at h₁
  have hQ0 : map (Ideal.Quotient.mk (Ideal.span {p})) Q = 0 :=
    (mul_eq_zero.mp h₁.symm).resolve_left hGp
  have hdvd : C p ∣ Q := by
    rw [C_dvd_iff_map_hom_eq_zero (Ideal.Quotient.mk (Ideal.span {p})) p fun r' ↦ by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]]
    exact hQ0
  obtain ⟨Q', rfl⟩ := hdvd
  refine Ideal.mem_span_singleton.mpr ⟨Q', ?_⟩
  have hC : (C p : MvPolynomial σ R) ≠ 0 := C_ne_zero.mpr hp.ne_zero
  refine mul_left_cancel₀ hC ?_
  rw [hQ]
  ring

/-- A family of hypersurfaces over a principal ideal domain, whose equation does not vanish modulo any
prime element, has a torsion free coordinate ring. -/
lemma isTorsionFree_quotient [IsPrincipalIdealRing R]
    (H : ∀ p : R, Prime p → map (Ideal.Quotient.mk (Ideal.span {p})) G ≠ 0) :
    Module.IsTorsionFree R (MvPolynomial σ R ⧸ (ideal G hG).toIdeal) := by
  have key (r : R) (hr : r ≠ 0) : ∀ P : MvPolynomial σ R, C r * P ∈ (ideal G hG).toIdeal →
      P ∈ (ideal G hG).toIdeal := by
    induction r using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hr
    | h₂ x hx =>
      intro P hP
      obtain ⟨y, hy⟩ := hx.exists_left_inv
      have := Ideal.mul_mem_left _ (C y) hP
      rwa [← mul_assoc, ← C_mul, hy, C_1, one_mul] at this
    | h₃ a p ha hp ih =>
      intro P hP
      rw [C_mul, mul_assoc] at hP
      exact ih ha P (mem_ideal_of_prime_mul hG hp (H p hp) hP)
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r x hx ↦ ?_
  by_contra! hcon
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine hcon.2 (Ideal.Quotient.eq_zero_iff_mem.mpr (key r hcon.1 P ?_))
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← smul_eq_C_mul]
  exact hx

/-- A family of hypersurfaces over a principal ideal domain, whose equation does not vanish modulo any
prime element, is flat. -/
theorem flat_toSpec_of_forall_prime [IsPrincipalIdealRing R]
    (H : ∀ p : R, Prime p → map (Ideal.Quotient.mk (Ideal.span {p})) G ≠ 0) :
    Flat (toSpec G hG) := by
  have htf := isTorsionFree_quotient hG H
  set A := MvPolynomial σ R ⧸ (ideal G hG).toIdeal
  have hflat : Module.Flat R A := inferInstance
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  refine IsZariskiLocalAtSource.of_openCover (P := @Flat)
    (Proj.affineOpenCover (ideal G hG).quotientGrading).openCover fun i ↦ ?_
  let s : A := i.2
  have hs : s ∈ (ideal G hG).quotientGrading i.1 := i.2.2
  have hk : 0 < (i.1 : ℕ) := i.1.2
  change Flat (Proj.awayι _ s hs hk ≫ Proj.toSpecBase _)
  rw [Proj.awayι_toSpecBase, HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom,
    RingHom.flat_algebraMap_iff]
  have hfl : Module.Flat R (Localization.Away s) := Module.Flat.trans R A (Localization.Away s)
  have : Module.IsTorsionFree R (Away (ideal G hG).quotientGrading s) :=
    Function.Injective.moduleIsTorsionFree _ (HomogeneousLocalization.val_injective _)
      (fun r y ↦ HomogeneousLocalization.val_smul _ r y)
  infer_instance

end Flat

end AlgebraicGeometry.ProjHypersurface
