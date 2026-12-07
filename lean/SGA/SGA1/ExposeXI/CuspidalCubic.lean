/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.PowerMap
import SGA.SGA1.ExposeIX.FundamentalGroupDescent
import SGA.SGA1.ExposeXI.PlaneDegeneration
import SGA.SGA1.ExposeXI.ProjectiveSpaceSimplyConnected

/-!
# SGA 1, X.2.5: an elliptic curve that degenerates to a cuspidal curve

* `isSimplyConnected_cusp`: the cuspidal cubic `z³ = x² y` over an algebraically closed field is simply
  connected. The map `(s : t) ↦ (s³ : t³ : s² t)` from the line is finite, surjective and universally
  injective.
* `cuspidalDegeneration`: over a discrete valuation ring in which `3` is a unit, with uniformizer `π`, the
  smooth cubic `z³ - x² y + π x y² = 0` degenerates to the cuspidal cubic.
* `not_injective_cuspidalDegeneration`: so the specialization homomorphism is not injective.
-/

universe u

open CategoryTheory Limits MvPolynomial AlgebraicGeometry
open IndexedProjectiveSpace (grading mem_grading X_mem_grading iSup_basicOpen_X)
open AlgebraicGeometry.ProjHypersurface

noncomputable section

namespace SGA.SGA1.ExposeXI.CuspidalCubic

open PlaneDegeneration

section Equation

variable {R : Type u} [CommRing R]

/-- The polynomial `z³ - x² y + π x y²`. -/
def eqn (π : R) : MvPolynomial Var.{u} R := X vz ^ 3 - X vx ^ 2 * X vy + C π * (X vx * X vy ^ 2)

lemma eqn_isHomogeneous (π : R) : (eqn π).IsHomogeneous 3 := by
  have h (i : Var.{u}) : (X i : MvPolynomial Var.{u} R).IsHomogeneous 1 := isHomogeneous_X R i
  refine ((by simpa using (h vz).pow 3 : (X vz ^ 3 : MvPolynomial Var.{u} R).IsHomogeneous 3).sub
    (by simpa using ((h vx).pow 2).mul (h vy))).add ?_
  exact IsHomogeneous.C_mul (by simpa using (h vx).mul ((h vy).pow 2)) π

lemma map_eqn {R' : Type u} [CommRing R'] (φ : R →+* R') (π : R) : map φ (eqn π) = eqn (φ π) := by
  simp [eqn]

lemma pderiv_z (π : R) : pderiv vz (eqn π) = 3 * X vz ^ 2 := by
  simp [eqn, pderiv_X]

lemma pderiv_x (π : R) : pderiv vx (eqn π) = -(2 * X vx * X vy) + C π * X vy ^ 2 := by
  simp [eqn, pderiv_X]
  ring

lemma pderiv_y (π : R) : pderiv vy (eqn π) = -X vx ^ 2 + C π * (2 * X vx * X vy) := by
  simp [eqn, pderiv_X]
  ring

end Equation

section Field

variable {K : Type u} [Field K]

/-- The ideal of the equation and its derivatives. -/
abbrev jac (π : K) : Ideal (MvPolynomial Var.{u} K) :=
  Ideal.span (insert (eqn π) (Set.range fun j ↦ pderiv j (eqn π)))

lemma pderiv_mem (π : K) (i : Var.{u}) : pderiv i (eqn π) ∈ jac π :=
  Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

lemma dz_mem (h3 : (3 : K) ≠ 0) (π : K) : (X vz ^ 2 : MvPolynomial Var.{u} K) ∈ jac π := by
  have h := Ideal.mul_mem_left _ (C (3 : K)⁻¹) (pderiv_mem π vz)
  have h1 : (C (3 : K)⁻¹ * 3 : MvPolynomial Var.{u} K) = 1 := by
    rw [show (3 : MvPolynomial Var.{u} K) = C 3 from (map_ofNat C 3).symm, ← C_mul,
      inv_mul_cancel₀ h3, C_1]
  rwa [pderiv_z, ← mul_assoc, h1, one_mul] at h

lemma dx_mem (π : K) :
    (-(2 * X vx * X vy) + C π * X vy ^ 2 : MvPolynomial Var.{u} K) ∈ jac π := by
  rw [← pderiv_x]
  exact pderiv_mem π vx

lemma dy_mem (π : K) :
    (-X vx ^ 2 + C π * (2 * X vx * X vy) : MvPolynomial Var.{u} K) ∈ jac π := by
  rw [← pderiv_y]
  exact pderiv_mem π vy

lemma mem_of_C_mul_mem {I : Ideal (MvPolynomial Var.{u} K)} {c : K} (hc : c ≠ 0)
    {P : MvPolynomial Var.{u} K} (h : C c * P ∈ I) : P ∈ I := by
  have h1 := Ideal.mul_mem_left I (C c⁻¹) h
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h1

/-- The cubic `z³ - x² y + π x y² = 0` satisfies the Jacobian condition if `3 π ≠ 0`. -/
lemma jacobianCondition_eqn (h3 : (3 : K) ≠ 0) {π : K} (hπ : π ≠ 0) : JacobianCondition (eqn π) := by
  have a := dx_mem π
  have b := dy_mem π
  have C3 : (C 3 : MvPolynomial Var.{u} K) = 3 := map_ofNat C 3
  -- `x y²` is in the ideal
  have h1 : (X vx * X vy ^ 2 : MvPolynomial Var.{u} K) ∈ jac π := by
    refine mem_of_C_mul_mem (mul_ne_zero h3 hπ) ?_
    have h := sub_mem (Ideal.mul_mem_left _ (2 * X vy) b) (Ideal.mul_mem_left _ (X vx) a)
    convert h using 1
    rw [C_mul, C3]
    ring
  have h2 : (X vx ^ 2 * X vy : MvPolynomial Var.{u} K) ∈ jac π := by
    have h := sub_mem (Ideal.mul_mem_left _ (C π * 2) h1) (Ideal.mul_mem_left _ (X vy) b)
    convert h using 1
    ring
  refine forall_var ⟨3, ?_⟩ ⟨3, ?_⟩ ⟨2, dz_mem h3 π⟩
  · have h := sub_mem (Ideal.mul_mem_left _ (C π * 2) h2) (Ideal.mul_mem_left _ (X vx) b)
    convert h using 1
    ring
  · refine mem_of_C_mul_mem hπ ?_
    have h := add_mem (Ideal.mul_mem_left _ (X vy) a) (Ideal.mul_mem_left _ 2 h1)
    convert h using 1
    ring

lemma eqn_ne_zero (π : K) : eqn π ≠ 0 := by
  intro h
  have := congrArg (eval fun i : Var.{u} ↦ if i = vz then (1 : K) else 0) h
  simp [eqn] at this

/-- The equation `z³ - x² y` has no multiple factor. -/
lemma squarefree_eqn (h3 : (3 : K) ≠ 0) : Squarefree (eqn (0 : K)) := by
  refine squarefree_of_isRelPrime (dz_mem h3 0) (dy_mem 0) (isRelPrime_X_pow 2 ?_)
  rintro ⟨Q, hQ⟩
  have := congrArg (eval fun i : Var.{u} ↦ if i = vx then (1 : K) else 0) hQ
  simp at this

end Field

section Cusp

variable (K : Type u) [Field K]

/-- The two variables `s` and `t`. -/
abbrev Two : Type u := ULift.{u} (Fin 2)

/-- The variable `s`. -/
abbrev vs : Two.{u} := ⟨0⟩
/-- The variable `t`. -/
abbrev vt : Two.{u} := ⟨1⟩

/-- The grading of the polynomial ring in `s` and `t`. -/
abbrev LGr : ℕ → Submodule K (MvPolynomial Two.{u} K) := grading Two.{u} K

/-- The projective line. -/
abbrev line : Scheme.{u} := AlgebraicGeometry.Proj (LGr.{u} K)

/-- The cuspidal cubic `z³ = x² y`. -/
abbrev cusp : Scheme.{u} := projHypersurface (eqn (0 : K)) (eqn_isHomogeneous 0)

/-- The forms `s³`, `t³`, `s² t`. -/
def forms (i : Var.{u}) : MvPolynomial Two.{u} K := ![X vs ^ 3, X vt ^ 3, X vs ^ 2 * X vt] i.down

lemma forms_isHomogeneous (i : Var.{u}) : (forms K i).IsHomogeneous 3 := by
  have h (i : Two.{u}) : (X i : MvPolynomial Two.{u} K).IsHomogeneous 1 := isHomogeneous_X K i
  refine forall_var (P := fun i ↦ (forms K i).IsHomogeneous 3) ?_ ?_ ?_ i
  · simpa [forms] using (h vs).pow 3
  · simpa [forms] using (h vt).pow 3
  · simpa [forms] using ((h vs).pow 2).mul (h vt)

lemma aeval_forms : aeval (forms K) (eqn (0 : K)) = 0 := by
  simp [eqn, forms]
  ring

/-- The homomorphism `x ↦ s³`, `y ↦ t³`, `z ↦ s² t`. -/
def param : coordRing (eqn_isHomogeneous (0 : K)) →ₐ[K] MvPolynomial Two.{u} K :=
  lift _ (forms K) (aeval_forms K)

lemma param_coord (i : Var.{u}) : param K (coord _ i) = forms K i := lift_coord _ _ _ i

/-- The grading of the coordinate ring of the cuspidal cubic. -/
abbrev Gr : ℕ → Submodule K (coordRing (eqn_isHomogeneous (0 : K))) :=
  (ideal (eqn (0 : K)) (eqn_isHomogeneous 0)).quotientGrading

lemma param_mem (d : ℕ) : ∀ a ∈ Gr K d, (param K : _ →+* MvPolynomial Two.{u} K) a ∈
    grading Two.{u} K (d * 3) := by
  rintro _ ⟨P, hP, rfl⟩
  rw [mem_grading, mul_comm]
  exact (mem_grading.mp hP).aeval (forms K) (forms_isHomogeneous K)

/-- The coordinate `x` or `y` whose image is the cube of `s` or of `t`. -/
def cube (i : Two.{u}) : Var.{u} := ![vx, vy] i.down

lemma param_cube (i : Two.{u}) :
    (param K : coordRing (eqn_isHomogeneous (0 : K)) →+* MvPolynomial Two.{u} K)
      (coord _ (cube i)) = X i ^ 3 := by
  refine (param_coord K _).trans ?_
  obtain ⟨i⟩ := i
  fin_cases i <;> rfl

lemma exists_mem_basicOpen (p : line.{u} K) :
    ∃ i, p ∈ Proj.basicOpen (LGr.{u} K) (X i) :=
  TopologicalSpace.Opens.mem_iSup.mp ((iSup_basicOpen_X Two.{u} K).ge (Set.mem_univ p))

lemma exists_mem (p : line.{u} K) :
    ∃ (d : ℕ) (t : coordRing (eqn_isHomogeneous (0 : K))) (_ : 0 < d) (_ : t ∈ Gr K d),
      p ∈ Proj.basicOpen (LGr.{u} K) ((param K : _ →+* MvPolynomial Two.{u} K) t) := by
  obtain ⟨i, hi⟩ := exists_mem_basicOpen K p
  refine ⟨1, coord _ (cube i), one_pos, coord_mem _ _, ?_⟩
  rw [param_cube, Proj.basicOpen_pow _ _ _ three_pos]
  exact hi

/-- The map `(s : t) ↦ (s³ : t³ : s² t)`. -/
def toCusp : line.{u} K ⟶ cusp K :=
  Proj.powMap (Gr K) (LGr.{u} K) X (X_mem_grading (R := K)) (iSup_basicOpen_X Two.{u} K)
    (param K : _ →+* MvPolynomial Two.{u} K) (param_mem K) (exists_mem K)

lemma toCusp_preimage (i : Two.{u}) : toCusp K ⁻¹ᵁ Proj.basicOpen (Gr K) (coord _ (cube i)) =
    Proj.basicOpen (LGr.{u} K) (X i) := by
  rw [toCusp, Proj.powMap_preimage_basicOpen _ _ _ _ _ _ _ _ (coord_mem _ _) one_pos, param_cube,
    Proj.basicOpen_pow _ _ _ three_pos]

/-- The open sets `x ≠ 0` and `y ≠ 0` cover the cuspidal cubic. -/
lemma exists_mem_basicOpen_cube (p : cusp K) :
    ∃ i : Two.{u}, p ∈ Proj.basicOpen (Gr K) (coord _ (cube i)) := by
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_basicOpen_coord (eqn_isHomogeneous (0 : K))).ge (Set.mem_univ p))
  by_cases hx : p ∈ Proj.basicOpen (Gr K) (coord _ vx)
  · exact ⟨vs, hx⟩
  · refine ⟨vt, ?_⟩
    have hx' : coord (eqn_isHomogeneous (0 : K)) vx ∈ p.asHomogeneousIdeal := by
      by_contra h
      exact hx h
    have hrel : coord (eqn_isHomogeneous (0 : K)) vz ^ 3 =
        coord (eqn_isHomogeneous (0 : K)) vx ^ 2 * coord (eqn_isHomogeneous (0 : K)) vy := by
      have h := mk_self (eqn_isHomogeneous (0 : K))
      have h0 : eqn (0 : K) = X vz ^ 3 - X vx ^ 2 * X vy := by simp [eqn]
      have h1 := (congrArg (Ideal.Quotient.mk (ideal (eqn (0 : K)) (eqn_isHomogeneous 0)).toIdeal) h0).symm.trans h
      rw [map_sub] at h1
      exact sub_eq_zero.mp h1
    have hz : coord (eqn_isHomogeneous (0 : K)) vz ∈ p.asHomogeneousIdeal := by
      refine p.isPrime.mem_of_pow_mem 3 ?_
      rw [hrel]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hx' 2 two_pos)
    revert hj
    refine forall_var (P := fun j ↦ p ∈ Proj.basicOpen (Gr K) (coord _ j) →
      p ∈ Proj.basicOpen (Gr K) (coord _ vy)) ?_ ?_ ?_ j
    · exact fun h ↦ (h hx').elim
    · exact id
    · exact fun h ↦ (h hz).elim

/-- The equation between the coordinates. -/
lemma map_coord_vz {F : Type*} [CommRing F] (Φ : coordRing (eqn_isHomogeneous (0 : K)) →+* F) :
    Φ (coord _ vz) ^ 3 = Φ (coord _ vx) ^ 2 * Φ (coord _ vy) := by
  have h := mk_self (eqn_isHomogeneous (0 : K))
  have h0 : eqn (0 : K) = X vz ^ 3 - X vx ^ 2 * X vy := by simp [eqn]
  have h1 := (congrArg (Ideal.Quotient.mk (ideal (eqn (0 : K)) (eqn_isHomogeneous 0)).toIdeal)
    h0).symm.trans h
  rw [map_sub] at h1
  have h2 := congrArg Φ (sub_eq_zero.mp h1)
  rw [map_pow, map_mul, map_pow, map_pow, map_mul, map_pow] at h2
  exact h2

/-- The map from the line to the cuspidal cubic is a morphism over `K`. -/
lemma toCusp_toSpec : toCusp K ≫ toSpec (eqn (0 : K)) (eqn_isHomogeneous 0) =
    Proj.toSpecBase (LGr.{u} K) := by
  exact Proj.powMap_toSpecBase (Gr K) (LGr.{u} K) X (X_mem_grading (R := K)) (iSup_basicOpen_X Two.{u} K)
    (param K) (param_mem K) (exists_mem K) fun i ↦ ⟨_, coord_mem _ (cube i), param_cube K i⟩

instance : IsProper (toCusp K) := by
  have : IsProper (toCusp K ≫ toSpec (eqn (0 : K)) (eqn_isHomogeneous 0)) := by
    rw [toCusp_toSpec]
    change IsProper (IndexedProjectiveSpace.projToSpec Two.{u} K)
    rw [← IndexedProjectiveSpace.isoProj_hom_over]
    infer_instance
  exact IsProper.of_comp _ (toSpec (eqn (0 : K)) (eqn_isHomogeneous 0))

instance : IsFinite (toCusp K) := by
  refine IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, ?_⟩
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun p ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_basicOpen_cube K p
  refine ⟨_, hi, Proj.isAffineOpen_basicOpen _ _ (coord_mem _ _) one_pos, ?_⟩
  rw [toCusp_preimage]
  exact Proj.isAffineOpen_basicOpen _ _ (X_mem_grading i) one_pos

lemma ringHom_ext_two {F : Type*} [CommRing F] {Φ Ψ : MvPolynomial Two.{u} K →+* F}
    (h : ∀ r, Φ (C r) = Ψ (C r)) (hs : Φ (X vs) = Ψ (X vs)) (ht : Φ (X vt) = Ψ (X vt)) : Φ = Ψ := by
  refine ringHom_ext h fun i ↦ ?_
  obtain ⟨i⟩ := i
  fin_cases i
  exacts [hs, ht]

/-- In a field, a number is determined by its square and its cube. -/
lemma eq_of_sq_eq_of_cube_eq {F : Type*} [Field F] {a b : F} (h2 : a ^ 2 = b ^ 2) (h3 : a ^ 3 = b ^ 3) :
    a = b := by
  by_cases ha : a = 0
  · subst ha
    have : b ^ 2 = 0 := by rw [← h2]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this |>.symm
  · have h : a ^ 2 * (a - b) = 0 := by linear_combination h3 - b * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 ha))

/-- The map is universally injective: `u` is determined by `u²` and `u³`. -/
instance : UniversallyInjective (toCusp K) := by
  refine ((tfae_universallyInjective (toCusp K)).out 1 2).mpr ?_
  intro F hF p q hpq
  change p ≫ toCusp K = q ≫ toCusp K at hpq
  obtain ⟨i, hi⟩ := exists_mem_basicOpen K (p default)
  have hq : q default ∈ Proj.basicOpen (LGr.{u} K) (X i) := by
    rw [← toCusp_preimage] at hi ⊢
    have hi' : (p ≫ toCusp K) default ∈ Proj.basicOpen (Gr K) (coord _ (cube i)) := hi
    rw [hpq] at hi'
    exact hi'
  obtain ⟨Φ, h1, rfl⟩ := Proj.exists_eq_fieldPoint (LGr.{u} K) p (X_mem_grading i) hi
  obtain ⟨Ψ, h2, rfl⟩ := Proj.exists_eq_fieldPoint (LGr.{u} K) q (X_mem_grading i) hq
  rw [toCusp, Proj.fieldPoint_powMap _ _ _ _ _ _ _ _ (coord_mem _ (cube i)) (param_cube K i) Φ h1,
    Proj.fieldPoint_powMap _ _ _ _ _ _ _ _ (coord_mem _ (cube i)) (param_cube K i) Ψ h2] at hpq
  have e := Proj.fieldPoint_injective (Gr K) (coord_mem _ (cube i))
    (by rw [RingHom.comp_apply, param_cube, map_pow, h1, one_pow])
    (by rw [RingHom.comp_apply, param_cube, map_pow, h2, one_pow]) _ _ hpq
  have e' (j : Var.{u}) : Φ (forms K j) = Ψ (forms K j) := by
    have := RingHom.congr_fun e (coord _ j)
    rw [RingHom.comp_apply, RingHom.comp_apply] at this
    change Φ (param K (coord _ j)) = Ψ (param K (coord _ j)) at this
    rwa [param_coord] at this
  have ec (r : K) : Φ (C r) = Ψ (C r) := by
    have := RingHom.congr_fun e (algebraMap K _ r)
    rw [RingHom.comp_apply, RingHom.comp_apply] at this
    change Φ (param K (algebraMap K _ r)) = Ψ (param K (algebraMap K _ r)) at this
    rwa [AlgHom.commutes] at this
  have ex : Φ (X vs) ^ 3 = Ψ (X vs) ^ 3 := by simpa [forms] using e' vx
  have ey : Φ (X vt) ^ 3 = Ψ (X vt) ^ 3 := by simpa [forms] using e' vy
  have ez : Φ (X vs) ^ 2 * Φ (X vt) = Ψ (X vs) ^ 2 * Ψ (X vt) := by simpa [forms] using e' vz
  have hΦ : Φ = Ψ := by
    obtain ⟨i⟩ := i
    fin_cases i
    · change Φ (X vs) = 1 at h1
      change Ψ (X vs) = 1 at h2
      rw [h1, h2, one_pow, one_mul, one_mul] at ez
      exact ringHom_ext_two K ec (h1.trans h2.symm) ez
    · change Φ (X vt) = 1 at h1
      change Ψ (X vt) = 1 at h2
      rw [h1, h2, mul_one, mul_one] at ez
      exact ringHom_ext_two K ec (eq_of_sq_eq_of_cube_eq ez ex) (h1.trans h2.symm)
  subst hΦ
  rfl

/-- The map is surjective. -/
instance : Surjective (toCusp K) := by
  refine ⟨fun c ↦ ?_⟩
  let F := (cusp K).residueField c
  let γ : Spec (.of F) ⟶ cusp K := (cusp K).fromSpecResidueField c
  have hγ : γ default = c := by
    have : γ default ∈ Set.range γ := ⟨_, rfl⟩
    rwa [Scheme.range_fromSpecResidueField] at this
  obtain ⟨i, hi⟩ := exists_mem_basicOpen_cube K c
  obtain ⟨Φ, h1, hΦ⟩ := Proj.exists_eq_fieldPoint (Gr K) γ (coord_mem _ (cube i))
    (by rw [hγ]; exact hi)
  have hrel := map_coord_vz K Φ
  -- a point of the line above the given point
  obtain ⟨Ψ, h2, h3⟩ : ∃ Ψ : MvPolynomial Two.{u} K →+* F, Ψ (X i) = 1 ∧
      Ψ.comp (param K : coordRing (eqn_isHomogeneous (0 : K)) →+* MvPolynomial Two.{u} K) = Φ := by
    have hc : ∀ (Ψ : MvPolynomial Two.{u} K →+* F) (_ : ∀ r, Ψ (C r) = Φ (algebraMap K _ r))
        (_ : ∀ j, Ψ (forms K j) = Φ (coord _ j)),
        Ψ.comp (param K : coordRing (eqn_isHomogeneous (0 : K)) →+* MvPolynomial Two.{u} K) = Φ := by
      intro Ψ hr hj
      refine Ideal.Quotient.ringHom_ext (ringHom_ext (fun r ↦ ?_) fun j ↦ ?_)
      · refine Eq.trans ?_ (hr r)
        exact congrArg Ψ ((param K).commutes r)
      · refine Eq.trans ?_ (hj j)
        exact congrArg Ψ (param_coord K j)
    obtain ⟨i⟩ := i
    fin_cases i
    · change Φ (coord _ vx) = 1 at h1
      let Ψ : MvPolynomial Two.{u} K →+* F :=
        eval₂Hom (Φ.comp (algebraMap K _)) fun i ↦ ![1, Φ (coord _ vz)] i.down
      have es : Ψ (X vs) = 1 := eval₂Hom_X' _ _ _
      have et : Ψ (X vt) = Φ (coord _ vz) := eval₂Hom_X' _ _ _
      refine ⟨Ψ, es, hc Ψ (fun r ↦ eval₂Hom_C _ _ _) ?_⟩
      refine forall_var ?_ ?_ ?_
      · simp [forms, es, h1]
      · simp only [forms, Matrix.cons_val_one, Matrix.cons_val_zero, map_pow, et]
        rw [hrel, h1, one_pow, one_mul]
      · simp [forms, es, et]
    · change Φ (coord _ vy) = 1 at h1
      rw [h1, mul_one] at hrel
      let v : F := Φ (coord _ vx) / Φ (coord _ vz)
      have hv2 : v ^ 2 = Φ (coord _ vz) := by
        by_cases hz : Φ (coord _ vz) = 0
        · simp [v, hz]
        · rw [div_pow, ← hrel, pow_succ _ 2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hz)]
      have hv3 : v ^ 3 = Φ (coord _ vx) := by
        by_cases hz : Φ (coord _ vz) = 0
        · have : Φ (coord _ vx) = 0 := by
            refine (pow_eq_zero_iff two_ne_zero).mp ?_
            rw [← hrel, hz]
            simp
          simp [v, hz, this]
        · rw [pow_succ, hv2]
          exact mul_div_cancel₀ _ hz
      let Ψ : MvPolynomial Two.{u} K →+* F :=
        eval₂Hom (Φ.comp (algebraMap K _)) fun i ↦ ![v, 1] i.down
      have es : Ψ (X vs) = v := eval₂Hom_X' _ _ _
      have et : Ψ (X vt) = 1 := eval₂Hom_X' _ _ _
      refine ⟨Ψ, et, hc Ψ (fun r ↦ eval₂Hom_C _ _ _) ?_⟩
      refine forall_var ?_ ?_ ?_
      · simp [forms, es, hv3]
      · simp [forms, et, h1]
      · simp [forms, es, et, hv2]
  refine ⟨(Proj.fieldPoint (LGr.{u} K) Ψ (X_mem_grading i) (Proj.isUnit_of_eq_one' h2)) default, ?_⟩
  refine Eq.trans ?_ hγ
  have h4 : Proj.fieldPoint (LGr.{u} K) Ψ (X_mem_grading i) (Proj.isUnit_of_eq_one' h2) ≫ toCusp K =
      γ := by
    rw [hΦ, toCusp,
      Proj.fieldPoint_powMap _ _ _ _ _ _ _ _ (coord_mem _ (cube i)) (param_cube K i) Ψ h2]
    subst h3
    rfl
  exact congrArg (fun f : Spec (.of F) ⟶ cusp K ↦ f default) h4

/-- **X.2.5.** The cuspidal cubic over an algebraically closed field is simply connected. -/
theorem isSimplyConnected_cusp [IsAlgClosed K] : IsSimplyConnected (cusp K) := by
  have hL : IsSimplyConnected (line.{u} K) := ProjectiveSpace.isSimplyConnected_proj K Two.{u}
  have hcL : ConnectedSpace (line.{u} K) := hL.1
  have hc : ConnectedSpace (cusp K) := (toCusp K).surjective.connectedSpace (toCusp K).continuous
  have hN : IsLocallyNoetherian (cusp K) :=
    LocallyOfFiniteType.isLocallyNoetherian (toSpec (eqn (0 : K)) (eqn_isHomogeneous 0))
  obtain ⟨p⟩ : Nonempty (line.{u} K) := inferInstance
  let Ω := AlgebraicClosure ((line.{u} K).residueField p)
  let s : Spec (.of Ω) ⟶ line.{u} K :=
    Spec.map (CommRingCat.ofHom (algebraMap ((line.{u} K).residueField p) Ω)) ≫
      (line.{u} K).fromSpecResidueField p
  have hs := (isSimplyConnected_iff_subsingleton Ω s).1 hL
  have hb := ExposeIX.bijective_etaleFundamentalGroup_map_of_isFinite (toCusp K) Ω s
  exact (isSimplyConnected_iff_subsingleton Ω (s ≫ toCusp K)).2 hb.2.subsingleton

end Cusp

section Family

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}

/-- The family `z³ - x² y + π x y² = 0`. -/
abbrev family (π : A) : projHypersurface (eqn π) (eqn_isHomogeneous π) ⟶ Spec (.of A) :=
  toSpec (eqn π) (eqn_isHomogeneous π)

/-- The special fibre is the cuspidal cubic. -/
lemma nonempty_iso_cusp (hπ : Irreducible π) {K : Type u} [Field K] (φ : A →+* K)
    (hφ : ¬ Function.Injective φ) : Nonempty (fibre (eqn_isHomogeneous π) φ ≅ cusp K) :=
  nonempty_iso_of_eq _ _ (by rw [map_eqn, map_uniformizer_eq_zero hπ φ hφ])

/-- **X.2.5: an elliptic curve that degenerates to a cuspidal curve.** Let `A` be a discrete valuation
ring in which `3` is a unit, with uniformizer `π`. The family of cubics `z³ - x² y + π x y² = 0` is proper
and separable with geometrically connected fibres. The generic fibre over an algebraically closed field is
a smooth curve of genus `1`, and it is not simply connected. The special fibre over an algebraically closed
field is the cuspidal cubic `z³ = x² y`, and it is simply connected. -/
theorem cuspidalDegeneration (hπ : Irreducible π) (h3 : IsUnit (3 : A)) :
    IsProper (family π) ∧ ExposeX.IsSeparable (family π) ∧ GeometricallyConnected (family π) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : A →+* K), Function.Injective φ →
        Smooth (toSpec (map φ (eqn π)) (isHomogeneous_map φ (eqn_isHomogeneous π))) ∧
        IsIntegral (fibre (eqn_isHomogeneous π) φ) ∧
        AlgebraicGeometry.genus (toSpec (map φ (eqn π)) (isHomogeneous_map φ (eqn_isHomogeneous π))) = 1 ∧
        ¬ IsSimplyConnected (fibre (eqn_isHomogeneous π) φ)) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : A →+* K), ¬ Function.Injective φ →
        Nonempty (fibre (eqn_isHomogeneous π) φ ≅ cusp K) ∧
        IsSimplyConnected (fibre (eqn_isHomogeneous π) φ) := by
  have hK {K : Type u} [Field K] (φ : A →+* K) : (3 : K) ≠ 0 := by
    have := (h3.map φ).ne_zero
    rwa [map_ofNat] at this
  have hsc : ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : A →+* K), ¬ Function.Injective φ →
      Nonempty (fibre (eqn_isHomogeneous π) φ ≅ cusp K) ∧
        IsSimplyConnected (fibre (eqn_isHomogeneous π) φ) := by
    intro K _ _ φ hφ
    obtain ⟨e⟩ := nonempty_iso_cusp hπ φ hφ
    exact ⟨⟨e⟩, ProjectiveSpace.isSimplyConnected_of_iso e.symm (isSimplyConnected_cusp K)⟩
  obtain ⟨h1, h2, h3', h4⟩ := planeDegeneration (eqn_isHomogeneous π) le_rfl
    (fun K _ φ hφ ↦ by
      rw [map_eqn]
      refine ⟨eqn_ne_zero _, jacobianCondition_eqn (hK φ) fun h ↦ hπ.ne_zero (hφ ?_)⟩
      rw [h, map_zero])
    (fun K _ φ hφ ↦ by
      rw [map_eqn, map_uniformizer_eq_zero hπ φ hφ]
      exact squarefree_eqn (hK φ))
    (fun K _ _ φ hφ ↦ (hsc K φ hφ).2.1)
  exact ⟨h1, h2, h3', h4, hsc⟩

/-- **X.2.5.** In the family of `cuspidalDegeneration`, no homomorphism from the fundamental group of a
geometric generic fibre to that of a geometric special fibre is injective. This applies to the
specialization homomorphism of X.2.4. -/
theorem not_injective_cuspidalDegeneration (hπ : Irreducible π) (h3 : IsUnit (3 : A)) {K₀ K₁ : Type u}
    [Field K₀] [IsAlgClosed K₀] [Field K₁] [IsAlgClosed K₁] (φ₀ : A →+* K₀) (φ₁ : A →+* K₁)
    (h₀ : ¬ Function.Injective φ₀) (h₁ : Function.Injective φ₁)
    (a₀ : Spec (.of K₀) ⟶ fibre (eqn_isHomogeneous π) φ₀)
    (a₁ : Spec (.of K₁) ⟶ fibre (eqn_isHomogeneous π) φ₁)
    (sp : ExposeV.etaleFundamentalGroup K₁ a₁ →* ExposeV.etaleFundamentalGroup K₀ a₀) :
    ¬ Function.Injective sp := by
  obtain ⟨-, -, -, h4, h5⟩ := cuspidalDegeneration hπ h3
  intro hinj
  have hc₀ := (h5 K₀ φ₀ h₀).2.1
  have hint := (h4 K₁ φ₁ h₁).2.1
  have hs := (isSimplyConnected_iff_subsingleton K₀ a₀).1 (h5 K₀ φ₀ h₀).2
  exact (h4 K₁ φ₁ h₁).2.2.2 ((isSimplyConnected_iff_subsingleton K₁ a₁).2 hinj.subsingleton)

end Family

end SGA.SGA1.ExposeXI.CuspidalCubic
