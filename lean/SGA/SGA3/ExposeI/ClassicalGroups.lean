/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.SymplecticGroup
import SGA.SGA3.ExposeI.GeneralLinear

/-!
# SGA 3, Exposé I, 4.3.3 and 4.5: the ring scheme `𝕆`, the symplectic and the orthogonal groups

* 4.3.3: the ring functor `S ↦ Γ(S, 𝒪_S)` is representable by the spectrum of `ℤ[T]`.
* 4.5: let `J` be a square matrix over `ℤ` with invertible determinant. The group functor
  `S ↦ {g ∈ GL_n(Γ(S, 𝒪_S)) | ᵗg J g = J}` is representable by an affine scheme of finite type over
  `ℤ`. The symplectic group is the case of the standard alternating matrix, the orthogonal group is
  the case of the unit matrix. (SGA only names these groups.)

`ℤ` is written `ULift ℤ`, because of the universe of `S`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry MvPolynomial

namespace SGA.SGA3.ExposeI

/-- I.4.3.3: the ring functor `S ↦ Γ(S, 𝒪_S)` on the category of schemes. -/
abbrev ringFunctor : Scheme.{u}ᵒᵖ ⥤ CommRingCat.{u} := Scheme.Γ

/-- I.4.3.3: the ring functor is representable by the spectrum of `ℤ[T]`. So this scheme has the
structure of a ring scheme. -/
noncomputable def ringFunctorRepresentableBy :
    (ringFunctor.{u} ⋙ forget CommRingCat).RepresentableBy
      (Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))) where
  homEquiv {X} := (specRingHomEquiv (Polynomial (ULift.{u} ℤ)) X).trans
    { toFun φ := φ Polynomial.X
      invFun x := Polynomial.eval₂RingHom
        ((Int.castRingHom (Scheme.Γ.obj (op X))).comp ULift.ringEquiv.toRingHom) x
      left_inv φ := by
        refine Polynomial.ringHom_ext (fun a ↦ ?_) (Polynomial.eval₂_X _ _)
        obtain ⟨a⟩ := a
        refine (Polynomial.eval₂_C _ _).trans ?_
        exact (eq_intCast ((φ.comp Polynomial.C).comp ULift.ringEquiv.symm.toRingHom) a).symm
      right_inv x := Polynomial.eval₂_X _ _ }
  homEquiv_comp {X Y} f g := by
    change specRingHomEquiv _ X (f ≫ g) Polynomial.X =
      (Scheme.Γ.map f.op).hom (specRingHomEquiv _ Y g Polynomial.X)
    rw [specRingHomEquiv_comp]
    rfl

section Isometries

variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℤ)

/-- The matrices `g` over `R` with `ᵗg J g = J`, as a subgroup of `GL_n(R)`. -/
def isometrySubgroup (R : Type*) [CommRing R] : Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g | g.1.transpose * J.map (Int.castRingHom R) * g.1 = J.map (Int.castRingHom R)}
  mul_mem' {g h} hg hh := by
    change (g.1 * h.1).transpose * _ * (g.1 * h.1) = _
    rw [Matrix.transpose_mul, show h.1.transpose * g.1.transpose * J.map (Int.castRingHom R) *
      (g.1 * h.1) = h.1.transpose * (g.1.transpose * J.map (Int.castRingHom R) * g.1) * h.1 by
        simp only [Matrix.mul_assoc], hg]
    exact hh
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) R).transpose * _ * 1 = _
    simp
  inv_mem' {g} hg := by
    change (g⁻¹).1.transpose * J.map (Int.castRingHom R) * (g⁻¹).1 = _
    have h₁ : g.1 * (g⁻¹).1 = 1 := g.mul_inv
    have h₂ : (g⁻¹).1.transpose * g.1.transpose = 1 := by
      rw [← Matrix.transpose_mul, h₁, Matrix.transpose_one]
    have hg' : g.1.transpose * J.map (Int.castRingHom R) * g.1 = J.map (Int.castRingHom R) := hg
    calc (g⁻¹).1.transpose * J.map (Int.castRingHom R) * (g⁻¹).1
        = (g⁻¹).1.transpose * (g.1.transpose * J.map (Int.castRingHom R) * g.1) * (g⁻¹).1 := by
          rw [hg']
      _ = ((g⁻¹).1.transpose * g.1.transpose) * J.map (Int.castRingHom R) * (g.1 * (g⁻¹).1) := by
          simp only [Matrix.mul_assoc]
      _ = J.map (Int.castRingHom R) := by rw [h₁, h₂, Matrix.one_mul, Matrix.mul_one]

lemma map_mem_isometrySubgroup {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {g : Matrix.GeneralLinearGroup (Fin n) R} (hg : g ∈ isometrySubgroup J R) :
    Matrix.GeneralLinearGroup.map φ g ∈ isometrySubgroup J S := by
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) R ↦ A.map φ) (show _ = _ from hg)
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_map] at h
  have hJ : J.map (φ ∘ Int.castRingHom R) = J.map (Int.castRingHom S) := by
    ext i j
    simp
  rw [hJ] at h
  exact h

/-- I.4.5: the group functor `S ↦ {g ∈ GL_n(Γ(S, 𝒪_S)) | ᵗg J g = J}`. -/
def isometryGroupFunctor : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (isometrySubgroup J (Scheme.Γ.obj X))
  map f := GrpCat.ofHom (((Matrix.GeneralLinearGroup.map (Scheme.Γ.map f).hom).comp
    (Subgroup.subtype _)).codRestrict _ fun g ↦ map_mem_isometrySubgroup J _ g.2)
  map_id X := GrpCat.hom_ext (MonoidHom.ext fun A ↦ Subtype.ext (Units.ext rfl))
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun A ↦ Subtype.ext (Units.ext rfl))

/-- The inclusion in the group functor `GL_n`. -/
def isometryGroupFunctorIncl :
    isometryGroupFunctor.{u} J ⟶ AlgebraicGeometry.generalLinearGroupFunctor.{u} n where
  app X := GrpCat.ofHom (Subgroup.subtype _)

/-- The matrix `ᵗT J T - J` for a matrix `T` of variables. -/
noncomputable def isometryRelation :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) (ULift.{u} ℤ)) :=
  (Matrix.mvPolynomialX (Fin n) (Fin n) (ULift.{u} ℤ)).transpose * J.map (Int.castRingHom _) *
      Matrix.mvPolynomialX (Fin n) (Fin n) (ULift.{u} ℤ) - J.map (Int.castRingHom _)

/-- The equations `ᵗT J T = J` for a matrix `T` of variables. -/
noncomputable def isometryIdeal : Ideal (MvPolynomial (Fin n × Fin n) (ULift.{u} ℤ)) :=
  Ideal.span (Set.range fun p : Fin n × Fin n ↦ isometryRelation J p.1 p.2)

/-- The ring `ℤ[T_ij]` modulo the equations `ᵗT J T = J`. -/
abbrev IsometryRing : Type u := MvPolynomial (Fin n × Fin n) (ULift.{u} ℤ) ⧸ isometryIdeal.{u} J

/-- The generic matrix. -/
noncomputable def isometryGeneric : Matrix (Fin n) (Fin n) (IsometryRing.{u} J) :=
  (Matrix.mvPolynomialX (Fin n) (Fin n) (ULift.{u} ℤ)).map (Ideal.Quotient.mk (isometryIdeal.{u} J))

lemma isometryGeneric_spec :
    (isometryGeneric.{u} J).transpose * J.map (Int.castRingHom _) * isometryGeneric.{u} J =
      J.map (Int.castRingHom _) := by
  have h : ∀ p : Fin n × Fin n, Ideal.Quotient.mk (isometryIdeal.{u} J)
      (isometryRelation J p.1 p.2) = 0 := fun p ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨p, rfl⟩)
  ext i j
  have hij := h (i, j)
  rw [isometryRelation, Matrix.sub_apply, map_sub, sub_eq_zero] at hij
  have hJ : (J.map (Int.castRingHom (MvPolynomial (Fin n × Fin n) (ULift.{u} ℤ)))).map
      (Ideal.Quotient.mk (isometryIdeal.{u} J)) = J.map (Int.castRingHom _) := by
    ext i j
    simp
  have hprod : ((Matrix.mvPolynomialX (Fin n) (Fin n) (ULift.{u} ℤ)).transpose *
      J.map (Int.castRingHom _) * Matrix.mvPolynomialX (Fin n) (Fin n) (ULift.{u} ℤ)).map
      (Ideal.Quotient.mk (isometryIdeal.{u} J)) =
      (isometryGeneric.{u} J).transpose * J.map (Int.castRingHom _) * isometryGeneric.{u} J := by
    rw [Matrix.map_mul, Matrix.map_mul, hJ, Matrix.transpose_map]
    rfl
  rw [← hprod, ← hJ]
  exact hij

variable {J} in
/-- A matrix with `ᵗg J g = J` is invertible if the determinant of `J` is invertible. -/
lemma isUnit_of_isometry (hJ : IsUnit J.det) {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R}
    (hA : A.transpose * J.map (Int.castRingHom R) * A = J.map (Int.castRingHom R)) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have hu : IsUnit (J.map (Int.castRingHom R)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hJ.map _
  rw [← h] at hu
  exact isUnit_of_mul_isUnit_right hu

variable {J} in
/-- The homomorphisms from the ring of the equations to `R` are the matrices with `ᵗg J g = J`. -/
noncomputable def isometryRingHomEquiv (hJ : IsUnit J.det) (R : Type u) [CommRing R] :
    (IsometryRing.{u} J →+* R) ≃ isometrySubgroup J R where
  toFun φ := ⟨(isUnit_of_isometry hJ (A := (isometryGeneric.{u} J).map φ) (by
      have h := congrArg (fun A : Matrix (Fin n) (Fin n) (IsometryRing.{u} J) ↦ A.map φ)
        (isometryGeneric_spec.{u} J)
      have hJ' : (J.map (Int.castRingHom (IsometryRing.{u} J))).map φ =
          J.map (Int.castRingHom R) := by
        ext i j
        simp
      simp only [Matrix.map_mul, Matrix.transpose_map] at h
      rw [hJ'] at h
      exact h)).unit, by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) (IsometryRing.{u} J) ↦ A.map φ)
      (isometryGeneric_spec.{u} J)
    have hJ' : (J.map (Int.castRingHom (IsometryRing.{u} J))).map φ =
        J.map (Int.castRingHom R) := by
      ext i j
      simp
    simp only [Matrix.map_mul, Matrix.transpose_map] at h
    rw [hJ'] at h
    exact h⟩
  invFun g := Ideal.Quotient.lift _ (eval₂Hom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
      fun p : Fin n × Fin n ↦ g.1.1 p.1 p.2) (by
    intro a ha
    refine Submodule.span_induction (p := fun a _ ↦ eval₂Hom
      ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
      (fun p : Fin n × Fin n ↦ g.1.1 p.1 p.2) a = 0) ?_ (map_zero _) ?_ ?_ ha
    · rintro _ ⟨p, rfl⟩
      set ψ := eval₂Hom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
        (fun p : Fin n × Fin n ↦ g.1.1 p.1 p.2) with hψ
      have hX : (Matrix.mvPolynomialX (Fin n) (Fin n) (ULift.{u} ℤ)).map ψ = g.1.1 := by
        ext i j
        simp [hψ]
      have hJ' : (J.map (Int.castRingHom (MvPolynomial (Fin n × Fin n) (ULift.{u} ℤ)))).map ψ =
          J.map (Int.castRingHom R) := by
        ext i j
        simp
      change (((Matrix.mvPolynomialX (Fin n) (Fin n) (ULift.{u} ℤ)).transpose *
        J.map (Int.castRingHom _) * Matrix.mvPolynomialX (Fin n) (Fin n) (ULift.{u} ℤ) -
        J.map (Int.castRingHom _)).map ψ) p.1 p.2 = 0
      rw [Matrix.map_sub ψ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, hJ', Matrix.transpose_map, hX]
      have h : g.1.1.transpose * J.map (Int.castRingHom R) * g.1.1 = J.map (Int.castRingHom R) := g.2
      rw [h, sub_self]
      rfl
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_eq_mul, map_mul, hx, mul_zero])
  left_inv φ := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun p ↦ ?_)
    · obtain ⟨a⟩ := a
      have h : (⟨a⟩ : ULift.{u} ℤ) = ((a : ℤ) : ULift.{u} ℤ) := rfl
      rw [h]
      simp
    · simp [isometryGeneric]
  right_inv g := by
    refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
    simp [isometryGeneric]

variable {J} in
/-- I.4.5: the group functor `S ↦ {g ∈ GL_n(Γ(S, 𝒪_S)) | ᵗg J g = J}` is representable by the spectrum of
`ℤ[T_ij]` modulo the equations `ᵗT J T = J`, if the determinant of `J` is invertible. -/
noncomputable def isometryGroupRepresentableBy (hJ : IsUnit J.det) :
    (isometryGroupFunctor.{u} J ⋙ forget GrpCat).RepresentableBy
      (Spec (CommRingCat.of (IsometryRing.{u} J))) where
  homEquiv {X} := (specRingHomEquiv (IsometryRing.{u} J) X).trans
    (isometryRingHomEquiv hJ (Scheme.Γ.obj (op X)))
  homEquiv_comp {X Y} f g := by
    refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
    change specRingHomEquiv _ X (f ≫ g) (isometryGeneric.{u} J i j) =
      (Scheme.Γ.map f.op).hom (specRingHomEquiv _ Y g (isometryGeneric.{u} J i j))
    rw [specRingHomEquiv_comp]
    rfl

end Isometries

/-- I.4.5: the group functor `S ↦ O_n(Γ(S, 𝒪_S))` of the matrices with `ᵗg g = 1` is representable by an
affine scheme. -/
noncomputable def orthogonalGroupRepresentableBy (n : ℕ) :
    (isometryGroupFunctor.{u} (1 : Matrix (Fin n) (Fin n) ℤ) ⋙ forget GrpCat).RepresentableBy
      (Spec (CommRingCat.of (IsometryRing.{u} (1 : Matrix (Fin n) (Fin n) ℤ)))) :=
  isometryGroupRepresentableBy (by rw [Matrix.det_one]; exact isUnit_one)

/-- The matrix of the standard alternating form on `ℤ^(2n)`. -/
def symplecticForm (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) ℤ :=
  (Matrix.J (Fin n) ℤ).reindex finSumFinEquiv finSumFinEquiv

/-- I.4.5: the group functor `S ↦ Sp_(2n)(Γ(S, 𝒪_S))` is representable by an affine scheme. -/
noncomputable def symplecticGroupRepresentableBy (n : ℕ) :
    (isometryGroupFunctor.{u} (symplecticForm n) ⋙ forget GrpCat).RepresentableBy
      (Spec (CommRingCat.of (IsometryRing.{u} (symplecticForm n)))) :=
  isometryGroupRepresentableBy (by
    rw [symplecticForm, Matrix.reindex_apply, Matrix.det_submatrix_equiv_self]
    exact Matrix.isUnit_det_J (Fin n) ℤ)

end SGA.SGA3.ExposeI
