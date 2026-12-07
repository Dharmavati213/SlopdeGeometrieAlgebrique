/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Fields.GeometricallyReduced
import SGA.Foundations.Projective.HypersurfaceCone
import SGA.Foundations.Projective.PlaneModelLiftFamily
import SGA.SGA1.ExposeX.EtaleCoverings
import SGA.SGA1.ExposeXI.ConeSimplyConnected
import SGA.SGA1.ExposeXI.ZariskiExampleLine

/-!
# X.2.5: the specialization homomorphism need not be injective

X.2.4 says that the specialization homomorphism from the fundamental group of one geometric fibre to
that of another is surjective, for a proper separable morphism. X.2.5 says that it need not be
injective, and gives as examples elliptic curves that degenerate to singular rational curves.

Here a hypersurface degenerates to a cone. Let `F(x, z)` be homogeneous in variables `xᵢ`, `z`, over an
algebraically closed field `k`. The equation `F(x, τ z) = 0` defines a family over the `τ`-line. The
fibres where `τ ≠ 0` are the hypersurface `F = 0`. The fibre where `τ = 0` is the cone over the
hypersurface `F(x, 0) = 0`, so it is simply connected by XI.3. For a plane curve `F = 0` the cone is a
union of lines through one point.

* `coneDegeneration`: the family is proper and separable with geometrically connected fibres. The
  geometric fibres where `τ ≠ 0` are simply connected if and only if the hypersurface is; those where
  `τ = 0` are simply connected.
-/

universe u

open CategoryTheory Limits MvPolynomial AlgebraicGeometry IndexedProjectiveSpace
open AlgebraicGeometry.ProjHypersurface

namespace SGA.SGA1.ExposeXI.ConeDegeneration

section Equations

variable {σ : Type u} {R : Type u} [CommRing R]

/-- The equation `F(x, 0)`. -/
noncomputable def atZero (F : MvPolynomial (Option σ) R) : MvPolynomial σ R :=
  aeval (fun o ↦ o.elim 0 X) F

lemma atZero_isHomogeneous {F : MvPolynomial (Option σ) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (atZero F).IsHomogeneous d :=
  mem_grading.mp (aeval_mem_of_isHomogeneous (grading σ R) _ (fun o ↦ by
    cases o with
    | none => exact Submodule.zero_mem _
    | some i => exact mem_grading.mpr (isHomogeneous_X R i)) hF)

lemma scale_zero (F : MvPolynomial (Option σ) R) : ProjHypersurface.scale σ 0 F = rename some (atZero F) := by
  have : ProjHypersurface.scale σ (0 : R) = (rename some).comp (aeval (fun o : Option σ ↦ o.elim 0 X)) := by
    refine algHom_ext fun o ↦ ?_
    cases o with
    | none => simp [ProjHypersurface.scale]
    | some i => simp [ProjHypersurface.scale]
  exact DFunLike.congr_fun this F

lemma map_scale {R' : Type u} [CommRing R'] (φ : R →+* R') (a : R) (F : MvPolynomial (Option σ) R) :
    map φ (ProjHypersurface.scale σ a F) = ProjHypersurface.scale σ (φ a) (map φ F) := by
  have : (map φ).comp (ProjHypersurface.scale σ a).toRingHom = (ProjHypersurface.scale σ (φ a)).toRingHom.comp (map φ) := by
    refine ringHom_ext (fun r ↦ ?_) fun o ↦ ?_
    · simp [ProjHypersurface.scale]
    · cases o with
      | none => simp [ProjHypersurface.scale]
      | some i => simp [ProjHypersurface.scale]
  exact RingHom.congr_fun this F

lemma map_atZero {R' : Type u} [CommRing R'] (φ : R →+* R') (F : MvPolynomial (Option σ) R) :
    map φ (atZero F) = atZero (map φ F) := by
  have : (map φ).comp (aeval (R := R) (fun o : Option σ ↦ o.elim 0 (X (R := R)))).toRingHom =
      (aeval (R := R') (fun o : Option σ ↦ o.elim 0 (X (R := R')))).toRingHom.comp (map φ) := by
    refine ringHom_ext (fun r ↦ ?_) fun o ↦ ?_
    · simp
    · cases o with
      | none => simp
      | some i => simp
  exact RingHom.congr_fun this F

end Equations

variable {k : Type u} [Field k] {σ : Type u} {F : MvPolynomial (Option σ) k} {d : ℕ}
  (hF : F.IsHomogeneous d)

variable (F) in
/-- The equation `F(x, τ z)` over `k[τ]`. -/
noncomputable def family : MvPolynomial (Option σ) (Polynomial k) :=
  ProjHypersurface.scale σ Polynomial.X (map Polynomial.C F)

include hF in
lemma family_isHomogeneous : (family F).IsHomogeneous d :=
  scale_isHomogeneous _ (isHomogeneous_map _ hF)

/-- The family of hypersurfaces `F(x, τ z) = 0` over the `τ`-line. -/
noncomputable abbrev toLine : projHypersurface (family F) (family_isHomogeneous hF) ⟶
    Spec (.of (Polynomial k)) :=
  toSpec (family F) (family_isHomogeneous hF)

section Fibres

variable {K : Type u} [Field K] (φ : Polynomial k →+* K)

lemma map_family : map φ (family F) = ProjHypersurface.scale σ (φ Polynomial.X) (map (φ.comp Polynomial.C) F) := by
  rw [family, map_scale, MvPolynomial.map_map]

/-- The fibres of a family of hypersurfaces. -/
lemma nonempty_pullback_iso {τ A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B)
    {G : MvPolynomial τ A} {e : ℕ} (hG : G.IsHomogeneous e) {Z : Scheme.{u}}
    {p : Z ⟶ projHypersurface G hG} {q : Z ⟶ Spec (.of B)}
    (h : IsPullback p q (toSpec G hG) (Spec.map (CommRingCat.ofHom ψ))) :
    Nonempty (Z ≅ projHypersurface (map ψ G) (isHomogeneous_map ψ hG)) := by
  letI := ψ.toAlgebra
  exact ⟨h.isoIsPullback _ _ (isPullback_baseChange B G hG)⟩

/-- A fibre where `τ` is not zero is a base change of the hypersurface `F = 0`. -/
lemma nonempty_iso_of_ne_zero (hφ : φ Polynomial.X ≠ 0) {Z : Scheme.{u}}
    {p : Z ⟶ projHypersurface (family F) (family_isHomogeneous hF)} {q : Z ⟶ Spec (.of K)}
    (h : IsPullback p q (toLine hF) (Spec.map (CommRingCat.ofHom φ))) :
    Nonempty (Z ≅ projHypersurface (map (φ.comp Polynomial.C) F) (isHomogeneous_map _ hF)) := by
  obtain ⟨e₁⟩ := nonempty_pullback_iso φ (family_isHomogeneous hF) h
  obtain ⟨e₂⟩ := nonempty_iso_of_eq (isHomogeneous_map φ (family_isHomogeneous hF))
    (scale_isHomogeneous (φ Polynomial.X) (isHomogeneous_map (φ.comp Polynomial.C) hF)) (map_family φ)
  obtain ⟨e₃⟩ := nonempty_scaleIso (φ Polynomial.X) (φ Polynomial.X)⁻¹ (mul_inv_cancel₀ hφ)
    (isHomogeneous_map (φ.comp Polynomial.C) hF)
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃.symm⟩

/-- A fibre where `τ = 0` is the cone over the hypersurface `F(x, 0) = 0`. -/
lemma nonempty_iso_of_eq_zero (hφ : φ Polynomial.X = 0) {Z : Scheme.{u}}
    {p : Z ⟶ projHypersurface (family F) (family_isHomogeneous hF)} {q : Z ⟶ Spec (.of K)}
    (h : IsPullback p q (toLine hF) (Spec.map (CommRingCat.ofHom φ))) :
    Nonempty (Z ≅ Proj (Polynomial.totalGrading (ideal (map (φ.comp Polynomial.C) (atZero F))
      (isHomogeneous_map _ (atZero_isHomogeneous hF))).quotientGrading)) := by
  obtain ⟨e₁⟩ := nonempty_pullback_iso φ (family_isHomogeneous hF) h
  obtain ⟨e₂⟩ := nonempty_iso_of_eq (isHomogeneous_map φ (family_isHomogeneous hF))
    (rename_isHomogeneous (isHomogeneous_map (φ.comp Polynomial.C) (atZero_isHomogeneous hF)))
    (by rw [map_family, hφ, scale_zero, map_atZero])
  obtain ⟨e₃⟩ := nonempty_coneIso (isHomogeneous_map (φ.comp Polynomial.C) (atZero_isHomogeneous hF))
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃.symm⟩

end Fibres

section Rings

/-- A polynomial ring over a reduced ring is reduced. -/
lemma isReduced_polynomial (A : Type*) [CommRing A] [_root_.IsReduced A] :
    _root_.IsReduced (Polynomial A) :=
  ⟨fun p hp ↦ Polynomial.ext fun i ↦ (Polynomial.isNilpotent_iff.mp hp i).eq_zero⟩

variable {A : Type u} [Field A] {τ : Type u} {P : MvPolynomial τ A} {e : ℕ} (hP : P.IsHomogeneous e)

lemma isReduced_coordRing_map [PerfectField A] (hred : _root_.IsReduced (coordRing hP)) {B : Type u}
    [Field B] (ψ : A →+* B) : _root_.IsReduced (coordRing (isHomogeneous_map ψ hP)) := by
  letI := ψ.toAlgebra
  have : Algebra.IsGeometricallyReduced A (coordRing hP) := .of_perfectField A _
  have : _root_.IsReduced (TensorProduct A B (coordRing hP)) :=
    Algebra.IsGeometricallyReduced.isReduced_tensorProduct' B
  exact isReduced_of_injective (baseChangeEquiv B P hP).symm.toRingHom
    (baseChangeEquiv B P hP).symm.injective

lemma not_isNilpotent_map {i : τ}
    (hi : ¬ IsNilpotent (Ideal.Quotient.mk (ideal P hP).toIdeal (X i))) {B : Type u}
    [Field B] (ψ : A →+* B) :
    ¬ IsNilpotent (Ideal.Quotient.mk (ideal (map ψ P) (isHomogeneous_map ψ hP)).toIdeal (X i)) := by
  letI := ψ.toAlgebra
  rintro ⟨m, hm⟩
  refine hi ⟨m, ?_⟩
  let x := Ideal.Quotient.mk (ideal P hP).toIdeal (X i)
  let t : TensorProduct A B (coordRing hP) := TensorProduct.tmul A 1 x
  have ht : baseChangeEquiv B P hP t =
      Ideal.Quotient.mk (ideal (map ψ P) (isHomogeneous_map ψ hP)).toIdeal (X i) := by
    have h := baseChangeEquiv_tmul B P hP 1 (X i)
    rw [one_smul, map_X] at h
    exact h
  have h₁ : baseChangeEquiv B P hP (t ^ m) = 0 := by
    rw [map_pow, ht]
    exact hm
  have h₂ : t ^ m = 0 := (baseChangeEquiv B P hP).injective (h₁.trans (map_zero _).symm)
  have h₃ : Algebra.TensorProduct.includeRight (R := A) (A := B) (x ^ m) = 0 := by
    rw [map_pow]
    exact h₂
  exact Algebra.TensorProduct.includeRight_injective (R := A) (A := B) (B := coordRing hP)
    (algebraMap A B).injective (h₃.trans (map_zero _).symm)

/-- The classes of the variables generate the coordinate ring. -/
lemma adjoin_range_mk_X : Algebra.adjoin A (Set.range fun i ↦
    Ideal.Quotient.mk (ideal P hP).toIdeal (X i)) = ⊤ := by
  have h := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ A (ideal P hP).toIdeal))
    (adjoin_range_X (R := A) (σ := τ))
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top,
    (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective A _)] at h
  exact h

end Rings

section Main

variable [IsAlgClosed k] [Finite σ]

/-- The cone over the hypersurface `F(x, 0) = 0`, over a field `K`. -/
lemma isSimplyConnected_cone (hnil : ∃ i, ¬ IsNilpotent
      (Ideal.Quotient.mk (ideal (atZero F) (atZero_isHomogeneous hF)).toIdeal (X i)))
    {K : Type u} [Field K] [IsAlgClosed K] (ψ : k →+* K) :
    IsSimplyConnected (Proj (Polynomial.totalGrading (ideal (map ψ (atZero F))
      (isHomogeneous_map _ (atZero_isHomogeneous hF))).quotientGrading)) := by
  have := Fintype.ofFinite σ
  obtain ⟨i, hi⟩ := hnil
  exact Cone.isSimplyConnected_projectiveCone_of_not_isNilpotent _
    (x := fun i ↦ Ideal.Quotient.mk (ideal (map ψ (atZero F)) _).toIdeal (X i))
    (fun i ↦ HomogeneousIdeal.mk_mem_quotientGrading (X_mem_grading i)) (adjoin_range_mk_X _)
    ⟨i, not_isNilpotent_map _ hi ψ⟩

omit [IsAlgClosed k] in
/-- The family is proper over the line. -/
theorem isProper_toLine : IsProper (toLine hF) := inferInstance

omit [IsAlgClosed k] [Finite σ] in
/-- The family is flat over the line. -/
theorem flat_toLine (h0 : atZero F ≠ 0) : Flat (toLine hF) := by
  refine flat_toSpec_of_forall_prime _ fun p hp h ↦ ?_
  have : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  letI : Field (Polynomial k ⧸ Ideal.span {p}) := Ideal.Quotient.field _
  let φ : Polynomial k →+* Polynomial k ⧸ Ideal.span {p} := Ideal.Quotient.mk _
  have hinj : Function.Injective (φ.comp Polynomial.C) := (φ.comp Polynomial.C).injective
  have h₁ : ProjHypersurface.scale σ (φ Polynomial.X) (map (φ.comp Polynomial.C) F) = 0 := (map_family φ).symm.trans h
  by_cases hφ : φ Polynomial.X = 0
  · rw [hφ, scale_zero, ← map_atZero] at h₁
    refine h0 (map_injective _ hinj ?_)
    rw [map_zero]
    exact rename_injective _ (Option.some_injective σ) (h₁.trans (map_zero _).symm)
  · have h₂ := congrArg (ProjHypersurface.scale σ (φ Polynomial.X)⁻¹) h₁
    rw [scale_scale _ _ (inv_mul_cancel₀ hφ), map_zero] at h₂
    have hF0 : F = 0 := map_injective _ hinj (h₂.trans (map_zero _).symm)
    exact h0 (by rw [hF0, atZero, map_zero])

/-- The fibres of the family are geometrically reduced if the two hypersurfaces `F(x, z) = 0` and
`F(x, 0) = 0` are reduced. -/
theorem geometricallyReduced_toLine (hred : _root_.IsReduced (coordRing hF))
    (hred₀ : _root_.IsReduced (coordRing (atZero_isHomogeneous hF))) :
    GeometricallyReduced (toLine hF) := by
  refine ⟨fun K _ t Z p q h ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  by_cases hφ : φ.hom Polynomial.X = 0
  · obtain ⟨e⟩ := nonempty_iso_of_eq_zero hF φ.hom hφ h
    have h₁ := isReduced_coordRing_map _ hred₀ (φ.hom.comp Polynomial.C)
    have h₀ := isReduced_polynomial
      (coordRing (isHomogeneous_map (φ.hom.comp Polynomial.C) (atZero_isHomogeneous hF)))
    have h₂ : IsReduced (Proj (Polynomial.totalGrading
        (ideal (map (φ.hom.comp Polynomial.C) (atZero F))
          (isHomogeneous_map _ (atZero_isHomogeneous hF))).quotientGrading)) :=
      Proj.isReduced_of_isReduced
    exact isReduced_of_isOpenImmersion e.hom
  · obtain ⟨e⟩ := nonempty_iso_of_ne_zero hF φ.hom hφ h
    have h₁ := isReduced_coordRing_map _ hred (φ.hom.comp Polynomial.C)
    have h₂ : IsReduced (projHypersurface (map (φ.hom.comp Polynomial.C) F)
        (isHomogeneous_map _ hF)) := Proj.isReduced_of_isReduced
    exact isReduced_of_isOpenImmersion e.hom

/-- The hypersurface `F = 0` over a larger field is a base change. -/
lemma isPullback_map {K : Type u} [Field K] (ψ : k →+* K) :
    ∃ p : projHypersurface (map ψ F) (isHomogeneous_map ψ hF) ⟶ projHypersurface F hF,
      IsPullback p (toSpec _ _) (toSpec F hF) (Spec.map (CommRingCat.ofHom ψ)) := by
  letI := ψ.toAlgebra
  exact ⟨_, isPullback_baseChange K F hF⟩

/-- The fibres of the family are geometrically connected. -/
theorem geometricallyConnected_toLine [ConnectedSpace (projHypersurface F hF)]
    (hnil : ∃ i, ¬ IsNilpotent
      (Ideal.Quotient.mk (ideal (atZero F) (atZero_isHomogeneous hF)).toIdeal (X i))) :
    GeometricallyConnected (toLine hF) := by
  have hgc : GeometricallyConnected (toSpec F hF) := geometricallyConnected_of_isAlgClosed (toSpec F hF)
  refine ⟨fun K _ t Z p q h ↦ ?_⟩
  -- it is enough to look at algebraically closed fields
  let L := AlgebraicClosure K
  let c : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hcs : Surjective c := ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have hL := ((IsPullback.of_hasPullback q c).flip.paste_vert h.flip).flip
  obtain ⟨φ, hφ'⟩ := Spec.map_surjective (c ≫ t)
  have hcon : ConnectedSpace ↥(pullback q c) := by
    have hL' : IsPullback (pullback.fst q c ≫ p) (pullback.snd q c) (toLine hF)
        (Spec.map (CommRingCat.ofHom φ.hom)) := by
      rw [show Spec.map (CommRingCat.ofHom φ.hom) = c ≫ t from hφ']
      exact hL
    by_cases hφ : φ.hom Polynomial.X = 0
    · obtain ⟨e⟩ := nonempty_iso_of_eq_zero hF φ.hom hφ hL'
      exact (Scheme.homeoOfIso e).connectedSpace_iff.mpr (isSimplyConnected_cone hF hnil _).1
    · obtain ⟨e⟩ := nonempty_iso_of_ne_zero hF φ.hom hφ hL'
      obtain ⟨p', hp'⟩ := isPullback_map hF (φ.hom.comp Polynomial.C)
      exact (Scheme.homeoOfIso e).connectedSpace_iff.mpr
        (hgc.geometrically_connectedSpace _ _ _ hp')
  have hs : Surjective (pullback.fst q c) := inferInstance
  exact hs.surj.connectedSpace (pullback.fst q c).continuous

/-- A fibre where `τ = 0` is simply connected. -/
theorem isSimplyConnected_fibre (hnil : ∃ i, ¬ IsNilpotent
      (Ideal.Quotient.mk (ideal (atZero F) (atZero_isHomogeneous hF)).toIdeal (X i)))
    {K : Type u} [Field K] [IsAlgClosed K] (φ : Polynomial k →+* K) (hφ : φ Polynomial.X = 0) :
    IsSimplyConnected (pullback (toLine hF) (Spec.map (CommRingCat.ofHom φ))) := by
  obtain ⟨e⟩ := nonempty_iso_of_eq_zero hF φ hφ (IsPullback.of_hasPullback _ _)
  exact ProjectiveSpace.isSimplyConnected_of_iso e.symm (isSimplyConnected_cone hF hnil _)

end Main

/-- X.1.8: a connected proper scheme over an algebraically closed field is simply connected if and only
if it is after an extension of the field. -/
lemma isSimplyConnected_pullback_iff {k K : Type u} [Field k] [IsAlgClosed k] [Field K]
    [IsAlgClosed K] [Algebra k K] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    [hcon : ConnectedSpace X] :
    IsSimplyConnected (pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ↔
      IsSimplyConnected X := by
  refine ⟨fun h ↦ ?_, ZariskiExample.isSimplyConnected_pullback s⟩
  have hP : ConnectedSpace ↥(pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := h.1
  have hne : Nonempty X := hcon.toNonempty
  have hneP := hP.toNonempty
  obtain ⟨x⟩ := ZariskiExample.exists_rationalPoint s
  obtain ⟨y⟩ := ZariskiExample.exists_rationalPoint
    (pullback.snd s (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  obtain ⟨E⟩ := ExposeX.nonempty_continuousMulEquiv_pullback k K s (Ω₀ := k) x (Ω := K) y
  have hy := (isSimplyConnected_iff_subsingleton K y).mp h
  exact (isSimplyConnected_iff_subsingleton k x).mpr E.symm.toEquiv.subsingleton

variable [IsAlgClosed k] [Finite σ]

/-- **X.2.5, an example where specialization is not injective.** Let `F(x, z)` be homogeneous over an
algebraically closed field `k`, such that the hypersurface `F = 0` is connected, `F(x, 0) ≠ 0`, the
homogeneous coordinate rings of `F = 0` and of `F(x, 0) = 0` are reduced, and `F(x, 0) = 0` is not empty.
The family `F(x, τ z) = 0` over the `τ`-line is proper and separable with geometrically connected fibres.
A geometric fibre where `τ ≠ 0` is simply connected if and only if the hypersurface `F = 0` is. A
geometric fibre where `τ = 0` is simply connected.

So if the hypersurface is not simply connected, for instance a smooth plane curve of genus at least 1
over the complex numbers, then no homomorphism from the fundamental group of a fibre where `τ ≠ 0` to
that of a fibre where `τ = 0` is injective.

SGA takes elliptic curves that degenerate to two lines, to two tangent curves or to a cuspidal curve.
Here they degenerate to lines through one point. -/
theorem coneDegeneration [ConnectedSpace (projHypersurface F hF)]
    (hred : _root_.IsReduced (coordRing hF))
    (hred₀ : _root_.IsReduced (coordRing (atZero_isHomogeneous hF))) (h0 : atZero F ≠ 0)
    (hnil : ∃ i, ¬ IsNilpotent
      (Ideal.Quotient.mk (ideal (atZero F) (atZero_isHomogeneous hF)).toIdeal (X i))) :
    IsProper (toLine hF) ∧ ExposeX.IsSeparable (toLine hF) ∧ GeometricallyConnected (toLine hF) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : Polynomial k →+* K), φ Polynomial.X ≠ 0 →
        (IsSimplyConnected (pullback (toLine hF) (Spec.map (CommRingCat.ofHom φ))) ↔
          IsSimplyConnected (projHypersurface F hF))) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : Polynomial k →+* K), φ Polynomial.X = 0 →
        IsSimplyConnected (pullback (toLine hF) (Spec.map (CommRingCat.ofHom φ))) := by
  have hfl := flat_toLine hF h0
  have hgr := geometricallyReduced_toLine hF hred hred₀
  refine ⟨isProper_toLine hF, { }, geometricallyConnected_toLine hF hnil, fun K _ _ φ hφ ↦ ?_,
    fun K _ _ φ hφ ↦ isSimplyConnected_fibre hF hnil φ hφ⟩
  obtain ⟨e⟩ := nonempty_iso_of_ne_zero hF φ hφ (IsPullback.of_hasPullback _ _)
  obtain ⟨p, hp⟩ := isPullback_map hF (φ.comp Polynomial.C)
  letI : Algebra k K := (φ.comp Polynomial.C).toAlgebra
  have e' : pullback (toLine hF) (Spec.map (CommRingCat.ofHom φ)) ≅
      pullback (toSpec F hF) (Spec.map (CommRingCat.ofHom (algebraMap k K))) := e ≪≫ hp.isoPullback
  rw [← isSimplyConnected_pullback_iff (K := K) (toSpec F hF)]
  exact ⟨ProjectiveSpace.isSimplyConnected_of_iso e', ProjectiveSpace.isSimplyConnected_of_iso e'.symm⟩

end SGA.SGA1.ExposeXI.ConeDegeneration
