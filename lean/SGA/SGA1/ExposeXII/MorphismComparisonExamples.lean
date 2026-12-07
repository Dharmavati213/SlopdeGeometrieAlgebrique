/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.LocalIso
import SGA.SGA1.ExposeXI.MultiplicativeGroupCoveringKummer
import SGA.SGA1.ExposeXII.MorphismComparisonAnyScheme
import SGA.SGA1.ExposeXII.RiemannLocalAffine

/-!
# SGA 1, XII.3.3: two examples

* `exists_isLocalIsomorphism_map_and_not_isLocalIso` (XII.3.3 a)): `f^an` can be a local isomorphism when
  `f` is not one. The example is `z ↦ z²` on `𝔾_m`.
* `exists_isClosedEmbedding_map_and_not_isClosedImmersion` (XII.3.3 b)): if `f` is not of finite type, then
  `f^an` can be a closed immersion when `f` is not one. The example is the inclusion of the integers in the
  affine line.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry AnalyticGeometry Topology Set Polynomial
open scoped LaurentPolynomial

namespace SGA.SGA1.ExposeXII

/-- Let `f : X ⟶ Y` be an affine morphism that is a local isomorphism, with `X` integral. Then the only
endomorphism of `X` over `Y` is the identity. -/
lemma eq_id_of_isLocalIso {X Y : Scheme.{0}} [IsIntegral X] (f : X ⟶ Y) [IsSeparated f] [IsLocalIso f]
    (σ : X ⟶ X) [IsIso σ] (hσ : σ ≫ f = f) : σ = 𝟙 X := by
  obtain ⟨U, hU, hUf⟩ := IsLocalIso.exists_isOpenImmersion (f := f) (genericPoint X)
  have hσg : σ (genericPoint X) = genericPoint X := genericPoint_eq_of_isOpenImmersion σ
  let W : X.Opens := U ⊓ σ ⁻¹ᵁ U
  have hW : genericPoint X ∈ W := ⟨hU, by change σ _ ∈ U; rwa [hσg]⟩
  have hr : Set.range (W.ι ≫ σ) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact x.2.2
  let a : W.toScheme ⟶ U := IsOpenImmersion.lift U.ι (W.ι ≫ σ) hr
  have ha : a ≫ U.ι = W.ι ≫ σ := IsOpenImmersion.lift_fac _ _ _
  let b : W.toScheme ⟶ U := X.homOfLE inf_le_left
  have hb : b ≫ U.ι = W.ι := X.homOfLE_ι _
  have hab : a = b := by
    rw [← cancel_mono (U.ι ≫ f), reassoc_of% ha, reassoc_of% hb, hσ]
  have : IsDominant W.ι := ⟨by
    rw [denseRange_iff_closure_range, Scheme.Opens.range_ι]
    exact (W.2.dense ⟨_, hW⟩).closure_eq⟩
  refine ext_of_isDominant_of_isSeparated f (by rw [hσ, Category.id_comp]) W.ι ?_
  rw [← ha, hab, hb, Category.comp_id]

section Kummer

section General

variable {A : Type} [CommRing A] (a : A)

/-- The polynomial `z² - a`. -/
def squarePoly : A[X] := Polynomial.X ^ 2 - C a

lemma root_squarePoly_sq :
    AdjoinRoot.root (squarePoly a) ^ 2 = AdjoinRoot.of (squarePoly a) a := by
  have h := AdjoinRoot.eval₂_root (squarePoly a)
  rw [squarePoly, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

lemma eval₂_squarePoly : eval₂ (AdjoinRoot.of (squarePoly a)) (-AdjoinRoot.root (squarePoly a))
    (squarePoly a) = 0 := by
  have h := root_squarePoly_sq a
  have h' {B : Type} [CommRing B] (φ : A →+* B) (r : B) (hr : r ^ 2 = φ a) :
      eval₂ φ (-r) (squarePoly a) = 0 := by
    rw [squarePoly, eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, hr, sub_self]
  exact h' _ _ h

/-- The involution `z ↦ -z` of `A[z]/(z² - a)`. -/
def squareInvolution : AdjoinRoot (squarePoly a) →ₐ[A] AdjoinRoot (squarePoly a) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (-AdjoinRoot.root _) (eval₂_squarePoly a)

lemma squareInvolution_root : squareInvolution a (AdjoinRoot.root _) = -AdjoinRoot.root _ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma squareInvolution_comp_self : (squareInvolution a).comp (squareInvolution a) = AlgHom.id _ _ := by
  refine AdjoinRoot.algHom_ext ?_
  rw [AlgHom.comp_apply, squareInvolution_root, map_neg, squareInvolution_root, neg_neg]
  rfl

lemma squareInvolution_ne_id [Nontrivial (AdjoinRoot (squarePoly a))] (h2 : IsUnit (2 : A))
    (ha : IsUnit a) : squareInvolution a ≠ AlgHom.id _ _ := by
  intro h
  have h1 : AdjoinRoot.root (squarePoly a) = -AdjoinRoot.root (squarePoly a) := by
    rw [← squareInvolution_root, h]
    rfl
  have h3 : 2 * AdjoinRoot.root (squarePoly a) = 0 := by
    rw [two_mul]
    nth_rw 1 [h1]
    exact neg_add_cancel _
  have h4 : IsUnit (2 : AdjoinRoot (squarePoly a)) := by
    have := h2.map (AdjoinRoot.of (squarePoly a))
    rwa [map_ofNat] at this
  have h5 : AdjoinRoot.root (squarePoly a) = 0 := (h4.mul_right_eq_zero).1 h3
  have h6 := root_squarePoly_sq a
  rw [h5, zero_pow two_ne_zero] at h6
  exact (ha.map (AdjoinRoot.of (squarePoly a))).ne_zero h6.symm

end General

/-- `ℂ[T, T⁻¹][z]/(z² - T)`, the ring of the covering `z ↦ z²` of `𝔾_m`. -/
abbrev SquareRing : Type := ExposeXI.KummerAlgebra ℂ[T;T⁻¹] 2 (LaurentPolynomial.T 1)

/-- The covering `z ↦ z²` of `𝔾_m`. -/
def squareMap : Spec (.of SquareRing) ⟶ Spec (.of ℂ[T;T⁻¹]) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ[T;T⁻¹] SquareRing))

instance : Etale squareMap := by
  have := ExposeXI.etale_kummer (k := ℂ) (d := 2) (by norm_num)
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr this)

instance : IsAffineHom squareMap := inferInstanceAs (IsAffineHom (Spec.map _))

lemma not_isLocalIso_squareMap : ¬ IsLocalIso squareMap := by
  intro _
  let σ : Spec (.of SquareRing) ⟶ Spec (.of SquareRing) :=
    Spec.map (CommRingCat.ofHom (squareInvolution (LaurentPolynomial.T 1 : ℂ[T;T⁻¹])).toRingHom)
  have hσσ : σ ≫ σ = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    exact DFunLike.congr_fun (squareInvolution_comp_self _) x
  have : IsIso σ := ⟨σ, hσσ, hσσ⟩
  have hσ : σ ≫ squareMap = squareMap := by
    rw [squareMap, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    exact (squareInvolution _).commutes x
  have h := eq_id_of_isLocalIso squareMap σ hσ
  rw [← Spec.map_id] at h
  have h2 : IsUnit (2 : ℂ[T;T⁻¹]) := by
    have := (isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℂ))).map (algebraMap ℂ ℂ[T;T⁻¹])
    rwa [map_ofNat] at this
  have : Nontrivial (AdjoinRoot (squarePoly (LaurentPolynomial.T 1 : ℂ[T;T⁻¹]))) :=
    inferInstanceAs (Nontrivial SquareRing)
  refine squareInvolution_ne_id _ h2 (LaurentPolynomial.isUnit_T 1) (AlgHom.ext fun x ↦ ?_)
  exact congr($(Spec.map_injective h) x)

end Kummer

section Statements

attribute [local instance] SchemePoints.specOver

/-- **XII.3.3 a)**: there is a morphism `f` of schemes of finite type over `ℂ`, such that `f^an` is a local
isomorphism and `f` is not. Here `f` is `z ↦ z²` on `𝔾_m`. It is étale (as it must be, by XII.3.1 (iii)). -/
theorem exists_isLocalIsomorphism_map_and_not_isLocalIso :
    ∃ (X Y : Scheme.{0}) (_ : X.Over (Spec (.of ℂ))) (_ : Y.Over (Spec (.of ℂ)))
      (_ : LocallyOfFiniteType (X ↘ Spec (.of ℂ))) (_ : LocallyOfFiniteType (Y ↘ Spec (.of ℂ)))
      (f : X ⟶ Y) (_ : f.IsOver (Spec (.of ℂ))),
      Etale f ∧ IsFinite f ∧ IsLocalIsomorphism (AnalyticOf.map f) ∧ ¬ IsLocalIso f := by
  have h1 : LocallyOfFiniteType (Spec (.of ℂ[T;T⁻¹]) ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[T;T⁻¹])))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap.mpr inferInstance)
  have h2 : squareMap.IsOver (Spec (.of ℂ)) := ⟨by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]⟩
  have h3 : LocallyOfFiniteType (Spec (.of SquareRing) ↘ Spec (.of ℂ)) := by
    rw [← comp_over squareMap (Spec (.of ℂ))]
    infer_instance
  refine ⟨_, _, inferInstance, inferInstance, h3, h1, squareMap, h2, inferInstance, ?_,
    (AnalyticOf.etale_iff_isLocalIsomorphism squareMap).1 inferInstance, not_isLocalIso_squareMap⟩
  rw [squareMap, IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- The sum of `ℤ` copies of `Spec ℂ`. -/
def integerPoints : Scheme.{0} := ∐ fun _ : ℤ ↦ Spec (.of ℂ)

instance : integerPoints.Over (Spec (.of ℂ)) := ⟨Sigma.desc fun _ ↦ 𝟙 _⟩

/-- The inclusion of the integers in the affine line. -/
def integerInclusion : integerPoints ⟶ Spec (.of ℂ[X]) :=
  Sigma.desc fun n ↦ Spec.map (CommRingCat.ofHom (evalRingHom (n : ℂ)))

/-- The inclusion of the `n`-th copy of `Spec ℂ`. -/
def integerPoint (n : ℤ) : Spec (.of ℂ) ⟶ integerPoints := Sigma.ι (fun _ : ℤ ↦ Spec (.of ℂ)) n

instance (n : ℤ) : IsOpenImmersion (integerPoint n) :=
  inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : ℤ ↦ Spec (.of ℂ)) n))

lemma integerPoint_over (n : ℤ) : integerPoint n ≫ integerPoints ↘ Spec (.of ℂ) = 𝟙 _ :=
  Sigma.ι_desc _ _

lemma integerPoint_comp (n : ℤ) : integerPoint n ≫ integerInclusion =
    Spec.map (CommRingCat.ofHom (evalRingHom (n : ℂ))) :=
  Sigma.ι_desc _ _

instance : LocallyOfFiniteType (integerPoints ↘ Spec (.of ℂ)) := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  exact IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFiniteType) fun _ : ℤ ↦
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))

instance : integerInclusion.IsOver (Spec (.of ℂ)) := ⟨by
  refine Sigma.hom_ext _ _ fun n ↦ ?_
  change integerPoint n ≫ _ ≫ _ = integerPoint n ≫ _
  rw [← Category.assoc, integerPoint_comp, integerPoint_over]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c
  exact eval_C⟩

instance : FormallyUnramified integerInclusion := by
  have : IsZariskiLocalAtSource @FormallyUnramified.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.sigmaDesc (P := @FormallyUnramified) fun n : ℤ ↦ ?_
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (evalRingHom (n : ℂ)))) :=
    IsClosedImmersion.spec_of_surjective _ fun c ↦ ⟨C c, eval_C⟩
  infer_instance

instance : LocallyOfFiniteType (Spec (.of ℂ[X]) ↘ Spec (.of ℂ)) := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- The coordinate of a point of the affine line. -/
def lineCoordinate (p : SchemePoints ℂ (Spec (.of ℂ[X]))) : ℂ :=
  (SchemePoints.specPointHomeomorph ℂ[X]).symm p (X : ℂ[X])

lemma continuous_lineCoordinate : Continuous lineCoordinate :=
  (Points.continuous_apply _).comp (SchemePoints.specPointHomeomorph ℂ[X]).symm.continuous

lemma injective_lineCoordinate : Function.Injective lineCoordinate := by
  intro p q h
  apply (SchemePoints.specPointHomeomorph ℂ[X]).symm.injective
  exact Polynomial.algHom_ext (R := ℂ) (B := ℂ) h

/-- The `ℂ`-point of `integerPoints` with number `n`. -/
def integerSchemePoint (n : ℤ) : SchemePoints ℂ integerPoints := ⟨integerPoint n, integerPoint_over n⟩

lemma surjective_integerSchemePoint : Function.Surjective integerSchemePoint := by
  intro p
  obtain ⟨n, x, hx⟩ := (sigmaOpenCover fun _ : ℤ ↦ Spec (.of ℂ)).exists_eq p.pt
  refine ⟨n, ?_⟩
  have h1 : (integerSchemePoint n).pt = p.pt := by
    rw [← hx]
    change integerPoint n _ = integerPoint n _
    congr 1
    exact Subsingleton.elim _ _
  have hJ : IsAlgClosed ℂ := inferInstance
  exact SchemePoints.equivClosedPoints.injective (Subtype.ext h1)

lemma lineCoordinate_map (n : ℤ) :
    lineCoordinate (SchemePoints.map integerInclusion (integerSchemePoint n)) = n := by
  let χ : Points ℂ ℂ[X] := Points.ofAlgHom (Polynomial.aeval (n : ℂ))
  have h : SchemePoints.map integerInclusion (integerSchemePoint n) =
      SchemePoints.specPointHomeomorph ℂ[X] χ := by
    refine Subtype.ext ?_
    rw [SchemePoints.specPointHomeomorph_apply_val]
    change integerPoint n ≫ integerInclusion = _
    rw [integerPoint_comp]
    rfl
  rw [lineCoordinate, h, Homeomorph.symm_apply_apply]
  exact aeval_X _

lemma isClosedEmbedding_schemePointsMap_integerInclusion :
    IsClosedEmbedding (SchemePoints.map (K := ℂ) integerInclusion) := by
  refine .of_continuous_injective_isClosedMap (SchemePoints.continuous_map _) ?_ fun S _ ↦ ?_
  · intro p q h
    obtain ⟨m, rfl⟩ := surjective_integerSchemePoint p
    obtain ⟨n, rfl⟩ := surjective_integerSchemePoint q
    have h1 := congrArg lineCoordinate h
    rw [lineCoordinate_map, lineCoordinate_map, Int.cast_inj] at h1
    rw [h1]
  · have h : SchemePoints.map integerInclusion '' S =
        lineCoordinate ⁻¹' ((fun n : ℤ ↦ (n : ℂ)) '' (integerSchemePoint ⁻¹' S)) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨m, rfl⟩ := surjective_integerSchemePoint p
        exact ⟨m, hp, (lineCoordinate_map m).symm⟩
      · rintro ⟨m, hm, h⟩
        refine ⟨_, hm, injective_lineCoordinate ?_⟩
        rw [lineCoordinate_map]
        exact h
    rw [h]
    have hc := (Complex.isometry_ofReal.isClosedEmbedding.comp
      Int.isClosedEmbedding_coe_real).isClosedMap _ (isClosed_discrete (integerSchemePoint ⁻¹' S))
    refine IsClosed.preimage continuous_lineCoordinate ?_
    convert hc using 2
    exact (Complex.ofReal_intCast _).symm

/-- **XII.3.3 b)**: there is a morphism `f` of schemes locally of finite type over `ℂ`, such that `f^an` is a
closed immersion (a closed embedding that is surjective on local rings) and `f` is not. Here `f` is the
inclusion of the integers in the affine line, as in SGA. So in XII.3.2 one needs that `f` is of finite
type. -/
theorem exists_isClosedEmbedding_map_and_not_isClosedImmersion :
    ∃ (X Y : Scheme.{0}) (_ : X.Over (Spec (.of ℂ))) (_ : Y.Over (Spec (.of ℂ)))
      (_ : LocallyOfFiniteType (X ↘ Spec (.of ℂ))) (_ : LocallyOfFiniteType (Y ↘ Spec (.of ℂ)))
      (f : X ⟶ Y) (_ : f.IsOver (Spec (.of ℂ))),
      (IsClosedEmbedding (AnalyticOf.map f).base ∧
        ∀ z, Function.Surjective ((AnalyticOf.map f).stalkMap z).hom) ∧ ¬ IsClosedImmersion f := by
  refine ⟨integerPoints, _, inferInstance, inferInstance, inferInstance, inferInstance,
    integerInclusion, inferInstance,
    ⟨?_, AnalyticOf.surjective_stalkMap_map_of_formallyUnramified _⟩, fun _ ↦ ?_⟩
  · rw [AnalyticOf.map_base_eq integerInclusion]
    exact (AnalyticOf.pointsHomeomorph _).symm.isClosedEmbedding.comp
      (isClosedEmbedding_schemePointsMap_integerInclusion.comp
        (AnalyticOf.pointsHomeomorph integerPoints).isClosedEmbedding)
  · have : CompactSpace integerPoints := QuasiCompact.compactSpace_of_compactSpace integerInclusion
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun n : ℤ ↦ Set.range (integerPoint n)) (fun n ↦ (integerPoint n).isOpenEmbedding.isOpen_range)
      (fun x _ ↦ by
        obtain ⟨n, y, hy⟩ := (sigmaOpenCover fun _ : ℤ ↦ Spec (.of ℂ)).exists_eq x
        exact mem_iUnion.2 ⟨n, y, hy⟩)
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset t
    have h := ht (mem_univ (integerSchemePoint m).pt)
    simp only [mem_iUnion] at h
    obtain ⟨n, hn, y, hy⟩ := h
    have h1 : integerSchemePoint n = integerSchemePoint m := by
      refine SchemePoints.equivClosedPoints.injective (Subtype.ext ?_)
      rw [SchemePoints.coe_equivClosedPoints, SchemePoints.coe_equivClosedPoints, ← hy]
      change integerPoint n _ = integerPoint n _
      congr 1
      exact Subsingleton.elim _ _
    have h2 := lineCoordinate_map n
    rw [h1, lineCoordinate_map, Int.cast_inj] at h2
    exact hm (h2 ▸ hn)

end Statements

end SGA.SGA1.ExposeXII
