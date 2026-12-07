/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.NormalCrossingsBaseChange
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCoordinateChart
import SGA.SGA1.ExposeIII.CurveLiftSmooth
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-!
# SGA 1, Exposé XIII, 2.1: normal crossings and smooth maps to affine spaces

Let `R` be a ring. Functions `h i`, `i ∈ ι`, on an `R`-scheme `W` define a map from `W` to the affine space with coordinates `X i` over `R`.

* `isStrictNormalCrossings_of_smooth`: if this map is smooth, the divisor of the `h i` has strictly normal crossings relative to `R`.
* `exists_smooth_chart`: conversely, near a point of a divisor with strictly normal crossings, the functions that vanish at the point define a smooth map.

So normal crossings can be brought down to a smaller base ring in the same way as smooth maps.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Polynomial

/-- The affine space with coordinates in `ι` over a ring. -/
noncomputable abbrev polySpec (ι : Type) (R : CommRingCat.{u}) : Scheme.{u} := Spec (.of (MvPolynomial ι R))

/-- The projection of the affine space to the base. -/
noncomputable abbrev polyProj (ι : Type) (R : CommRingCat.{u}) : polySpec ι R ⟶ Spec R := Spec.map (CommRingCat.ofHom MvPolynomial.C)

/-- The coordinates of the affine space. -/
noncomputable abbrev polyCoord {ι : Type} {R : CommRingCat.{u}} (i : ι) : Γ(polySpec ι R, ⊤) := (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X i)

variable {ι : Type} {R : CommRingCat.{u}}

/-- A map to the affine space is given by the map to the base and by the coordinates. -/
lemma polySpec_hom_ext {Z : Scheme.{u}} {a b : Z ⟶ polySpec ι R} (h : a ≫ polyProj ι R = b ≫ polyProj ι R)
    (hX : ∀ i, a.appTop (polyCoord i) = b.appTop (polyCoord i)) : a = b := by
  refine ext_of_isAffine ?_
  rw [← cancel_epi (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv]
  refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ hX i)
  have key (c : Z ⟶ polySpec ι R) : (c ≫ polyProj ι R).appTop ((Scheme.ΓSpecIso R).inv r) = c.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.C r)) := by
    have h₁ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.C (σ := ι) (R := R)))) r
    rw [Scheme.Hom.comp_appTop]
    exact congrArg (fun q ↦ c.appTop q) h₁.symm
  change a.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.C r)) = b.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.C r))
  rw [← key, ← key, h]

/-- The projection of the affine space is smooth, and its relative dimension is the number of coordinates. -/
lemma smoothOfRelativeDimension_polyProj [Finite ι] : SmoothOfRelativeDimension (Nat.card ι) (polyProj ι R) := by
  have h₁ : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R (MvPolynomial (Fin (Nat.card ι)) R) := inferInstance
  have h₂ : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R (MvPolynomial ι R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (Nat.card ι) (MvPolynomial.renameEquiv R (Finite.equivFin ι).symm)
  refine (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Nat.card ι))).2 (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_)
  change RingHom.IsStandardSmoothOfRelativeDimension (Nat.card ι) (algebraMap R (MvPolynomial ι R))
  rw [RingHom.IsStandardSmoothOfRelativeDimension]
  convert h₂
  exact Algebra.algebra_ext _ _ fun _ ↦ rfl

/-- Forgetting coordinates is a smooth map of affine spaces. -/
lemma smooth_rename [Finite ι] (I : Set ι) :Smooth (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (Subtype.val : I → ι)).toRingHom) : polySpec ι R ⟶ polySpec I R) := by
  classical
  refine (HasRingHomProperty.Spec_iff (P := @Smooth)).2 ?_
  let e : MvPolynomial (↥(Iᶜ : Set ι)) (MvPolynomial I R) ≃ₐ[R] MvPolynomial ι R :=
    (MvPolynomial.sumAlgEquiv R (↥(Iᶜ : Set ι)) I).symm.trans (MvPolynomial.renameEquiv R ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl I)))
  have h₁ : (MvPolynomial.rename (R := R) (Subtype.val : I → ι)).toRingHom =
      (e.toRingEquiv : _ →+* _).comp (MvPolynomial.C (σ := ↥(Iᶜ : Set ι)) (R := MvPolynomial I R)) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
    · have h₂ : (MvPolynomial.C (MvPolynomial.C r) : MvPolynomial (↥(Iᶜ : Set ι)) (MvPolynomial I R)) = algebraMap R _ r := rfl
      change MvPolynomial.rename _ (MvPolynomial.C r) = e (MvPolynomial.C (MvPolynomial.C r))
      rw [h₂, e.commutes, MvPolynomial.rename_C]
      rfl
    · change MvPolynomial.rename _ (MvPolynomial.X i) = MvPolynomial.renameEquiv R _ ((MvPolynomial.sumAlgEquiv R (↥(Iᶜ : Set ι)) I).symm (MvPolynomial.C (MvPolynomial.X i)))
      have h₂ : (MvPolynomial.sumAlgEquiv R (↥(Iᶜ : Set ι)) I).symm (MvPolynomial.C (MvPolynomial.X i)) = MvPolynomial.X (Sum.inr i) := by
        rw [AlgEquiv.symm_apply_eq]
        exact (MvPolynomial.sumAlgEquiv_X_inr R _ _ i).symm
      rw [h₂, MvPolynomial.rename_X, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      simp
  change RingHom.Smooth (MvPolynomial.rename (R := R) (Subtype.val : I → ι)).toRingHom
  rw [h₁]
  have h₃ : RingHom.Smooth (MvPolynomial.C (σ := ↥(Iᶜ : Set ι)) (R := MvPolynomial I R)) := by
    have h₄ : Algebra.Smooth (MvPolynomial I R) (MvPolynomial (↥(Iᶜ : Set ι)) (MvPolynomial I R)) := { }
    exact RingHom.smooth_algebraMap.2 h₄
  exact RingHom.Smooth.respectsIso.1 _ e.toRingEquiv h₃

end Polynomial

section Strict

/-- All the coordinates of an affine space cut out the zero section: this subscheme is isomorphic to the base. -/
lemma isIso_zeroSubscheme_coord {ι : Type} {R : CommRingCat.{u}} :
    IsIso ((zeroSubscheme (fun i : ι ↦ (polyCoord i : Γ(polySpec ι R, ⊤))) Set.univ).subschemeι ≫ polyProj ι R) := by
  let J := zeroSubscheme (fun i : ι ↦ (polyCoord i : Γ(polySpec ι R, ⊤))) Set.univ
  let z : Spec R ⟶ polySpec ι R := Spec.map (CommRingCat.ofHom MvPolynomial.constantCoeff)
  have hzp : z ≫ polyProj ι R = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h₁ : (MvPolynomial.constantCoeff (σ := ι) (R := R)).comp MvPolynomial.C = RingHom.id R := RingHom.ext fun r ↦ MvPolynomial.constantCoeff_C _ r
    rw [h₁]
    exact Spec.map_id R
  have hzX (i : ι) : z.appTop (polyCoord i) = 0 := by
    have h₁ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.constantCoeff (σ := ι) (R := R)))) (MvPolynomial.X i)
    refine h₁.symm.trans ?_
    change (Scheme.ΓSpecIso R).inv (MvPolynomial.constantCoeff (MvPolynomial.X i)) = 0
    rw [MvPolynomial.constantCoeff_X, map_zero]
  have hJX (i : ι) : J.subschemeι.appTop (polyCoord i) = 0 :=
    (Scheme.IdealSheafData.ofIdealTop_span_le_ker_iff J.subschemeι _).1 (Scheme.IdealSheafData.ker_subschemeι J).ge _ ⟨i, trivial, rfl⟩
  have hle : J.subschemeι.ker ≤ z.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    refine (Scheme.IdealSheafData.ofIdealTop_span_le_ker_iff z _).2 ?_
    rintro _ ⟨i, -, rfl⟩
    exact hzX i
  let s := IsClosedImmersion.lift J.subschemeι z hle
  have hs : s ≫ J.subschemeι = z := IsClosedImmersion.lift_fac _ _ _
  refine ⟨s, ?_, ?_⟩
  · rw [← cancel_mono J.subschemeι, Category.id_comp]
    refine polySpec_hom_ext ?_ fun i ↦ ?_
    · simp only [Category.assoc]
      rw [reassoc_of% hs, hzp, Category.comp_id]
    · simp only [Category.assoc]
      rw [hs, hJX, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      change J.subschemeι.appTop ((polyProj ι R).appTop (z.appTop (polyCoord i))) = 0
      rw [hzX, map_zero, map_zero]
  · rw [reassoc_of% hs, hzp]

variable {R : CommRingCat.{u}} {W : Scheme.{u}} {ι : Type} [Finite ι]

/-- If functions define a smooth map to the affine space, their divisor has strictly normal crossings. -/
theorem isStrictNormalCrossings_of_smooth {p : W ⟶ Spec R} (h : ι → Γ(W, ⊤)) (v : W ⟶ polySpec ι R) [Smooth v] (hv : v ≫ polyProj ι R = p)
    (hvh : ∀ i, v.appTop (polyCoord i) = h i) : IsStrictNormalCrossings p h := by
  intro x hx
  let I : Set ι := {i | x ∈ W.zeroLocus {h i}}
  let ρ : polySpec ι R ⟶ polySpec I R := Spec.map (CommRingCat.ofHom (MvPolynomial.rename (Subtype.val : I → ι)).toRingHom)
  have hρ : Smooth ρ := smooth_rename I
  have hρp : ρ ≫ polyProj I R = polyProj ι R := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    exact MvPolynomial.rename_C _ r
  have hρX (i : I) : ρ.appTop (polyCoord i) = polyCoord (i : ι) := by
    have h₁ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.rename (R := R) (Subtype.val : I → ι)).toRingHom)) (MvPolynomial.X i)
    refine h₁.symm.trans ?_
    change (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.rename (Subtype.val : I → ι) (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X]
  let w : W ⟶ polySpec I R := v ≫ ρ
  have hwX (i : I) : w.appTop (polyCoord i) = h i := by
    rw [Scheme.Hom.comp_appTop]
    change v.appTop (ρ.appTop (polyCoord i)) = _
    rw [hρX, hvh]
  have hwp : w ≫ polyProj I R = p := by rw [Category.assoc, hρp, hv]
  obtain ⟨V, d, hxV, hV, -⟩ := ExposeIII.CurveLift.exists_smoothOfRelativeDimension_nhds w x
  have hπ := smoothOfRelativeDimension_polyProj (ι := I) (R := R)
  refine ⟨d + Nat.card I, d, ⟨V, hxV, ?_⟩, rfl, ?_⟩
  · have h₁ : V.ι ≫ p = (V.ι ≫ w) ≫ polyProj I R := by rw [Category.assoc, hwp]
    rw [h₁]
    infer_instance
  · -- the subscheme where the coordinates vanish
    have hz : zeroSubscheme h I = zeroSubscheme (fun i : I ↦ w.appTop (polyCoord i)) Set.univ := by
      rw [zeroSubscheme, zeroSubscheme]
      refine congrArg (fun s ↦ Scheme.IdealSheafData.ofIdealTop (Ideal.span s)) (Set.ext fun a ↦ ⟨?_, ?_⟩)
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, trivial, hwX ⟨i, hi⟩⟩
      · rintro ⟨i, -, rfl⟩
        exact ⟨i, i.2, (hwX i).symm⟩
    change ∃ v₀ : (zeroSubscheme h I).subscheme, (zeroSubscheme h I).subschemeι v₀ = x ∧ IsSmoothOfRelativeDimensionAt ((zeroSubscheme h I).subschemeι ≫ p) d v₀
    rw [hz]
    obtain ⟨k, hk⟩ := exists_isPullback_zeroSubscheme w (fun i : I ↦ (polyCoord i : Γ(polySpec I R, ⊤))) Set.univ
    have hmem : w x ∈ Set.range (zeroSubscheme (fun i : I ↦ (polyCoord i : Γ(polySpec I R, ⊤))) Set.univ).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι, zeroSubscheme, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span]
      refine Set.mem_iInter₂.2 ?_
      rintro _ ⟨i, -, rfl⟩
      have h₁ : x ∈ W.zeroLocus {w.appTop (polyCoord i)} := by
        rw [hwX]
        exact i.2
      have h₂ := (mem_zeroLocus_appTop_iff (h := w) (polyCoord i) x).1 h₁
      rw [Scheme.zeroLocus_singleton] at h₂
      exact h₂
    obtain ⟨v₀, hv₀⟩ := hmem
    obtain ⟨y, hy₁, hy₂⟩ := Scheme.exists_preimage_of_isPullback hk v₀ x hv₀
    refine ⟨y, hy₂, ?_⟩
    have h₁ : IsSmoothOfRelativeDimensionAt w d ((zeroSubscheme (fun i : I ↦ w.appTop (polyCoord i)) Set.univ).subschemeι y) := by
      rw [hy₂]
      exact ⟨V, hxV, hV⟩
    obtain ⟨V', hyV', hV'⟩ := IsSmoothOfRelativeDimensionAt.of_isPullback hk.flip h₁
    refine ⟨V', hyV', ?_⟩
    have hiso := isIso_zeroSubscheme_coord (ι := I) (R := R)
    have h₂ : V'.ι ≫ (zeroSubscheme (fun i : I ↦ w.appTop (polyCoord i)) Set.univ).subschemeι ≫ p = (V'.ι ≫ k) ≫
        (zeroSubscheme (fun i : I ↦ (polyCoord i : Γ(polySpec I R, ⊤))) Set.univ).subschemeι ≫ polyProj I R := by
      rw [← hwp, Category.assoc V'.ι k, reassoc_of% hk.w]
    rw [h₂]
    have h₃ : SmoothOfRelativeDimension (d + 0) ((V'.ι ≫ k) ≫ (zeroSubscheme (fun i : I ↦ (polyCoord i : Γ(polySpec I R, ⊤))) Set.univ).subschemeι ≫ polyProj I R) :=
      inferInstance
    exact h₃

end Strict

section Chart

/-- Forgetting coordinates is a smooth map of affine spaces, for an injective map of the sets of indices. -/
lemma smooth_rename_of_injective {κ ι : Type} {R : CommRingCat.{u}} [Finite ι] (f : κ → ι) (hf : Function.Injective f) :
    Smooth (Spec.map (CommRingCat.ofHom (MvPolynomial.rename f).toRingHom) : polySpec ι R ⟶ polySpec κ R) := by
  let e : MvPolynomial κ R ≃ₐ[R] MvPolynomial (Set.range f) R := MvPolynomial.renameEquiv R (Equiv.ofInjective f hf)
  have h₁ : (MvPolynomial.rename (R := R) f).toRingHom = (MvPolynomial.rename (Subtype.val : Set.range f → ι)).toRingHom.comp e.toRingEquiv.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
    · change MvPolynomial.rename f (MvPolynomial.C r) = MvPolynomial.rename Subtype.val (MvPolynomial.rename _ (MvPolynomial.C r))
      rw [MvPolynomial.rename_C, MvPolynomial.rename_C, MvPolynomial.rename_C]
    · change MvPolynomial.rename f (MvPolynomial.X i) = MvPolynomial.rename Subtype.val (MvPolynomial.rename _ (MvPolynomial.X i))
      rw [MvPolynomial.rename_X, MvPolynomial.rename_X, MvPolynomial.rename_X]
      rfl
  have h₂ : IsIso (CommRingCat.ofHom e.toRingEquiv.toRingHom) := inferInstanceAs (IsIso (RingEquiv.toCommRingCatIso e.toRingEquiv).hom)
  have h₃ := smooth_rename (R := R) (Set.range f)
  rw [h₁, CommRingCat.ofHom_comp, Spec.map_comp]
  infer_instance

/-- A change of the base ring by an open immersion gives an étale map of affine spaces. -/
lemma etale_polyMap {κ : Type} {R R' : CommRingCat.{u}} (α : R ⟶ R') (hα : Etale (Spec.map α)) :
    Etale (Spec.map (CommRingCat.ofHom (MvPolynomial.map α.hom)) : polySpec κ R' ⟶ polySpec κ R) := by
  let _ : Algebra R R' := α.hom.toAlgebra
  have h₁ : Algebra.Etale R R' := RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hα)
  let P := MvPolynomial κ R
  have h₂ : Algebra.Etale P (TensorProduct R P R') := inferInstance
  let e : TensorProduct R P R' ≃+* MvPolynomial κ R' :=
    (Algebra.TensorProduct.comm R P R').toRingEquiv.trans (MvPolynomial.algebraTensorAlgEquiv R R').toRingEquiv
  have h₃ : MvPolynomial.map α.hom = (e : _ →+* _).comp (algebraMap P (TensorProduct R P R')) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
    · change _ = MvPolynomial.algebraTensorAlgEquiv R R' (Algebra.TensorProduct.comm R P R' (MvPolynomial.C r ⊗ₜ[R] (1 : R')))
      rw [Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_C, MvPolynomial.map_C]
      rfl
    · change _ = MvPolynomial.algebraTensorAlgEquiv R R' (Algebra.TensorProduct.comm R P R' (MvPolynomial.X i ⊗ₜ[R] (1 : R')))
      rw [Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X, MvPolynomial.map_X]
  refine (HasRingHomProperty.Spec_iff (P := @Etale)).2 ?_
  change RingHom.Etale (MvPolynomial.map α.hom)
  rw [h₃]
  exact RingHom.Etale.respectsIso.1 _ e (RingHom.etale_algebraMap.2 h₂)

variable {R : CommRingCat.{u}} {W : Scheme.{u}} {ι : Type} [Finite ι]

/-- Near a point of a divisor with strictly normal crossings, an affine open subset has a smooth map to an affine space, such that the divisor is the inverse image of the coordinate
hyperplanes. -/
theorem exists_smooth_chart {p : W ⟶ Spec R} {h : ι → Γ(W, ⊤)} (hh : IsStrictNormalCrossings p h) {x : W} (hx : x ∈ ⋃ i, W.zeroLocus {h i}) :
    ∃ (κ : Type) (_ : Finite κ) (B : CommRingCat.{u}) (b : Spec B ⟶ W) (_ : IsOpenImmersion b) (v : Spec B ⟶ polySpec κ R) (_ : Smooth v), x ∈ Set.range b ∧
      v ≫ polyProj κ R = b ≫ p ∧ b ⁻¹' (⋃ i, W.zeroLocus {h i}) = ⋃ i : κ, (Spec B).zeroLocus {v.appTop (polyCoord i)} := by
  classical
  obtain ⟨R', bS, _, k, B, b, _, θ, hθ, hxb, hp, hθX⟩ := exists_etale_coordinates p h hh x hx
  let I : Set ι := {i | x ∈ W.zeroLocus {h i}}
  -- the functions which do not vanish at `x` become invertible
  let g : B := ∏ j ∈ (Set.toFinite (Iᶜ : Set ι)).toFinset, (Scheme.ΓSpecIso B).hom (b.appTop (h j))
  let B' : CommRingCat.{u} := .of (Localization.Away g)
  let c : Spec B' ⟶ Spec B := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g)))
  have hc : IsOpenImmersion c := IsOpenImmersion.of_isLocalization (S := Localization.Away g) g
  let α : R ⟶ R' := Spec.preimage bS
  have hα : Spec.map α = bS := Spec.map_preimage bS
  have hαe : Etale (Spec.map α) := by rw [hα]; infer_instance
  let v₁ : Spec B ⟶ polySpec (I ⊕ Fin k) R' := Spec.map (CommRingCat.ofHom θ)
  have hv₁ : Etale v₁ := (HasRingHomProperty.Spec_iff (P := @Etale)).2 hθ
  let v₂ : polySpec (I ⊕ Fin k) R' ⟶ polySpec I R' := Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := R') (Sum.inl : I → I ⊕ Fin k)).toRingHom)
  have hv₂ : Smooth v₂ := smooth_rename_of_injective _ Sum.inl_injective
  let v₃ : polySpec I R' ⟶ polySpec I R := Spec.map (CommRingCat.ofHom (MvPolynomial.map α.hom))
  have hv₃ : Etale v₃ := etale_polyMap α hαe
  let v : Spec B' ⟶ polySpec I R := c ≫ v₁ ≫ v₂ ≫ v₃
  have hv : Smooth v := inferInstance
  have hcoord (i : I) : v.appTop (polyCoord i) = (c ≫ b).appTop (h i) := by
    have h₁ : v₃.appTop (polyCoord i) = polyCoord i := by
      refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.map (σ := I) α.hom))) (MvPolynomial.X i)).symm.trans ?_
      change (Scheme.ΓSpecIso (.of (MvPolynomial I R'))).inv (MvPolynomial.map α.hom (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X]
    have h₂ : v₂.appTop (polyCoord i) = polyCoord (Sum.inl i) := by
      refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.rename (R := R') (Sum.inl : I → I ⊕ Fin k)).toRingHom))
        (MvPolynomial.X i)).symm.trans ?_
      change (Scheme.ΓSpecIso (.of (MvPolynomial (I ⊕ Fin k) R'))).inv (MvPolynomial.rename (Sum.inl : I → I ⊕ Fin k) (MvPolynomial.X i)) = _
      rw [MvPolynomial.rename_X]
    have h₃ : v₁.appTop (polyCoord (Sum.inl i)) = b.appTop (h i) := by
      refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom θ)) (MvPolynomial.X (Sum.inl i))).symm.trans ?_
      change (Scheme.ΓSpecIso B).inv (θ (MvPolynomial.X (Sum.inl i))) = _
      rw [hθX]
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso B).hom_inv_id (b.appTop (h i))
    simp only [v, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [h₁, h₂, h₃]
  refine ⟨I, inferInstance, B', c ≫ b, inferInstance, v, hv, ?_, ?_, ?_⟩
  · -- the point `x` is in the open subset
    obtain ⟨y, hy⟩ := hxb
    have hyg : y ∈ Set.range c := by
      have h₁ : Set.range c = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum B)) := PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
      rw [h₁]
      change g ∉ PrimeSpectrum.asIdeal y
      have hyp : (PrimeSpectrum.asIdeal y).IsPrime := PrimeSpectrum.isPrime y
      rw [Ideal.IsPrime.prod_mem_iff]
      rintro ⟨j, hj, hjy⟩
      have hjI : j ∉ I := by simpa using hj
      refine hjI ?_
      change x ∈ W.zeroLocus {h j}
      rw [← hy, ← mem_zeroLocus_appTop_iff (h := b) (h j) y, Scheme.mem_zeroLocus_iff]
      intro a ha
      rw [Set.mem_singleton_iff.1 ha]
      have h₂ : b.appTop (h j) = (Scheme.ΓSpecIso B).inv ((Scheme.ΓSpecIso B).hom (b.appTop (h j))) :=
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso B).hom_inv_id (b.appTop (h j))).symm
      rw [h₂]
      change y ∉ (Spec B).basicOpen ((Scheme.ΓSpecIso B).inv _)
      rw [basicOpen_eq_of_affine]
      intro h₃
      exact h₃ hjy
    obtain ⟨y', rfl⟩ := hyg
    exact ⟨y', by rw [Scheme.Hom.comp_apply, hy]⟩
  · have h₁ : v₃ ≫ polyProj I R = polyProj I R' ≫ bS := by
      rw [← hα, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
      exact MvPolynomial.map_C _ r
    have h₂ : v₂ ≫ polyProj I R' = polyProj (I ⊕ Fin k) R' := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
      exact MvPolynomial.rename_C _ r
    have h₃ : v₁ ≫ polyProj (I ⊕ Fin k) R' = Spec.map (CommRingCat.ofHom (θ.comp MvPolynomial.C)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp only [v, Category.assoc]
    rw [h₁, reassoc_of% h₂, reassoc_of% h₃, hp]
  · ext z
    have h₁ : z ∈ (c ≫ b) ⁻¹' (⋃ i, W.zeroLocus {h i}) ↔ ∃ i, z ∈ (Spec B').zeroLocus {(c ≫ b).appTop (h i)} := by
      rw [Set.mem_preimage, Set.mem_iUnion]
      exact exists_congr fun i ↦ (mem_zeroLocus_appTop_iff (h := c ≫ b) (h i) z).symm
    rw [h₁, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      have hiI : i ∈ I := by
        by_contra hiI
        -- the function `h i` is invertible on `Spec B'`
        have hdvd : (Scheme.ΓSpecIso B).hom (b.appTop (h i)) ∣ g := Finset.dvd_prod_of_mem _ (by simpa using hiI)
        have hu : IsUnit (algebraMap B (Localization.Away g) ((Scheme.ΓSpecIso B).hom (b.appTop (h i)))) :=
          isUnit_of_dvd_unit (map_dvd _ hdvd) (IsLocalization.Away.algebraMap_isUnit g)
        have hu' : IsUnit ((c ≫ b).appTop (h i)) := by
          have h₂ := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap B (Localization.Away g))))
            ((Scheme.ΓSpecIso B).hom (b.appTop (h i)))
          have h₃ : (Scheme.ΓSpecIso B).inv ((Scheme.ΓSpecIso B).hom (b.appTop (h i))) = b.appTop (h i) :=
            ConcreteCategory.congr_hom (Scheme.ΓSpecIso B).hom_inv_id (b.appTop (h i))
          have h₄ : (c ≫ b).appTop (h i) = (Scheme.ΓSpecIso B').inv (algebraMap B (Localization.Away g) ((Scheme.ΓSpecIso B).hom (b.appTop (h i)))) := by
            refine Eq.trans ?_ h₂.symm
            change c.appTop (b.appTop (h i)) = c.appTop ((Scheme.ΓSpecIso B).inv ((Scheme.ΓSpecIso B).hom (b.appTop (h i))))
            rw [h₃]
          rw [h₄]
          exact hu.map (Scheme.ΓSpecIso B').inv.hom
        rw [Scheme.zeroLocus_singleton] at hi
        have h₅ : (Spec B').basicOpen ((c ≫ b).appTop (h i)) = ⊤ := Scheme.basicOpen_of_isUnit _ hu'
        rw [h₅] at hi
        exact hi trivial
      exact ⟨⟨i, hiI⟩, by rw [hcoord]; exact hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [hcoord] at hi; exact hi⟩

end Chart

end SGA.SGA1.ExposeXIII
