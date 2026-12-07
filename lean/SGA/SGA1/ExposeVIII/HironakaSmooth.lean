/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.HironakaExample
import StacksFrontier.AlgebraicGeometry.Blowup.SmoothCentre
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.CartierCentre
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.InverseImageCentre
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

/-!
# SGA 1, VIII.5.10: Hironaka's threefold is smooth

`HironakaExample` gives Hironaka's example of a proper morphism `f : X ⟶ Y` that is projective over the
members of an open cover of `Y` but is not projective. Here `Y` is the projective space of dimension 3
over a field `k`. We prove that `X` is smooth over `k`, as SGA says.

* `smooth_strictTower_comp`: let `I` and `J` define smooth closed subschemes of a smooth scheme, and
  suppose that `I` cuts out a Cartier divisor on `V(J)`. Blow up `V(I)`, then the strict transform of
  `V(J)`. The result is smooth.
* `smooth_hironakaThreefold`: the threefold is smooth. Near the two special points, the two conics are
  `(x, y)` and `(x - y², z)` in `k[x, y, z]`.
* `hironaka_example_smooth`: VIII.5.10, with the smoothness of `X`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.Examples.HironakaConicIdealSheaf Stacks.Examples.HironakaThreefold
open Stacks.Examples.HironakaNotProjective Stacks.Examples.HironakaConicChart
open AlgebraicGeometry.TwoStepTower Stacks.AlgebraicGeometry.ProjPolyChart

namespace SGA.SGA1.ExposeVIII

section General

variable {S W : Scheme.{u}} (f : W ⟶ S)

/-- Let `I` and `J` define smooth closed subschemes of a smooth scheme, such that `I` cuts out a Cartier
divisor on `V(J)`. Blow up `V(I)`, then the strict transform of `V(J)`. The result is smooth. -/
theorem smooth_strictTower_comp [Smooth f] (I J : W.IdealSheafData) (hI : Smooth (I.subschemeι ≫ f))
    (hJ : Smooth (J.subschemeι ≫ f))
    (h : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap J.subschemeι)) :
    Smooth (strictTower I J ≫ f) := by
  have h₁ : Smooth (blowUpToBase I ≫ f) :=
    Stacks.AlgebraicGeometry.smooth_blowUpToBase_comp_of_idealSheafData f I
  let K := Stacks.StrictTransform.ideal J.subschemeι (blowUpToBase I) (exceptionalIdeal I)
  let i : K.subscheme ⟶ blowUp I := K.subschemeι ≫ pullback.snd J.subschemeι (blowUpToBase I)
  have hi : IsClosedImmersion i := inferInstance
  have hb : IsIso (blowUpToBase (I.comap J.subschemeι)) :=
    isIso_blowUpToBase_of_isEffectiveCartierDivisor _ h
  let e := (Over.forget _).mapIso (strictTransformBlowUpIso J.subschemeι I)
  have he : e.hom ≫ blowUpToBase (I.comap J.subschemeι) =
      K.subschemeι ≫ pullback.fst J.subschemeι (blowUpToBase I) :=
    Over.w (strictTransformBlowUpIso J.subschemeι I).hom
  have hi' : i ≫ blowUpToBase I ≫ f =
      (e.hom ≫ blowUpToBase (I.comap J.subschemeι)) ≫ J.subschemeι ≫ f := by
    rw [he]
    simp only [i, Category.assoc, pullback.condition_assoc]
  have h₂ : Smooth (i ≫ blowUpToBase I ≫ f) := by
    rw [hi']
    infer_instance
  have h₃ := Stacks.AlgebraicGeometry.smooth_blowUpToBase_comp (blowUpToBase I ≫ f) i
  rw [strictTower, Category.assoc]
  exact h₃

/-- The smoothness of the tower can be checked on an open cover. -/
theorem smooth_strictTower_of_cover (I J : W.IdealSheafData)
    (H : ∀ x : W, ∃ (U : Scheme.{u}) (φ : U ⟶ W) (_ : IsOpenImmersion φ), x ∈ Set.range φ ∧
      Smooth (strictTower (I.comap φ) (J.comap φ) ≫ φ ≫ f)) : Smooth (strictTower I J ≫ f) := by
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  choose U φ hφ hx hs using H
  choose t ht using fun x ↦ exists_isPullback_strictTower (φ x) I J
  have hto (x : W) : IsOpenImmersion (t x) := MorphismProperty.of_isPullback (ht x) (hφ x)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) (fun x : W ↦ (t x).opensRange) ?_
    fun x ↦ ?_
  · refine top_le_iff.mp fun z _ ↦ ?_
    obtain ⟨y, hy⟩ := hx (strictTower I J z)
    obtain ⟨z', -, hz'⟩ := Scheme.exists_preimage_of_isPullback (ht (strictTower I J z)) y z hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨_, z', hz'⟩
  · have h₁ : Smooth (t x ≫ strictTower I J ≫ f) := by
      have hw : strictTower (I.comap (φ x)) (J.comap (φ x)) ≫ φ x = t x ≫ strictTower I J := (ht x).w
      have hw' : t x ≫ strictTower I J ≫ f =
          strictTower (I.comap (φ x)) (J.comap (φ x)) ≫ φ x ≫ f := by
        rw [← Category.assoc, ← hw, Category.assoc]
      rw [hw']
      exact hs x
    have h₂ : (t x).opensRange.ι ≫ strictTower I J ≫ f =
        (t x).isoOpensRange.inv ≫ t x ≫ strictTower I J ≫ f := by
      rw [Scheme.Hom.isoOpensRange_inv_comp_assoc]
    rw [h₂]
    infer_instance

end General

section Model

variable (k : Type u) [Field k]

/-- The structure morphism of the affine space of dimension 3. -/
noncomputable abbrev modelToSpec : Spec (.of (ModelRing k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (ModelRing k)))

/-- The restriction of functions to the line `x = y = 0`. -/
noncomputable def curveI : ModelRing k →ₐ[k] Polynomial k := aeval ![0, 0, Polynomial.X]

/-- The restriction of functions to the curve `x = y²`, `z = 0`. -/
noncomputable def curveJ : ModelRing k →ₐ[k] Polynomial k :=
  aeval ![Polynomial.X ^ 2, Polynomial.X, 0]

/-- A criterion for an ideal to be the kernel of a homomorphism with a section. -/
lemma ker_eq_of_section (φ : ModelRing k →ₐ[k] Polynomial k) (σ : Polynomial k →ₐ[k] ModelRing k)
    (𝔞 : Ideal (ModelRing k)) (h : 𝔞 ≤ RingHom.ker φ) (hσ : ∀ i, X i - σ (φ (X i)) ∈ 𝔞) :
    RingHom.ker (φ : ModelRing k →+* Polynomial k) = 𝔞 := by
  refine le_antisymm (fun a ha ↦ ?_) h
  have hmk : (Ideal.Quotient.mkₐ k 𝔞).comp (σ.comp φ) = Ideal.Quotient.mkₐ k 𝔞 :=
    MvPolynomial.algHom_ext fun i ↦ ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hσ i)).symm
  have h₁ := DFunLike.congr_fun hmk a
  have ha' : φ a = 0 := ha
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ha', map_zero, map_zero] at h₁
  exact Ideal.Quotient.eq_zero_iff_mem.mp h₁.symm

lemma ker_curveI : RingHom.ker (curveI k : ModelRing k →+* Polynomial k) = modelIdealI k := by
  refine ker_eq_of_section k (curveI k) (Polynomial.aeval (X 2)) _ ?_ fun i ↦ ?_
  · rw [modelIdealI, Ideal.span_le]
    rintro _ (rfl | rfl) <;> simp [curveI, RingHom.mem_ker]
  · fin_cases i
    · have h := Ideal.subset_span (α := ModelRing k) (s := {X 0, X 1}) (Or.inl rfl)
      simpa [curveI, modelIdealI] using h
    · have h := Ideal.subset_span (α := ModelRing k) (s := {X 0, X 1}) (Or.inr rfl)
      simpa [curveI, modelIdealI] using h
    · simp [curveI]

lemma ker_curveJ : RingHom.ker (curveJ k : ModelRing k →+* Polynomial k) = modelIdealJ k := by
  refine ker_eq_of_section k (curveJ k) (Polynomial.aeval (X 1)) _ ?_ fun i ↦ ?_
  · rw [modelIdealJ, Ideal.span_le]
    rintro _ (rfl | rfl) <;> simp [curveJ, RingHom.mem_ker]
  · fin_cases i
    · have h := Ideal.subset_span (α := ModelRing k) (s := {X 0 - X 1 ^ 2, X 2}) (Or.inl rfl)
      simpa [curveJ, modelIdealJ] using h
    · simp [curveJ]
    · have h := Ideal.subset_span (α := ModelRing k) (s := {X 0 - X 1 ^ 2, X 2}) (Or.inr rfl)
      simpa [curveJ, modelIdealJ] using h

lemma surjective_curveI : Function.Surjective (curveI k) := fun f ↦
  ⟨Polynomial.aeval (X 2) f, by
    rw [← Polynomial.aeval_algHom_apply]
    simp [curveI]⟩

lemma surjective_curveJ : Function.Surjective (curveJ k) := fun f ↦
  ⟨Polynomial.aeval (X 1) f, by
    rw [← Polynomial.aeval_algHom_apply]
    simp [curveJ]⟩

/-- The closed subscheme of the kernel of a surjection onto `k[t]` is smooth over `k`. -/
lemma smooth_subschemeι_specIdeal (φ : ModelRing k →ₐ[k] Polynomial k) (hφ : Function.Surjective φ)
    (𝔞 : Ideal (ModelRing k)) (h : RingHom.ker (φ : ModelRing k →+* Polynomial k) = 𝔞) :
    ∃ e : Spec (.of (Polynomial k)) ≅ (specIdeal 𝔞).subscheme,
      e.hom ≫ (specIdeal 𝔞).subschemeι =
        Spec.map (CommRingCat.ofHom (φ : ModelRing k →+* Polynomial k)) ∧
      Smooth ((specIdeal 𝔞).subschemeι ≫ modelToSpec k) := by
  let i := Spec.map (CommRingCat.ofHom (φ : ModelRing k →+* Polynomial k))
  have hi : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ hφ
  have hker : i.ker = specIdeal 𝔞 := by
    rw [Scheme.ker_SpecMap, CommRingCat.hom_ofHom, h]
  let e : Spec (.of (Polynomial k)) ≅ i.ker.subscheme := asIso i.toImage
  have he : e.hom ≫ i.ker.subschemeι = i := i.toImage_imageι
  rw [← hker]
  refine ⟨e, he, ?_⟩
  have h₁ : i.ker.subschemeι ≫ modelToSpec k = e.inv ≫ i ≫ modelToSpec k := by
    rw [Iso.eq_inv_comp, reassoc_of% he]
  have h₂ : i ≫ modelToSpec k = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
  have h₃ : Algebra.Smooth k (Polynomial k) := ⟨inferInstance, inferInstance⟩
  have h₄ : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr h₃)
  rw [h₁, h₂]
  infer_instance

/-- The local model: blow up `(x, y)`, then the strict transform of `(x - y², z)`. The result is
smooth. -/
theorem smooth_strictTower_model :
    Smooth (strictTower (modelIdealSheafI k) (modelIdealSheafJ k) ≫ modelToSpec k) := by
  obtain ⟨-, -, hI⟩ := smooth_subschemeι_specIdeal k (curveI k) (surjective_curveI k) _ (ker_curveI k)
  obtain ⟨e, he, hJ⟩ := smooth_subschemeι_specIdeal k (curveJ k) (surjective_curveJ k) _
    (ker_curveJ k)
  have hA : Algebra.Smooth k (ModelRing k) := ⟨inferInstance, inferInstance⟩
  have hm : Smooth (modelToSpec k) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hA)
  refine smooth_strictTower_comp (modelToSpec k) _ _ hI hJ ?_
  -- on the curve `x = y²`, `z = 0` the ideal `(x, y)` is generated by the coordinate
  have h₁ : ((modelIdealI k).map (curveJ k : ModelRing k →+* Polynomial k)) =
      Ideal.span {Polynomial.X} := by
    rw [modelIdealI, Ideal.map_span, Set.image_pair]
    have hx : (curveJ k : ModelRing k →+* Polynomial k) (X 0) = Polynomial.X ^ 2 := by simp [curveJ]
    have hy : (curveJ k : ModelRing k →+* Polynomial k) (X 1) = Polynomial.X := by simp [curveJ]
    rw [hx, hy]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (by simp))
    rintro _ (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr (dvd_pow_self _ two_ne_zero)
    · exact Ideal.mem_span_singleton_self _
  have h₂ : Stacks.Divisors.IsEffectiveCartierDivisor
      ((modelIdealSheafI k).comap (Spec.map (CommRingCat.ofHom
        (curveJ k : ModelRing k →+* Polynomial k)))) := by
    rw [comap_specIdeal, h₁]
    exact Stacks.Examples.HironakaLocalModel.isEffectiveCartierDivisor_idealSheafSpec_span_singleton
      _ (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)
  rw [← he, Scheme.IdealSheafData.comap_comp] at h₂
  have h₃ := Stacks.Blowup.isEffectiveCartierDivisor_comap_of_isOpenImmersion _ h₂ e.inv
  rwa [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id] at h₃

end Model

section Threefold

variable (k : Type u) [Field k]

/-- The structure morphism of the projective space. -/
noncomputable abbrev threeSpaceToSpec : projectiveThreeSpace k ⟶ Spec (.of k) := projToSpecCoeff k 3

/-- The chart `D₊(X₀)` is a morphism over `k`. -/
lemma chartP_threeSpaceToSpec : chartP k ≫ threeSpaceToSpec k = modelToSpec k := by
  have h := Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff k 3 0
  rw [chartP, Category.assoc]
  refine (congrArg (_ ≫ ·) h).trans ?_
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun c ↦ ?_
  change (chartRingEquivP k).symm (coeffToAway k 3 0 c) = algebraMap k (ModelRing k) c
  rw [← chartHom_C, ← chartEquiv_apply]
  change (chartCoordEquivP k).symm ((chartEquiv k 3 0).symm (chartEquiv k 3 0 (C c))) = _
  rw [RingEquiv.symm_apply_apply]
  exact (chartCoordEquivP k).symm.commutes c

/-- The chart `D₊(X₁)` is a morphism over `k`. -/
lemma chartQ_threeSpaceToSpec : chartQ k ≫ threeSpaceToSpec k = modelToSpec k := by
  have h := Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff k 3 1
  rw [chartQ, Category.assoc]
  refine (congrArg (_ ≫ ·) h).trans ?_
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun c ↦ ?_
  change (chartRingEquivQ k).symm (coeffToAway k 3 1 c) = algebraMap k (ModelRing k) c
  rw [← chartHom_C, ← chartEquiv_apply]
  change (chartCoordEquivQ k).symm ((chartEquiv k 3 1).symm (chartEquiv k 3 1 (C c))) = _
  rw [RingEquiv.symm_apply_apply]
  exact (chartCoordEquivQ k).symm.commutes c

/-- If the two supports lie in the image of a chart on which the two ideals are those of the local
model, the tower is smooth. -/
lemma smooth_strictTower_of_chart {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [Smooth f]
    (I J : W.IdealSheafData) (φ : Spec (.of (ModelRing k)) ⟶ W) [IsOpenImmersion φ]
    (hφ : φ ≫ f = modelToSpec k) (hI : I.comap φ = modelIdealSheafI k)
    (hJ : J.comap φ = modelIdealSheafJ k) (hs : ∀ x, x ∈ I.support ∨ x ∈ J.support → x ∈ Set.range φ) :
    Smooth (strictTower I J ≫ f) := by
  refine smooth_strictTower_of_cover f I J fun x ↦ ?_
  by_cases hx : x ∈ Set.range φ
  · refine ⟨_, φ, inferInstance, hx, ?_⟩
    rw [hI, hJ, hφ]
    exact smooth_strictTower_model k
  · let U : W.Opens := I.support.compl ⊓ J.support.compl
    have hxU : x ∈ U := ⟨fun h ↦ hx (hs x (Or.inl h)), fun h ↦ hx (hs x (Or.inr h))⟩
    refine ⟨U, U.ι, inferInstance, ⟨⟨x, hxU⟩, rfl⟩, ?_⟩
    have hempty (K : W.IdealSheafData) (hK : ∀ z ∈ U, z ∉ K.support) :
        IsEmpty (K.comap U.ι).subscheme := by
      refine ⟨fun z ↦ ?_⟩
      have h₁ : (K.comap U.ι).subschemeι z ∈ (K.comap U.ι).support := by
        have h₂ : (K.comap U.ι).subschemeι z ∈ Set.range (K.comap U.ι).subschemeι := ⟨z, rfl⟩
        rw [Scheme.IdealSheafData.range_subschemeι] at h₂
        exact h₂
      rw [Scheme.IdealSheafData.support_comap] at h₁
      exact hK _ ((K.comap U.ι).subschemeι z).2 h₁
    have hIe := hempty I fun z hz ↦ hz.1
    have hJe := hempty J fun z hz ↦ hz.2
    refine smooth_strictTower_comp (U.ι ≫ f) _ _ inferInstance inferInstance ?_
    exact Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen _ fun z ↦
      (hJe.false z).elim

lemma mem_support_comap_ι {X : Scheme.{u}} (U : X.Opens) (K : X.IdealSheafData) (x : U.toScheme) :
    x ∈ (K.comap U.ι).support ↔ U.ι x ∈ K.supportSet := by
  rw [← Scheme.IdealSheafData.mem_supportSet_iff_mem_support, mem_supportSet_comap_iff]

lemma smooth_towerAwayQ : Smooth (towerAwayQ k ≫ (opensAwayQ k).ι ≫ threeSpaceToSpec k) := by
  have := smooth_projToSpecCoeff k 3
  have hz (z : projectiveThreeSpace k) (hz : z ∈ opensAwayQ k) : z ≠ pointQ k := fun h ↦ hz h
  have hr (x : (opensAwayQ k).toScheme)
      (h : (opensAwayQ k).ι x ∈ Proj.basicOpen (homogeneousSubmodule (Fin 4) k) (X 0)) :
      x ∈ Set.range (chartPAwayQ k) := by
    rw [← opensRange_chartP] at h
    obtain ⟨p, hp⟩ := h
    refine ⟨p, (opensAwayQ k).ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, chartPAwayQ_ι]
    exact hp
  refine smooth_strictTower_of_chart k ((opensAwayQ k).ι ≫ threeSpaceToSpec k) _ _ (chartPAwayQ k)
    ?_ (comap_comap_idealSheafC_chartPAwayQ k) (comap_comap_idealSheafD_chartPAwayQ k) fun x hx ↦ ?_
  · rw [← Category.assoc, chartPAwayQ_ι, chartP_threeSpaceToSpec]
  · refine hr x ?_
    rcases hx with hx | hx
    · have h : (opensAwayQ k).ι x ∈ (idealSheafC k).supportSet \ {pointQ k} :=
        ⟨(mem_support_comap_ι _ _ x).mp hx, hz _ x.2⟩
      rw [← basicOpen_X_zero_inter_supportSet_idealSheafC] at h
      exact h.1
    · have h : (opensAwayQ k).ι x ∈ (idealSheafD k).supportSet \ {pointQ k} :=
        ⟨(mem_support_comap_ι _ _ x).mp hx, hz _ x.2⟩
      rw [← basicOpen_X_zero_inter_supportSet_idealSheafD] at h
      exact h.1

lemma smooth_towerAwayP : Smooth (towerAwayP k ≫ (opensAwayP k).ι ≫ threeSpaceToSpec k) := by
  have := smooth_projToSpecCoeff k 3
  have hz (z : projectiveThreeSpace k) (hz : z ∈ opensAwayP k) : z ≠ pointP k := fun h ↦ hz h
  have hr (x : (opensAwayP k).toScheme)
      (h : (opensAwayP k).ι x ∈ Proj.basicOpen (homogeneousSubmodule (Fin 4) k) (X 1)) :
      x ∈ Set.range (chartQAwayP k) := by
    rw [← opensRange_chartQ] at h
    obtain ⟨p, hp⟩ := h
    refine ⟨p, (opensAwayP k).ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, chartQAwayP_ι]
    exact hp
  refine smooth_strictTower_of_chart k ((opensAwayP k).ι ≫ threeSpaceToSpec k) _ _ (chartQAwayP k)
    ?_ (comap_comap_idealSheafD_chartQAwayP k) (comap_comap_idealSheafC_chartQAwayP k) fun x hx ↦ ?_
  · rw [← Category.assoc, chartQAwayP_ι, chartQ_threeSpaceToSpec]
  · refine hr x ?_
    rcases hx with hx | hx
    · have h : (opensAwayP k).ι x ∈ (idealSheafD k).supportSet \ {pointP k} :=
        ⟨(mem_support_comap_ι _ _ x).mp hx, hz _ x.2⟩
      rw [← basicOpen_X_one_inter_supportSet_idealSheafD] at h
      exact h.1
    · have h : (opensAwayP k).ι x ∈ (idealSheafC k).supportSet \ {pointP k} :=
        ⟨(mem_support_comap_ι _ _ x).mp hx, hz _ x.2⟩
      rw [← basicOpen_X_one_inter_supportSet_idealSheafC] at h
      exact h.1

/-- VIII.5.10: Hironaka's threefold is smooth over the field. -/
theorem smooth_hironakaThreefold : Smooth (hironakaMorphism k ≫ threeSpaceToSpec k) := by
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have hP : IsOpenImmersion (ιAwayP k) :=
    MorphismProperty.of_isPullback (isPullback_awayP k) inferInstance
  have hQ : IsOpenImmersion (ιAwayQ k) :=
    MorphismProperty.of_isPullback (isPullback_awayQ k) inferInstance
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (fun b : Bool ↦ cond b (ιAwayQ k).opensRange (ιAwayP k).opensRange) ?_ fun b ↦ ?_
  · rw [iSup_bool_eq]
    refine top_le_iff.mp fun z _ ↦ ?_
    have h : hironakaMorphism k z ∈ opensAwayQ k ⊔ opensAwayP k := by
      rw [opensAwayQ_sup_opensAwayP]
      trivial
    rcases h with h | h
    · obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (isPullback_awayQ k) ⟨_, h⟩ z rfl
      exact Or.inl ⟨y, hy⟩
    · obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (isPullback_awayP k) ⟨_, h⟩ z rfl
      exact Or.inr ⟨y, hy⟩
  · cases b
    · have h₁ : Smooth (ιAwayP k ≫ hironakaMorphism k ≫ threeSpaceToSpec k) := by
        rw [ιAwayP_hironakaMorphism_assoc]
        exact smooth_towerAwayP k
      change Smooth ((ιAwayP k).opensRange.ι ≫ _)
      rw [← Scheme.Hom.isoOpensRange_inv_comp_assoc]
      infer_instance
    · have h₁ : Smooth (ιAwayQ k ≫ hironakaMorphism k ≫ threeSpaceToSpec k) := by
        rw [ιAwayQ_hironakaMorphism_assoc]
        exact smooth_towerAwayQ k
      change Smooth ((ιAwayQ k).opensRange.ι ≫ _)
      rw [← Scheme.Hom.isoOpensRange_inv_comp_assoc]
      infer_instance

/-- **VIII.5.10, Hironaka's example.** Over every field `k` there are a proper morphism `f : X ⟶ Y` of
smooth `k`-schemes, with `Y` the projective space of dimension 3, and two open sets `Y₁`, `Y₂` that
cover `Y`, such that `f` is projective over `Y₁` and over `Y₂`, but `f` is not projective.

"Projective" means: a closed subscheme of the projective bundle of a quasi-coherent module of finite
type (as in EGA II 5.5.2). SGA says "nonsingular"; smooth over `k` is stronger. -/
theorem hironaka_example_smooth :
    ∃ (X : Scheme.{u}) (f : X ⟶ projectiveThreeSpace k)
      (Y₁ Y₂ : (projectiveThreeSpace k).Opens), Y₁ ⊔ Y₂ = ⊤ ∧ IsProper f ∧
      Smooth (threeSpaceToSpec k) ∧ Smooth (f ≫ threeSpaceToSpec k) ∧
      IsProjective (pullback.snd f Y₁.ι) ∧ IsProjective (pullback.snd f Y₂.ι) ∧
        ¬ IsProjective f := by
  refine ⟨_, hironakaMorphism k, opensAwayQ k, opensAwayP k, opensAwayQ_sup_opensAwayP k,
    isProper_hironakaMorphism k, smooth_projToSpecCoeff k 3, smooth_hironakaThreefold k, ?_, ?_,
    not_isProjective_hironakaMorphism_of_modelFacts k
      (Stacks.Examples.HironakaLocalModel.modelFacts k)⟩
  · have h := IsProjective.comp_iso (isPullback_awayQ k).flip.isoPullback.symm
      (isProjective_towerAwayQ k)
    rwa [Iso.symm_hom, IsPullback.isoPullback_inv_snd] at h
  · have h := IsProjective.comp_iso (isPullback_awayP k).flip.isoPullback.symm
      (isProjective_towerAwayP k)
    rwa [Iso.symm_hom, IsPullback.isoPullback_inv_snd] at h

end Threefold

end SGA.SGA1.ExposeVIII
