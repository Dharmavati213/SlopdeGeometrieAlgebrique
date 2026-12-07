/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.ConeCover
import SGA.SGA1.ExposeXI.SimplyConnectedFibres

/-!
# Projecting cones are simply connected (XI.3)

XI.3: over an algebraically closed field, the projecting cone `Proj S[t]` of a projective scheme
`V = Proj S` is simply connected (`isSimplyConnected_projectiveCone`).

SGA uses the blow-up `X ⟶ Y` of the vertex, which is a bundle of projective lines over `V`, and
X.1.4. We replace `X` by a bundle of projective lines over an affine scheme
(`SGA.SGA1.ExposeXI.ConeCover`). An étale covering of `Y` has a section over the vertex. This section
extends to the bundle (`exists_section_extending`) and then descends to `Y`, because the bundle maps
universally submersively onto `Y` and its fibres over the points other than the vertex are connected.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
open AlgebraicGeometry.IndexedProjectiveSpace (grading X_mem_grading projToSpec)

namespace SGA.SGA1.ExposeXI.Cone

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (𝒜 : ℕ → Submodule k S)
  [GradedAlgebra 𝒜] {ι : Type u} [Fintype ι] {x : ι → S} (hx : ∀ i, x i ∈ 𝒜 1)

section Point

variable {K : Type u} [Field K]

include hx in
/-- A point of the line, with values in a field, that is in no `D₊(xⱼ a)` is on the section
`a = 0`. -/
theorem eq_comp_zeroSection (α : Spec (.of K) ⟶ coneLine x) (pt : Spec (.of K))
    (hα : ∀ j, α pt ∉
      Proj.basicOpen (grading Two.{u} (ConeBase x)) (coneHom 𝒜 x (Polynomial.C (x j)))) :
    (α ≫ projToSpec Two.{u} (ConeBase x)) ≫ zeroSection 𝒜 = α := by
  have hr := (coneHom 𝒜 x).map_mem (Polynomial.X_mem_totalGrading (𝒜 := 𝒜))
  set z := α pt with hzdef
  -- `a` vanishes at the point
  have h0 : (X 0 : MvPolynomial Two.{u} (ConeBase x)) ∈ z.asHomogeneousIdeal.toIdeal := by
    have hmem (j : ι) : C (algebraMap S (ConeBase x) (x j)) * X 0 ∈
        z.asHomogeneousIdeal.toIdeal := by
      have := hα j
      rw [Proj.mem_basicOpen, not_not] at this
      rwa [coneHom_apply, coneRingHom_C 𝒜 x (hx j), pow_one] at this
    obtain ⟨u, hu⟩ := (isUnit_sum x).map (C : ConeBase x →+* MvPolynomial Two.{u} (ConeBase x))
    rw [← Ideal.unit_mul_mem_iff_mem _ u.isUnit, hu, C_pairing]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (hmem i)
  have h1 : z ∈ Proj.basicOpen (grading Two.{u} (ConeBase x)) (coneHom 𝒜 x Polynomial.X) := by
    rw [Proj.mem_basicOpen, coneHom_apply, coneRingHom_X]
    intro h
    refine z.not_irrelevant_le ?_
    rw [← toIdeal_le_toIdeal_iff]
    refine irrelevant_le_span_coneHom.trans (Ideal.span_le.mpr ?_)
    rintro _ (rfl | rfl)
    · exact h0
    · exact h
  -- the point in the chart `D₊(b)`
  have hrange : Set.range α ⊆ Set.range (Proj.awayι (grading Two.{u} (ConeBase x))
      (coneHom 𝒜 x Polynomial.X) hr one_pos) := by
    rintro _ ⟨c, rfl⟩
    rw [Subsingleton.elim c pt, ← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
    exact h1
  let α' := IsOpenImmersion.lift (Proj.awayι (grading Two.{u} (ConeBase x))
      (coneHom 𝒜 x Polynomial.X) hr one_pos) α hrange
  have hα' : α' ≫ Proj.awayι (grading Two.{u} (ConeBase x)) (coneHom 𝒜 x Polynomial.X) hr one_pos =
    α := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨χ, hχ⟩ := Spec.map_surjective α'
  have hχ0 : χ.hom (awayFrac _ hr (X 0) (X_mem_grading 0)) = 0 := by
    by_contra hne
    have hz : z ∉ Proj.basicOpen (grading Two.{u} (ConeBase x)) (X 0) := by
      rw [Proj.mem_basicOpen, not_not]
      exact h0
    refine hz ?_
    have hpre := Proj.awayι_preimage_basicOpen (grading Two.{u} (ConeBase x)) hr one_pos
      (X_mem_grading (R := ConeBase x) (0 : Two.{u})) one_pos
    have hel : (Away.isLocalizationElem hr (X_mem_grading (R := ConeBase x) (0 : Two.{u}))) =
        awayFrac _ hr (X 0) (X_mem_grading 0) := by
      apply val_injective
      refine (Away.val_mk _ _ _ _ _).trans (Eq.trans ?_ (val_awayFrac _ hr _).symm)
      congr 1
      exact pow_one _
    have hmem : α' pt ∈ PrimeSpectrum.basicOpen
        (Away.isLocalizationElem hr (X_mem_grading (R := ConeBase x) (0 : Two.{u}))) := by
      rw [hel, ← hχ]
      intro h
      exact pt.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_iff_ne_zero.mpr hne))
    have hzα : z = Proj.awayι (grading Two.{u} (ConeBase x)) (coneHom 𝒜 x Polynomial.X) hr one_pos
        (α' pt) := by
      rw [← Scheme.Hom.comp_apply, hα']
    rw [hzα]
    exact hpre.ge hmem
  have hcomp : (χ.hom.comp (IndexedProjectiveSpace.awayC (coneHom 𝒜 x Polynomial.X))).comp
      (zeroHom 𝒜) = χ.hom := by
    refine line_away_hom_ext hr (fun β ↦ ?_) ?_ ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply]
      have h₁ : zeroHom 𝒜 (awayFrac (d := 0) _ hr (C β) (isHomogeneous_C _ β)) = β :=
        (zeroHom_awayFrac 𝒜 (d := 0) (isHomogeneous_C _ β)).trans (by simp [lineEval])
      rw [h₁]
      exact congrArg χ.hom (ProjectiveSpace.awayC_eq_mk hr β)
    · rw [RingHom.comp_apply, RingHom.comp_apply, hχ0]
      have h₁ : zeroHom 𝒜 (awayFrac _ hr (X 0) (X_mem_grading 0)) = 0 :=
        (zeroHom_awayFrac 𝒜 (X_mem_grading 0)).trans (by simp [lineEval])
      rw [h₁, map_zero, map_zero]
    · have h₁ : zeroHom 𝒜 (awayFrac _ hr (X 1) (X_mem_grading 1)) = 1 :=
        (zeroHom_awayFrac 𝒜 (X_mem_grading 1)).trans (by simp [lineEval])
      have h₂ : awayFrac _ hr (X 1) (X_mem_grading 1) = 1 :=
        (awayFrac_congr _ hr (coneRingHom_X 𝒜 x).symm _ hr).trans (awayFrac_self _ hr)
      rw [RingHom.comp_apply, RingHom.comp_apply, h₁, h₂, map_one, map_one]
  calc (α ≫ projToSpec Two.{u} (ConeBase x)) ≫ zeroSection 𝒜
      = ((α' ≫ Proj.awayι (grading Two.{u} (ConeBase x)) (coneHom 𝒜 x Polynomial.X) hr one_pos) ≫
          projToSpec Two.{u} (ConeBase x)) ≫ zeroSection 𝒜 := by rw [hα']
    _ = (Spec.map χ ≫ Spec.map (CommRingCat.ofHom
          (IndexedProjectiveSpace.awayC (coneHom 𝒜 x Polynomial.X)))) ≫ zeroSection 𝒜 := by
        have := IndexedProjectiveSpace.awayι_projToSpec (σ := Two.{u}) (R := ConeBase x)
          (t := coneHom 𝒜 x Polynomial.X) hr
        rw [Category.assoc α', this, hχ]
    _ = Spec.map (CommRingCat.ofHom ((χ.hom.comp
          (IndexedProjectiveSpace.awayC (coneHom 𝒜 x Polynomial.X))).comp (zeroHom 𝒜))) ≫
          Proj.awayι (grading Two.{u} (ConeBase x)) (coneHom 𝒜 x Polynomial.X) hr one_pos := by
        rw [zeroSection, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        rfl
    _ = α := by
        rw [hcomp, ← hα', ← hχ]
        rfl

end Point

/-- Let `g : X' ⟶ S'` be universally submersive with geometrically connected fibres, `q : Y' ⟶ S`
étale and `φ : X' ⟶ Y'` a morphism such that `φ ≫ q` factors through `g`. Then `φ` takes the same
value on two points of `X'` over the same point of `S'`. -/
lemma comp_eq_of_geometricallyConnected {X' S' S Y' T : Scheme.{u}} (g : X' ⟶ S')
    [ExposeIX.UniversallySubmersive g] [GeometricallyConnected g] (i : S' ⟶ S) (q : Y' ⟶ S) [Etale q]
    (φ : X' ⟶ Y') (hφ : φ ≫ q = g ≫ i) (a b : T ⟶ X') (hab : a ≫ g = b ≫ g) : a ≫ φ = b ≫ φ := by
  let φ' : pullback (𝟙 S') g ⟶ pullback q i :=
    pullback.lift (pullback.snd _ _ ≫ φ) (pullback.fst _ _)
      (by rw [Category.assoc, hφ, ← pullback.condition_assoc, Category.id_comp])
  have h := ExposeIX.kernelPair_condition_of_geometricallyConnected g (𝟙 S') (pullback.snd q i) φ'
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm)
  let t (c : T ⟶ X') : T ⟶ pullback (𝟙 S') g := pullback.lift (c ≫ g) c (Category.comp_id _)
  have ht (c : T ⟶ X') : t c ≫ φ' ≫ pullback.fst q i = c ≫ φ := by
    calc t c ≫ φ' ≫ pullback.fst q i = t c ≫ pullback.snd (𝟙 S') g ≫ φ :=
          congrArg (t c ≫ ·) (pullback.lift_fst _ _ _)
      _ = c ≫ φ := by
          rw [← Category.assoc]
          exact congrArg (· ≫ φ) (pullback.lift_snd _ _ _)
  let T' : T ⟶ pullback (pullback.fst (𝟙 S') g) (pullback.fst (𝟙 S') g) :=
    pullback.lift (t a) (t b)
      ((pullback.lift_fst _ _ _).trans (hab.trans (pullback.lift_fst _ _ _).symm))
  have h₁ : T' ≫ pullback.fst _ _ = t a := pullback.lift_fst _ _ _
  have h₂ : T' ≫ pullback.snd _ _ = t b := pullback.lift_snd _ _ _
  calc a ≫ φ = (T' ≫ pullback.fst _ _) ≫ φ' ≫ pullback.fst q i := by rw [h₁, ht]
    _ = T' ≫ (pullback.fst _ _ ≫ φ') ≫ pullback.fst q i := by simp only [Category.assoc]
    _ = T' ≫ (pullback.snd _ _ ≫ φ') ≫ pullback.fst q i := by rw [h]
    _ = (T' ≫ pullback.snd _ _) ≫ φ' ≫ pullback.fst q i := by simp only [Category.assoc]
    _ = b ≫ φ := by rw [h₂, ht]

variable (hgen : Algebra.adjoin k (Set.range x) = ⊤)

include hx hgen in
/-- Over the vertex, the line only has the points of the section `a = 0`; over the other points its
fibres are connected. So an étale `Y'` over the cone has the following property: a morphism from the
line to `Y'` that is constant on the section `a = 0` descends to the cone. -/
theorem fst_comp_eq_snd_comp [IsAlgClosed k] [Nontrivial S] (hnil : ∃ i, ¬ IsNilpotent (x i))
    {Y' : Scheme.{u}} (q : Y' ⟶ projectiveCone 𝒜) [Etale q] (φ : coneLine x ⟶ Y')
    (hφ : φ ≫ q = coneCover 𝒜 hx) (e : Spec (.of k) ⟶ Y')
    (he : zeroSection 𝒜 ≫ φ = coneBaseToSpec ≫ e) :
    pullback.fst (coneCover 𝒜 hx) (coneCover 𝒜 hx) ≫ φ =
      pullback.snd (coneCover 𝒜 hx) (coneCover 𝒜 hx) ≫ φ := by
  have hsub := universallySubmersive_coneCover 𝒜 hx hgen hnil
  set f := coneCover 𝒜 hx
  have hc : (pullback.fst f f ≫ φ) ≫ q = (pullback.snd f f ≫ φ) ≫ q := by
    rw [Category.assoc, Category.assoc, hφ, pullback.condition]
  -- it suffices to test on points with values in fields
  have key (K : Type u) [Field K] (w : Spec (.of K) ⟶ pullback f f) :
      w ≫ pullback.fst f f ≫ φ = w ≫ pullback.snd f f ≫ φ := by
    let pt : Spec (.of K) := IsLocalRing.closedPoint K
    let y := (w ≫ pullback.fst f f ≫ f) pt
    have hy₁ : y = f ((w ≫ pullback.fst f f) pt) := rfl
    have hy₂ : y = f ((w ≫ pullback.snd f f) pt) := by
      change (w ≫ pullback.fst f f ≫ f) _ = ((w ≫ pullback.snd f f) ≫ f) _
      rw [pullback.condition, Category.assoc]
    by_cases hy : ∃ j, y ∈ Proj.basicOpen (Polynomial.totalGrading 𝒜) (Polynomial.C (x j))
    · obtain ⟨j, hj⟩ := hy
      let i := Proj.awayι (Polynomial.totalGrading 𝒜) (Polynomial.C (x j))
        (Polynomial.C_mem_totalGrading (hx j)) one_pos
      let i' := Proj.awayι (grading Two.{u} (ConeBase x)) (coneHom 𝒜 x (Polynomial.C (x j)))
        ((coneHom 𝒜 x).map_mem (Polynomial.C_mem_totalGrading (hx j))) one_pos
      let g := Spec.map (CommRingCat.ofHom (Away.map (coneHom 𝒜 x) (Polynomial.C (x j))))
      have H : IsPullback i' g f i := isPullback_chart 𝒜 hx (Polynomial.C_mem_totalGrading (hx j))
      have : GeometricallyConnected g := geometricallyConnected_snd 𝒜 hx j
      have : ExposeIX.UniversallySubmersive g := MorphismProperty.of_isPullback H hsub
      -- the point of the chart
      have hrange : Set.range (w ≫ pullback.fst f f ≫ f) ⊆ Set.range i := by
        rintro _ ⟨z, rfl⟩
        rw [Subsingleton.elim z pt, ← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
        exact hj
      let c : Spec (.of K) ⟶ _ := IsOpenImmersion.lift i (w ≫ pullback.fst f f ≫ f) hrange
      have hc' : c ≫ i = w ≫ pullback.fst f f ≫ f := IsOpenImmersion.lift_fac _ _ _
      let a := H.lift (w ≫ pullback.fst f f) c (by rw [hc', Category.assoc])
      let b := H.lift (w ≫ pullback.snd f f) c
        (by rw [hc', pullback.condition, Category.assoc])
      have hab := comp_eq_of_geometricallyConnected g i q (i' ≫ φ)
        (by rw [Category.assoc, hφ, H.w]) a b ((H.lift_snd _ _ _).trans (H.lift_snd _ _ _).symm)
      rw [← Category.assoc, ← Category.assoc, H.lift_fst, H.lift_fst] at hab
      simpa using hab
    · push Not at hy
      have hz (α : Spec (.of K) ⟶ coneLine x) (hα : f (α pt) = y) :
          (α ≫ projToSpec Two.{u} (ConeBase x)) ≫ zeroSection 𝒜 = α := by
        refine eq_comp_zeroSection 𝒜 hx α pt fun j hj ↦ hy j ?_
        rw [← hα]
        exact hj
      have h₁ := hz _ hy₁.symm
      have h₂ := hz _ hy₂.symm
      set α₁ := w ≫ pullback.fst f f
      set α₂ := w ≫ pullback.snd f f
      have hv : (α₁ ≫ projToSpec Two.{u} (ConeBase x)) ≫ coneBaseToSpec (k := k) (x := x) =
          (α₂ ≫ projToSpec Two.{u} (ConeBase x)) ≫ coneBaseToSpec (k := k) (x := x) := by
        rw [← cancel_mono (vertex 𝒜 hx hgen), Category.assoc (α₁ ≫ _), Category.assoc (α₂ ≫ _),
          ← zeroSection_coneCover 𝒜 hx hgen, ← Category.assoc (α₁ ≫ _), ← Category.assoc (α₂ ≫ _),
          h₁, h₂, Category.assoc, Category.assoc]
        exact congrArg (w ≫ ·) pullback.condition
      calc w ≫ pullback.fst f f ≫ φ = α₁ ≫ φ := (Category.assoc _ _ _).symm
        _ = (α₁ ≫ projToSpec Two.{u} (ConeBase x)) ≫ zeroSection 𝒜 ≫ φ := by
            rw [← Category.assoc, h₁]
        _ = (α₂ ≫ projToSpec Two.{u} (ConeBase x)) ≫ zeroSection 𝒜 ≫ φ := by
            rw [he, ← Category.assoc, hv, Category.assoc]
        _ = α₂ ≫ φ := by rw [← Category.assoc, h₂]
        _ = w ≫ pullback.snd f f ≫ φ := Category.assoc _ _ _
  apply ExposeIX.eq_of_range_lift_subset q hc
  rintro _ ⟨w, rfl⟩
  let wK := (pullback f f).fromSpecResidueField w
  have hw : wK ≫ pullback.lift _ _ hc =
      (wK ≫ pullback.fst f f ≫ φ) ≫ pullback.diagonal q := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id]
      exact congrArg (wK ≫ ·) (pullback.lift_fst _ _ _)
    · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id]
      exact (congrArg (wK ≫ ·) (pullback.lift_snd _ _ _)).trans
        (key ((pullback f f).residueField w) wK).symm
  let pt : Spec ((pullback f f).residueField w) :=
    IsLocalRing.closedPoint ((pullback f f).residueField w)
  have hpt : wK pt = w := (pullback f f).fromSpecResidueField_apply w pt
  refine ⟨(wK ≫ pullback.fst f f ≫ φ) pt, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← hw, Scheme.Hom.comp_apply, hpt]

include hx hgen in
/-- The projecting cone is connected: every point is on the image of a connected line through the
vertex. -/
theorem connectedSpace_projectiveCone [IsAlgClosed k] [Nontrivial S]
    (hnil : ∃ i, ¬ IsNilpotent (x i)) : ConnectedSpace (projectiveCone 𝒜) := by
  have hsub := universallySubmersive_coneCover 𝒜 hx hgen hnil
  have hgc : GeometricallyConnected (projToSpec Two.{u} (ConeBase x)) := by
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ t ↦ ?_⟩
    let K' := AlgebraicClosure K
    let a : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
    have : Surjective a := ⟨fun y ↦ ⟨IsLocalRing.closedPoint K', Subsingleton.elim _ _⟩⟩
    have h := (ProjectiveSpace.isSimplyConnected_pullback_projToSpec Two.{u} K' (a ≫ t)).1
    let e : pullback (projToSpec Two.{u} (ConeBase x)) (a ≫ t) ⟶
        pullback (projToSpec Two.{u} (ConeBase x)) t :=
      pullback.map _ _ _ _ (𝟙 _) a (𝟙 _) (by simp) (by simp)
    have H : IsPullback e (pullback.snd _ _) (pullback.snd _ _) a := by
      refine IsPullback.of_right (h₁₂ := pullback.fst _ t) (v₁₃ := projToSpec Two.{u} (ConeBase x))
        (h₂₂ := t) ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
      have he : e ≫ pullback.fst _ t = pullback.fst _ _ :=
        (pullback.lift_fst _ _ _).trans (Category.comp_id _)
      rw [he]
      exact IsPullback.of_hasPullback _ _
    have : Surjective e := MorphismProperty.of_isPullback H.flip inferInstance
    exact e.surjective.connectedSpace e.continuous
  let pt : Spec (.of k) := IsLocalRing.closedPoint k
  let v : projectiveCone 𝒜 := vertex 𝒜 hx hgen pt
  let l := projToSpec Two.{u} (ConeBase x)
  let f := coneCover 𝒜 hx
  have hf : Surjective f := inferInstance
  have key (y : projectiveCone 𝒜) : y ∈ connectedComponent v := by
    obtain ⟨p, rfl⟩ := f.surjective y
    have hzl : l (zeroSection 𝒜 (l p)) = l p := by
      rw [← Scheme.Hom.comp_apply, zeroSection_projToSpec]
      rfl
    have hzf : f (zeroSection 𝒜 (l p)) = v := by
      rw [← Scheme.Hom.comp_apply, zeroSection_coneCover 𝒜 hx hgen, Scheme.Hom.comp_apply,
        Subsingleton.elim (coneBaseToSpec (l p)) pt]
    have hconn := ((l.isConnected_preimage_singleton (l p)).image f f.continuous.continuousOn)
    exact hconn.isPreconnected.subset_connectedComponent ⟨_, hzl, hzf⟩ ⟨p, rfl, rfl⟩
  exact (connectedSpace_iff_connectedComponent).mpr ⟨v, Set.eq_univ_of_forall key⟩

include hx hgen in
/-- XI.3: let `k` be an algebraically closed field and `S` a graded `k`-algebra, generated by finitely
many elements of degree `1`. The projecting cone `Proj S[t]` of `V = Proj S` is simply connected.

Differences from SGA: the closed subscheme `V` of `ℙʳ` is given by its graded ring `S`, a quotient of
`k[x₀, …, x_r]`; the cone is `Proj S[t]`, as in EGA II 8.3. SGA supposes `V` connected; we only suppose
that `V` is not empty (some `xᵢ` is not nilpotent). -/
theorem isSimplyConnected_projectiveCone_of_not_isNilpotent [IsAlgClosed k]
    (hnil : ∃ i, ¬ IsNilpotent (x i)) : IsSimplyConnected (projectiveCone 𝒜) := by
  have : Nontrivial S := by
    obtain ⟨i, hi⟩ := hnil
    exact ⟨x i, 0, fun h ↦ hi (h ▸ IsNilpotent.zero)⟩
  have hsub := universallySubmersive_coneCover 𝒜 hx hgen hnil
  have hconn := connectedSpace_projectiveCone 𝒜 hx hgen hnil
  refine ⟨hconn, fun Y' q _ _ hY' ↦ ?_⟩
  let f := coneCover 𝒜 hx
  let l := projToSpec Two.{u} (ConeBase x)
  -- a point of `Y'` over the vertex
  have hq : Surjective q := ⟨ProjectiveSpace.surjective_of_isFinite_of_etale q⟩
  have hne : Nonempty ↥(pullback q (vertex 𝒜 hx hgen)) := by
    have : Surjective (pullback.snd q (vertex 𝒜 hx hgen)) := inferInstance
    exact ((pullback.snd q (vertex 𝒜 hx hgen)).surjective (IsLocalRing.closedPoint k)).nonempty
  have : CompactSpace ↥(pullback q (vertex 𝒜 hx hgen)) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd q (vertex 𝒜 hx hgen))
  obtain ⟨e₀, he₀⟩ := ExposeX.exists_comp_eq_id (pullback.snd q (vertex 𝒜 hx hgen))
  let e : Spec (.of k) ⟶ Y' := e₀ ≫ pullback.fst _ _
  have he : e ≫ q = vertex 𝒜 hx hgen := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, he₀, Category.id_comp]
  -- extend it to the line
  have : Algebra.FiniteType k S := ⟨⟨(Set.finite_range x).toFinset, by simpa using hgen⟩⟩
  let _ : Algebra k (ConeBase x) := ((algebraMap S (ConeBase x)).comp (algebraMap k S)).toAlgebra
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have : IsNoetherianRing (ConeBase x) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (pairing x)) _ inferInstance
  have : ExposeX.IsSeparable l := ProjectiveSpace.isSeparable_projToSpec Two.{u} k
  obtain ⟨s, hs, hzs⟩ := exists_section_extending l (pullback.snd q f)
    (fun K _ _ t ↦ ProjectiveSpace.isSimplyConnected_pullback_projToSpec Two.{u} K t)
    (zeroSection 𝒜) (zeroSection_projToSpec 𝒜)
    (pullback.lift (coneBaseToSpec ≫ e) (zeroSection 𝒜)
      (by rw [Category.assoc, he, zeroSection_coneCover 𝒜 hx hgen])) (pullback.lift_snd _ _ _)
  let φ : coneLine x ⟶ Y' := s ≫ pullback.fst q f
  have hφ : φ ≫ q = f := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  have hzφ : zeroSection 𝒜 ≫ φ = coneBaseToSpec ≫ e := by
    rw [← Category.assoc, hzs, pullback.lift_fst]
  -- descend the section
  obtain ⟨σ, ⟨hσ, -⟩, -⟩ := ExposeIX.existsUnique_section_of_universallySubmersive f q φ hφ
    (fst_comp_eq_snd_comp 𝒜 hx hgen hnil q φ hφ e hzφ)
  have hclopen : IsClopen (Set.range σ) := ExposeIX.isClopen_range_of_section q hσ
  have hne' : (Set.range σ).Nonempty := ⟨_, ⟨vertex 𝒜 hx hgen (IsLocalRing.closedPoint k), rfl⟩⟩
  have huniv : Set.range σ = Set.univ := hclopen.eq_univ hne'
  have : IsOpenImmersion σ := ExposeIX.isOpenImmersion_of_section q hσ
  have : Surjective σ := ⟨Set.range_eq_univ.mp huniv⟩
  have : IsIso σ := (isIso_iff_isOpenImmersion_and_surjective σ).mpr ⟨inferInstance, inferInstance⟩
  have hqσ : q = inv σ := by rw [← cancel_epi σ, hσ, IsIso.hom_inv_id]
  rw [hqσ]
  infer_instance

include hx hgen in
/-- XI.3: let `k` be an algebraically closed field and `S` a graded `k`-algebra, generated by finitely
many elements of degree `1`, with `V = Proj S` not empty. The projecting cone `Proj S[t]` of `V` is
simply connected. (The differences from SGA are listed in
`isSimplyConnected_projectiveCone_of_not_isNilpotent`.) -/
theorem isSimplyConnected_projectiveCone [IsAlgClosed k] [Nonempty (Proj 𝒜)] :
    IsSimplyConnected (projectiveCone 𝒜) := by
  refine isSimplyConnected_projectiveCone_of_not_isNilpotent 𝒜 hx hgen ?_
  by_contra! h
  obtain ⟨p⟩ := ‹Nonempty (Proj 𝒜)›
  refine p.not_irrelevant_le ?_
  rw [← toIdeal_le_toIdeal_iff]
  refine (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun n hn s hs ↦ ?_
  have hle : Ideal.span (Set.range x) ≤ p.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := h i
    exact p.isPrime.mem_of_pow_mem m (hm ▸ zero_mem _)
  exact hle (mem_span_of_pos 𝒜 hx hgen hn hs)

end SGA.SGA1.ExposeXI.Cone
