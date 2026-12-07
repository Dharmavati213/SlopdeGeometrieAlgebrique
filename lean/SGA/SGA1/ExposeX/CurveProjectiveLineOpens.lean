/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Normed.Module.Connected
import SGA.Foundations.Analytic.RiemannSurfacePunctures
import SGA.SGA1.ExposeX.CurveGenericEtale
import SGA.SGA1.ExposeX.ProjectiveLinePoints

/-!
# Open sets of the projective line over which a finite morphism is a covering

Let `g : X ⟶ ℙ¹` be a finite dominant morphism, `X` integral over `ℂ`. There is an open set `Z` of
`ℙ¹` over which `g` is étale, such that the points of the sphere outside `Z` form a finite set with
at least two points, one of them `∞` (`exists_etale_open`). Over the other points of the sphere,
`X(ℂ) → ℙ¹(ℂ)` is a covering (`isCoveringMap_of_etale`), with a constant number of sheets
(`exists_card_fibre`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Set
open AlgebraicGeometry.IndexedProjectiveSpace AlgebraicGeometry.AmpleLift MvPolynomial
  HomogeneousLocalization OnePoint Complex

noncomputable section

namespace SGA.SGA1.ExposeX

open ExposeXII ExposeXII.SchemePoints ExposeXII.ProjectivePoints

attribute [local instance] projOver awayAlgebra SchemePoints.specOver

/-- A nonzero function on a chart of `ℙ¹` has finitely many zeros. -/
lemma finite_zeros (i : Two.{0}) {y : Away (grading Two.{0} ℂ) (X i)} (hy : y ≠ 0) :
    {z : ℂ | linePt i z y = 0}.Finite := by
  let f : MvPolynomial {j : Two.{0} // j ≠ i} ℂ := awayEquiv i rfl y
  have hf : f ≠ 0 := by
    intro h
    exact hy ((awayEquiv (R := ℂ) i (rfl : (X i : MvPolynomial Two.{0} ℂ) = X i)).injective
      (h.trans (map_zero _).symm))
  have : Subsingleton {j : Two.{0} // j ≠ i} := ⟨fun a b ↦ Subtype.ext (eq_of_ne a.2 b.2)⟩
  have : Nonempty {j : Two.{0} // j ≠ i} := by
    by_cases hi : i = Two.zero
    · exact ⟨⟨Two.one, hi ▸ ne_one_zero⟩⟩
    · exact ⟨⟨Two.zero, fun h ↦ hi h.symm⟩⟩
  let _ : Unique {j : Two.{0} // j ≠ i} := Classical.choice (nonempty_unique _)
  let q : Polynomial ℂ := uniqueAlgEquiv ℂ {j : Two.{0} // j ≠ i} f
  have hq : q ≠ 0 := by
    intro h
    exact hf ((uniqueAlgEquiv ℂ {j : Two.{0} // j ≠ i}).injective (h.trans (map_zero _).symm))
  refine (Polynomial.finite_setOfPred_isRoot hq).subset fun z hz ↦ ?_
  have h1 : Polynomial.aeval z q = aeval (R := ℂ) (fun _ : {j : Two.{0} // j ≠ i} ↦ z) f := by
    have h2 : ((Polynomial.aeval z).comp (uniqueAlgEquiv ℂ {j : Two.{0} // j ≠ i}).toAlgHom) =
        aeval (R := ℂ) (fun _ : {j : Two.{0} // j ≠ i} ↦ z) := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      have h3 : uniqueAlgEquiv ℂ {j : Two.{0} // j ≠ i} (X j) = Polynomial.X :=
        eval₂_X (Polynomial.C : ℂ →+* Polynomial ℂ) (fun _ ↦ Polynomial.X) j
      rw [aeval_X]
      exact (congrArg (Polynomial.aeval z) h3).trans (Polynomial.aeval_X z)
    exact DFunLike.congr_fun h2 f
  change Polynomial.eval z q = 0
  rw [← Polynomial.coe_aeval_eq_eval, h1]
  exact hz

/-- The number of sheets of a covering of a connected space with finite fibres is constant. -/
theorem exists_card_fibre {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [PreconnectedSpace B] {f : E → B} (hf : IsCoveringMap f) :
    ∃ d : ℕ, ∀ b, (f ⁻¹' {b}).ncard = d := by
  have hloc : IsLocallyConstant fun b ↦ (f ⁻¹' {b}).ncard := by
    rw [IsLocallyConstant.iff_exists_open]
    intro b
    obtain ⟨hd, U, hbU, hU, -, H, hH⟩ := hf b
    have key : ∀ c ∈ U, (f ⁻¹' {c}).ncard = Nat.card (f ⁻¹' {b}) := by
      intro c hc
      rw [← Nat.card_coe_set_eq]
      refine Nat.card_congr
        { toFun := fun x ↦ (H ⟨x.1, by
            rw [mem_preimage, show f x.1 = c from x.2]
            exact hc⟩).2
          invFun := fun i ↦ ⟨(H.symm (⟨c, hc⟩, i) : f ⁻¹' U), by
            have h1 := hH (H.symm (⟨c, hc⟩, i))
            rw [Homeomorph.apply_symm_apply] at h1
            exact h1.symm⟩
          left_inv := fun x ↦ ?_
          right_inv := fun i ↦ ?_ }
      · refine Subtype.ext ?_
        have hx : f x.1 = c := x.2
        have hxU : x.1 ∈ f ⁻¹' U := by rw [mem_preimage, hx]; exact hc
        have h1 := hH ⟨x.1, hxU⟩
        have h2 : H ⟨x.1, hxU⟩ = (⟨c, hc⟩, (H ⟨x.1, hxU⟩).2) :=
          Prod.ext (Subtype.ext (h1.trans hx)) rfl
        change ((H.symm (⟨c, hc⟩, (H ⟨x.1, hxU⟩).2) : f ⁻¹' U) : E) = x.1
        rw [← h2, Homeomorph.symm_apply_apply]
      · change (H ⟨(H.symm (⟨c, hc⟩, i) : f ⁻¹' U), _⟩).2 = i
        rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
    exact ⟨U, hU, hbU, fun c hc ↦ (key c hc).trans (key b hbU).symm⟩
  rcases isEmpty_or_nonempty B with h | ⟨⟨b₀⟩⟩
  · exact ⟨0, fun b ↦ isEmptyElim b⟩
  · exact ⟨(f ⁻¹' {b₀}).ncard, fun b ↦ hloc.apply_eq_of_preconnectedSpace b b₀⟩

/-- The sphere minus a finite set containing `∞` is connected. -/
lemma preconnectedSpace_compl (B : Finset (OnePoint ℂ)) (hB : (∞ : OnePoint ℂ) ∈ B) :
    PreconnectedSpace ((↑B : Set (OnePoint ℂ))ᶜ : Set (OnePoint ℂ)) := by
  refine Subtype.preconnectedSpace ?_
  have hS : ((↑) ⁻¹' (↑B : Set (OnePoint ℂ)) : Set ℂ).Countable :=
    (B.finite_toSet.preimage OnePoint.coe_injective.injOn).countable
  have h1 : IsPreconnected (((↑) ⁻¹' (↑B : Set (OnePoint ℂ)) : Set ℂ)ᶜ) :=
    (hS.isPathConnected_compl_of_one_lt_rank (by
      rw [rank_real_complex]
      exact Nat.one_lt_ofNat)).isConnected.isPreconnected
  have h2 : (↑B : Set (OnePoint ℂ))ᶜ = (↑) '' (((↑) ⁻¹' (↑B : Set (OnePoint ℂ)) : Set ℂ)ᶜ) := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [hB]
    | coe z => simp [OnePoint.coe_injective.eq_iff]
  rw [h2]
  exact h1.image _ OnePoint.continuous_coe.continuousOn

/-- Over an open set `Z` of `ℙ¹` over which the finite morphism `g : X ⟶ ℙ¹` is étale, the map
`X(ℂ) → ℙ¹(ℂ)` is a covering. -/
theorem isCoveringMap_of_etale {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] (g : X ⟶ P1)
    [g.IsOver (Spec (.of ℂ))] [IsFinite g] (Z : P1.Opens) [Etale (g ∣_ Z)]
    (B : Finset (OnePoint ℂ)) (hB : ∀ z, z ∈ B ↔ (projectiveLineHomeomorph z).pt ∉ Z)
    (p : SchemePoints ℂ X → OnePoint ℂ)
    (hp : p = fun x ↦ projectiveLineHomeomorph.symm (map (K := ℂ) g x)) :
    IsCoveringMap fun y : p ⁻¹' (↑B : Set (OnePoint ℂ))ᶜ ↦
      (⟨p y, y.2⟩ : ((↑B : Set (OnePoint ℂ))ᶜ : Set (OnePoint ℂ))) := by
  let _ : (g ⁻¹ᵁ Z).toScheme.Over (Spec (.of ℂ)) := .ofHom ((g ⁻¹ᵁ Z).ι ≫ X ↘ Spec (.of ℂ))
  let _ : Z.toScheme.Over (Spec (.of ℂ)) := .ofHom (Z.ι ≫ P1 ↘ Spec (.of ℂ))
  have hι : (g ⁻¹ᵁ Z).ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hι' : Z.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hres : (g ∣_ Z).IsOver (Spec (.of ℂ)) := ⟨by
    change g ∣_ Z ≫ Z.ι ≫ P1 ↘ Spec (.of ℂ) = (g ⁻¹ᵁ Z).ι ≫ X ↘ Spec (.of ℂ)
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, comp_over]⟩
  have hfin : IsFinite (g ∣_ Z) := inferInstance
  have hcov := isCoveringMap_map (K := ℂ) (g ∣_ Z)
  -- the open subsets of points
  have h1 := isOpenEmbedding_map (K := ℂ) (g ⁻¹ᵁ Z).ι
  have h2 := projectiveLineHomeomorph.symm.isOpenEmbedding.comp (isOpenEmbedding_map (K := ℂ) Z.ι)
  have hcomm (q : SchemePoints ℂ (g ⁻¹ᵁ Z).toScheme) :
      map (K := ℂ) g (map (g ⁻¹ᵁ Z).ι q) = map Z.ι (map (g ∣_ Z) q) := by
    refine SchemePoints.ext ?_
    change (q.1 ≫ (g ⁻¹ᵁ Z).ι) ≫ g = (q.1 ≫ g ∣_ Z) ≫ Z.ι
    rw [Category.assoc, Category.assoc, morphismRestrict_ι]
  have hr2 : range (projectiveLineHomeomorph.symm ∘ map (K := ℂ) Z.ι) =
      ((↑B : Set (OnePoint ℂ))ᶜ) := by
    ext z
    rw [mem_compl_iff, Finset.mem_coe, hB, not_not]
    constructor
    · rintro ⟨q, rfl⟩
      rw [Function.comp_apply, Homeomorph.apply_symm_apply]
      change Z.ι (q.pt) ∈ Z
      exact (q.pt).2
    · intro hz
      obtain ⟨q, hq⟩ := exists_map_eq_of_isOpenImmersion (K := ℂ) Z.ι (projectiveLineHomeomorph z)
        (by rw [Scheme.Opens.range_ι]; exact hz)
      exact ⟨q, by rw [Function.comp_apply, hq, Homeomorph.symm_apply_apply]⟩
  have hr1 : range (map (K := ℂ) (g ⁻¹ᵁ Z).ι) = p ⁻¹' (↑B : Set (OnePoint ℂ))ᶜ := by
    ext x
    rw [mem_preimage, mem_compl_iff, Finset.mem_coe, hB, not_not, hp, Homeomorph.apply_symm_apply]
    constructor
    · rintro ⟨q, rfl⟩
      rw [hcomm]
      exact ((map (K := ℂ) (g ∣_ Z) q).pt).2
    · intro hx
      exact exists_map_eq_of_isOpenImmersion (K := ℂ) (g ⁻¹ᵁ Z).ι x
        (by rw [Scheme.Opens.range_ι]; exact hx)
  let e₁ := h1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr1)
  let e₂ := h2.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr2)
  have h3 := (hcov.comp_homeomorph e₁.symm).homeomorph_comp e₂
  convert h3 using 1
  funext y
  obtain ⟨q, rfl⟩ := e₁.surjective y
  refine Subtype.ext ?_
  rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply]
  change p (map (g ⁻¹ᵁ Z).ι q) = projectiveLineHomeomorph.symm (map Z.ι (map (g ∣_ Z) q))
  rw [hp]
  exact congrArg projectiveLineHomeomorph.symm (hcomm q)

/-- The chart `D₊(xᵢ)` of `ℙ¹`. -/
abbrev chartOpen (i : Two.{0}) : P1.Opens := Proj.basicOpen (grading Two.{0} ℂ) (X i)

lemma line_pt_mem (i : Two.{0}) (z : ℂ) : (line i z).pt ∈ chartOpen i := by
  rw [chartOpen, ← Proj.opensRange_awayι _ _ (X_mem_grading i) one_pos]
  exact ⟨_, rfl⟩

lemma line_zero_notMem {i j : Two.{0}} (hij : j ≠ i) : (line i 0).pt ∉ chartOpen j := by
  intro h1
  let x : Spec (.of (Away (grading Two.{0} ℂ) (X i))) :=
    Spec.map (CommRingCat.ofHom (linePt i 0).toRingHom) (IsLocalRing.closedPoint ℂ)
  have h2 : x ∈ awayι (K := ℂ) i ⁻¹ᵁ chartOpen j := h1
  rw [chartOpen, awayι, Proj.awayι_preimage_basicOpen _ (X_mem_grading i) one_pos
    (X_mem_grading j) one_pos] at h2
  have helem : Away.isLocalizationElem (X_mem_grading i) (X_mem_grading j) =
      ProjectivePoints.coord (K := ℂ) i j := by
    ext
    simp [ProjectivePoints.coord, awayX, Away.val_mk]
  rw [helem] at h2
  refine h2 ?_
  change linePt i 0 (ProjectivePoints.coord i j) ∈ IsLocalRing.maximalIdeal ℂ
  rw [linePt_coord hij]
  exact zero_mem _

/-- A nonzero function on the chart `D₊(x₀)` vanishes at finitely many points of the sphere. -/
lemma finite_notMem_basicOpen (s : Γ(P1, chartOpen Two.zero)) (hs : P1.basicOpen s ≠ ⊥) :
    {z : ℂ | (line Two.zero z).pt ∉ P1.basicOpen s}.Finite := by
  have hle : (⊤ : (Spec (.of (Away (grading Two.{0} ℂ) (X Two.zero)))).Opens) ≤
      awayι (K := ℂ) Two.zero ⁻¹ᵁ chartOpen Two.zero := by
    rw [chartOpen, ← Proj.opensRange_awayι _ _ (X_mem_grading Two.zero) one_pos]
    exact fun x _ ↦ ⟨x, rfl⟩
  let t := (awayι (K := ℂ) Two.zero).appLE (chartOpen Two.zero) ⊤ hle s
  let y : Away (grading Two.{0} ℂ) (X Two.zero) := (Scheme.ΓSpecIso _).hom t
  have hpre : awayι (K := ℂ) Two.zero ⁻¹ᵁ P1.basicOpen s = PrimeSpectrum.basicOpen y := by
    have h1 := Scheme.basicOpen_appLE (awayι (K := ℂ) Two.zero) ⊤ (chartOpen Two.zero) hle s
    rw [← top_inf_eq (awayι (K := ℂ) Two.zero ⁻¹ᵁ P1.basicOpen s), ← h1]
    exact basicOpen_eq_of_affine' t
  have hy : y ≠ 0 := by
    intro h0
    rw [h0, PrimeSpectrum.basicOpen_zero] at hpre
    refine hs (TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_))
    have hx' : x ∈ chartOpen Two.zero := P1.basicOpen_le s hx
    rw [chartOpen, ← Proj.opensRange_awayι _ _ (X_mem_grading Two.zero) one_pos] at hx'
    obtain ⟨x, rfl⟩ := hx'
    have : x ∈ awayι (K := ℂ) Two.zero ⁻¹ᵁ P1.basicOpen s := hx
    rw [hpre] at this
    exact this
  refine (finite_zeros Two.zero hy).subset fun z hz ↦ ?_
  by_contra hne
  refine hz ?_
  have h1 : Spec.map (CommRingCat.ofHom (linePt Two.zero z).toRingHom)
      (IsLocalRing.closedPoint ℂ) ∈ awayι (K := ℂ) Two.zero ⁻¹ᵁ P1.basicOpen s := by
    rw [hpre]
    intro h2
    have h3 : linePt Two.zero z y ∈ IsLocalRing.maximalIdeal ℂ := h2
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at h3
    exact hne h3
  exact h1

/-- **The open set of étaleness of a finite morphism to `ℙ¹`**: there is an open set `Z` of `ℙ¹`
over which `g` is étale, and the points of the sphere outside `Z` form a finite set that contains
`∞` and has at least two points. -/
theorem exists_etale_open {X : Scheme.{0}} (g : X ⟶ P1) [IsFinite g] [IsIntegral X]
    [IsDominant g] [IsIntegral P1] [IsNoetherianRing Γ(P1, chartOpen Two.zero)]
    [CharZero Γ(P1, chartOpen Two.zero)] :
    ∃ Z : P1.Opens, Etale (g ∣_ Z) ∧ ∃ B : Finset (OnePoint ℂ), (∞ : OnePoint ℂ) ∈ B ∧
      2 ≤ B.card ∧ ∀ z, z ∈ B ↔ (projectiveLineHomeomorph z).pt ∉ Z := by
  classical
  have hU : IsAffineOpen (chartOpen Two.zero) := by
    rw [chartOpen, ← Proj.opensRange_awayι _ _ (X_mem_grading Two.zero) one_pos]
    exact isAffineOpen_opensRange _
  have hne : Nonempty (chartOpen Two.zero) := ⟨⟨_, line_pt_mem Two.zero 0⟩⟩
  obtain ⟨s, hs, het⟩ := exists_etale_morphismRestrict_basicOpen g hU
  have hs' : P1.basicOpen s ≠ ⊥ := fun h ↦ hs ((basicOpen_eq_bot_iff s).mp h)
  set Z : P1.Opens := P1.basicOpen s ⊓ chartOpen Two.one with hZ
  refine ⟨Z, ?_, ?_⟩
  · have hle : g ⁻¹ᵁ Z ≤ g ⁻¹ᵁ P1.basicOpen s := fun x hx ↦ hx.1
    have h1 : Etale ((g ⁻¹ᵁ Z).ι ≫ g) := by
      have : (g ⁻¹ᵁ Z).ι ≫ g =
          X.homOfLE hle ≫ (g ∣_ P1.basicOpen s) ≫ (P1.basicOpen s).ι := by
        rw [morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
      rw [this]
      infer_instance
    rw [← morphismRestrict_ι] at h1
    exact Etale.of_comp _ Z.ι
  · have hfin : {z : OnePoint ℂ | (projectiveLineHomeomorph z).pt ∉ Z}.Finite := by
      refine (((finite_notMem_basicOpen s hs').image ((↑) : ℂ → OnePoint ℂ)).union
        (Set.toFinite {∞, ((0 : ℂ) : OnePoint ℂ)})).subset fun z hz ↦ ?_
      induction z using OnePoint.rec with
      | infty => exact Or.inr (Or.inl rfl)
      | coe z =>
        by_cases hz0 : z = 0
        · exact Or.inr (Or.inr (by rw [hz0]; rfl))
        · refine Or.inl ⟨z, fun hmem ↦ hz ⟨hmem, ?_⟩, rfl⟩
          change (line Two.zero z).pt ∈ chartOpen Two.one
          rw [line_eq_line ne_one_zero hz0]
          exact line_pt_mem _ _
    have hinf : (∞ : OnePoint ℂ) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      intro h
      exact line_zero_notMem (i := Two.one) (j := Two.zero) ne_one_zero.symm
        (P1.basicOpen_le s h.1)
    have hzero : ((0 : ℂ) : OnePoint ℂ) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact fun h ↦ line_zero_notMem (i := Two.zero) (j := Two.one) ne_one_zero h.2
    refine ⟨hfin.toFinset, hinf, ?_, fun z ↦ Set.Finite.mem_toFinset hfin⟩
    exact Finset.one_lt_card.mpr ⟨_, hinf, _, hzero, OnePoint.infty_ne_coe 0⟩

end SGA.SGA1.ExposeX
