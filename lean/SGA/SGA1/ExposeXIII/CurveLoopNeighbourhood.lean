/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopComparison

/-!
# Loops around a point of a complex curve and inertia groups

`inertiaLoopComparisonStatement` speaks of a special affine neighbourhood of the point `a`, and of a
small chart. Here both are removed.

* `exists_homeomorph_ball_subset`: a chart at `a` can be made small.
* `exists_isAffineOpen_basicOpen_eq`: a point `a` of a normal curve has an affine neighbourhood `V`
  such that `V ∖ {a}` is the place where a function on `V` does not vanish.
* `exists_isInertiaSubgroupAt_of_isLoopAround`: if `a` is an isolated point of the complement of
  `U`, the class of a loop around `a`, read in any chart at `a`, generates an inertia group at `a`,
  modulo the kernel of `π₁(U) → π₁^L(U)`.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite Topology Set Complex

namespace SGA.SGA1.ExposeXIII

open ExposeXII

section Chart

/-- A chart at a point `q` can be made small: it contains a chart at `q` inside a given
neighbourhood of `q`, with the same coordinate near `q`. -/
theorem exists_homeomorph_ball_subset {Y : Type*} [TopologicalSpace Y] {W : Set Y} (hW : IsOpen W)
    {r : ℝ} (φ : W ≃ₜ Metric.ball (0 : ℂ) r) {q : Y} (hqW : q ∈ W) (hφ : (φ ⟨q, hqW⟩ : ℂ) = 0)
    {A : Set Y} (hA : IsOpen A) (hqA : q ∈ A) :
    ∃ (W' : Set Y) (ε : ℝ) (φ' : W' ≃ₜ Metric.ball (0 : ℂ) ε) (hqW' : q ∈ W'), 0 < ε ∧
      IsOpen W' ∧ W' ⊆ A ∧ (φ' ⟨q, hqW'⟩ : ℂ) = 0 ∧
      ∀ y : Y, chartCoord φ y ∈ Metric.ball (0 : ℂ) ε \ {0} → chartCoord φ' y = chartCoord φ y := by
  have hr : 0 < r := by
    have := (φ ⟨q, hqW⟩).2
    rw [hφ] at this
    simpa using this
  let z₀ : Metric.ball (0 : ℂ) r := ⟨0, Metric.mem_ball_self hr⟩
  have hz₀ : φ.symm z₀ = ⟨q, hqW⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext hφ.symm
  have hev : ∀ᶠ z in 𝓝 z₀, (φ.symm z : Y) ∈ A :=
    (continuous_subtype_val.comp φ.symm.continuous).continuousAt.eventually_mem
      (hA.mem_nhds (by
        change ((φ.symm z₀ : W) : Y) ∈ A
        rw [hz₀]
        exact hqA))
  obtain ⟨ε₁, hε₁, hεA⟩ := Metric.eventually_nhds_iff.mp hev
  set ε := min ε₁ r with hεdef
  have hε : 0 < ε := lt_min hε₁ hr
  have hεr : Metric.ball (0 : ℂ) ε ⊆ Metric.ball (0 : ℂ) r :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hmemA (z : Metric.ball (0 : ℂ) r) (hz : (z : ℂ) ∈ Metric.ball (0 : ℂ) ε) :
      (φ.symm z : Y) ∈ A :=
    hεA (by
      change dist (z : ℂ) 0 < ε₁
      exact (Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
  let W₀ : Set W := {y | (φ y : ℂ) ∈ Metric.ball (0 : ℂ) ε}
  have hW₀ : IsOpen W₀ := Metric.isOpen_ball.preimage (continuous_subtype_val.comp φ.continuous)
  let W' : Set Y := Subtype.val '' W₀
  have hW'o : IsOpen W' := hW.isOpenMap_subtype_val _ hW₀
  have hWmem (y : W') : (y : Y) ∈ W := by
    obtain ⟨y', -, hy'⟩ := y.2
    exact hy' ▸ y'.2
  have hWball (y : W') : (φ ⟨y, hWmem y⟩ : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
    obtain ⟨y', hy, hy'⟩ := y.2
    have : y' = ⟨y, hWmem y⟩ := Subtype.ext hy'
    rwa [← this]
  let φ' : W' ≃ₜ Metric.ball (0 : ℂ) ε :=
    { toFun := fun y ↦ ⟨φ ⟨y, hWmem y⟩, hWball y⟩
      invFun := fun z ↦ ⟨φ.symm ⟨z, hεr z.2⟩, φ.symm ⟨z, hεr z.2⟩, by
          change (φ (φ.symm ⟨z, hεr z.2⟩) : ℂ) ∈ Metric.ball (0 : ℂ) ε
          rw [Homeomorph.apply_symm_apply]
          exact z.2, rfl⟩
      left_inv := fun y ↦ Subtype.ext (by
        change ((φ.symm (φ ⟨y, hWmem y⟩) : W) : Y) = _
        rw [Homeomorph.symm_apply_apply])
      right_inv := fun z ↦ Subtype.ext (by
        change (φ (φ.symm ⟨z, hεr z.2⟩) : ℂ) = z
        rw [Homeomorph.apply_symm_apply])
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (φ.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _ }
  have hqW' : q ∈ W' := ⟨⟨q, hqW⟩, by
    change (φ ⟨q, hqW⟩ : ℂ) ∈ Metric.ball (0 : ℂ) ε
    rw [hφ]
    exact Metric.mem_ball_self hε, rfl⟩
  refine ⟨W', ε, φ', hqW', hε, hW'o, ?_, hφ, fun y hy ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have := hmemA (φ y) hy
    rwa [Homeomorph.symm_apply_apply] at this
  · have hyW : y ∈ W := mem_of_chartCoord_ne_zero φ hy.2
    have hyW' : y ∈ W' := ⟨⟨y, hyW⟩, by
      change (φ ⟨y, hyW⟩ : ℂ) ∈ Metric.ball (0 : ℂ) ε
      rw [← chartCoord_of_mem φ hyW]
      exact hy.1, rfl⟩
    rw [chartCoord_of_mem φ' hyW', chartCoord_of_mem φ hyW]
    rfl

end Chart

section Affine

attribute [local instance] SchemePoints.sectionsAlgebra

/-- **A point of a normal curve is principal near itself.** Let `x` be a closed point of a normal
integral scheme `X` locally of finite type over a field, such that the local ring at `x` is a
discrete valuation ring. Every neighbourhood of `x` contains an affine neighbourhood `V` of `x`,
whose ring is a Dedekind domain, with a function `h` such that `V ∖ {x}` is the place where `h` does
not vanish. -/
theorem exists_isAffineOpen_basicOpen_eq {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsIntegral X]
    (hX : ExposeI.IsNormalScheme X) (x : X) (hx : IsClosed ({x} : Set X))
    [IsDomain (X.presheaf.stalk x)] (hdvr : IsDiscreteValuationRing (X.presheaf.stalk x))
    {O : X.Opens} (hxO : x ∈ O) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (_ : V ≤ O) (h : Γ(X, V)),
      IsDedekindDomain Γ(X, V) ∧ (X.basicOpen h : Set X) = (V : Set X) \ {x} := by
  obtain ⟨_, ⟨V₀, hV₀', rfl⟩, hxV₀, hV₀O⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxO O.isOpen
  have hV₀ : IsAffineOpen V₀ := hV₀'
  have hnV : Nonempty V₀ := ⟨⟨x, hxV₀⟩⟩
  have : Algebra.FiniteType k Γ(X, V₀) := SchemePoints.finiteType_sections (K := k) hV₀
  have : IsIntegrallyClosed Γ(X, V₀) := ExposeX.isIntegrallyClosed_of_isAffineOpen hX hV₀
  -- `Γ(X, V₀)` is a Dedekind domain
  let m : PrimeSpectrum Γ(X, V₀) := hV₀.primeIdealOf ⟨x, hxV₀⟩
  have hmm : hV₀.fromSpec m = x := hV₀.fromSpec_primeIdealOf _
  have hmax : m.asIdeal.IsMaximal := by
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have h1 : ({m} : Set (PrimeSpectrum Γ(X, V₀))) = hV₀.fromSpec ⁻¹' {x} := by
      refine Set.ext fun p ↦ ⟨fun h ↦ ?_, fun h ↦ hV₀.fromSpec.injective (h.trans hmm.symm)⟩
      have h2 : p = m := h
      rw [h2]
      exact hmm
    exact h1 ▸ hx.preimage hV₀.fromSpec.continuous
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV₀⟩
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) m.asIdeal :=
    hV₀.isLocalization_stalk ⟨x, hxV₀⟩
  have : IsDedekindDomain Γ(X, V₀) :=
    LoopAlgebra.isDedekindDomain_of_isDiscreteValuationRing k m.asIdeal (X.presheaf.stalk x)
  -- a function vanishing at `x`
  have hm0 : m.asIdeal ≠ ⊥ := by
    intro h0
    have h1 := IsLocalization.AtPrime.map_eq_maximalIdeal m.asIdeal (X.presheaf.stalk x)
    rw [h0, Ideal.map_bot] at h1
    exact IsDiscreteValuationRing.not_a_field (X.presheaf.stalk x) h1.symm
  obtain ⟨h₀, hh₀m, hh₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm0
  -- its other zeros
  have hfin : {p : PrimeSpectrum Γ(X, V₀) | h₀ ∈ p.asIdeal}.Finite := by
    have h1 := Ideal.finite_minimalPrimes_of_isNoetherianRing Γ(X, V₀) (Ideal.span {h₀})
    refine Set.Finite.of_finite_image (f := PrimeSpectrum.asIdeal) (h1.subset ?_)
      fun p _ q _ h ↦ PrimeSpectrum.ext h
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨p.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr hp⟩, fun q hq hqp ↦ ?_⟩
    have hq0 : q ≠ ⊥ := by
      rintro rfl
      exact hh₀ (by simpa using hq.2 (Ideal.mem_span_singleton_self h₀))
    have hqm : q.IsMaximal := hq.1.isMaximal hq0
    exact (hqm.eq_of_le p.isPrime.ne_top hqp).symm.le
  set Z : Set (PrimeSpectrum Γ(X, V₀)) := {p | h₀ ∈ p.asIdeal} \ {m} with hZ
  have hZc : IsClosed Z := by
    have h1 : Z.Finite := hfin.subset sdiff_subset
    rw [← biUnion_of_singleton Z]
    refine h1.isClosed_biUnion fun p hp ↦ ?_
    rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    refine p.isPrime.isMaximal fun h0 ↦ hh₀ ?_
    have := hp.1
    rw [mem_ofPred_eq, h0] at this
    simpa using this
  let O' : X.Opens := hV₀.fromSpec ''ᵁ ⟨Zᶜ, hZc.isOpen_compl⟩
  have hxO' : x ∈ O' := ⟨m, fun h ↦ h.2 rfl, hmm⟩
  obtain ⟨s, hsO', hxs⟩ := hV₀.exists_basicOpen_le ⟨x, hxO'⟩ hxV₀
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at hxs
    exact hxs
  have : Nonempty (X.basicOpen s) := ⟨⟨x, hxs⟩⟩
  have hsloc : IsLocalization.Away s Γ(X, X.basicOpen s) := hV₀.isLocalization_basicOpen s
  refine ⟨X.basicOpen s, hV₀.basicOpen s, hxs, (X.basicOpen_le s).trans hV₀O,
    X.presheaf.map (homOfLE (X.basicOpen_le s)).op h₀,
    IsLocalization.isDedekindDomain Γ(X, V₀)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hs0) _, ?_⟩
  rw [Scheme.basicOpen_res]
  ext y
  change y ∈ X.basicOpen s ∧ y ∈ X.basicOpen h₀ ↔ y ∈ X.basicOpen s ∧ y ≠ x
  refine and_congr_right fun hy ↦ ?_
  obtain ⟨p, hp, rfl⟩ := hsO' hy
  have h1 : hV₀.fromSpec p ∈ X.basicOpen h₀ ↔ h₀ ∉ p.asIdeal :=
    (hV₀.fromSpec_preimage_basicOpen h₀ ▸ Iff.rfl :
      p ∈ hV₀.fromSpec ⁻¹ᵁ X.basicOpen h₀ ↔ p ∈ PrimeSpectrum.basicOpen h₀)
  refine h1.trans ⟨fun h2 h3 ↦ ?_, fun h2 h3 ↦ hp ⟨h3, fun h4 ↦ h2 ?_⟩⟩
  · have h4 : p = m := hV₀.fromSpec.injective (h3.trans hmm.symm)
    rw [h4] at h2
    exact h2 hh₀m
  · have h5 : p = m := h4
    rw [h5]
    exact hmm

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsIntegral X]

/-- **A loop around a point of a complex curve generates an inertia group.** Let `X` be a normal
integral scheme locally of finite type over `ℂ`, and `U` a connected open of `X`. Let `a` be a
complex point of `X` which is not in `U`, such that the local ring at `a` is a discrete valuation
ring and some neighbourhood `O` of `a` satisfies `O ∖ {a} ⊆ U`. Let `φ : W ≅ D(0, r)` be a chart of
`X(ℂ)` at `a`, and `σ ∈ π₁(U(ℂ), x)` a loop around `a` in this chart. For every set `L` of primes
there is an inertia group `H` at `a` which generates the same closed subgroup as `σ`, modulo the
kernel of `π₁(U) → π₁^L(U)`. -/
theorem exists_isInertiaSubgroupAt_of_isLoopAround (hX : ExposeI.IsNormalScheme X) {U O : X.Opens}
    [ConnectedSpace U] (a : SchemePoints ℂ X) (haU : a.pt ∉ U) (haO : a.pt ∈ O)
    (hO : ∀ y ∈ O, y ≠ a.pt → y ∈ U) [IsDomain (X.presheaf.stalk a.pt)]
    (hdvr : IsDiscreteValuationRing (X.presheaf.stalk a.pt)) {W : Set (SchemePoints ℂ X)}
    (hW : IsOpen W) {r : ℝ} (φ : W ≃ₜ Metric.ball (0 : ℂ) r) (haW : a ∈ W)
    (hφ : (φ ⟨a, haW⟩ : ℂ) = 0) :
    letI := RiemannLocal.overVia U.ι
    haveI := RiemannLocal.isOverVia U.ι
    ∀ (x : SchemePoints ℂ U) (σ : _root_.FundamentalGroup (SchemePoints ℂ U) x),
      FundamentalGroup.IsLoopAround (fun y ↦ chartCoord φ (SchemePoints.map U.ι y)) 0 σ →
      ∀ L : Set ℕ, ∃ H : Subgroup (ExposeV.etaleFundamentalGroup ℂ x.1),
        IsInertiaSubgroupAt U a.1 x.1 H ∧
        (H ⊔ proLKernel L _).topologicalClosure =
          (Subgroup.zpowers (comparisonHom U x σ) ⊔ proLKernel L _).topologicalClosure := by
  let := RiemannLocal.overVia U.ι
  have := RiemannLocal.isOverVia U.ι
  intro x σ hσ L
  have hclosed : IsClosed ({a.pt} : Set X) := by
    have h1 : a.pt ∈ closedPoints X := by
      rw [← SchemePoints.range_pt (K := ℂ)]
      exact mem_range_self _
    exact h1
  obtain ⟨V, hV, haV, hVO, h, -, hh⟩ :=
    exists_isAffineOpen_basicOpen_eq (k := ℂ) hX a.pt hclosed hdvr haO
  have hUV : U ⊓ V = X.basicOpen h := by
    apply SetLike.coe_injective
    rw [hh]
    ext y
    change y ∈ U ∧ y ∈ V ↔ y ∈ V ∧ y ≠ a.pt
    exact ⟨fun hy ↦ ⟨hy.2, fun h ↦ haU (h ▸ hy.1)⟩, fun hy ↦ ⟨hO y (hVO hy.1) hy.2, hy.1⟩⟩
  obtain ⟨W', ε, φ', haW', hε, hW', hW'V, hφ', hcoord⟩ :=
    exists_homeomorph_ball_subset hW φ haW hφ (RiemannLocal.isOpen_setOf_pt_mem V) haV
  refine inertiaLoopComparisonStatement X hX U a hdvr V hV haV h hUV W' ε φ' haW' hW'
    (fun y hy ↦ hW'V hy) hφ' (fun y hy ↦ ⟨?_, fun hya ↦ ?_⟩) x σ
    (hσ.congr hε fun y hy ↦ hcoord _ hy) L
  · rintro ⟨z, rfl⟩ hza
    exact haU (hza ▸ z.pt.2)
  · have hyU : y.pt ∈ U := by
      refine hO _ (hVO (hW'V hy)) fun h ↦ hya ?_
      have h1 : SchemePoints.equivClosedPoints y = SchemePoints.equivClosedPoints a :=
        Subtype.ext h
      exact SchemePoints.equivClosedPoints.injective h1
    have hr : range y.1 ⊆ range U.ι := by
      rintro _ ⟨w, rfl⟩
      rw [Scheme.Opens.range_ι, Subsingleton.elim w (IsLocalRing.closedPoint ℂ)]
      exact hyU
    refine ⟨⟨IsOpenImmersion.lift U.ι _ hr, ?_⟩, SchemePoints.ext (IsOpenImmersion.lift_fac _ _ _)⟩
    change IsOpenImmersion.lift U.ι _ hr ≫ U.ι ≫ X ↘ Spec (.of ℂ) = _
    rw [IsOpenImmersion.lift_fac_assoc]
    exact y.2

end Affine

end SGA.SGA1.ExposeXIII
