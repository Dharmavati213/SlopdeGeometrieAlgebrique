/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.HypersurfaceCoordinates
import SGA.SGA1.ExposeXII.SheetPolynomialFamily

/-!
# XII.5.4: a covering that is the set of roots of a polynomial extends

Let `U'` be a finite étale covering of the complement of a hypersurface in a ball in `ℂᵈ`. Suppose that off a larger hypersurface `U'` is the set of
roots of a monic polynomial whose coefficients are holomorphic on the whole ball. Then `U'` extends to a normal finite covering of the ball
(`nonempty_normalExtension_of_polynomial`), after the ball has been made smaller as in `FiniteModel.exists_normalization`.

The extension is the normalization of the zeros of the polynomial, without the components that lie over the hypersurface. Off the hypersurface,
it and `U'` are both the set of roots.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData Polynomial
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

open FiniteModel FiniteMapSheets SquarefreeFamily

/-- A space over `B` that is the set of roots of a family of polynomials is homeomorphic to the space of roots. -/
lemma exists_rootHomeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {b : A → B} (hb : IsProperMap b) {v : A → ℂ} (hv : Continuous v)
    {Q : B → ℂ[X]} {m : ℕ} (hQ : ∀ x, (Q x).Monic) (hQd : ∀ x, (Q x).natDegree = m) (hQc : ∀ i, Continuous fun x ↦ (Q x).coeff i)
    (hQs : ∀ x, (Q x).Separable) (hroot : ∀ y, (Q (b y)).IsRoot (v y)) (hinj : ∀ y y', b y = b y' → v y = v y' → y = y')
    (hsurj : ∀ x t, (Q x).IsRoot t → ∃ y, b y = x ∧ v y = t) : ∃ ε : A ≃ₜ RiemannHigher.RootSpace Q, ∀ y, (ε y).1.1 = b y := by
  have hcov := RiemannHigher.isCoveringMap_rootSpace (P := Q) (n := m) hQ hQd hQc hQs
  let ψ : A → RiemannHigher.RootSpace Q := fun y ↦ ⟨(b y, v y), hroot y⟩
  have hψc : Continuous ψ := (hb.continuous.prodMk hv).subtype_mk _
  have hψp : IsProperMap ψ := isProperMap_of_comp_of_t2' hψc hcov hb
  have hψb : Function.Bijective ψ := by
    constructor
    · intro y y' hyy
      exact hinj y y' (congrArg (fun z : RiemannHigher.RootSpace Q ↦ z.1.1) hyy) (congrArg (fun z : RiemannHigher.RootSpace Q ↦ z.1.2) hyy)
    · rintro ⟨⟨x, t⟩, ht⟩
      obtain ⟨y, hy, hyt⟩ := hsurj x t ht
      exact ⟨y, Subtype.ext (Prod.ext hy hyt)⟩
  exact ⟨(Equiv.ofBijective ψ hψb).toHomeomorphOfContinuousClosed hψc hψp.isClosedMap, fun _ ↦ rfl⟩

/-- The zeros of a holomorphic function that is not identically zero on a ball have no interior points. -/
lemma interior_zeros_ball {d : ℕ} {v₀ : Fin d → ℂ} {ρ : ℝ} {δ : (Fin d → ℂ) → ℂ} (hδ : ∀ z ∈ Metric.ball v₀ ρ, AnalyticAt ℂ δ z)
    (hne : ∃ z ∈ Metric.ball v₀ ρ, δ z ≠ 0) : interior (zeros (Metric.isOpen_ball (x := v₀) (ε := ρ)) δ) = ∅ := by
  refine interior_eq_empty_of_frequently (D := openModel (Metric.ball v₀ ρ) Metric.isOpen_ball)
    (S := zeros (Metric.isOpen_ball (x := v₀) (ε := ρ)) δ) (fun z ↦ δ z = 0) (fun _ h ↦ h) fun y ↦ ?_
  have h1 := dense_ne_zero (n := d) (B := Metric.ball v₀ ρ) (g := δ) Metric.isPreconnected_ball hδ hne (z := y.1) y.2.1.2
  have hemb : IsOpenEmbedding (Subtype.val : (openModel (Metric.ball v₀ ρ) Metric.isOpen_ball).zeroSet → Fin d → ℂ) := by
    refine ⟨IsEmbedding.subtypeVal, ?_⟩
    have h2 : Set.range (Subtype.val : (openModel (Metric.ball v₀ ρ) Metric.isOpen_ball).zeroSet → Fin d → ℂ) = Metric.ball v₀ ρ := by
      ext w
      exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2.1.2, fun hw ↦ ⟨⟨w, ⟨⟨trivial, hw⟩, fun i ↦ i.elim0⟩⟩, rfl⟩⟩
    rw [h2]
    exact Metric.isOpen_ball
  intro h2
  refine h1 ?_
  have h3 := hemb.map_nhds_eq y
  rw [← h3]
  exact h2

/-- A product of holomorphic functions that are not identically zero on a ball is not identically zero. -/
lemma exists_mul_ne_zero {d : ℕ} {v₀ : Fin d → ℂ} {ρ : ℝ} {f g : (Fin d → ℂ) → ℂ} (hf : ∀ z ∈ Metric.ball v₀ ρ, AnalyticAt ℂ f z)
    (hg : ∀ z ∈ Metric.ball v₀ ρ, AnalyticAt ℂ g z) (hfne : ∃ z ∈ Metric.ball v₀ ρ, f z ≠ 0) (hgne : ∃ z ∈ Metric.ball v₀ ρ, g z ≠ 0) :
    ∃ z ∈ Metric.ball v₀ ρ, f z * g z ≠ 0 := by
  obtain ⟨z₁, hz₁, hfz⟩ := hfne
  have h1 := dense_ne_zero (n := d) (B := Metric.ball v₀ ρ) (g := g) Metric.isPreconnected_ball hg hgne hz₁
  obtain ⟨z, hz, hfz', hzB⟩ := (h1.and_eventually (((hf z₁ hz₁).continuousAt.eventually_ne hfz).and (Metric.isOpen_ball.mem_nhds hz₁))).exists
  exact ⟨z, hzB, mul_ne_zero hfz' hz⟩

/-- A finite map stays finite on an open and closed part of the source. -/
lemma isFiniteMap_restrict_clopen {A B : LocallyRingedSpace.{0}} {q : A ⟶ B} (hq : IsFiniteMap q) (C : Opens A) (hC : IsClosed (C : Set A)) :
    IsFiniteMap (A.ofRestrict C.isOpenEmbedding ≫ q) := by
  have h1 : IsProperMap (Subtype.val : C → A) := hC.isClosedEmbedding_subtypeVal.isProperMap
  refine ⟨hq.1.comp h1, fun x ↦ ?_⟩
  refine Set.Finite.of_finite_image (f := (Subtype.val : C → A)) ((hq.2 x).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨y, hy, rfl⟩
  exact hy

section Comparison

variable {d m : ℕ} {v₀ : Fin d → ℂ} {ρ : ℝ} {a : (Fin d → ℂ) → Fin m → ℂ}

/-- The part of the normalization that does not lie over the hypersurface is open and closed. -/
lemma isOpen_compl_interior (N : Normalization a v₀ ρ) :
    IsOpen (interior (N.Ψ.toHom.base ⁻¹' zeros Metric.isOpen_ball N.δ))ᶜ := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hD' : IsAnalyticSpaceOver ℂ N.D'.toLocallyRingedSpace N.D'.toSpecField := SinCovering.isAnalyticSpaceOver_localModel N.D'
  have hdom := (N.normal y).1
  let D := openModel (Metric.ball v₀ ρ) Metric.isOpen_ball
  let W : Opens D.toLocallyRingedSpace := ⊤
  let t : D.toLocallyRingedSpace.presheaf.obj (op W) := D.globalSection N.δ fun v hv ↦ N.analytic v hv.2
  let σ : N.D'.toLocallyRingedSpace.presheaf.obj (op ((Opens.map N.Ψ.toHom.base).obj W)) := N.Ψ.toHom.c.app (op W) t
  have hval (z : N.D'.zeroSet) : value N.D' (W := (Opens.map N.Ψ.toHom.base).obj W) z trivial σ = N.δ (N.Ψ.toFun z) :=
    (value_pullback (W := W) N.Ψ z trivial t).trans (D.evalFiber_classOf _ _ _)
  have hunit (z : N.D'.zeroSet) : IsUnit (N.D'.toLocallyRingedSpace.presheaf.germ ((Opens.map N.Ψ.toHom.base).obj W) z trivial σ) ↔
      N.δ (N.Ψ.toFun z) ≠ 0 := by
    rw [← hval]
    exact isUnit_germ_iff_value (D := N.D') (W := (Opens.map N.Ψ.toHom.base).obj W) z trivial σ
  have hgerm : N.D'.toLocallyRingedSpace.presheaf.germ ((Opens.map N.Ψ.toHom.base).obj W) y trivial σ ≠ 0 := by
    intro h0
    refine hy (mem_interior_iff_mem_nhds.mpr ?_)
    obtain ⟨O, hO, hyO, hO0⟩ := exists_le_forall_germ_eq_zero (Z := N.D'.toLocallyRingedSpace) (W := (Opens.map N.Ψ.toHom.base).obj W) (x₀ := y)
      trivial σ h0
    filter_upwards [O.2.mem_nhds hyO] with z hz
    by_contra hne
    have h1 := (hunit z).mpr hne
    rw [hO0 z hz] at h1
    exact not_isUnit_zero h1
  have hfreq := eventually_frequently_isUnit hD' (N := (Opens.map N.Ψ.toHom.base).obj W) σ y trivial hgerm
  filter_upwards [hfreq] with z hz hzint
  refine hz ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hzint] with w hw hw'
  obtain ⟨hw₁, hw₂⟩ := hw'
  exact (hunit w).mp hw₂ hw

/-- **A covering of the complement of a hypersurface in a ball, that is the set of roots of a polynomial off a larger hypersurface, extends.** -/
theorem nonempty_normalExtension_of_polynomial (N : Normalization a v₀ ρ) (ha : ∀ k, ∀ v ∈ Metric.ball v₀ ρ, AnalyticAt ℂ (fun v ↦ a v k) v)
    {δ₁ δ₂ : (Fin d → ℂ) → ℂ} (hδ₁ : ∀ v ∈ Metric.ball v₀ ρ, AnalyticAt ℂ δ₁ v) (hδ₂ : ∀ v ∈ Metric.ball v₀ ρ, AnalyticAt ℂ δ₂ v)
    (hne₁ : ∃ v ∈ Metric.ball v₀ ρ, δ₁ v ≠ 0) (hne₂ : ∃ v ∈ Metric.ball v₀ ρ, δ₂ v ≠ 0)
    {Y₁ : Set (openModel (Metric.ball v₀ ρ) Metric.isOpen_ball).toLocallyRingedSpace} (hY₁ : IsAnalyticSubset Y₁)
    (hY₁δ : ∀ x : (openModel (Metric.ball v₀ ρ) Metric.isOpen_ball).zeroSet, x ∈ Y₁ → δ₁ x.1 = 0)
    {U' : LocallyRingedSpace.{0}} [T2Space U'.toPresheafedSpace]
    (r₀ : U' ⟶ (openModel (Metric.ball v₀ ρ) Metric.isOpen_ball).toLocallyRingedSpace.restrict (partOver (𝟙 _) hY₁.isClosed).isOpenEmbedding)
    (hr₀ : IsFiniteMap r₀) (hl : IsLocalIsomorphism r₀) (Θ : U' → ℂ)
    (hΘc : ∀ u : U', δ₂ ((r₀ ≫ partOverι (𝟙 _) hY₁.isClosed).base u).1 ≠ 0 → ContinuousAt Θ u)
    (hΘr : ∀ u : U', δ₂ ((r₀ ≫ partOverι (𝟙 _) hY₁.isClosed).base u).1 ≠ 0 → (poly (a ((r₀ ≫ partOverι (𝟙 _) hY₁.isClosed).base u).1)).IsRoot (Θ u))
    (hΘi : ∀ u u' : U', δ₂ ((r₀ ≫ partOverι (𝟙 _) hY₁.isClosed).base u).1 ≠ 0 →
      (r₀ ≫ partOverι (𝟙 _) hY₁.isClosed).base u = (r₀ ≫ partOverι (𝟙 _) hY₁.isClosed).base u' → Θ u = Θ u' → u = u')
    (hΘs : ∀ x : (openModel (Metric.ball v₀ ρ) Metric.isOpen_ball).zeroSet, x ∉ Y₁ → δ₂ x.1 ≠ 0 → ∀ τ, (poly (a x.1)).IsRoot τ →
      ∃ u : U', (r₀ ≫ partOverι (𝟙 _) hY₁.isClosed).base u = x ∧ Θ u = τ) :
    Nonempty (NormalExtension (openModel (Metric.ball v₀ ρ) Metric.isOpen_ball).toSpecField (r₀ ≫ partOverι (𝟙 _) hY₁.isClosed) hY₁.isClosed) := by
  let D := openModel (Metric.ball v₀ ρ) Metric.isOpen_ball
  let X := D.toLocallyRingedSpace
  have hX : IsAnalyticSpaceOver ℂ X D.toSpecField := SinCovering.isAnalyticSpaceOver_localModel D
  have hXn : IsNormalSpace X := isNormalSpace_openModel Metric.isOpen_ball
  -- the larger hypersurface
  let δ₃ : (Fin d → ℂ) → ℂ := fun v ↦ (δ₁ v * δ₂ v) * N.δ v
  have hδ₃ : ∀ v ∈ Metric.ball v₀ ρ, AnalyticAt ℂ δ₃ v := fun v hv ↦ ((hδ₁ v hv).mul (hδ₂ v hv)).mul (N.analytic v hv)
  have hne₃ : ∃ v ∈ Metric.ball v₀ ρ, δ₃ v ≠ 0 :=
    exists_mul_ne_zero (fun v hv ↦ (hδ₁ v hv).mul (hδ₂ v hv)) N.analytic (exists_mul_ne_zero hδ₁ hδ₂ hne₁ hne₂) N.ne_zero
  let Y₂ : Set X := zeros Metric.isOpen_ball δ₃
  have hY₂ : IsAnalyticSubset Y₂ := isAnalyticSubset_zeros Metric.isOpen_ball hδ₃
  have hY₂c : IsClosed Y₂ := hY₂.isClosed
  have hY₂i : interior Y₂ = ∅ := interior_zeros_ball hδ₃ hne₃
  have hle : Y₁ ⊆ Y₂ := fun x hx ↦ by
    change (δ₁ x.1 * δ₂ x.1) * N.δ x.1 = 0
    rw [hY₁δ x hx, zero_mul, zero_mul]
  have hY₂ne (x : D.zeroSet) (hx : x ∉ Y₂) : δ₂ x.1 ≠ 0 ∧ N.δ x.1 ≠ 0 := by
    have h1 : (δ₁ x.1 * δ₂ x.1) * N.δ x.1 ≠ 0 := hx
    exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h1), right_ne_zero_of_mul h1⟩
  let ω₁ := partOverι (𝟙 X) hY₁.isClosed
  have hl' : IsLocalIsomorphism (r₀ ≫ ω₁) := hl.comp (isLocalIsomorphism_of_isOpenImmersion ω₁)
  refine nonempty_normalExtension_of_larger hX hY₁ hY₂ hY₂i r₀ (hX.of_isLocalIsomorphism hl') (hXn.of_isLocalIsomorphism hl')
    ⟨hr₀, fun _ _ h ↦ interior_preimage_of_isLocalIsomorphism hl h⟩ ?_
  obtain ⟨r₂, hr₂, hr₂f, hr₂l⟩ := exists_restrict_etale hY₁.isClosed hY₂c r₀ hr₀ hle fun z _ ↦ hl z
  -- the good part of the normalization
  let A := N.D'.toLocallyRingedSpace
  let q := N.Ψ.toHom
  let C : Opens A := ⟨(interior (q.base ⁻¹' zeros Metric.isOpen_ball N.δ))ᶜ, isOpen_compl_interior N⟩
  have hC : IsClosed (C : Set A) := isOpen_interior.isClosed_compl
  let X' := A.restrict C.isOpenEmbedding
  let i : X' ⟶ A := A.ofRestrict C.isOpenEmbedding
  let p : X' ⟶ X := i ≫ q
  have hAT2 : T2Space A.toPresheafedSpace := inferInstanceAs (T2Space N.D'.zeroSet)
  have hX'T2 : T2Space X'.toPresheafedSpace := t2Space_restrict C
  have hpf : IsFiniteMap p := isFiniteMap_restrict_clopen N.finite C hC
  have hX'n : IsNormalSpace X' := N.normal.of_isOpenImmersion i
  have hX'a : IsAnalyticSpaceOver ℂ X' (p ≫ D.toSpecField) := by
    have h1 : p ≫ D.toSpecField = i ≫ N.D'.toSpecField := by
      rw [Category.assoc, (isKLinear_iff_comp_toSpecField _).mp N.Ψ.isKLinear_toHom]
    rw [h1]
    exact (SinCovering.isAnalyticSpaceOver_localModel N.D').of_isOpenImmersion i
  have hpet (y : X') (hy : N.δ (p.base y).1 ≠ 0) : ∃ (W : Opens X') (_ : y ∈ W),
      LocallyRingedSpace.IsOpenImmersion (X'.ofRestrict W.isOpenEmbedding ≫ p) :=
    exists_isOpenImmersion_of_square (q₂ := p) (q := q) i (𝟙 X) (Category.comp_id p) y (N.etale (i.base y) hy)
  have hp1 : interior (p.base ⁻¹' zeros Metric.isOpen_ball N.δ) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have h1 : IsOpen (i.base '' interior (p.base ⁻¹' zeros Metric.isOpen_ball N.δ)) :=
      (inferInstance : LocallyRingedSpace.IsOpenImmersion i).base_open.isOpenMap _ isOpen_interior
    have h2 : i.base '' interior (p.base ⁻¹' zeros Metric.isOpen_ball N.δ) ⊆ q.base ⁻¹' zeros Metric.isOpen_ball N.δ := by
      rintro _ ⟨z, hz, rfl⟩
      exact interior_subset (s := p.base ⁻¹' zeros Metric.isOpen_ball N.δ) hz
    exact y.2 (interior_maximal h2 h1 ⟨y, hy, rfl⟩)
  have hp2 : interior (p.base ⁻¹' Y₂) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have h1 : interior (p.base ⁻¹' Y₂) ⊆ p.base ⁻¹' zeros Metric.isOpen_ball N.δ := by
      intro z hz
      by_contra hne
      obtain ⟨W, hzW, hW⟩ := hpet z hne
      let j := X'.ofRestrict W.isOpenEmbedding
      let z' : X'.restrict W.isOpenEmbedding := ⟨z, hzW⟩
      have h2 : IsOpen ((j ≫ p).base '' (j.base ⁻¹' interior (p.base ⁻¹' Y₂))) :=
        hW.base_open.isOpenMap _ (isOpen_interior.preimage j.base.hom.continuous)
      have h3 : (j ≫ p).base '' (j.base ⁻¹' interior (p.base ⁻¹' Y₂)) ⊆ Y₂ := by
        rintro _ ⟨w, hw, rfl⟩
        exact interior_subset (s := p.base ⁻¹' Y₂) hw
      have h4 : (j ≫ p).base z' ∈ interior Y₂ := interior_maximal h3 h2 ⟨z', hz, rfl⟩
      rw [hY₂i] at h4
      exact h4
    have h5 := interior_maximal h1 isOpen_interior hy
    rw [hp1] at h5
    exact h5
  -- the two coverings of the complement
  let ι₂ := partOverι (𝟙 X) hY₂c
  have hι₂ : Set.range ι₂.base = Y₂ᶜ := range_partOverι hY₂c (𝟙 X)
  let jp := partOverι p hY₂c
  have hpr : Set.range (jp ≫ p).base ⊆ Set.range ι₂.base := by
    rw [hι₂]
    rintro _ ⟨x, rfl⟩
    exact x.2
  let q₂ := LocallyRingedSpace.IsOpenImmersion.lift ι₂ (jp ≫ p) hpr
  have hq₂ : q₂ ≫ ι₂ = jp ≫ p := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hq₂f : IsFiniteMap q₂ := isFiniteMap_of_cartesian hpf ι₂ jp q₂ hq₂ (by rw [hι₂]; exact range_partOverι hY₂c p)
  have hq₂b (y) : ι₂.base (q₂.base y) = p.base (jp.base y) := base_congr hq₂ y
  have hgood (b : X.restrict (partOver (𝟙 X) hY₂c).isOpenEmbedding) : (ι₂.base b) ∉ Y₂ := b.2
  have hq₂l : IsLocalIsomorphism q₂ := fun y ↦
    exists_isOpenImmersion_of_square (q₂ := q₂) (q := p) jp ι₂ hq₂ y (hpet (jp.base y) (hY₂ne (p.base (jp.base y)) y.2).2)
  let j₂ := partOverι (r₀ ≫ ω₁) hY₂c
  have hr₂b (u) : ι₂.base (r₂.base u) = (r₀ ≫ ω₁).base (j₂.base u) := base_congr hr₂ u
  let Q : X.restrict (partOver (𝟙 X) hY₂c).isOpenEmbedding → ℂ[X] := fun b ↦ poly (a (ι₂.base b).1)
  have hQc (k : ℕ) : Continuous fun b ↦ (Q b).coeff k := by
    have h1 : Continuous fun b : X.restrict (partOver (𝟙 X) hY₂c).isOpenEmbedding ↦ a (ι₂.base b).1 := by
      rw [continuous_iff_continuousAt]
      intro b
      have h2 : ContinuousAt a (ι₂.base b).1 := continuousAt_pi.mpr fun k ↦ (ha k _ (ι₂.base b).2.1.2).continuousAt
      have h3 : Continuous fun b : X.restrict (partOver (𝟙 X) hY₂c).isOpenEmbedding ↦ (ι₂.base b).1 :=
        continuous_subtype_val.comp ι₂.base.hom.continuous
      exact ContinuousAt.comp (g := a) (f := fun b ↦ (ι₂.base b).1) h2 h3.continuousAt
    exact (continuous_coeff_poly k).comp h1
  have hι₂i : Function.Injective ι₂.base := fun _ _ h ↦ Subtype.ext h
  obtain ⟨ε₁, hε₁⟩ := exists_rootHomeo (b := q₂.base) (m := m) hq₂f.1 (v := fun y ↦ N.Θ (i.base (jp.base y)))
    (N.continuous.comp (i.base.hom.continuous.comp jp.base.hom.continuous)) (Q := Q) (fun b ↦ monic_poly _) (fun b ↦ natDegree_poly _) hQc
    (fun b ↦ N.separable _ (ι₂.base b).2.1.2 (hY₂ne _ (hgood b)).2) (fun y ↦ by
      have h1 := N.root (i.base (jp.base y)) (hY₂ne (p.base (jp.base y)) y.2).2
      change (poly (a (ι₂.base (q₂.base y)).1)).IsRoot _
      rw [hq₂b]
      exact h1) (fun y y' h1 h2 ↦ by
      have h3 : p.base (jp.base y) = p.base (jp.base y') := by rw [← hq₂b, ← hq₂b, h1]
      have h4 := N.injective (i.base (jp.base y)) (i.base (jp.base y')) (hY₂ne (p.base (jp.base y)) y.2).2 (congrArg Subtype.val h3) h2
      exact Subtype.ext (Subtype.ext h4)) (fun b τ hτ ↦ by
      obtain ⟨z, hz, hzτ⟩ := N.surjective (ι₂.base b).1 (ι₂.base b).2.1.2 (hY₂ne _ (hgood b)).2 τ hτ
      have hzq : q.base z = ι₂.base b := Subtype.ext hz
      have hzC : z ∈ C := by
        intro h1
        have h2 : N.δ (q.base z).1 = 0 := interior_subset (s := q.base ⁻¹' zeros Metric.isOpen_ball N.δ) h1
        rw [hzq] at h2
        exact (hY₂ne _ (hgood b)).2 h2
      have hzY : p.base (⟨z, hzC⟩ : X') ∈ Y₂ᶜ := by
        change q.base z ∈ Y₂ᶜ
        rw [hzq]
        exact hgood b
      refine ⟨⟨⟨z, hzC⟩, hzY⟩, hι₂i ?_, hzτ⟩
      exact (hq₂b _).trans hzq)
  obtain ⟨ε₂, hε₂⟩ := exists_rootHomeo (b := r₂.base) (m := m) hr₂f.1 (v := fun u ↦ Θ (j₂.base u))
    (continuous_iff_continuousAt.mpr fun u ↦ ContinuousAt.comp (g := Θ) (f := j₂.base)
      (hΘc (j₂.base u) (hY₂ne ((r₀ ≫ ω₁).base (j₂.base u)) u.2).1) j₂.base.hom.continuous.continuousAt)
    (Q := Q) (fun b ↦ monic_poly _) (fun b ↦ natDegree_poly _) hQc
    (fun b ↦ N.separable _ (ι₂.base b).2.1.2 (hY₂ne _ (hgood b)).2) (fun u ↦ by
      have h1 := hΘr (j₂.base u) (hY₂ne ((r₀ ≫ ω₁).base (j₂.base u)) u.2).1
      change (poly (a (ι₂.base (r₂.base u)).1)).IsRoot _
      rw [hr₂b]
      exact h1) (fun u u' h1 h2 ↦ by
      have h3 : (r₀ ≫ ω₁).base (j₂.base u) = (r₀ ≫ ω₁).base (j₂.base u') := by rw [← hr₂b, ← hr₂b, h1]
      exact Subtype.ext (hΘi (j₂.base u) (j₂.base u') (hY₂ne ((r₀ ≫ ω₁).base (j₂.base u)) u.2).1 h3 h2)) (fun b τ hτ ↦ by
      obtain ⟨u, hu, huτ⟩ := hΘs (ι₂.base b) (fun h ↦ hgood b (hle h)) (hY₂ne _ (hgood b)).1 τ hτ
      have huY : (r₀ ≫ ω₁).base u ∈ Y₂ᶜ := by
        rw [hu]
        exact hgood b
      refine ⟨⟨u, huY⟩, hι₂i ?_, huτ⟩
      exact (hr₂b _).trans hu)
  let Φ := ε₁.trans ε₂.symm
  have hΦ (y) : r₂.base (Φ y) = q₂.base y := by
    have h1 := hε₂ (ε₂.symm (ε₁ y))
    rw [Homeomorph.apply_symm_apply, hε₁] at h1
    exact h1.symm
  have hiso₁ : ∀ y, IsIso (q₂.stalkMap y) := ((isLocalIsomorphism_iff q₂).mp hq₂l).2
  have hiso₂ : ∀ y, IsIso (r₂.stalkMap y) := ((isLocalIsomorphism_iff r₂).mp hr₂l).2
  obtain ⟨e, he⟩ := exists_iso_of_homeomorph q₂ r₂ Φ hΦ
  have hcomp : e.hom ≫ j₂ ≫ r₀ ≫ ω₁ = jp ≫ p := by
    rw [← hr₂, ← Category.assoc, he, hq₂]
  have hj₂l : IsLocalIsomorphism (j₂ ≫ r₀ ≫ ω₁) := (isLocalIsomorphism_of_isOpenImmersion j₂).comp hl'
  exact ⟨
    { X' := X'
      p := p
      t2 := hX'T2
      isAnalytic := hX'a
      isNormal := hX'n
      isFiniteCovering := isFiniteCovering_of_part hpf hY₂c hp2 e hcomp fun _ _ h' ↦ interior_preimage_of_isLocalIsomorphism hj₂l h'
      e := e
      e_comp := hcomp }⟩

end Comparison

end SGA.SGA1.ExposeXII
