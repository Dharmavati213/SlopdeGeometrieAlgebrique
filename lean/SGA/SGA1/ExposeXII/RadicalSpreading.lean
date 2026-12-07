/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.IdealSpreading

/-!
# The theorem of Cartan and Oka on ideals of analytic subsets

Let `j₁, …, j_r` be holomorphic functions on an analytic space, near a point `x₀`. If they generate a radical ideal at `x₀`, then they generate a
radical ideal at every point near `x₀` (`exists_forall_isRadical`).

* `exists_generic`: if the ideal `J` is prime at `x₀`, then there is a function `s`, not in `J` at `x₀`, such that near `x₀`, at the points where `s`
  is not zero, either `J` is the unit ideal, or the quotient by `J` is an integrally closed domain. This comes from a local parametrization of the
  zeros of `J`.

For prime ideals the theorem follows: if `fᵏ ∈ J`, then `f ∈ J` where `s ≠ 0`, so `s^N f ∈ J` by the Nullstellensatz. And `s` is not a zero divisor
modulo `J` near `x₀`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII.IdealSpreading

open FiniteMapSheets

variable {n : ℕ} {D : LocalModelData ℂ (Fin n → ℂ)}

section Quotient

variable {O : Set (Fin n → ℂ)} (hO : IsOpen O) {r : ℕ} {g : Fin r → (Fin n → ℂ) → ℂ} (hg : ∀ i, ∀ z ∈ O, AnalyticAt ℂ (g i) z)

/-- The zeros of finitely many functions in an open part of a local model. -/
abbrev zeroModel : LocalModelData ℂ (Fin n → ℂ) := (D.restrictU O hO).addEquations g fun i z hz ↦ hg i z hz.2

lemma mem_zeroModel_iff {x : Fin n → ℂ} : x ∈ (zeroModel (D := D) hO hg).zeroSet ↔ (x ∈ D.zeroSet ∧ x ∈ O) ∧ ∀ i, g i x = 0 := by
  rw [mem_addEquations_zeroSet, mem_zeroSet_restrictU]

/-- The point of the local model under a point of the zeros. -/
def underPoint (z : (zeroModel (D := D) hO hg).zeroSet) : D.zeroSet := ⟨z.1, ((mem_zeroModel_iff hO hg).mp z.2).1.1⟩

/-- The map of local rings to the zeros. -/
def quotMap (z : (zeroModel (D := D) hO hg).zeroSet) :
    D.toLocallyRingedSpace.presheaf.stalk (underPoint hO hg z) →+* (zeroModel (D := D) hO hg).Fiber z :=
  (addEquationsFiberMap (D := D.restrictU O hO) (he := fun i z hz ↦ hg i z hz.2) z).comp
    (D.stalkIso (underPoint hO hg z) : _ →+* D.Fiber (underPoint hO hg z))

lemma surjective_quotMap (z : (zeroModel (D := D) hO hg).zeroSet) : Function.Surjective (quotMap hO hg z) :=
  (surjective_addEquationsFiberMap (D := D.restrictU O hO) (he := fun i z hz ↦ hg i z hz.2) z).comp (D.stalkIso (underPoint hO hg z)).surjective

variable {W : Opens D.toLocallyRingedSpace} {j : Fin r → D.toLocallyRingedSpace.presheaf.obj (op W)} (hOW : ∀ x : D.zeroSet, x.1 ∈ O → x ∈ W)
  (hgO : ∀ i (x : D.zeroSet) (hx : x.1 ∈ O), D.stalkIso x (D.toLocallyRingedSpace.presheaf.germ W x (hOW x hx) (j i)) =
    D.classOf x (g i) (hg i x.1 hx))

include hgO in
lemma ker_quotMap (z : (zeroModel (D := D) hO hg).zeroSet) :
    RingHom.ker (quotMap hO hg z) = idealAt j (underPoint hO hg z) (hOW _ ((mem_zeroModel_iff hO hg).mp z.2).1.2) := by
  have hzO := ((mem_zeroModel_iff hO hg).mp z.2).1.2
  ext t
  rw [RingHom.mem_ker]
  constructor
  · intro ht
    obtain ⟨b, hb⟩ := mem_span_of_addEquationsFiberMap_eq_zero (D := D.restrictU O hO) (he := fun i z hz ↦ hg i z hz.2) z ht
    let b' : Fin r → D.Fiber (underPoint hO hg z) := b
    refine mem_idealAt_iff.mpr ⟨fun l ↦ (D.stalkIso (underPoint hO hg z)).symm (b' l), (D.stalkIso (underPoint hO hg z)).injective ?_⟩
    rw [map_sum]
    refine hb.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [map_mul, hgO l (underPoint hO hg z) hzO]
    have h3 : D.stalkIso (underPoint hO hg z) ((D.stalkIso (underPoint hO hg z)).symm (b' l)) = b' l := RingEquiv.apply_symm_apply _ _
    rw [h3]
    rfl
  · intro ht
    obtain ⟨e, rfl⟩ := mem_idealAt_iff.mp ht
    rw [map_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [map_mul]
    have h1 : quotMap hO hg z (D.toLocallyRingedSpace.presheaf.germ W (underPoint hO hg z) (hOW _ hzO) (j l)) = 0 := by
      refine (congrArg (addEquationsFiberMap (D := D.restrictU O hO) (he := fun i z hz ↦ hg i z hz.2) z) (hgO l (underPoint hO hg z) hzO)).trans ?_
      exact addEquationsFiberMap_classOf_e (D := D.restrictU O hO) (he := fun i z hz ↦ hg i z hz.2) z l
    rw [h1, mul_zero]

/-- The quotient of the local ring by the ideal is the local ring of the zeros. -/
def quotEquiv (z : (zeroModel (D := D) hO hg).zeroSet) :
    D.toLocallyRingedSpace.presheaf.stalk (underPoint hO hg z) ⧸ idealAt j (underPoint hO hg z) (hOW _ ((mem_zeroModel_iff hO hg).mp z.2).1.2) ≃+*
      (zeroModel (D := D) hO hg).Fiber z :=
  (Ideal.quotEquivOfEq (ker_quotMap hO hg hOW hgO z).symm).trans (RingHom.quotientKerEquivOfSurjective (surjective_quotMap hO hg z))

end Quotient

/-- The local ring of a local model is a normal domain at a point where a map to an open subset of `ℂᵉ` is étale. -/
lemma isNormal_fiber_of_etale {e : ℕ} {D' : LocalModelData ℂ (Fin n → ℂ)} {V : Set (Fin e → ℂ)} (hV : IsOpen V) (Ψ : AnalyticMap D' (openModel V hV))
    (y : D'.zeroSet) (h : ∃ (W : Opens D'.toLocallyRingedSpace) (_ : y ∈ W),
      LocallyRingedSpace.IsOpenImmersion (D'.toLocallyRingedSpace.ofRestrict W.isOpenEmbedding ≫ Ψ.toHom)) :
    IsDomain (D'.Fiber y) ∧ IsIntegrallyClosed (D'.Fiber y) := by
  obtain ⟨W, hyW, hW⟩ := h
  let j := D'.toLocallyRingedSpace.ofRestrict W.isOpenEmbedding
  let y' : D'.toLocallyRingedSpace.restrict W.isOpenEmbedding := ⟨y, hyW⟩
  have h1 : IsIso ((j ≫ Ψ.toHom).stalkMap y') := inferInstance
  have h2 : IsIso (j.stalkMap y') := inferInstance
  let ε₁ := (asIso ((j ≫ Ψ.toHom).stalkMap y')).commRingCatIsoToRingEquiv
  let ε₂ := (asIso (j.stalkMap y')).commRingCatIsoToRingEquiv
  let ε₃ : D'.toLocallyRingedSpace.presheaf.stalk (j.base y') ≃+* D'.Fiber y := D'.stalkIso y
  obtain ⟨h3, h4⟩ := isNormalSpace_openModel (n := e) (B := V) hV ((j ≫ Ψ.toHom).base y')
  let ε := (ε₁.trans ε₂.symm).trans ε₃
  exact ⟨ε.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv ε⟩

/-- **The zeros of a prime ideal at their general points.** If the ideal `J` is prime at `x₀`, there is a function `s`, not in `J` at `x₀`, such that near
`x₀`, at the points where `s` is not zero, `J` is the unit ideal or the quotient by `J` is an integrally closed domain. -/
theorem exists_generic {W : Opens D.toLocallyRingedSpace} {x₀ : D.zeroSet} (hx₀ : x₀ ∈ W) {r : ℕ}
    (j : Fin r → D.toLocallyRingedSpace.presheaf.obj (op W)) (hJ : (idealAt j x₀ hx₀).IsPrime) :
    ∃ (W' : Opens D.toLocallyRingedSpace) (hW : W' ≤ W) (hx : x₀ ∈ W') (s : D.toLocallyRingedSpace.presheaf.obj (op W')),
      D.toLocallyRingedSpace.presheaf.germ W' x₀ hx s ∉ idealAt j x₀ hx₀ ∧
      ∀ (x : D.zeroSet) (hx : x ∈ W'), IsUnit (D.toLocallyRingedSpace.presheaf.germ W' x hx s) → idealAt j x (hW hx) = ⊤ ∨
        (IsDomain (D.toLocallyRingedSpace.presheaf.stalk x ⧸ idealAt j x (hW hx)) ∧
          IsIntegrallyClosed (D.toLocallyRingedSpace.presheaf.stalk x ⧸ idealAt j x (hW hx))) := by
  obtain ⟨O, hO, hxO, hOW, g, hg, hgO⟩ := exists_classOf_family hx₀ j
  let Z := zeroModel (D := D) hO hg
  have hgx (x : D.zeroSet) (hx : x.1 ∈ O) (i : Fin r) (hi : g i x.1 ≠ 0) : idealAt j x (hOW x hx) = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) ?_
    refine (MulEquiv.isUnit_map (D.stalkIso x).toMulEquiv).mp ?_
    change IsUnit (D.stalkIso x _)
    rw [hgO i x hx, isUnit_fiber_iff, evalFiber_classOf]
    exact hi
  have hx₀Z : x₀.1 ∈ Z.zeroSet := (mem_zeroModel_iff hO hg).mpr ⟨⟨x₀.2, hxO⟩, fun i ↦ by
    by_contra hi
    exact hJ.ne_top (hgx x₀ hxO i hi)⟩
  let z₀ : Z.zeroSet := ⟨x₀.1, hx₀Z⟩
  have hdom : IsDomain (Z.Fiber z₀) := by
    have h1 : IsDomain (D.toLocallyRingedSpace.presheaf.stalk x₀ ⧸ idealAt j x₀ hx₀) := Ideal.Quotient.isDomain _
    exact @MulEquiv.isDomain _ _ _ _ h1 (quotEquiv hO hg hOW hgO z₀).symm.toMulEquiv
  have hone : AnalyticAt ℂ (fun _ : Fin n → ℂ ↦ (1 : ℂ)) z₀ := analyticAt_const
  obtain ⟨e, O', hO', hxO', hO'sub, ρ, hρ, Ψ, δ, -, hδan, -, hint, het, -⟩ := exists_parametrization_model Z z₀ (fun _ ↦ 1) hone
    (by rw [Z.classOf_one]; exact one_ne_zero) (hO.mem_nhds hxO)
  let z₁ : (Z.restrictU O' hO').zeroSet := ⟨x₀.1, mem_zeroSet_restrictU.mpr ⟨hx₀Z, hxO'⟩⟩
  have hσ₀ : AnalyticAt ℂ (fun w ↦ δ (Ψ.toFun w)) x₀.1 := (hδan _ (Ψ.mapsTo z₁.1 z₁.2).2).comp (Ψ.analyticAt z₁.1 z₁.2)
  obtain ⟨M, hMsub, hM, hxM⟩ := mem_nhds_iff.mp hσ₀.eventually_analyticAt
  let W' : Opens (TopCat.of D.zeroSet) := ⟨Subtype.val ⁻¹' (O' ∩ M), (hO'.inter hM).preimage continuous_subtype_val⟩
  have hW'O (x : D.zeroSet) (hx : x ∈ W') : x.1 ∈ O := hO'sub hx.1
  have hσ (x : W') : AnalyticAt ℂ (fun w ↦ δ (Ψ.toFun w)) x.1.1 := hMsub x.2.2
  let s : D.presheaf.obj (op W') := D.classSectionOn (fun w ↦ δ (Ψ.toFun w)) W' fun x hx ↦ hσ ⟨x, hx⟩
  have hs (x : D.zeroSet) (hx : x ∈ W') : D.stalkIso x (D.toLocallyRingedSpace.presheaf.germ W' x hx s) = D.classOf x _ (hσ ⟨x, hx⟩) :=
    stalkIso_germ W' x hx s
  refine ⟨W', fun x hx ↦ hOW x (hW'O x hx), ⟨hxO', hxM⟩, s, fun hmem ↦ ?_, fun x hx hu ↦ ?_⟩
  · -- `s` is not in the ideal
    have h1 : quotMap hO hg z₀ (D.toLocallyRingedSpace.presheaf.germ W' x₀ ⟨hxO', hxM⟩ s) = 0 := by
      have h2 := ker_quotMap hO hg hOW hgO z₀
      have h3 : D.toLocallyRingedSpace.presheaf.germ W' x₀ ⟨hxO', hxM⟩ s ∈ RingHom.ker (quotMap hO hg z₀) := by
        rw [h2]
        exact hmem
      exact h3
    have h2 : Z.classOf z₀ (fun w ↦ δ (Ψ.toFun w)) hσ₀ = 0 :=
      (congrArg (addEquationsFiberMap (D := D.restrictU O hO) (he := fun i z hz ↦ hg i z hz.2) z₀) (hs x₀ ⟨hxO', hxM⟩)).symm.trans h1
    obtain ⟨b, hb, hb'⟩ := Z.exists_eq_sum_of_classOf_eq_zero hσ₀ h2
    have h3 : ∀ᶠ y : (Z.restrictU O' hO').zeroSet in 𝓝 z₁, δ (Ψ.toFun y.1) = 0 := by
      filter_upwards [(continuous_subtype_val.tendsto z₁).eventually hb'] with y hy
      refine hy.trans (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [(zeroSet_restrictU_subset y.2).2 i, mul_zero]
    have h4 : z₁ ∈ interior (Ψ.toHom.base ⁻¹' ballZeros ρ δ) := mem_interior_iff_mem_nhds.mpr h3
    rw [hint] at h4
    exact h4
  · by_cases hzero : ∀ i, g i x.1 = 0
    · right
      let z : Z.zeroSet := ⟨x.1, (mem_zeroModel_iff hO hg).mpr ⟨⟨x.2, hW'O x hx⟩, hzero⟩⟩
      let z' : (Z.restrictU O' hO').zeroSet := ⟨x.1, mem_zeroSet_restrictU.mpr ⟨z.2, hx.1⟩⟩
      have hne : Ψ.toHom.base z' ∉ ballZeros ρ δ := by
        intro h0
        have h1 : δ (Ψ.toFun x.1) = 0 := h0
        have h2 : IsUnit (D.stalkIso x (D.toLocallyRingedSpace.presheaf.germ W' x hx s)) := hu.map (D.stalkIso x)
        rw [hs x hx, isUnit_fiber_iff, evalFiber_classOf] at h2
        exact h2 h1
      obtain ⟨h1, h2⟩ := isNormal_fiber_of_etale Metric.isOpen_ball Ψ z' (het z' hne)
      have h3 : IsDomain (Z.Fiber z) := h1
      have h4 : IsIntegrallyClosed (Z.Fiber z) := h2
      let ε := quotEquiv hO hg hOW hgO z
      exact ⟨ε.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv ε.symm⟩
    · obtain ⟨i, hi⟩ := not_forall.mp hzero
      exact Or.inl (hgx x (hW'O x hx) i hi)

/-- If a generated ideal is the unit ideal in a local ring, then some generator is a unit. -/
lemma exists_isUnit_of_one_mem {X : LocallyRingedSpace.{0}} {W : Opens X} {ι : Type} [Fintype ι] {a : ι → X.presheaf.obj (op W)} {x : X}
    {hx : x ∈ W} (h : (1 : X.presheaf.stalk x) ∈ idealAt a x hx) : ∃ m, IsUnit (X.presheaf.germ W x hx (a m)) := by
  by_contra! hcon
  have h1 : idealAt a x hx ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr (hcon m)
  exact (IsLocalRing.mem_maximalIdeal _).mp (h1 h) isUnit_one

/-- A membership in a generated ideal holds at all points near the given one. -/
lemma exists_forall_mem_idealAt {X : LocallyRingedSpace.{0}} {W : Opens X} {x₀ : X} (hx₀ : x₀ ∈ W) {ι : Type} [Fintype ι]
    (f : X.presheaf.obj (op W)) (j : ι → X.presheaf.obj (op W)) (h : X.presheaf.germ W x₀ hx₀ f ∈ idealAt j x₀ hx₀) :
    ∃ (W' : Opens X) (hW : W' ≤ W) (_ : x₀ ∈ W'), ∀ (x : X) (hx : x ∈ W'), X.presheaf.germ W x (hW hx) f ∈ idealAt j x (hW hx) := by
  obtain ⟨e, he⟩ := mem_idealAt_iff.mp h
  obtain ⟨W₁, hW₁, hx₁, E, hE⟩ := exists_sections hx₀ e
  let R (t : X.presheaf.obj (op W)) : X.presheaf.obj (op W₁) := X.presheaf.map (homOfLE hW₁).op t
  have hR (t) {x : X} (hx : x ∈ W₁) : X.presheaf.germ W₁ x hx (R t) = X.presheaf.germ W x (hW₁ hx) t :=
    X.presheaf.germ_res_apply (homOfLE hW₁) x hx t
  obtain ⟨W₂, hW₂, hx₂, h₂⟩ := exists_forall_germ_eq hx₁ (R f) (∑ l, E l * R (j l)) (by
    rw [map_sum]
    simp only [map_mul, hR, hE]
    exact he)
  refine ⟨W₂, hW₂.trans hW₁, hx₂, fun x hx ↦ mem_idealAt_iff.mpr ⟨fun l ↦ X.presheaf.germ W₁ x (hW₂ hx) (E l), ?_⟩⟩
  have h3 := h₂ x hx
  rw [map_sum] at h3
  simp only [map_mul, hR] at h3
  exact h3

/-- A prime ideal stays radical at the points near the given one. -/
theorem exists_forall_isRadical_of_isPrime {W : Opens D.toLocallyRingedSpace} {x₀ : D.zeroSet} (hx₀ : x₀ ∈ W) {r : ℕ}
    (j : Fin r → D.toLocallyRingedSpace.presheaf.obj (op W)) (hJ : (idealAt j x₀ hx₀).IsPrime) :
    ∃ (W' : Opens D.toLocallyRingedSpace) (hW : W' ≤ W) (_ : x₀ ∈ W'), ∀ (x : D.zeroSet) (hx : x ∈ W'), (idealAt j x (hW hx)).IsRadical := by
  have hX : D.toLocallyRingedSpace.HasLocallyFiniteRelations := D.hasLocallyFiniteRelations
  obtain ⟨W₁, hW₁, hx₁, s, hs, hgen⟩ := exists_generic hx₀ j hJ
  let R (t : D.toLocallyRingedSpace.presheaf.obj (op W)) : D.toLocallyRingedSpace.presheaf.obj (op W₁) :=
    D.toLocallyRingedSpace.presheaf.map (homOfLE hW₁).op t
  have hR (t) {x : D.toLocallyRingedSpace} (hx : x ∈ W₁) : D.toLocallyRingedSpace.presheaf.germ W₁ x hx (R t) =
      D.toLocallyRingedSpace.presheaf.germ W x (hW₁ hx) t := D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hW₁) x hx t
  have hid (x : D.toLocallyRingedSpace) (hx : x ∈ W₁) : idealAt (fun l ↦ R (j l)) x hx = idealAt j x (hW₁ hx) := by
    rw [idealAt, idealAt]
    simp only [hR]
  -- `s` is not a zero divisor modulo the ideal
  obtain ⟨W₂, hW₂, hx₂, hnzd⟩ := transfer hX hx₁ (ι := Option (Fin r)) (κ := Unit) (ν := Fin r) (fun o _ ↦ o.elim s fun l ↦ R (j l))
    (fun o ↦ o.elim 1 fun _ ↦ 0) (fun l ↦ R (j l)) (fun c hc ↦ by
      have h1 := hc ()
      rw [Fintype.sum_option] at h1
      have h2 : c none * D.toLocallyRingedSpace.presheaf.germ W₁ x₀ hx₁ s ∈ idealAt j x₀ hx₀ := by
        refine mem_idealAt_iff.mpr ⟨fun l ↦ -c (some l), ?_⟩
        have h3 := eq_neg_of_add_eq_zero_left h1
        rw [← Finset.sum_neg_distrib] at h3
        refine h3.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
        rw [neg_mul]
        exact congrArg (fun z ↦ -(c (some l) * z)) (hR (j l) hx₁)
      have h3 := (hJ.mem_or_mem h2).resolve_right hs
      rw [← hid x₀ hx₁] at h3
      obtain ⟨e, he⟩ := mem_idealAt_iff.mp h3
      refine ⟨e, ?_⟩
      rw [Fintype.sum_option, ← he]
      simp [Option.elim])
  refine ⟨W₂, hW₂.trans hW₁, hx₂, fun x hx f hf ↦ ?_⟩
  obtain ⟨k, hk⟩ := hf
  -- spread `f` and the equation to a neighbourhood of `x`
  obtain ⟨V₀, hV₀, hxV₀, F, hF⟩ := exists_sections (X := D.toLocallyRingedSpace) (W := W₂) (x₀ := x) hx (ι := Unit) fun _ ↦ f
  let R₀ (t : D.toLocallyRingedSpace.presheaf.obj (op W)) : D.toLocallyRingedSpace.presheaf.obj (op V₀) :=
    D.toLocallyRingedSpace.presheaf.map (homOfLE (hV₀.trans (hW₂.trans hW₁))).op t
  have hR₀ (t) {y : D.toLocallyRingedSpace} (hy : y ∈ V₀) : D.toLocallyRingedSpace.presheaf.germ V₀ y hy (R₀ t) =
      D.toLocallyRingedSpace.presheaf.germ W y (hW₁ (hW₂ (hV₀ hy))) t :=
    D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE (hV₀.trans (hW₂.trans hW₁))) y hy t
  have hid₀ (y : D.toLocallyRingedSpace) (hy : y ∈ V₀) : idealAt (fun l ↦ R₀ (j l)) y hy = idealAt j y (hW₁ (hW₂ (hV₀ hy))) := by
    rw [idealAt, idealAt]
    simp only [hR₀]
  obtain ⟨V₁, hV₁, hxV₁, hpow⟩ := exists_forall_mem_idealAt (X := D.toLocallyRingedSpace) hxV₀ (F () ^ k) (fun l ↦ R₀ (j l)) (by
    rw [hid₀, map_pow, hF]
    exact hk)
  obtain ⟨V₂, hV₂, hxV₂, μ, _, a, ha⟩ := exists_colon hX hxV₁ (ι := Fin r)
    (D.toLocallyRingedSpace.presheaf.map (homOfLE hV₁).op (F ())) fun l ↦ D.toLocallyRingedSpace.presheaf.map (homOfLE hV₁).op (R₀ (j l))
  have hFr {y : D.toLocallyRingedSpace} (hy : y ∈ V₂) : D.toLocallyRingedSpace.presheaf.germ V₁ y (hV₂ hy)
      (D.toLocallyRingedSpace.presheaf.map (homOfLE hV₁).op (F ())) = D.toLocallyRingedSpace.presheaf.germ V₀ y (hV₁ (hV₂ hy)) (F ()) :=
    D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV₁) y (hV₂ hy) (F ())
  have hidr {y : D.toLocallyRingedSpace} (hy : y ∈ V₂) :
      idealAt (fun l ↦ D.toLocallyRingedSpace.presheaf.map (homOfLE hV₁).op (R₀ (j l))) y (hV₂ hy) =
        idealAt j y (hW₁ (hW₂ (hV₀ (hV₁ (hV₂ hy))))) := by
    rw [← hid₀ y (hV₁ (hV₂ hy)), idealAt, idealAt]
    congr 2
    funext l
    exact D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV₁) y (hV₂ hy) (R₀ (j l))
  -- the Nullstellensatz
  have hV₂₁ : V₂ ≤ W₁ := hV₂.trans (hV₁.trans (hV₀.trans hW₂))
  obtain ⟨N, hN⟩ := exists_pow_mem_span (D := D) hxV₂ a (D.toLocallyRingedSpace.presheaf.map (homOfLE hV₂₁).op s) (fun y hy hu ↦ by
    have hu' : IsUnit (D.toLocallyRingedSpace.presheaf.germ W₁ y (hV₂₁ hy) s) := by
      rwa [D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV₂₁) y hy s] at hu
    refine exists_isUnit_of_one_mem ((ha y hy 1).mp ?_)
    rw [one_mul, hFr hy, hidr hy]
    have h1 : D.toLocallyRingedSpace.presheaf.germ V₀ y (hV₁ (hV₂ hy)) (F ()) ^ k ∈ idealAt j y (hW₁ (hW₂ (hV₀ (hV₁ (hV₂ hy))))) := by
      have h2 := hpow y (hV₂ hy)
      rwa [hid₀, map_pow] at h2
    rcases hgen y (hV₂₁ hy) hu' with h | ⟨h, -⟩
    · rw [h]
      trivial
    · have hp : (idealAt j y (hW₁ (hV₂₁ hy))).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp h
      exact hp.mem_of_pow_mem k h1)
  rw [D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV₂₁) x hxV₂ s] at hN
  have h1 := (ha x hxV₂ _).mpr hN
  rw [hFr hxV₂, hF, hidr hxV₂] at h1
  -- cancel the power of `s`
  have hcancel (N : ℕ) : D.toLocallyRingedSpace.presheaf.germ W₁ x (hV₂₁ hxV₂) s ^ N * f ∈ idealAt j x (hW₁ (hW₂ hx)) →
      f ∈ idealAt j x (hW₁ (hW₂ hx)) := by
    induction N with
    | zero => intro h; rwa [pow_zero, one_mul] at h
    | succ N ih =>
      intro h
      refine ih ?_
      rw [pow_succ, mul_right_comm, ← hid x (hW₂ hx)] at h
      obtain ⟨e, he⟩ := mem_idealAt_iff.mp h
      obtain ⟨e', he'⟩ := hnzd x hx (fun o ↦ o.elim (D.toLocallyRingedSpace.presheaf.germ W₁ x (hV₂₁ hxV₂) s ^ N * f) fun l ↦ -e l) (fun _ ↦ by
        rw [Fintype.sum_option]
        simp only [Option.elim]
        rw [he]
        simp [Finset.sum_neg_distrib])
      rw [← hid x (hW₂ hx)]
      refine mem_idealAt_iff.mpr ⟨e', ?_⟩
      rw [← he', Fintype.sum_option]
      simp [Option.elim]
  exact hcancel N h1

/-- The local rings of a local model are noetherian. -/
lemma isNoetherianRing_stalk_localModel (x : D.zeroSet) : IsNoetherianRing (D.toLocallyRingedSpace.presheaf.stalk x) := by
  have h1 : IsNoetherianRing (D.Fiber x) := inferInstance
  exact isNoetherianRing_of_ringEquiv (D.Fiber x) (D.stalkIso x).symm

/-- **The theorem of Cartan and Oka**: if finitely many functions generate a radical ideal at `x₀`, then they do so at all points near `x₀`. -/
theorem exists_forall_isRadical {W : Opens D.toLocallyRingedSpace} {x₀ : D.zeroSet} (hx₀ : x₀ ∈ W) {r : ℕ}
    (j : Fin r → D.toLocallyRingedSpace.presheaf.obj (op W)) (hJ : (idealAt j x₀ hx₀).IsRadical) :
    ∃ (W' : Opens D.toLocallyRingedSpace) (hW : W' ≤ W) (_ : x₀ ∈ W'), ∀ (x : D.zeroSet) (hx : x ∈ W'), (idealAt j x (hW hx)).IsRadical := by
  classical
  have hX : D.toLocallyRingedSpace.HasLocallyFiniteRelations := D.hasLocallyFiniteRelations
  have hnoeth : IsNoetherianRing (D.toLocallyRingedSpace.presheaf.stalk x₀) := isNoetherianRing_stalk_localModel x₀
  let J := idealAt j x₀ hx₀
  let Pr := {p : Ideal (D.toLocallyRingedSpace.presheaf.stalk x₀) // p ∈ J.minimalPrimes}
  have hfin : Finite Pr := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).to_subtype
  have : Fintype Pr := Fintype.ofFinite Pr
  choose m g hg using fun p : Pr ↦ Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian p.1)
  obtain ⟨W₁, hW₁, hx₁, Q, hQ⟩ := exists_sections (X := D.toLocallyRingedSpace) hx₀ (ι := Σ p : Pr, Fin (m p)) fun q ↦ g q.1 q.2
  let R (t : D.toLocallyRingedSpace.presheaf.obj (op W)) : D.toLocallyRingedSpace.presheaf.obj (op W₁) :=
    D.toLocallyRingedSpace.presheaf.map (homOfLE hW₁).op t
  have hR (t) {x : D.toLocallyRingedSpace} (hx : x ∈ W₁) : D.toLocallyRingedSpace.presheaf.germ W₁ x hx (R t) =
      D.toLocallyRingedSpace.presheaf.germ W x (hW₁ hx) t := D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hW₁) x hx t
  have hid (x : D.toLocallyRingedSpace) (hx : x ∈ W₁) : idealAt (fun l ↦ R (j l)) x hx = idealAt j x (hW₁ hx) := by
    rw [idealAt, idealAt]
    simp only [hR]
  have hQp (p : Pr) : idealAt (fun l : Fin (m p) ↦ Q ⟨p, l⟩) x₀ hx₁ = p.1 := by
    rw [idealAt, ← hg p]
    simp only [hQ]
  -- each prime ideal stays radical
  choose V hV hxV hrad using fun p : Pr ↦ exists_forall_isRadical_of_isPrime (D := D) hx₁ (fun l : Fin (m p) ↦ Q ⟨p, l⟩) (by
    rw [hQp]
    exact p.2.1.1)
  -- the ideal is contained in each of them
  choose V' hV' hxV' hle using fun q : Pr × Fin r ↦ exists_forall_mem_idealAt (X := D.toLocallyRingedSpace) hx₁ (R (j q.2))
    (fun l : Fin (m q.1) ↦ Q ⟨q.1, l⟩) (by
      rw [hQp, hR]
      exact q.1.2.1.2 (Ideal.subset_span ⟨q.2, rfl⟩))
  -- the intersection of the prime ideals is contained in the ideal
  obtain ⟨V'', hV'', hxV'', hint⟩ := transfer hX hx₁ (ι := Option (Σ p : Pr, Fin (m p))) (κ := Pr) (ν := Fin r)
    (fun o p ↦ o.elim 1 fun q ↦ if q.1 = p then Q q else 0) (fun o ↦ o.elim 1 fun _ ↦ 0) (fun l ↦ R (j l)) (fun c hc ↦ by
      have h1 (p : Pr) : c none ∈ p.1 := by
        have h2 := hc p
        rw [Fintype.sum_option] at h2
        simp only [Option.elim, map_one, mul_one] at h2
        rw [eq_neg_of_add_eq_zero_left h2]
        refine neg_mem (Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_left _ _ ?_)
        split_ifs with hq
        · rw [hQ, ← hq, ← hg q.1]
          exact Submodule.subset_span ⟨q.2, rfl⟩
        · rw [map_zero]
          exact zero_mem _
      have h2 : c none ∈ J := by
        have h4 : J.radical = J := hJ.radical
        rw [← h4, ← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
        exact fun p hp ↦ h1 ⟨p, hp⟩
      have h3 : c none ∈ idealAt (fun l ↦ R (j l)) x₀ hx₁ := by
        rw [hid x₀ hx₁]
        exact h2
      obtain ⟨e, he⟩ := mem_idealAt_iff.mp h3
      refine ⟨e, ?_⟩
      rw [Fintype.sum_option, ← he]
      simp [Option.elim])
  let W' : Opens D.toLocallyRingedSpace := V'' ⊓ ((⨅ p, V p) ⊓ ⨅ q, V' q)
  have hW'₁ : W' ≤ W₁ := inf_le_left.trans hV''
  refine ⟨W', hW'₁.trans hW₁, ⟨hxV'', mem_iInf_opens hxV, mem_iInf_opens hxV'⟩, fun x hx f hf ↦ ?_⟩
  obtain ⟨k, hk⟩ := hf
  have hfp (p : Pr) : f ∈ idealAt (fun l : Fin (m p) ↦ Q ⟨p, l⟩) x (hW'₁ hx) := by
    refine hrad p x ((iInf_le V p) hx.2.1) ⟨k, ?_⟩
    refine (Ideal.span_le.mpr ?_ : idealAt j x (hW₁ (hW'₁ hx)) ≤ _) hk
    rintro _ ⟨l, rfl⟩
    have h1 := hle (p, l) x ((iInf_le V' (p, l)) hx.2.2)
    rwa [hR] at h1
  choose e he using fun p ↦ mem_idealAt_iff.mp (hfp p)
  obtain ⟨e', he'⟩ := hint x hx.1 (fun o ↦ o.elim f fun q ↦ -e q.1 q.2) (fun p ↦ by
    rw [Fintype.sum_option, Fintype.sum_sigma]
    simp only [Option.elim, map_one, mul_one]
    rw [Finset.sum_eq_single p]
    · rw [he p]
      simp [Finset.sum_neg_distrib]
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ite_eq_right hp', map_zero, mul_zero]
    · simp)
  have h1 : f ∈ idealAt (fun l ↦ R (j l)) x (hW'₁ hx) := by
    refine mem_idealAt_iff.mpr ⟨e', ?_⟩
    rw [← he', Fintype.sum_option]
    simp [Option.elim]
  rwa [hid] at h1

end SGA.SGA1.ExposeXII.IdealSpreading
