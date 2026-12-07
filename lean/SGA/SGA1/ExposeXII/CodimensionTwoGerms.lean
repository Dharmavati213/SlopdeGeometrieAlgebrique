/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.BranchLocusCodimTwo

/-!
# Closed analytic subsets of codimension at least two

* `vanishingIdeal Y x`: the germs at `x` of functions that vanish on `Y` near `x`.
* `HasCodimAtLeastTwo Y`: the ideal `vanishingIdeal Y y` has height at least two, for all `y ∈ Y`. The height of this ideal is the codimension of `Y` at `y`.
* `exists_two_functions`: in an integral extension `A → Bᵢ` of a noetherian domain (finitely many `i`), let `Iᵢ ⊆ Bᵢ` be ideals of height at least two.
  Then there are `f ≠ 0` and `g` in `A`, with images in all `Iᵢ`, such that no minimal prime over `f` contains `g`.
* `exists_projection_equation`: for two such germs `f` and `g` of holomorphic functions, the projection of the set `f = g = 0` to the `z`-space lies in a
  hypersurface, for all coordinates `(z, w)` in which `f` is not identically zero on the vertical line.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData Polynomial
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

section Algebra

/-- An element of a finite algebra that lies in no minimal prime divides an element `≠ 0` of the base. -/
lemma exists_dvd_of_notMem_minimalPrimes {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] (φ : A →+* B) (hφ : φ.IsIntegral) {γ : B}
    (hγ : ∀ P ∈ minimalPrimes B, γ ∉ P) : ∃ τ : A, τ ≠ 0 ∧ ∃ b : B, φ τ = γ * b := by
  obtain ⟨p, hp, hp0⟩ := hφ γ
  obtain ⟨k, q, hq, hpq⟩ : ∃ (k : ℕ) (q : A[X]), q.coeff 0 ≠ 0 ∧ p = Polynomial.X ^ k * q := by
    obtain ⟨q, hq, hq'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
    rw [C_0, sub_zero] at hq hq'
    exact ⟨_, q, fun h ↦ hq' (Polynomial.X_dvd_iff.mpr h), hq⟩
  have hqγ : ∀ P ∈ minimalPrimes B, q.eval₂ φ γ ∈ P := by
    intro P hP
    have hPp : P.IsPrime := hP.1.1
    have h1 : γ ^ k * q.eval₂ φ γ = 0 := by
      rw [hpq, eval₂_mul, eval₂_pow, eval₂_X] at hp0
      exact hp0
    have h2 : γ ^ k * q.eval₂ φ γ ∈ P := by
      rw [h1]
      exact P.zero_mem
    exact (hPp.mem_or_mem h2).resolve_left fun h ↦ hγ P hP (hPp.mem_of_pow_mem k h)
  have hnil : q.eval₂ φ γ ∈ nilradical B := by
    rw [nilradical, ← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
    exact hqγ
  obtain ⟨N, hN⟩ := hnil
  refine ⟨q.coeff 0 ^ N, pow_ne_zero N hq, ?_⟩
  have h3 : q.eval₂ φ γ = γ * q.divX.eval₂ φ γ + φ (q.coeff 0) := by
    conv_lhs => rw [← divX_mul_X_add q, eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
    ring
  have h4 : φ (q.coeff 0) ^ N ∈ Ideal.span {γ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    have h5 : Ideal.Quotient.mk (Ideal.span {γ}) (φ (q.coeff 0)) = Ideal.Quotient.mk (Ideal.span {γ}) (q.eval₂ φ γ) := by
      rw [Ideal.Quotient.eq, h3]
      have h6 : φ (q.coeff 0) - (γ * q.divX.eval₂ φ γ + φ (q.coeff 0)) = γ * -(q.divX.eval₂ φ γ) := by ring
      rw [h6]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self γ)
    rw [h5, ← map_pow, hN, map_zero]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h4
  exact ⟨b, by rw [map_pow, hb]⟩

/-- Heights do not become smaller under contraction along an integral map. -/
lemma two_le_height_comap {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : φ.IsIntegral) (Q : Ideal B) [hQ : Q.IsPrime]
    (h : 2 ≤ Q.height) : 2 ≤ (Q.comap φ).height := by
  let _ : Algebra A B := φ.toAlgebra
  have hint : Algebra.IsIntegral A B := ⟨hφ⟩
  let f : PrimeSpectrum B → PrimeSpectrum A := PrimeSpectrum.comap φ
  have hf : StrictMono f := fun P P' hP ↦ by
    have h1 : P.asIdeal < P'.asIdeal := hP
    exact Ideal.IsIntegral.comap_lt_comap (R := A) h1
  have h1 := Order.height_le_height_apply_of_strictMono f hf ⟨Q, hQ⟩
  rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h1
  exact h.trans h1

/-- Two functions without common factor, in ideals of height at least two. -/
theorem exists_two_functions {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] {ι : Type*} [Finite ι] {B : ι → Type*}
    [∀ i, CommRing (B i)] (φ : ∀ i, A →+* B i) (hφ : ∀ i, (φ i).IsIntegral) (I : ∀ i, Ideal (B i)) (hI : ∀ i, 2 ≤ (I i).height) :
    ∃ f g : A, f ≠ 0 ∧ (∀ i, φ i f ∈ I i) ∧ (∀ i, φ i g ∈ I i) ∧ ∀ P ∈ (Ideal.span {f}).minimalPrimes, g ∉ P := by
  classical
  have := Fintype.ofFinite ι
  let J : Ideal A := ⨅ i, (I i).comap (φ i)
  have hJ : ∀ P : Ideal A, P.IsPrime → J ≤ P → 2 ≤ P.height := by
    intro P hP hJP
    have h1 : Finset.univ.inf (fun i ↦ (I i).comap (φ i)) ≤ P := by
      rw [Finset.inf_univ_eq_iInf]
      exact hJP
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.inf_le' hP).mp h1
    let _ : Algebra A (B i) := (φ i).toAlgebra
    have hint : Algebra.IsIntegral A (B i) := ⟨hφ i⟩
    obtain ⟨Q, hIQ, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (I i) hi
    have h2 := two_le_height_comap (φ i) (hφ i) Q ((hI i).trans (Ideal.height_mono hIQ))
    rwa [show Q.comap (φ i) = P from hQP] at h2
  have hJne : J ≠ ⊥ := by
    intro h
    have h1 := hJ ⊥ Ideal.isPrime_bot h.le
    have h2 : (⊥ : Ideal A).height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes ⊥ ⊥ ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩
    exact absurd (h1.trans h2) (by norm_num)
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJne
  have hfin : (Ideal.span {f}).minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A _
  obtain ⟨g, hg, hgP⟩ : ∃ g ∈ J, ∀ P ∈ (Ideal.span {f}).minimalPrimes, g ∉ P := by
    by_contra! hcon
    have h1 : (J : Set A) ⊆ ⋃ P ∈ (Ideal.span {f}).minimalPrimes, (P : Set A) := fun g hg ↦ by
      obtain ⟨P, hP, hgP⟩ := hcon g hg
      exact Set.mem_biUnion hP hgP
    obtain ⟨P, hP, hJP⟩ := (Ideal.subset_union_prime_finite hfin (f := id) 0 0 fun P hP _ _ ↦ hP.1.1).mp h1
    have h2 := hJ P hP.1.1 hJP
    have h3 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {f}) P hP
    exact absurd (h2.trans h3) (by norm_num)
  have hmem {a : A} (ha : a ∈ J) (i : ι) : φ i a ∈ I i := (Submodule.mem_iInf _).mp ha i
  exact ⟨f, g, hf0, hmem hf, hmem hg, hgP⟩

end Algebra

section Vanishing

/-- The germs at `x` of functions that vanish on `Y` near `x`. -/
def vanishingIdeal {X : LocallyRingedSpace.{0}} (Y : Set X) (x : X) : Ideal (X.presheaf.stalk x) where
  carrier := {t | ∃ (U : Opens X) (hx : x ∈ U) (s : X.presheaf.obj (op U)), X.presheaf.germ U x hx s = t ∧
    ∀ (y : X) (hy : y ∈ U), y ∈ Y → ¬ IsUnit (X.presheaf.germ U y hy s)}
  zero_mem' := ⟨⊤, trivial, 0, map_zero _, fun y hy _ ↦ by
    rw [map_zero]
    exact not_isUnit_zero⟩
  add_mem' := by
    rintro _ _ ⟨U, hx, s, rfl, hs⟩ ⟨U', hx', s', rfl, hs'⟩
    have hadd (y : X) (hy : y ∈ U ⊓ U') : X.presheaf.germ (U ⊓ U') y hy (X.presheaf.map (homOfLE inf_le_left).op s +
        X.presheaf.map (homOfLE inf_le_right).op s') = X.presheaf.germ U y hy.1 s + X.presheaf.germ U' y hy.2 s' := by
      rw [map_add]
      exact congrArg₂ (· + ·) (X.presheaf.germ_res_apply (homOfLE inf_le_left) y hy s) (X.presheaf.germ_res_apply (homOfLE inf_le_right) y hy s')
    refine ⟨U ⊓ U', ⟨hx, hx'⟩, X.presheaf.map (homOfLE inf_le_left).op s + X.presheaf.map (homOfLE inf_le_right).op s', hadd x ⟨hx, hx'⟩,
      fun y hy hyY ↦ ?_⟩
    rw [hadd y hy]
    exact IsLocalRing.nonunits_add (hs y hy.1 hyY) (hs' y hy.2 hyY)
  smul_mem' := by
    rintro c _ ⟨U, hx, s, rfl, hs⟩
    obtain ⟨U', hx', c', rfl⟩ := X.presheaf.exists_germ_eq c
    have hmul (y : X) (hy : y ∈ U' ⊓ U) : X.presheaf.germ (U' ⊓ U) y hy (X.presheaf.map (homOfLE inf_le_left).op c' *
        X.presheaf.map (homOfLE inf_le_right).op s) = X.presheaf.germ U' y hy.1 c' * X.presheaf.germ U y hy.2 s := by
      rw [map_mul]
      exact congrArg₂ (· * ·) (X.presheaf.germ_res_apply (homOfLE inf_le_left) y hy c') (X.presheaf.germ_res_apply (homOfLE inf_le_right) y hy s)
    refine ⟨U' ⊓ U, ⟨hx', hx⟩, X.presheaf.map (homOfLE inf_le_left).op c' * X.presheaf.map (homOfLE inf_le_right).op s, hmul x ⟨hx', hx⟩,
      fun y hy hyY h ↦ ?_⟩
    rw [hmul y hy] at h
    exact hs y hy.2 hyY (isUnit_of_mul_isUnit_right h)

/-- A closed subset has codimension at least two if the ideals of functions that vanish on it have height at least two, at all its points. -/
def HasCodimAtLeastTwo {X : LocallyRingedSpace.{0}} (Y : Set X) : Prop := ∀ y ∈ Y, 2 ≤ (vanishingIdeal Y y).height

lemma vanishingIdeal_eq_top {X : LocallyRingedSpace.{0}} {Y : Set X} (hY : IsClosed Y) {x : X} (hx : x ∉ Y) : vanishingIdeal Y x = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact ⟨⟨Yᶜ, hY.isOpen_compl⟩, hx, 1, map_one _, fun y hy hyY ↦ (hy hyY).elim⟩

lemma HasCodimAtLeastTwo.two_le {X : LocallyRingedSpace.{0}} {Y : Set X} (h : HasCodimAtLeastTwo Y) (hY : IsClosed Y) (x : X) :
    2 ≤ (vanishingIdeal Y x).height := by
  by_cases hx : x ∈ Y
  · exact h x hx
  · rw [vanishingIdeal_eq_top hY hx, Ideal.height_top]
    exact le_top

/-- Codimension at least two is a local condition. -/
lemma HasCodimAtLeastTwo.preimage {X X₀ : LocallyRingedSpace.{0}} {Y : Set X} (h : HasCodimAtLeastTwo Y) (ω : X₀ ⟶ X)
    [LocallyRingedSpace.IsOpenImmersion ω] : HasCodimAtLeastTwo (X := X₀) (ω.base ⁻¹' Y) := by
  intro x hx
  have hiso : IsIso (ω.stalkMap x) := inferInstance
  let e : X.presheaf.stalk (ω.base x) ≃+* X₀.presheaf.stalk x := (CategoryTheory.asIso (ω.stalkMap x)).commRingCatIsoToRingEquiv
  have h1 : vanishingIdeal Y (ω.base x) ≤ (vanishingIdeal (X := X₀) (ω.base ⁻¹' Y) x).comap (e : _ →+* _) := by
    rintro _ ⟨U, hxU, s, rfl, hs⟩
    refine ⟨(Opens.map ω.base).obj U, hxU, ω.c.app (op U) s, ?_, fun y hy hyY hu ↦ ?_⟩
    · exact (LocallyRingedSpace.stalkMap_germ_apply ω U x hxU s).symm
    · rw [← LocallyRingedSpace.stalkMap_germ_apply ω U y hy s] at hu
      have h2 : IsLocalHom (ω.stalkMap y).hom := inferInstance
      exact hs (ω.base y) hy hyY (isUnit_of_map_unit (ω.stalkMap y).hom _ hu)
  have h2 := Ideal.height_mono h1
  have h3 := e.height_comap (vanishingIdeal (X := X₀) (ω.base ⁻¹' Y) x)
  rw [← h3]
  exact (h (ω.base x) hx).trans h2

end Vanishing

section Projection

open IsolatedPoint GermLift HypersurfaceCoordinates

variable {d e : ℕ}

/-- **The projection of a set of codimension two**: let `f` and `g` be holomorphic near `v₀`, such that no minimal prime over the germ of `f` contains the
germ of `g`. In coordinates `(z, w)` such that `f` is not identically zero on the vertical line, the projection of `f = g = 0` lies in a hypersurface. -/
theorem exists_projection_equation {v₀ : Fin d → ℂ} {f g : (Fin d → ℂ) → ℂ} (hf : AnalyticAt ℂ f v₀) (hg : AnalyticAt ℂ g v₀)
    (hfg : ∀ P ∈ (Ideal.span {germOf f hf}).minimalPrimes, germOf g hg ∉ P) (A : (Fin d → ℂ) ≃L[ℂ] (Fin e → ℂ) × ℂ)
    (hline : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f (v₀ + A.symm (0, s)) ≠ 0) :
    ∃ τ : (Fin e → ℂ) → ℂ, AnalyticAt ℂ τ 0 ∧ (∃ᶠ z in 𝓝 0, τ z ≠ 0) ∧ ∀ᶠ x in 𝓝 v₀, f x = 0 ∧ g x = 0 → τ (chg v₀ A x).1 = 0 := by
  by_cases h0 : f v₀ = 0
  swap
  · refine ⟨fun _ ↦ 1, analyticAt_const, (Eventually.of_forall fun _ ↦ one_ne_zero).frequently, ?_⟩
    filter_upwards [hf.continuousAt.eventually_ne h0] with x hx h
    exact (hx h.1).elim
  obtain ⟨V, hVs, hV, hv₀⟩ := mem_nhds_iff.mp hf.eventually_analyticAt
  have hfV : ∀ v ∈ V, AnalyticAt ℂ f v := fun v hv ↦ hVs hv
  obtain ⟨η₀, hη₀, hη₀f⟩ := Metric.mem_nhdsWithin_iff.mp hline
  let D := zeroLocus hV hfV
  let a : D.zeroSet := ⟨v₀, hv₀, fun _ ↦ h0⟩
  let Φ : (Fin d → ℂ) → Fin e → ℂ := fun v ↦ (chg v₀ A v).1
  let G : (Fin d → ℂ) → ℂ := fun v ↦ (chg v₀ A v).2
  have hΦ : AnalyticAt ℂ Φ a := analyticAt_fst.comp (analyticAt_chg v₀ A v₀)
  have hΦ0 : Φ a = 0 := congrArg Prod.fst (chg_self v₀ A)
  have hG0 : G a = 0 := congrArg Prod.snd (chg_self v₀ A)
  have hiso : ∀ᶠ y in 𝓝 a, Φ (y : D.zeroSet).1 = 0 → y = a := by
    have hGc : Tendsto (fun y : D.zeroSet ↦ G y.1) (𝓝 a) (𝓝 0) := by
      have h1 : Continuous G := continuous_snd.comp (chg v₀ A).continuous
      have h2 := (h1.tendsto v₀).comp (continuous_subtype_val.tendsto a)
      rwa [show G v₀ = 0 from hG0] at h2
    filter_upwards [hGc.eventually (Metric.ball_mem_nhds 0 hη₀)] with y hy hy0
    have h2 : A (y.1 - v₀) = (0, G y.1) := Prod.ext hy0 rfl
    have h3 : y.1 = v₀ + A.symm (0, G y.1) := by
      rw [← h2, A.symm_apply_apply]
      abel
    have h5 : G y.1 = 0 := by
      by_contra hne0
      refine hη₀f ⟨hy, hne0⟩ ?_
      rw [← h3]
      exact y.2.2 (0 : Fin 1)
    refine Subtype.ext ?_
    rw [h3, h5]
    change v₀ + A.symm 0 = v₀
    rw [map_zero, add_zero]
  have hfin : (germMap D a hΦ).Finite := IsolatedPoint.finite hΦ hΦ0 hiso
  -- the germ of `g` lies in no minimal prime of the quotient
  have hideal : D.ideal a (D.mem_U a) = Ideal.span {germOf f hf} := by
    change Ideal.span (Set.range fun i : Fin 1 ↦ germOf f _) = _
    congr 1
    ext t
    constructor
    · rintro ⟨i, rfl⟩
      rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  have hγ : ∀ P ∈ minimalPrimes (D.Fiber a), D.classOf a g hg ∉ P := by
    intro P hP hgP
    refine hfg (P.comap (Ideal.Quotient.mk (D.ideal a (D.mem_U a)))) ?_ hgP
    rw [← hideal, Ideal.minimalPrimes_eq_comap]
    exact ⟨P, hP, rfl⟩
  obtain ⟨τ', hτ', b, hb⟩ := exists_dvd_of_notMem_minimalPrimes (germMap D a hΦ) hfin.to_isIntegral hγ
  obtain ⟨τ, hτ, rfl⟩ := exists_germOf_eq τ'
  obtain ⟨b', hb', rfl⟩ := D.classOf_surjective a b
  have hτ0 : AnalyticAt ℂ τ 0 := by
    rw [← hΦ0]
    exact hτ
  refine ⟨τ, hτ0, ?_, ?_⟩
  · intro h
    refine hτ' ((germOf_eq_zero_iff hτ).mpr ?_)
    rw [hΦ0]
    exact h.mono fun z hz ↦ not_not.mp hz
  · rw [germMap_germOf, ← D.classOf_mul] at hb
    have h1 : D.classOf a (fun w ↦ τ (Φ w) - g w * b' w) ((hτ.comp hΦ).sub (hg.mul hb')) = 0 := by
      have h2 := D.classOf_add ((hτ.comp hΦ).sub (hg.mul hb')) (hg.mul hb')
      have h3 : D.classOf a (fun w ↦ τ (Φ w) - g w * b' w + g w * b' w) (((hτ.comp hΦ).sub (hg.mul hb')).add (hg.mul hb')) =
          D.classOf a (fun w ↦ τ (Φ w)) (hτ.comp hΦ) := D.classOf_congr _ (Eventually.of_forall fun w ↦ sub_add_cancel _ _)
      exact right_eq_add.mp (hb.symm.trans (h3.symm.trans h2) |>.trans (add_comm _ _) |>.trans (add_comm _ _))
    obtain ⟨c, -, hc⟩ := D.exists_eq_sum_of_classOf_eq_zero _ h1
    filter_upwards [hc, hV.mem_nhds hv₀] with x hx hxV h
    have hxD : x ∈ D.zeroSet := ⟨hxV, fun _ ↦ h.1⟩
    have h2 : ∑ i, c i x * D.f i x = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [show D.f i x = 0 from h.1, mul_zero]
    rw [h2, h.2, zero_mul, sub_zero] at hx
    exact hx

end Projection

end SGA.SGA1.ExposeXII
