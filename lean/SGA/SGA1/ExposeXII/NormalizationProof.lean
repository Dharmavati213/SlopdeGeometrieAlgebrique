/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.NormalizationModel

/-!
# The normalization of the zeros of a monic polynomial: proof

We prove `exists_normalization`: let `P_v` be a monic polynomial whose coefficients are holomorphic functions of `v` near `v₀ ∈ ℂᵈ`, squarefree for
some `v` arbitrarily close to `v₀`. Near `v₀` there is a normal finite covering that is the set of roots of `P_v` off a hypersurface.

* `eq_zero_of_fibreMap`: the powers `1, T, …, T^(m-1)` satisfy no relation over the germs. Off the zeros of the denominator, every root of `P_v` gives
  a point of the model. So a relation would vanish at all roots of `P_v`.
* `isNormal_stalk`: the local rings over the centre are integrally closed domains, because their product is the integral closure.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData Polynomial
  LocallyRingedSpace GrauertRemmertCriterion

namespace SGA.SGA1.ExposeXII.FiniteModel

open FiniteMapSheets GermLift SquarefreeFamily

section General

variable {d N r : ℕ} {U : Opens (TopCat.of (Fin d → ℂ))} (g : Fin r → MvPolynomial (Fin N) (analyticSections ℂ U))

/-- The pullback of a germ at a point of the base, at a point of the fibre. -/
lemma stalkIso_fiberHom_classOf (x₀ : (openModel U.1 U.2).zeroSet) (y : (proj g).toHom.base ⁻¹' {x₀}) (H : (Fin d → ℂ) → ℂ)
    (hH : AnalyticAt ℂ H x₀.1) (hH' : AnalyticAt ℂ (fun w ↦ H (base w)) y.1.1) :
    (model g).stalkIso y.1 (LocallyRingedSpace.fiberHom (proj g).toHom x₀
      (((openModel U.1 U.2).stalkIso x₀).symm ((openModel U.1 U.2).classOf x₀ H hH)) y) = (model g).classOf y.1 (fun w ↦ H (base w)) hH' := by
  obtain ⟨y, rfl⟩ := y
  refine (stalkIso_fiberHom (proj g) y _).trans ?_
  have h1 : (openModel U.1 U.2).stalkIso ((proj g).pointMap y) (((openModel U.1 U.2).stalkIso ((proj g).pointMap y)).symm
      ((openModel U.1 U.2).classOf ((proj g).pointMap y) H hH)) = (openModel U.1 U.2).classOf ((proj g).pointMap y) H hH := RingEquiv.apply_symm_apply _ _
  exact (congrArg ((proj g).fiberMap y) h1).trans ((proj g).fiberMap_classOf y H hH)

end General

section Fibre

variable {d : ℕ} {v₀ : Fin d → ℂ} {p : (Germs v₀)[X]} (R : Relations p)

/-- The polynomial is squarefree at points arbitrarily close to the centre. -/
def FrequentlySeparable : Prop := ∃ᶠ v in 𝓝 v₀, ∃ hv : v ∈ ballOpens v₀ R.ρ₀, (R.P.map (evalAt ⟨v, hv⟩)).Separable

/-- The discriminant (up to sign), as a function on the ball. -/
def res : analyticSections ℂ (ballOpens v₀ R.ρ₀) := R.P.resultant (derivative R.P) R.P.natDegree (R.P.natDegree - 1)

lemma evalAt_res_ne_zero_iff (v : ballOpens v₀ R.ρ₀) : evalAt v (res R) ≠ 0 ↔ (R.P.map (evalAt v)).Separable := by
  have h1 : evalAt v (res R) = (R.P.map (evalAt v)).resultant (derivative (R.P.map (evalAt v))) := by
    rw [natDegree_derivative, R.P_monic.natDegree_map, derivative_map, resultant_map_map]
    rfl
  rw [h1, Ne, resultant_eq_zero_iff, not_and, not_not]
  exact ⟨fun h ↦ h (Or.inl (R.P_monic.map _).ne_zero), fun h _ ↦ h⟩

lemma gam_res_ne_zero (hsep : FrequentlySeparable R) : gam R.ρ₀_pos (res R) ≠ 0 := by
  intro h
  rw [gam_eq_zero_iff] at h
  obtain ⟨v, ⟨hv, hs⟩, hv0⟩ := (hsep.and_eventually h).exists
  refine (evalAt_res_ne_zero_iff R ⟨v, hv⟩).mpr hs ?_
  rw [evalAt_apply, ← extendByZero_apply (res R) hv]
  exact hv0

/-- The numerators, with the obvious choice for the first generator. -/
def num (j : Fin (R.N + 1)) : (analyticSections ℂ (ballOpens v₀ R.ρ₀))[X] := if j = 0 then C R.Δ * Polynomial.X else R.s j

lemma num_spec (j : Fin (R.N + 1)) : gam R.ρ₀_pos R.Δ • R.β j =
    aeval (AdjoinRoot.root (p.map (algebraMap (Germs v₀) (FractionRing (Germs v₀))))) ((num R j).map (gam R.ρ₀_pos)) := by
  by_cases hj : j = 0
  · subst hj
    rw [num, ite_eq_left rfl, Polynomial.map_mul, map_C, map_X, map_mul, aeval_C, aeval_X, R.β_zero, Algebra.smul_def]
  · rw [num, ite_eq_right hj, R.Δ_map, R.s_map]

/-- A root of the polynomial gives a point of the model, if the denominator is not zero. -/
lemma exists_point (v : ballOpens v₀ R.ρ₀) (hΔ : evalAt v R.Δ ≠ 0) {τ : ℂ} (hτ : (R.P.map (evalAt v)).IsRoot τ) :
    ∃ z : (model R.g).zeroSet, base z.1 = v.1 ∧ z.1 (Fin.natAdd d 0) = τ := by
  let y : Fin (R.N + 1) → ℂ := fun j ↦ (num R j).eval₂ (evalAt v) τ / evalAt v R.Δ
  let z : Fin (d + (R.N + 1)) → ℂ := Fin.append v.1 y
  have hb : base z = v.1 := funext fun i ↦ Fin.append_left _ _ i
  have hf : fib z = y := funext fun j ↦ Fin.append_right _ _ j
  have hpoly (l : Fin R.r) : (R.g l).eval₂ (evalAt v) y = 0 := by
    have hRp : ∀ (q : (Germs v₀)[X]) (hq : R.P.map (gam R.ρ₀_pos) = q) (β : Fin (R.N + 1) → SeparableClosure.Total (Germs v₀) q),
        (∀ j, gam R.ρ₀_pos R.Δ • β j = aeval (AdjoinRoot.root (q.map (algebraMap (Germs v₀) (FractionRing (Germs v₀))))) ((num R j).map (gam R.ρ₀_pos))) →
        ((R.g l).map (gam R.ρ₀_pos)).eval₂ (algebraMap (Germs v₀) (SeparableClosure.Total (Germs v₀) q)) β = 0 →
        (R.g l).eval₂ (evalAt v) y = 0 := by
      rintro q rfl β hβ hrel
      refine eval₂_eq_zero_of_root (gam_injective R.ρ₀_pos) R.P_monic (by rw [R.Δ_map]; exact R.D_ne_zero) (num R) β hβ ?_ (evalAt v) hΔ ?_
      · rw [MvPolynomial.eval₂_map] at hrel
        exact hrel
      · rw [IsRoot.def, Polynomial.eval_map] at hτ
        exact hτ
    exact hRp p R.P_map R.β (num_spec R) (R.relation l)
  have hz : z ∈ (model R.g).zeroSet := by
    have hbU : base z ∈ ballOpens v₀ R.ρ₀ := by rw [hb]; exact v.2
    refine (mem_zeroSet_iff R.g).mpr ⟨hbU, fun l ↦ ?_⟩
    have h1 : (⟨base z, hbU⟩ : ballOpens v₀ R.ρ₀) = v := Subtype.ext hb
    rw [h1, hf]
    exact hpoly l
  refine ⟨⟨z, hz⟩, hb, ?_⟩
  have h1 : z (Fin.natAdd d 0) = y 0 := congrFun hf 0
  refine h1.trans ?_
  change (num R 0).eval₂ (evalAt v) τ / evalAt v R.Δ = τ
  rw [num, ite_eq_left rfl, eval₂_mul, eval₂_C, eval₂_X, mul_div_cancel_left₀ _ hΔ]

/-- **The powers of the first coordinate satisfy no linear relation over the germs.** -/
theorem eq_zero_of_fibreMap (hsep : FrequentlySeparable R) (c : Fin p.natDegree → Germs v₀)
    (h : ∑ k, LocallyRingedSpace.fiberHom (proj R.g).toHom (centre R) (germEquiv R (c k)) * fibreMap R (MvPolynomial.X 0) ^ (k : ℕ) = 0) : c = 0 := by
  choose ch hch hchc using fun k ↦ exists_germOf_eq (c k)
  let Ψ := proj R.g
  have hbase (y : Ψ.toHom.base ⁻¹' {centre R}) : base y.1.1 = v₀ := congrArg Subtype.val y.2
  have han (y : Ψ.toHom.base ⁻¹' {centre R}) (k) : AnalyticAt ℂ (fun w ↦ ch k (base w)) y.1.1 :=
    AnalyticAt.comp (g := ch k) (f := base) (by rw [hbase y]; exact hch k) (analyticAt_base y.1.1)
  have hcoord (y : Ψ.toHom.base ⁻¹' {centre R}) : AnalyticAt ℂ (fun w : Fin (d + (R.N + 1)) → ℂ ↦ w (Fin.natAdd d 0)) y.1.1 :=
    MvPowerSeries.analyticAt_apply _ _
  let G : (Fin (d + (R.N + 1)) → ℂ) → ℂ := fun w ↦ ∑ k, ch k (base w) * w (Fin.natAdd d 0) ^ (k : ℕ)
  -- the relation vanishes near the fibre
  have hzero (y : Ψ.toHom.base ⁻¹' {centre R}) : ∀ᶠ z in 𝓝 y.1, G z.1 = 0 := by
    have h1 := congrArg ((model R.g).stalkIso y.1) (congrFun h y)
    rw [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero] at h1
    have h2 (k) : (model R.g).stalkIso y.1 ((LocallyRingedSpace.fiberHom Ψ.toHom (centre R) (germEquiv R (c k)) *
        fibreMap R (MvPolynomial.X 0) ^ (k : ℕ)) y) =
        (model R.g).classOf y.1 _ (han y k) * (model R.g).classOf y.1 _ (hcoord y) ^ (k : ℕ) := by
      rw [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, fibreMap_X, stalkIso_coordGerm]
      congr 1
      have h3 := stalkIso_fiberHom_classOf R.g (centre R) y (ch k) (hch k) (han y k)
      rw [← h3]
      have h4 : germEquiv R (c k) = ((openModel (ballOpens v₀ R.ρ₀).1 (ballOpens v₀ R.ρ₀).2).stalkIso (centre R)).symm
          ((openModel (ballOpens v₀ R.ρ₀).1 (ballOpens v₀ R.ρ₀).2).classOf (centre R) (ch k) (hch k)) := by
        rw [← hchc k]
        rfl
      rw [h4]
    have h5 : (model R.g).classOf y.1 G (Finset.univ.analyticAt_fun_sum fun k _ ↦ (han y k).mul ((hcoord y).pow _)) = 0 := by
      refine (classOf_sum_pow (model R.g) y.1 (fun k w ↦ ch k (base w)) (han y) _ (hcoord y)).trans ?_
      rw [← h1]
      exact Finset.sum_congr rfl fun k _ ↦ (h2 k).symm
    obtain ⟨b, hb, hb'⟩ := (model R.g).exists_eq_sum_of_classOf_eq_zero _ h5
    filter_upwards [(continuous_subtype_val.tendsto y.1).eventually hb'] with z hz
    refine hz.trans (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [(model R.g).f_eq_zero, mul_zero]
  -- so it vanishes over a neighbourhood of the centre
  let O : Set (model R.g).zeroSet := interior {z | G z.1 = 0}
  have hO : IsOpen O := isOpen_interior
  have hOfib : Ψ.pointMap ⁻¹' {centre R} ⊆ O := fun y hy ↦ mem_interior_iff_mem_nhds.mpr (hzero ⟨y, hy⟩)
  have hclosed : IsClosedMap Ψ.pointMap := (isFiniteMap R).1.isClosedMap
  have hW : IsOpen (Ψ.pointMap '' Oᶜ)ᶜ := (hclosed _ hO.isClosed_compl).isOpen_compl
  have hcW : centre R ∈ (Ψ.pointMap '' Oᶜ)ᶜ := by
    rintro ⟨y, hy, hyc⟩
    exact hy (hOfib hyc)
  obtain ⟨W', hW', hW'eq⟩ := isOpen_induced_iff.mp hW
  have hvW' : v₀ ∈ W' := by
    have h1 : centre R ∈ (Subtype.val ⁻¹' W' : Set _) := by
      rw [hW'eq]
      exact hcW
    exact h1
  have hkey (v : Fin d → ℂ) (hv : v ∈ ballOpens v₀ R.ρ₀) (hvW : v ∈ W') (hΔ : evalAt ⟨v, hv⟩ R.Δ ≠ 0) (hs : (R.P.map (evalAt ⟨v, hv⟩)).Separable) (k) :
      ch k v = 0 := by
    have h1 : (∑ k, C (ch k v) * Polynomial.X ^ (k : ℕ) : ℂ[X]) = 0 := by
      refine eq_zero_of_forall_isRoot (R.P_monic.map _) hs ?_ fun τ hτ ↦ ?_
      · rw [R.P_monic.natDegree_map, R.P_natDegree]
        exact degree_sum_lt _
      · obtain ⟨z, hz, hzτ⟩ := exists_point R ⟨v, hv⟩ hΔ hτ
        have h2 : Ψ.pointMap z ∈ (Subtype.val ⁻¹' W' : Set _) := by
          change base z.1 ∈ W'
          rw [hz]
          exact hvW
        rw [hW'eq] at h2
        have h3 : z ∈ O := by
          by_contra hcon
          exact h2 ⟨z, hcon, rfl⟩
        have h4 : G z.1 = 0 := interior_subset (s := {z : (model R.g).zeroSet | G z.1 = 0}) h3
        rw [IsRoot.def, eval_finsetSum]
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        have h5 : G z.1 = ∑ k, ch k v * τ ^ (k : ℕ) := by
          change ∑ k, ch k (base z.1) * z.1 (Fin.natAdd d 0) ^ (k : ℕ) = _
          rw [hz, hzτ]
        rw [← h5, h4]
    have h6 := congrArg (fun q : ℂ[X] ↦ q.coeff k) h1
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero, mul_ite, mul_one, mul_zero] at h6
    rw [Finset.sum_eq_single k] at h6
    · simpa using h6
    · intro j _ hj
      exact ite_eq_right fun h ↦ hj (Fin.ext h.symm)
    · simp
  -- the product with the denominator and the discriminant is zero
  funext k
  have hmem : v₀ ∈ ballOpens v₀ R.ρ₀ := Metric.mem_ball_self R.ρ₀_pos
  have hΔan : AnalyticAt ℂ (extendByZero R.Δ.1) v₀ := R.Δ.2 ⟨v₀, hmem⟩
  have hran : AnalyticAt ℂ (extendByZero (res R).1) v₀ := (res R).2 ⟨v₀, hmem⟩
  have hprod : germOf (fun v ↦ ch k v * (extendByZero R.Δ.1 v * extendByZero (res R).1 v)) ((hch k).mul (hΔan.mul hran)) = 0 := by
    rw [← germOf_zero]
    refine (germOf_eq_germOf_iff _ _).mpr ?_
    filter_upwards [hW'.mem_nhds hvW', Metric.ball_mem_nhds v₀ R.ρ₀_pos] with v hvW hvB
    rw [extendByZero_apply R.Δ hvB, extendByZero_apply (res R) hvB]
    by_cases hΔ : evalAt ⟨v, hvB⟩ R.Δ = 0
    · rw [show R.Δ.1 ⟨v, hvB⟩ = 0 from hΔ, zero_mul, mul_zero]
    · by_cases hr : evalAt ⟨v, hvB⟩ (res R) = 0
      · rw [show (res R).1 ⟨v, hvB⟩ = 0 from hr, mul_zero, mul_zero]
      · rw [hkey v hvB hvW hΔ ((evalAt_res_ne_zero_iff R ⟨v, hvB⟩).mp hr) k, zero_mul]
  have h1 : c k * (gam R.ρ₀_pos R.Δ * gam R.ρ₀_pos (res R)) = 0 := by
    rw [← hprod, ← hchc k, gam_apply, gam_apply, ← germOf_mul, ← germOf_mul]
    rfl
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [R.Δ_map] at h3
      exact (R.D_ne_zero h3).elim
    · exact (gam_res_ne_zero R hsep h3).elim

/-- An element of the integral closure is determined by its values on the fibre. -/
lemma gens_eq_zero (hp : p.Monic) (hp1 : p ≠ 1) (hsep : FrequentlySeparable R) {h : MvPolynomial (Fin (R.N + 1)) (Germs v₀)}
    (hh : fibreMap R h = 0) : gens R h = 0 := by
  obtain ⟨f, hfd, hf, hfm⟩ := exists_denominator R hp hp1 h
  have h1 : fibreMap R (aeval (MvPolynomial.X 0) f) = 0 := by rw [← hfm, map_mul, hh, mul_zero]
  have h2 : (fun k : Fin p.natDegree ↦ f.coeff k) = 0 := eq_zero_of_fibreMap R hsep _ (by
    rw [fibreMap_aeval, eval₂_eq_sum_range' _ hfd, Finset.sum_range] at h1
    exact h1)
  have h3 : f = 0 := by
    ext k
    by_cases hk : k < p.natDegree
    · exact congrFun h2 ⟨k, hk⟩
    · rw [coeff_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h3, map_zero] at hf
  have h4 : algebraMap (Germs v₀) (FractionRing (Germs v₀)) R.D ≠ 0 := fun h0 ↦ R.D_ne_zero (IsFractionRing.injective (Germs v₀) (FractionRing (Germs v₀)) (by rw [h0, map_zero]))
  rw [← IsScalarTower.algebraMap_smul (FractionRing (Germs v₀))] at hf
  exact (smul_eq_zero.mp hf).resolve_left h4

/-- **The local rings over the centre are integrally closed domains.** -/
theorem isNormal_stalk (hp : p.Monic) (hp1 : p ≠ 1) (hs : (p.map (algebraMap (Germs v₀) (FractionRing (Germs v₀)))).Separable)
    (hsep : FrequentlySeparable R) (y : (proj R.g).toHom.base ⁻¹' {centre R}) :
    IsDomain ((model R.g).toLocallyRingedSpace.presheaf.stalk y.1) ∧ IsIntegrallyClosed ((model R.g).toLocallyRingedSpace.presheaf.stalk y.1) := by
  let M := ∀ y : (proj R.g).toHom.base ⁻¹' {centre R}, (model R.g).toLocallyRingedSpace.presheaf.stalk y.1
  let B := (gens R).range
  -- the product of the local rings is the integral closure
  let φ : MvPolynomial (Fin (R.N + 1)) (Germs v₀) →+* B := (gens R).rangeRestrict.toRingHom
  have hφs : Function.Surjective φ := (gens R).rangeRestrict_surjective
  have hker : RingHom.ker φ = RingHom.ker (fibreMap R) := by
    ext h
    rw [RingHom.mem_ker, RingHom.mem_ker]
    constructor
    · intro hh
      exact fibreMap_eq_zero R (congrArg Subtype.val hh)
    · intro hh
      exact Subtype.ext (gens_eq_zero R hp hp1 hsep hh)
  let e : B ≃+* M := (RingHom.quotientKerEquivOfSurjective hφs).symm.trans
    ((Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective (surjective_fibreMap R)))
  have hredL : IsReduced (SeparableClosure.Total (Germs v₀) p) := SeparableClosure.isReduced_total hs
  have hredB : IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  have hredM : IsReduced M := isReduced_of_injective e.symm e.symm.injective
  have hnoeth (y : (proj R.g).toHom.base ⁻¹' {centre R}) : IsNoetherianRing ((model R.g).toLocallyRingedSpace.presheaf.stalk y.1) :=
    IdealSpreading.isNoetherianRing_stalk_localModel y.1
  refine isDomain_factor (F := fun y : (proj R.g).toHom.base ⁻¹' {centre R} ↦ ((model R.g).toLocallyRingedSpace.presheaf.stalk y.1 : Type)) hredM
    (fun f g hg hfg ↦ ?_) y
  have hg' : e.symm g ∈ nonZeroDivisors B := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    have h1 : e x * g = 0 := by
      have h2 := congrArg e hx
      rwa [map_mul, RingEquiv.apply_symm_apply, map_zero] at h2
    have h3 := (mem_nonZeroDivisors_iff_right.mp hg) _ h1
    exact e.injective (h3.trans (map_zero e).symm)
  have hfg' : IsIntegralFraction (e.symm f) (e.symm g) := by
    obtain ⟨n, a, hn, hrel⟩ := hfg
    refine ⟨n, fun i ↦ e.symm (a i), hn, ?_⟩
    have h1 := congrArg e.symm hrel
    rw [map_add, map_pow, map_sum, map_zero] at h1
    simp only [map_mul, map_pow] at h1
    exact h1
  obtain ⟨c, hc⟩ := dvd_of_integralClosure hp (B := B) (mem_range_gens_iff R) hg' hfg'
  refine ⟨e c, ?_⟩
  have h1 := congrArg e hc
  rwa [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at h1

end Fibre

end SGA.SGA1.ExposeXII.FiniteModel
