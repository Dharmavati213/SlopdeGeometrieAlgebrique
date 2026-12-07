/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.IntegralClosureAdjoinRoot
import SGA.SGA1.ExposeXII.FiniteModel

/-!
# From germs to functions on a small ball

* `GermLift.gam`: the map from holomorphic functions on a ball to germs at its centre. It is injective (`gam_injective`).
* `GermLift.exists_radius`: finitely many germs come from functions on a common ball. The same is true for polynomials over the germs
  (`exists_radius_polynomial`, `exists_radius_mvPolynomial`).
* `GermLift.eval₂_eq_zero_of_root`: a relation between generators of the algebra `K[T]/(P)` gives a relation between complex numbers, at each root
  of `P` at each point where the denominator is not zero.
-/

noncomputable section

open Opposite TopologicalSpace Topology Filter AnalyticGeometry Polynomial

namespace SGA.SGA1.ExposeXII.GermLift

open FiniteModel

variable {d : ℕ} (v₀ : Fin d → ℂ)

/-- A ball, as an open set. -/
def ballOpens (ρ : ℝ) : Opens (TopCat.of (Fin d → ℂ)) := ⟨Metric.ball v₀ ρ, Metric.isOpen_ball⟩

/-- The germs of holomorphic functions at `v₀`. -/
abbrev Germs : Type := (analyticPresheaf ℂ (Fin d → ℂ)).stalk v₀

variable {v₀}

/-- The germ of a function on a ball. -/
def gam {ρ : ℝ} (hρ : 0 < ρ) : analyticSections ℂ (ballOpens v₀ ρ) →+* Germs v₀ :=
  ((analyticPresheaf ℂ (Fin d → ℂ)).germ (ballOpens v₀ ρ) v₀ (Metric.mem_ball_self hρ)).hom

lemma gam_apply {ρ : ℝ} (hρ : 0 < ρ) (t : analyticSections ℂ (ballOpens v₀ ρ)) :
    gam hρ t = germOf (extendByZero t.1) (t.2 ⟨v₀, Metric.mem_ball_self hρ⟩) :=
  germ_eq_germOf (ballOpens v₀ ρ) (Metric.mem_ball_self hρ) t

lemma gam_eq_zero_iff {ρ : ℝ} (hρ : 0 < ρ) (t : analyticSections ℂ (ballOpens v₀ ρ)) :
    gam hρ t = 0 ↔ ∀ᶠ v in 𝓝 v₀, extendByZero t.1 v = 0 := by
  rw [gam_apply, ← germOf_zero]
  exact germOf_eq_germOf_iff _ _

lemma gam_injective {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (gam (v₀ := v₀) hρ) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  rw [gam_eq_zero_iff] at ht
  have han : AnalyticOnNhd ℂ (extendByZero t.1) (Metric.ball v₀ ρ) := fun v hv ↦ t.2 ⟨v, hv⟩
  have h1 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero Metric.isPreconnected_ball (Metric.mem_ball_self hρ) ht
  refine Subtype.ext (funext fun v ↦ ?_)
  have h2 := h1 v.2
  exact (extendByZero_apply t v.2).symm.trans h2

/-- A germ comes from a function on every small ball. -/
lemma exists_radius_single (t : Germs v₀) : ∃ ρ₀ > 0, ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ ρ₀ → t ∈ (gam (v₀ := v₀) hρ).range := by
  obtain ⟨f, hf, rfl⟩ := exists_germOf_eq t
  obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hf.eventually_analyticAt
  refine ⟨ρ₀, hρ₀, fun ρ hρ hle ↦ ?_⟩
  have han : ∀ v ∈ ballOpens v₀ ρ, AnalyticAt ℂ f v := fun v hv ↦ hsub (Metric.ball_subset_ball hle hv)
  refine ⟨ofAnalyticOnNhd f han, ?_⟩
  rw [gam_apply]
  refine germOf_congr _ ?_
  filter_upwards [Metric.ball_mem_nhds v₀ hρ] with v hv
  exact extendByZero_apply (ofAnalyticOnNhd f han) hv

/-- Finitely many germs come from functions on every small ball. -/
lemma exists_radius {ι : Type*} [Finite ι] (t : ι → Germs v₀) :
    ∃ ρ₀ > 0, ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ ρ₀ → ∀ i, t i ∈ (gam (v₀ := v₀) hρ).range := by
  have := Fintype.ofFinite ι
  choose r hr hrt using fun i ↦ exists_radius_single (t i)
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun _ _ _ i ↦ h.elim i⟩
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty r, (Finset.lt_inf'_iff _).mpr fun i _ ↦ hr i, fun ρ hρ hle i ↦ hrt i ρ hρ ?_⟩
    exact hle.trans (Finset.inf'_le _ (Finset.mem_univ i))

lemma exists_radius_polynomial {ι : Type*} [Finite ι] (f : ι → (Germs v₀)[X]) :
    ∃ ρ₀ > 0, ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ ρ₀ → ∀ i, f i ∈ (mapRingHom (gam (v₀ := v₀) hρ)).range := by
  obtain ⟨ρ₀, hρ₀, h⟩ := exists_radius fun q : Σ i, (f i).support ↦ (f q.1).coeff q.2
  refine ⟨ρ₀, hρ₀, fun ρ hρ hle i ↦ (mem_map_range _).mpr fun n ↦ ?_⟩
  by_cases hn : n ∈ (f i).support
  · exact h ρ hρ hle ⟨i, n, hn⟩
  · rw [notMem_support_iff.mp hn]
    exact zero_mem _

lemma exists_radius_mvPolynomial {ι : Type*} [Finite ι] {σ : Type*} (f : ι → MvPolynomial σ (Germs v₀)) :
    ∃ ρ₀ > 0, ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ ρ₀ → ∀ i, f i ∈ (MvPolynomial.map (σ := σ) (gam (v₀ := v₀) hρ)).range := by
  classical
  obtain ⟨ρ₀, hρ₀, h⟩ := exists_radius fun q : Σ i, (f i).support ↦ (f q.1).coeff q.2
  refine ⟨ρ₀, hρ₀, fun ρ hρ hle i ↦ ?_⟩
  rw [(f i).as_sum]
  refine sum_mem fun s hs ↦ ?_
  obtain ⟨c, hc⟩ := h ρ hρ hle ⟨i, s, hs⟩
  exact ⟨MvPolynomial.monomial s c, by rw [MvPolynomial.map_monomial, hc]⟩

/-- **A relation between generators of `K[T]/(P)` gives a relation between complex numbers**, at each root of `P`, if the denominator is not zero. -/
theorem eval₂_eq_zero_of_root {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] {γ : R →+* A} (hγ : Function.Injective γ) {P : R[X]}
    (hP : P.Monic) {D : R} (hD : γ D ≠ 0) {N : ℕ} (s : Fin N → R[X]) (β : Fin N → SeparableClosure.Total A (P.map γ))
    (hβ : ∀ j, γ D • β j = aeval (AdjoinRoot.root ((P.map γ).map (algebraMap A (FractionRing A)))) ((s j).map γ)) {g : MvPolynomial (Fin N) R}
    (hg : g.eval₂ ((algebraMap A (SeparableClosure.Total A (P.map γ))).comp γ) β = 0) (ev : R →+* ℂ) (hev : ev D ≠ 0) {τ : ℂ}
    (hτ : P.eval₂ ev τ = 0) : g.eval₂ ev (fun j ↦ (s j).eval₂ ev τ / ev D) = 0 := by
  let K := FractionRing A
  let L := SeparableClosure.Total A (P.map γ)
  let RD := Localization.Away D
  let ιK : A →+* K := algebraMap A K
  have hιK : Function.Injective ιK := IsFractionRing.injective A K
  have hDK : IsUnit ((ιK.comp γ) D) := (show ιK (γ D) ≠ 0 from fun h ↦ hD (hιK (by rw [h, map_zero]))).isUnit
  let φK : RD →+* K := IsLocalization.Away.lift D hDK
  have hφK (x : R) : φK (algebraMap R RD x) = ιK (γ x) := IsLocalization.Away.lift_eq D hDK x
  have hφKi : Function.Injective φK := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨y, m⟩, hy⟩ := IsLocalization.surj (Submonoid.powers D) x
    have h1 := congrArg φK hy
    rw [map_mul, hx, zero_mul, hφK] at h1
    have h2 : y = 0 := hγ (hιK (by rw [← h1, map_zero, map_zero]))
    have h3 : x * algebraMap R RD m = 0 := by
      have h4 : x * algebraMap R RD m = algebraMap R RD y := hy
      rw [h4, h2, map_zero]
    exact ((IsLocalization.map_units RD m).mul_left_eq_zero).mp h3
  let PD : RD[X] := P.map (algebraMap R RD)
  have hPD : PD.Monic := hP.map _
  have hPK : PD.map φK = (P.map γ).map ιK := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext hφK
  let C := AdjoinRoot PD
  let ρ : L := AdjoinRoot.root _
  let φL : RD →+* L := (algebraMap K L).comp φK
  have hroot : PD.eval₂ φL ρ = 0 := by
    have h1 : eval₂ (algebraMap K L) ρ ((P.map γ).map ιK) = 0 := AdjoinRoot.eval₂_root _
    have h2 : eval₂ (algebraMap K L) ρ (PD.map φK) = 0 := (congrArg (eval₂ (algebraMap K L) ρ) hPK).trans h1
    rw [eval₂_map] at h2
    exact h2
  let lam : C →+* L := AdjoinRoot.lift φL ρ hroot
  have hlam : Function.Injective lam := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.mk_eq_zero]
    have h1 : lam (AdjoinRoot.mk PD f) = AdjoinRoot.mk _ (f.map φK) := by
      rw [AdjoinRoot.lift_mk, ← AdjoinRoot.aeval_eq (f.map φK), aeval_def, eval₂_map]
    rw [h1, AdjoinRoot.mk_eq_zero, ← hPK] at hx
    exact (map_dvd_map φK hφKi hPD).mp hx
  have heu : IsUnit (ev D) := hev.isUnit
  let evD : RD →+* ℂ := IsLocalization.Away.lift D heu
  have hevD (x : R) : evD (algebraMap R RD x) = ev x := IsLocalization.Away.lift_eq D heu x
  have hτ' : PD.eval₂ evD τ = 0 := by
    rw [eval₂_map]
    have h1 : evD.comp (algebraMap R RD) = ev := RingHom.ext hevD
    rw [h1]
    exact hτ
  let e : C →+* ℂ := AdjoinRoot.lift evD τ hτ'
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := RD) D
  let c (j : Fin N) : C := AdjoinRoot.of PD (↑u⁻¹ : RD) * AdjoinRoot.mk PD ((s j).map (algebraMap R RD))
  let ιC : R →+* C := (AdjoinRoot.of PD).comp (algebraMap R RD)
  have hlamC (x : R) : lam (ιC x) = algebraMap A L (γ x) := by
    change lam (AdjoinRoot.of PD (algebraMap R RD x)) = _
    rw [AdjoinRoot.lift_of]
    change algebraMap K L (φK (algebraMap R RD x)) = _
    rw [hφK]
    rfl
  have hlamc (j : Fin N) : lam (c j) = β j := by
    have h1 : algebraMap A L (γ D) * lam (c j) = algebraMap A L (γ D) * β j := by
      rw [← hlamC, ← map_mul]
      have h2 : ιC D * c j = AdjoinRoot.mk PD ((s j).map (algebraMap R RD)) := by
        change AdjoinRoot.of PD (algebraMap R RD D) * (AdjoinRoot.of PD (↑u⁻¹ : RD) * _) = _
        rw [← mul_assoc, ← map_mul, ← hu, Units.mul_inv, map_one, one_mul]
      rw [h2, hlamC, ← Algebra.smul_def, hβ, AdjoinRoot.lift_mk, eval₂_map, aeval_def, eval₂_map]
      congr 1
      refine RingHom.ext fun x ↦ ?_
      change algebraMap K L (φK (algebraMap R RD x)) = algebraMap A L (γ x)
      rw [hφK]
      rfl
    have h3 : IsUnit (algebraMap A L (γ D)) := by
      have h4 : algebraMap A L (γ D) = algebraMap K L (ιK (γ D)) := rfl
      rw [h4]
      exact hDK.map (algebraMap K L)
    exact h3.mul_left_cancel h1
  have hzero : g.eval₂ ιC c = 0 := by
    refine hlam ?_
    rw [MvPolynomial.hom_eval₂, map_zero, ← hg]
    have h1 : lam.comp ιC = (algebraMap A L).comp γ := RingHom.ext hlamC
    rw [h1]
    congr 1
    exact funext hlamc
  have h1 := congrArg e hzero
  rw [MvPolynomial.hom_eval₂, map_zero] at h1
  have h2 : e.comp ιC = ev := by
    refine RingHom.ext fun x ↦ ?_
    change e (AdjoinRoot.of PD (algebraMap R RD x)) = _
    rw [AdjoinRoot.lift_of, hevD]
  have h3 : (fun j ↦ e (c j)) = fun j ↦ (s j).eval₂ ev τ / ev D := by
    funext j
    rw [eq_div_iff hev, mul_comm, ← h2]
    change e (ιC D) * e (c j) = _
    rw [← map_mul]
    have h4 : ιC D * c j = AdjoinRoot.mk PD ((s j).map (algebraMap R RD)) := by
      change AdjoinRoot.of PD (algebraMap R RD D) * (AdjoinRoot.of PD (↑u⁻¹ : RD) * _) = _
      rw [← mul_assoc, ← map_mul, ← hu, Units.mul_inv, map_one, one_mul]
    rw [h4, AdjoinRoot.lift_mk, eval₂_map]
    congr 1
    refine RingHom.ext fun x ↦ ?_
    change evD (algebraMap R RD x) = e (AdjoinRoot.of PD (algebraMap R RD x))
    rw [AdjoinRoot.lift_of]
  rw [h2] at h1
  rw [← h3]
  exact h1

end SGA.SGA1.ExposeXII.GermLift
