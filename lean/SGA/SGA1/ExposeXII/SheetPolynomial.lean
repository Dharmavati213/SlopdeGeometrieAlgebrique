/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.SheetSums
import SGA.SGA1.ExposeXII.SquarefreeFamily

/-!
# The characteristic polynomial of a function on a covering off a hypersurface

Let `D` be a holomorphic function on an open set `V`, and `p` a covering with `m` sheets over the set where `D ≠ 0`. Let `θ` be a function on
the covering that is holomorphic on each sheet and locally bounded near the zeros of `D`. Then the product of the factors `T - D² θ(u)`, over
the sheets `u`, is a monic polynomial in `T` whose coefficients are holomorphic on all of `V` (`exists_sheetPolynomial`). The factor `D²`
makes Riemann's extension theorem unnecessary.
-/

noncomputable section

open Topology Polynomial Set Filter

namespace SGA.SGA1.ExposeXII.SheetSeparation

open SquarefreeFamily

/-- If the roots are multiplied by a small number, then all coefficients but the leading one are small. -/
lemma norm_coeff_prod_X_sub_C_mul_le {ι : Type*} (J : Finset ι) (t : ι → ℂ) {s : ℂ} (hs : ‖s‖ ≤ 1) (k : ℕ) (hk : k < J.card) :
    ‖(∏ i ∈ J, (Polynomial.X - C (s * t i))).coeff k‖ ≤ ‖s‖ * ∏ i ∈ J, (1 + ‖t i‖) := by
  classical
  induction J using Finset.induction_on generalizing k with
  | empty => simp at hk
  | insert a J ha ih =>
    have hQ : ‖(∏ i ∈ J, (Polynomial.X - C (s * t i))).coeff k‖ ≤ ∏ i ∈ J, (1 + ‖t i‖) := by
      refine (norm_coeff_prod_X_sub_C_le J (fun i ↦ s * t i) k).trans ?_
      refine Finset.prod_le_prod (fun i _ ↦ by positivity) fun i _ ↦ ?_
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_right hs (norm_nonneg (t i))
      linarith
    have hP : 0 ≤ ∏ i ∈ J, (1 + ‖t i‖) := Finset.prod_nonneg fun i _ ↦ by positivity
    have h2 : ‖s * t a * (∏ i ∈ J, (Polynomial.X - C (s * t i))).coeff k‖ ≤ ‖s‖ * ‖t a‖ * ∏ i ∈ J, (1 + ‖t i‖) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left hQ (by positivity)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, sub_mul, coeff_sub, coeff_C_mul]
    rw [Finset.card_insert_of_notMem ha] at hk
    rcases k with _ | k
    · rw [mul_coeff_zero, coeff_X_zero, zero_mul, zero_sub, norm_neg]
      refine h2.trans ?_
      have := mul_nonneg (norm_nonneg s) hP
      nlinarith
    · rw [coeff_X_mul]
      refine (norm_sub_le _ _).trans ?_
      have h1 := ih k (by omega)
      nlinarith

/-- A function that is bounded by the square of a holomorphic function that vanishes is differentiable. -/
lemma differentiableAt_of_norm_le_sq {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] {f D : M → ℂ} {v : M} (hD : DifferentiableAt ℂ D v)
    (hDv : D v = 0) {C : ℝ} (hf : ∀ᶠ w in 𝓝 v, ‖f w‖ ≤ C * ‖D w‖ ^ 2) : DifferentiableAt ℂ f v := by
  have h1 : (fun w ↦ D w) =O[𝓝 v] fun w ↦ w - v := by
    have h := hD.hasFDerivAt.isBigO_sub
    simpa [hDv] using h
  have h2 : (fun w ↦ D w ^ 2) =O[𝓝 v] fun w ↦ ‖w - v‖ ^ 2 := by
    have h := (h1.norm_right.pow 2)
    exact h
  have h3 : f =O[𝓝 v] fun w ↦ D w ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hf] with w hw
    rwa [norm_pow]
  exact ((h3.trans h2).hasFDerivAt (by norm_num)).differentiableAt

section Coeff

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]

lemma differentiableAt_coeff_prod {ι : Type*} (J : Finset ι) {ρ : ι → M → ℂ} {v : M} (hρ : ∀ i ∈ J, DifferentiableAt ℂ (ρ i) v) (k : ℕ) :
    DifferentiableAt ℂ (fun w ↦ (∏ i ∈ J, (Polynomial.X - C (ρ i w))).coeff k) v := by
  classical
  induction J using Finset.induction_on generalizing k with
  | empty => simp
  | insert a J ha ih =>
    have ih' := ih fun i hi ↦ hρ i (Finset.mem_insert_of_mem hi)
    have hρa := hρ a (Finset.mem_insert_self _ _)
    simp only [Finset.prod_insert ha, sub_mul, coeff_sub, coeff_C_mul]
    rcases k with _ | k
    · simp only [mul_coeff_zero, coeff_X_zero, zero_mul]
      exact (differentiableAt_const _).sub (hρa.mul (ih' 0))
    · simp only [coeff_X_mul]
      exact (ih' k).sub (hρa.mul (ih' (k + 1)))

end Coeff

/-- **The characteristic polynomial of a function on a covering off a hypersurface.** -/
theorem exists_sheetPolynomial {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] {V : Set M} (hV : IsOpen V) {D : M → ℂ}
    (hD : DifferentiableOn ℂ D V) {U : Type*} [TopologicalSpace U] {p : U → M} (hp : IsCoveringMapOn p {v | v ∈ V ∧ D v ≠ 0}) {m : ℕ}
    (hm : ∀ v ∈ V, D v ≠ 0 → Nonempty (Fin m ≃ p ⁻¹' {v})) (θ : U → ℂ)
    (hθ : ∀ u, p u ∈ V → D (p u) ≠ 0 → ∀ σ : M → U, ContinuousAt σ (p u) → σ (p u) = u → (∀ᶠ v in 𝓝 (p u), p (σ v) = v) →
      DifferentiableAt ℂ (fun v ↦ θ (σ v)) (p u))
    (hb : ∀ v ∈ V, D v = 0 → ∃ B : ℝ, ∀ᶠ w in 𝓝 v, D w ≠ 0 → ∀ u, p u = w → ‖θ u‖ ≤ B) :
    ∃ a : M → Fin m → ℂ, (∀ k, DifferentiableOn ℂ (fun v ↦ a v k) V) ∧
      ∀ v ∈ V, D v ≠ 0 → ∀ e : Fin m ≃ p ⁻¹' {v}, poly (a v) = ∏ i, (Polynomial.X - C (D v ^ 2 * θ (e i))) := by
  classical
  have : ∀ v : {v : M // v ∈ V ∧ D v ≠ 0}, Nonempty (Fin m ≃ p ⁻¹' {v.1}) := fun v ↦ hm v v.2.1 v.2.2
  let a (v : M) (k : Fin m) : ℂ := if h : v ∈ V ∧ D v ≠ 0 then (∏ i, (Polynomial.X - C (D v ^ 2 * θ ((this ⟨v, h⟩).some i)))).coeff k else 0
  have hprod (v : M) (h : v ∈ V ∧ D v ≠ 0) (e : Fin m ≃ p ⁻¹' {v}) :
      ∏ i, (Polynomial.X - C (D v ^ 2 * θ ((this ⟨v, h⟩).some i))) = ∏ i, (Polynomial.X - C (D v ^ 2 * θ (e i))) := by
    let e' : Fin m ≃ p ⁻¹' {v} := (this ⟨v, h⟩).some
    have h1 := Equiv.prod_comp (e'.trans e.symm) fun i ↦ (Polynomial.X - C (D v ^ 2 * θ (e i)))
    rw [← h1]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have ha (v : M) (h : v ∈ V ∧ D v ≠ 0) (e : Fin m ≃ p ⁻¹' {v}) (k : Fin m) :
      a v k = (∏ i, (Polynomial.X - C (D v ^ 2 * θ (e i)))).coeff k := by
    rw [← hprod v h e]
    exact dite_eq_left h
  refine ⟨a, fun k v hv ↦ ?_, fun v hv hDv e ↦ ?_⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hDv : D v = 0
    · obtain ⟨B, hB⟩ := hb v hv hDv
      have hDd : DifferentiableAt ℂ D v := hD.differentiableAt (hV.mem_nhds hv)
      have hsmall : ∀ᶠ w in 𝓝 v, ‖D w‖ < 1 := by
        have h1 := hDd.continuousAt.norm
        refine h1.eventually_lt continuousAt_const ?_
        simp [hDv]
      refine differentiableAt_of_norm_le_sq (C := (1 + |B|) ^ m) hDd hDv ?_
      filter_upwards [hB, hsmall, hV.mem_nhds hv] with w hw hw1 hwV
      by_cases hDw : D w = 0
      · have h1 : a w k = 0 := dite_eq_right fun h ↦ h.2 hDw
        rw [h1, norm_zero]
        positivity
      · obtain ⟨e⟩ := hm w hwV hDw
        rw [ha w ⟨hwV, hDw⟩ e k]
        have hs : ‖D w ^ 2‖ ≤ 1 := by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) hw1.le
        refine (norm_coeff_prod_X_sub_C_mul_le Finset.univ (fun i ↦ θ (e i)) hs k (by simp)).trans ?_
        rw [norm_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc ∏ i : Fin m, (1 + ‖θ (e i)‖) ≤ ∏ _i : Fin m, (1 + |B|) :=
              Finset.prod_le_prod (fun i _ ↦ by positivity) fun i _ ↦ by
                have := (hw hDw (e i) (e i).2).trans (le_abs_self B)
                linarith
          _ = (1 + |B|) ^ m := by simp
    · -- near a point where `D` is not zero
      obtain ⟨hdisc, N, hvN, hN, -, H, hH⟩ := hp v ⟨hv, hDv⟩
      obtain ⟨e⟩ := hm v hv hDv
      let σ : Fin m → M → U := fun i z ↦ if hz : z ∈ N then (H.symm (⟨z, hz⟩, e i)).1 else (e i).1
      have hσN (i : Fin m) (z : M) (hz : z ∈ N) : σ i z = (H.symm (⟨z, hz⟩, e i)).1 := dite_eq_left hz
      have hσp (i : Fin m) (z : M) (hz : z ∈ N) : p (σ i z) = z := by
        rw [hσN i z hz, ← hH, Homeomorph.apply_symm_apply]
      have hσc (i : Fin m) : ContinuousAt (σ i) v := by
        refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt (hN.mem_nhds hvN)
        have h1 : N.domRestrict (σ i) = fun z : N ↦ (H.symm (z, e i)).1 := by
          funext z
          exact hσN i z z.2
        rw [h1]
        fun_prop
      have hσe (z : M) (hz : z ∈ N) (hz' : z ∈ V ∧ D z ≠ 0) : ∃ e' : Fin m ≃ p ⁻¹' {z}, ∀ i, (e' i : U) = σ i z := by
        let f : Fin m → p ⁻¹' {z} := fun i ↦ ⟨σ i z, hσp i z hz⟩
        have hf : Function.Injective f := fun i j h ↦ by
          have h1 : σ i z = σ j z := congrArg Subtype.val h
          rw [hσN i z hz, hσN j z hz] at h1
          exact e.injective (congrArg Prod.snd (H.symm.injective (Subtype.ext h1)))
        obtain ⟨e'⟩ := hm z hz'.1 hz'.2
        have hf' : Function.Bijective f := by
          have h2 : Function.Injective (e'.symm ∘ f) := e'.symm.injective.comp hf
          have h3 := Finite.injective_iff_bijective.mp h2
          exact (Function.Bijective.of_comp_iff' e'.symm.bijective f).mp h3
        exact ⟨Equiv.ofBijective f hf', fun i ↦ rfl⟩
      have hdiff (i : Fin m) : DifferentiableAt ℂ (fun z ↦ D z ^ 2 * θ (σ i z)) v := by
        have h1 := hθ (σ i v) (by rw [hσp i v hvN]; exact hv) (by rw [hσp i v hvN]; exact hDv) (σ i)
          (by rw [hσp i v hvN]; exact hσc i) (by rw [hσp i v hvN]) (by
            rw [hσp i v hvN]
            filter_upwards [hN.mem_nhds hvN] with z hz using hσp i z hz)
        rw [hσp i v hvN] at h1
        exact ((hD.differentiableAt (hV.mem_nhds hv)).pow 2).mul h1
      refine (differentiableAt_coeff_prod Finset.univ (fun i _ ↦ hdiff i) k).congr_of_eventuallyEq ?_
      have hDn : ∀ᶠ z in 𝓝 v, D z ≠ 0 := (hD.differentiableAt (hV.mem_nhds hv)).continuousAt.eventually_ne hDv
      filter_upwards [hN.mem_nhds hvN, hV.mem_nhds hv, hDn] with z hz hzV hzD
      obtain ⟨e', he'⟩ := hσe z hz ⟨hzV, hzD⟩
      rw [ha z ⟨hzV, hzD⟩ e' k]
      simp only [he']
  · rw [← hprod v ⟨hv, hDv⟩ e]
    have hmon : (∏ i, (Polynomial.X - C (D v ^ 2 * θ ((this ⟨v, hv, hDv⟩).some i)))).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    have hdeg : (∏ i, (Polynomial.X - C (D v ^ 2 * θ ((this ⟨v, hv, hDv⟩).some i)))).natDegree = m := by
      rw [natDegree_finsetProd_X_sub_C_eq_card]
      simp
    ext k
    rw [coeff_poly]
    by_cases hk : k < m
    · rw [dite_eq_left hk]
      exact dite_eq_left ⟨hv, hDv⟩
    · rw [dite_eq_right hk]
      split_ifs with h
      · rw [h]
        have h1 := hmon.coeff_natDegree
        rw [hdeg] at h1
        exact h1.symm
      · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

end SGA.SGA1.ExposeXII.SheetSeparation
