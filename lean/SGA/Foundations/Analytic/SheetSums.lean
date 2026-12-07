/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Covering.Basic

/-!
# Sums over some sheets of a covering are holomorphic

* `differentiableAt_of_simpleRoot`: a continuous function `τ` with `∑ᵢ aᵢ(z) τ(z)ⁱ = 0`, the `aᵢ`
  differentiable and the root simple, is differentiable.
* `IsCoveringMapOn.differentiableAt_sum_sheets`: for a covering `π : X → E` with finite fibres over `W`, a
  subset `P ⊆ X` which is open and closed over `W` (a union of sheets) and a continuous function `t` on `X`
  which is a simple root of a polynomial with differentiable coefficients, the function
  `z ↦ ∑_{y ∈ π⁻¹(z) ∩ P} t(y)ᵐ` is differentiable on `W`.
* `differentiableAt_sq_mul`: if `h` is differentiable with `h(z₁) = 0` and `s` is bounded near `z₁`, then
  `h² s` is differentiable at `z₁`. So the sums above, multiplied by `h²`, extend across `h = 0`. (This is
  an easy form of Riemann's extension theorem.)
-/

noncomputable section

open Topology Filter Asymptotics Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If `f` is differentiable at `z₁` with `f(z₁) = 0` and `u` is continuous at `z₁`, then `f u` is
differentiable at `z₁`. -/
lemma differentiableAt_mul_of_eq_zero {f u : E → ℂ} {z₁ : E} (hf : DifferentiableAt ℂ f z₁)
    (hf0 : f z₁ = 0) (hu : ContinuousAt u z₁) : DifferentiableAt ℂ (fun z ↦ f z * u z) z₁ := by
  obtain ⟨f', hf'⟩ := hf
  have hO : f =O[𝓝 z₁] fun z ↦ z - z₁ := by
    have := hf'.isBigO_sub
    simpa [hf0] using this
  have ho : (fun z ↦ u z - u z₁) =o[𝓝 z₁] fun _ ↦ (1 : ℝ) := by
    rw [isLittleO_one_iff]
    have := hu.tendsto.sub_const (u z₁)
    rwa [sub_self] at this
  have h₁ : (fun z ↦ f z * (u z - u z₁)) =o[𝓝 z₁] fun z ↦ z - z₁ := by
    have := hO.norm_right.mul_isLittleO ho
    simp only [mul_one] at this
    exact isLittleO_norm_right.mp this
  have h₂ : HasFDerivAt (fun z ↦ f z * (u z - u z₁)) (0 : E →L[ℂ] ℂ) z₁ := by
    rw [hasFDerivAt_iff_isLittleO]
    simpa [hf0] using h₁
  have h₃ : DifferentiableAt ℂ (fun z ↦ f z * (u z - u z₁) + f z * u z₁) z₁ :=
    h₂.differentiableAt.add (hf'.differentiableAt.mul_const _)
  refine h₃.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  ring

/-- A continuous simple root of a polynomial with differentiable coefficients is differentiable. -/
theorem differentiableAt_of_simpleRoot {n : ℕ} {a : ℕ → E → ℂ} {τ : E → ℂ} {z₁ : E}
    (ha : ∀ i, DifferentiableAt ℂ (a i) z₁) (hτ : ContinuousAt τ z₁)
    (hroot : ∀ᶠ z in 𝓝 z₁, ∑ i ∈ range n, a i z * τ z ^ i = 0)
    (hsimple : ∑ i ∈ range n, a i z₁ * (i * τ z₁ ^ (i - 1)) ≠ 0) : DifferentiableAt ℂ τ z₁ := by
  let q : E → ℂ := fun z ↦ ∑ i ∈ range n, a i z *
    ∑ k ∈ range i, τ z ^ k * τ z₁ ^ (i - 1 - k)
  let f : E → ℂ := fun z ↦ ∑ i ∈ range n, a i z * τ z₁ ^ i
  have hq : ContinuousAt q z₁ := by
    refine tendsto_finsetSum _ fun i _ ↦ (ha i).continuousAt.mul ?_
    exact tendsto_finsetSum _ fun k _ ↦ (hτ.pow k).mul continuousAt_const
  have hq1 : q z₁ ≠ 0 := by
    have : q z₁ = ∑ i ∈ range n, a i z₁ * (i * τ z₁ ^ (i - 1)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [geom_sum₂_self]
    rw [this]
    exact hsimple
  have hf : DifferentiableAt ℂ f z₁ := by
    have : f = ∑ i ∈ range n, fun z ↦ a i z * τ z₁ ^ i := by
      ext z
      simp [f]
    rw [this]
    exact DifferentiableAt.sum fun i _ ↦ (ha i).mul_const _
  have hf0 : f z₁ = 0 := hroot.self_of_nhds
  have hfq : DifferentiableAt ℂ (fun z ↦ f z * (q z)⁻¹) z₁ :=
    differentiableAt_mul_of_eq_zero hf hf0 (hq.inv₀ hq1)
  have hne : ∀ᶠ z in 𝓝 z₁, q z ≠ 0 := hq.eventually_ne hq1
  refine (hfq.const_sub (τ z₁)).congr_of_eventuallyEq ?_
  filter_upwards [hroot, hne] with z hz hqz
  have h₁ : (∑ i ∈ range n, a i z * τ z ^ i) - f z = q z * (τ z - τ z₁) := by
    simp only [f, q, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, (Commute.all (τ z) (τ z₁)).geom_sum₂_mul, mul_sub]
  rw [hz, zero_sub] at h₁
  have h₂ : f z * (q z)⁻¹ = -(τ z - τ z₁) := by
    rw [← div_eq_mul_inv, div_eq_iff hqz]
    linear_combination -h₁
  rw [h₂]
  ring

/-- If `h` is differentiable and vanishes at `z₁`, and `s` is bounded near `z₁`, then `h² s` is
differentiable at `z₁`. -/
theorem differentiableAt_sq_mul {h s : E → ℂ} {z₁ : E} (hh : DifferentiableAt ℂ h z₁)
    (h0 : h z₁ = 0) {C : ℝ} (hs : ∀ᶠ z in 𝓝 z₁, ‖s z‖ ≤ C) :
    DifferentiableAt ℂ (fun z ↦ h z ^ 2 * s z) z₁ := by
  have hcont : ContinuousAt (fun z ↦ h z * s z) z₁ := by
    have h₁ : Tendsto (fun z ↦ h z) (𝓝 z₁) (𝓝 0) := by
      have := hh.continuousAt.tendsto
      rwa [h0] at this
    have hb : IsBoundedUnder (· ≤ ·) (𝓝 z₁) (norm ∘ s) := ⟨C, by simpa using hs⟩
    have := h₁.zero_mul_isBoundedUnder_le hb
    change Tendsto _ _ (𝓝 (h z₁ * s z₁))
    rw [h0, zero_mul]
    exact this
  have := differentiableAt_mul_of_eq_zero hh h0 hcont
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  ring

namespace IsCoveringMapOn

variable {X : Type*} [TopologicalSpace X] {π : X → E} {W : Set E}

open Classical in
/-- **Sums over some sheets of a covering are differentiable.** -/
theorem differentiableAt_sum_sheets (hcov : IsCoveringMapOn π W)
    (hfin : ∀ z, (π ⁻¹' {z}).Finite) {P : Set X} (hP : IsOpen P) (hP' : IsOpen (π ⁻¹' W \ P))
    {t : X → ℂ} (ht : Continuous t) {n : ℕ} {a : ℕ → E → ℂ} (ha : ∀ i, Differentiable ℂ (a i))
    (hroot : ∀ y, ∑ i ∈ range n, a i (π y) * t y ^ i = 0)
    (hsimple : ∀ y, π y ∈ W → ∑ i ∈ range n, a i (π y) * (i * t y ^ (i - 1)) ≠ 0) (m : ℕ)
    {z₁ : E} (hz₁ : z₁ ∈ W) :
    DifferentiableAt ℂ (fun z ↦ ∑ y ∈ (hfin z).toFinset, if y ∈ P then t y ^ m else 0) z₁ := by
  obtain ⟨hdisc, U, hz₁U, hU, -, H, hH⟩ := hcov z₁ hz₁
  have : Fintype (π ⁻¹' {z₁}) := (hfin z₁).fintype
  -- the local sections
  let σ : (π ⁻¹' {z₁}) → E → X := fun i z ↦ if hz : z ∈ U then (H.symm (⟨z, hz⟩, i)).1 else i.1
  have hσU : ∀ i z (hz : z ∈ U), σ i z = (H.symm (⟨z, hz⟩, i)).1 := fun i z hz ↦ dite_eq_left hz
  have hσπ : ∀ i z, z ∈ U → π (σ i z) = z := fun i z hz ↦ by
    rw [hσU i z hz, ← hH, Homeomorph.apply_symm_apply]
  have hσc : ∀ i z, z ∈ U → ContinuousAt (σ i) z := fun i z hz ↦ by
    refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt (hU.mem_nhds hz)
    have : U.domRestrict (σ i) = fun z : U ↦ (H.symm (z, i)).1 := funext fun z ↦ hσU i z.1 z.2
    rw [this]
    exact continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hσinj : ∀ z, z ∈ U → Function.Injective fun i ↦ σ i z := fun z hz i j hij ↦ by
    have h₁ : H.symm (⟨z, hz⟩, i) = H.symm (⟨z, hz⟩, j) := by
      refine Subtype.ext ?_
      rw [← hσU i z hz, ← hσU j z hz]
      exact hij
    exact congrArg Prod.snd (H.symm.injective h₁)
  have hσsurj : ∀ y (hy : π y ∈ U), σ (H ⟨y, hy⟩).2 (π y) = y := fun y hy ↦ by
    have h₁ : ((⟨π y, hy⟩ : U), (H ⟨y, hy⟩).2) = H ⟨y, hy⟩ :=
      Prod.ext (Subtype.ext (hH ⟨y, hy⟩).symm) rfl
    rw [hσU _ _ hy, h₁, Homeomorph.symm_apply_apply]
  -- the sum is a sum over the sheets
  have hsum : ∀ z ∈ U, (∑ y ∈ (hfin z).toFinset, if y ∈ P then t y ^ m else 0) =
      ∑ i : (π ⁻¹' {z₁}), if σ i z ∈ P then t (σ i z) ^ m else 0 := fun z hz ↦ by
    symm
    refine sum_bij (fun i _ ↦ σ i z) (fun i _ ↦ ?_) (fun i _ j _ hij ↦ hσinj z hz hij)
      (fun y hy ↦ ?_) (fun i _ ↦ rfl)
    · rw [Set.Finite.mem_toFinset]
      exact hσπ i z hz
    · have hyz : π y = z := (hfin z).mem_toFinset.mp hy
      have hyU : π y ∈ U := by rw [hyz]; exact hz
      refine ⟨(H ⟨y, hyU⟩).2, mem_univ _, ?_⟩
      have := hσsurj y hyU
      rwa [hyz] at this
  -- the sheets in `P` do not change near `z₁`
  have hσW : ∀ i, σ i z₁ ∈ π ⁻¹' W := fun i ↦ by
    change π (σ i z₁) ∈ W
    rw [hσπ i z₁ hz₁U]
    exact hz₁
  have hloc : ∀ i, ∀ᶠ z in 𝓝 z₁, (σ i z ∈ P ↔ σ i z₁ ∈ P) := fun i ↦ by
    by_cases hi : σ i z₁ ∈ P
    · filter_upwards [(hσc i z₁ hz₁U).preimage_mem_nhds (hP.mem_nhds hi)] with z hz
      exact ⟨fun _ ↦ hi, fun _ ↦ hz⟩
    · filter_upwards [(hσc i z₁ hz₁U).preimage_mem_nhds (hP'.mem_nhds ⟨hσW i, hi⟩)] with z hz
      exact ⟨fun h ↦ (hz.2 h).elim, fun h ↦ (hi h).elim⟩
  have hdiff : ∀ i, DifferentiableAt ℂ (fun z ↦ t (σ i z)) z₁ := fun i ↦ by
    refine differentiableAt_of_simpleRoot (a := a) (n := n) (fun k ↦ (ha k) z₁)
      (ht.continuousAt.comp (hσc i z₁ hz₁U)) ?_ ?_
    · filter_upwards [hU.mem_nhds hz₁U] with z hz
      have := hroot (σ i z)
      rwa [hσπ i z hz] at this
    · have := hsimple (σ i z₁) (hσW i)
      rwa [hσπ i z₁ hz₁U] at this
  have hD : DifferentiableAt ℂ (fun z ↦ ∑ i : (π ⁻¹' {z₁}),
      if σ i z₁ ∈ P then t (σ i z) ^ m else 0) z₁ := by
    have : (fun z ↦ ∑ i : (π ⁻¹' {z₁}), if σ i z₁ ∈ P then t (σ i z) ^ m else 0) =
        ∑ i : (π ⁻¹' {z₁}), fun z ↦ if σ i z₁ ∈ P then t (σ i z) ^ m else 0 := by
      ext z
      simp
    rw [this]
    refine DifferentiableAt.sum fun i _ ↦ ?_
    by_cases hi : σ i z₁ ∈ P
    · simp only [hi, ite_true]
      exact (hdiff i).pow m
    · simp only [hi, ite_false]
      exact differentiableAt_const _
  refine hD.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hz₁U, eventually_all.mpr hloc] with z hz hzl
  rw [hsum z hz]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [hzl i]

end IsCoveringMapOn
