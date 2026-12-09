/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# SGA 3, Exposé XXI, 3.6.1 and 3.6.2: chambers of independent linear forms

Let `V` be a finite-dimensional real vector space and `fᵢ` linearly independent linear forms on `V`.
Put `C = {x | fᵢ(x) > 0 for all i}` and `X = V − ⋃ fᵢ⁻¹(0)`.

* `formChamber_nonempty`: `C` is not empty (here independence is used).
* `maximal_formChamber` (3.6.1): `C` is a maximal convex subset of `X`.
* `closure_formChamber` (3.6.5, first assertion): `C̄ = {x | fᵢ(x) ≥ 0}`.

A set of this form is a *chamber* of `V` (3.6.2). SGA works with `ℚ`; the translation replaces it by
`ℝ` (N.D.E. (14)).
-/

open Set Module

namespace SGA.SGA3.ExposeXXI

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] (f : ι → Dual ℝ V)

/-- The chamber `{x | fᵢ(x) > 0}` of a family of linear forms (3.6.2). -/
def formChamber : Set V := {x | ∀ i, 0 < f i x}

/-- The complement `X` of the hyperplanes `fᵢ = 0`. -/
def formRegular : Set V := {x | ∀ i, f i x ≠ 0}

lemma convex_formChamber : Convex ℝ (formChamber f) := by
  intro x hx y hy a b ha hb hab i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases ha.lt_or_eq with ha | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hx i)) (mul_nonneg hb (hy i).le)
  · rw [zero_add] at hab
    rw [hab, zero_mul, one_mul, zero_add]
    exact hy i

lemma formChamber_subset : formChamber f ⊆ formRegular f := fun _ hx i ↦ (hx i).ne'

/-- With independent forms on a finite-dimensional space, the chamber is not empty. -/
theorem formChamber_nonempty [Finite ι] [FiniteDimensional ℝ V] (hf : LinearIndependent ℝ f) :
    (formChamber f).Nonempty := by
  have := Fintype.ofFinite ι
  let Φ : V →ₗ[ℝ] ι → ℝ := LinearMap.pi fun i ↦ f i
  -- `Φ` is onto: its kernel is the annihilator of the span of the `fᵢ`
  have hker : LinearMap.ker Φ = (Submodule.span ℝ (Set.range f)).dualCoannihilator := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_dualCoannihilator, Φ]
    constructor
    · intro h φ hφ
      refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ congrFun h i) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun a _ _ h ↦ by simp [h]) hφ
    · intro h
      funext i
      exact h _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrank : Module.finrank ℝ (LinearMap.range Φ) = Fintype.card ι := by
    have h₁ := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℝ (Set.range f))
    have h₂ := LinearMap.finrank_range_add_finrank_ker Φ
    rw [finrank_span_eq_card hf] at h₁
    rw [hker] at h₂
    omega
  have htop : LinearMap.range Φ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fintype_fun_eq_card])
  obtain ⟨x, hx⟩ : (fun _ ↦ (1 : ℝ)) ∈ LinearMap.range Φ := htop ▸ Submodule.mem_top
  refine ⟨x, fun i ↦ ?_⟩
  have := congrFun hx i
  simp only [Φ, LinearMap.pi_apply] at this
  rw [this]
  exact one_pos

/-- **XXI.3.6.1**: a convex subset of `X` that meets the chamber `C` lies in `C`. -/
theorem subset_formChamber {D : Set V} (hD : Convex ℝ D) (hDX : D ⊆ formRegular f) {x : V}
    (hx : x ∈ formChamber f) (hxD : x ∈ D) : D ⊆ formChamber f := by
  intro y hy i
  by_contra hneg
  have hy0 : f i y < 0 := lt_of_le_of_ne (not_lt.mp hneg) (hDX hy i)
  have hxi := hx i
  have hd : 0 < f i x - f i y := by linarith
  have hmem := hD hxD hy (a := -f i y / (f i x - f i y)) (b := f i x / (f i x - f i y))
    (div_nonneg (by linarith) hd.le) (div_nonneg hxi.le hd.le)
    (by rw [← add_div, neg_add_eq_sub, div_self hd.ne'])
  refine hDX hmem i ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- **XXI.3.6.1**: for linearly independent forms `fᵢ` on a finite-dimensional real vector space,
`C = {x | fᵢ(x) > 0}` is a maximal convex subset of `X = V − ⋃ fᵢ⁻¹(0)`. -/
theorem maximal_formChamber [Finite ι] [FiniteDimensional ℝ V] (hf : LinearIndependent ℝ f) :
    Maximal (fun C ↦ Convex ℝ C ∧ C ⊆ formRegular f) (formChamber f) := by
  refine ⟨⟨convex_formChamber f, formChamber_subset f⟩, fun D ⟨hD, hDX⟩ hsub ↦ ?_⟩
  obtain ⟨x, hx⟩ := formChamber_nonempty f hf
  exact subset_formChamber f hD hDX hx (hsub hx)

section Closure

variable [Finite ι] [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V]

/-- **XXI.3.6.5**, the first assertion: the closure of the chamber is `{x | fᵢ(x) ≥ 0}`. -/
theorem closure_formChamber (hf : LinearIndependent ℝ f) :
    closure (formChamber f) = {x | ∀ i, 0 ≤ f i x} := by
  have hcont (i : ι) : Continuous (f i) := LinearMap.continuous_of_finiteDimensional _
  refine le_antisymm ?_ fun x hx ↦ ?_
  · refine closure_minimal (fun x hx i ↦ (hx i).le) ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (hcont i)
  · obtain ⟨c, hc⟩ := formChamber_nonempty f hf
    let g : ℝ → V := fun t ↦ x + t • (c - x)
    have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      have h := (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [g] using h
    refine mem_closure_of_tendsto hlim
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun t ht i ↦ ?_)
    have hxi := hx i
    have hci := hc i
    simp only [g, map_add, map_smul, map_sub, smul_eq_mul]
    nlinarith [ht.1, ht.2]

end Closure

end SGA.SGA3.ExposeXXI
