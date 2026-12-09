/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.ChamberOfForms
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Order.Interval.Set.Infinite

/-!
# SGA 3, Exposé XXI, 3.6.3 and 3.6.5: walls of a chamber

A hyperplane `H` of `V` is a *wall* of `C` if `H ∩ (C̄ − C)` contains a nonempty open subset of `H`
(3.6.3, `IsWall`). For `C = {x | fᵢ(x) > 0}` with linearly independent forms `fᵢ` on a
finite-dimensional real vector space, the walls of `C` are the hyperplanes `fᵢ⁻¹(0)` (3.6.5, second
assertion: `isWall_ker_iff`). From 3.6.6: any other equations `uᵢ` of the walls define `C` up to
signs (`exists_sign_formChamber_eq`), `H ∩ C = ∅` (`ker_inter_formChamber`), and `Hᵢ ∩ C̄` is the
closure of the face `C_{Hᵢ} = {x | fᵢ(x) = 0, f_j(x) > 0, j ≠ i}` (3.6.7, `formFace`,
`ker_inter_closure_formChamber`), a chamber of `Hᵢ` (`formFace_eq_image`, for the independent forms
`f_j|_{Hᵢ}`, `linearIndependent_faceForms`) whose walls are the `H_j ∩ Hᵢ` (`isWall_face_iff`).
-/

open Set Module

namespace SGA.SGA3.ExposeXXI

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] (f : ι → Dual ℝ V)

/-- **XXI.3.6.3**: `H` is a wall of `C` if `H ∩ (C̄ − C)` contains a nonempty open subset of `H`. -/
def IsWall [TopologicalSpace V] (C : Set V) (H : Submodule ℝ V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ (U ∩ H).Nonempty ∧ U ∩ H ⊆ closure C \ C

variable [Finite ι] [FiniteDimensional ℝ V]

/-- Independent forms take any prescribed values. -/
lemma exists_eval_eq_of_linearIndependent (hf : LinearIndependent ℝ f) (c : ι → ℝ) :
    ∃ x : V, ∀ i, f i x = c i := by
  have := Fintype.ofFinite ι
  let Φ : V →ₗ[ℝ] ι → ℝ := LinearMap.pi fun i ↦ f i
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
  obtain ⟨x, hx⟩ : c ∈ LinearMap.range Φ := htop ▸ Submodule.mem_top
  exact ⟨x, fun i ↦ congrFun hx i⟩

omit [Finite ι] [FiniteDimensional ℝ V] in
/-- If `ker φ ⊆ ker ψ` and `ψ ≠ 0`, the two kernels are equal. -/
lemma ker_eq_of_ker_le {φ ψ : Dual ℝ V} (hψ : ψ ≠ 0) (h : LinearMap.ker φ ≤ LinearMap.ker ψ) :
    LinearMap.ker φ = LinearMap.ker ψ := by
  have hmem : ψ ∈ Submodule.span ℝ (Set.range fun _ : Unit ↦ φ) :=
    mem_span_of_iInf_ker_le_ker (L := fun _ : Unit ↦ φ) (by simpa using h)
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have hc : c ≠ 0 := by rintro rfl; exact hψ (zero_smul _ _)
  rw [LinearMap.ker_smul _ _ hc]

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- **XXI.3.6.5**: every hyperplane `fᵢ⁻¹(0)` is a wall of `C`. -/
theorem isWall_ker (hf : LinearIndependent ℝ f) (i : ι) :
    IsWall (formChamber f) (LinearMap.ker (f i)) := by
  classical
  have hcont (j : ι) : Continuous (f j) := LinearMap.continuous_of_finiteDimensional _
  obtain ⟨x, hx⟩ := exists_eval_eq_of_linearIndependent f hf (fun j ↦ if j = i then 0 else 1)
  refine ⟨⋂ j, ⋂ (_ : j ≠ i), {y | 0 < f j y}, ?_, ⟨x, ?_, ?_⟩, ?_⟩
  · exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt continuous_const (hcont j)
  · simp only [mem_iInter, mem_ofPred_eq]
    intro j hj
    rw [hx j]
    simp [hj]
  · change f i x = 0
    simp [hx i]
  · rintro y ⟨hyU, hyH⟩
    simp only [mem_iInter, mem_ofPred_eq] at hyU
    have hyi : f i y = 0 := hyH
    refine ⟨?_, fun hC ↦ (hC i).ne' hyi⟩
    rw [closure_formChamber f hf]
    intro j
    by_cases hj : j = i
    · rw [hj, hyi]
    · exact (hyU j hj).le

/-- **XXI.3.6.5**: a hyperplane `φ⁻¹(0)` that is a wall of `C` is one of the `fᵢ⁻¹(0)`. -/
theorem exists_eq_ker_of_isWall (hf : LinearIndependent ℝ f) {φ : Dual ℝ V}
    (h : IsWall (formChamber f) (LinearMap.ker φ)) : ∃ i, LinearMap.ker φ = LinearMap.ker (f i) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨U, hU, ⟨y, hyU, hyH⟩, hsub⟩ := h
  by_contra hne
  push Not at hne
  have hnle (j : ι) : ¬ LinearMap.ker φ ≤ LinearMap.ker (f j) := fun hle ↦
    hne j (ker_eq_of_ker_le (hf.ne_zero j) hle)
  let H := LinearMap.ker φ
  let p : ι → Submodule ℝ H := fun j ↦ (LinearMap.ker (f j)).comap H.subtype
  have hp (j : ι) : p j ≠ ⊤ := by
    intro htop
    refine hnle j fun z hz ↦ ?_
    have : (⟨z, hz⟩ : H) ∈ p j := htop ▸ Submodule.mem_top
    exact this
  have hcard : (Finset.univ : Finset ι).card < ENat.card ℝ := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.natCast_lt_top _
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem _).mp (ssubset_univ_iff.mp
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ p hp hcard))
  have hwj (j : ι) : f j (w : V) ≠ 0 := fun h0 ↦
    hw (mem_iUnion₂.mpr ⟨j, Finset.mem_univ _, show w ∈ p j from h0⟩)
  let T : Set ℝ := {t | y + t • (w : V) ∈ U}
  have hTo : IsOpen T := hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hT0 : (0 : ℝ) ∈ T := by simpa [T] using hyU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hTo 0 hT0
  have hTinf : T.Infinite := by
    refine (Set.Ioo_infinite (show -ε < ε by linarith)).mono fun t ht ↦ hball ?_
    rw [Real.ball_eq_Ioo]
    simpa using ht
  let S : Finset ℝ := Finset.univ.image fun j ↦ -(f j y) / f j (w : V)
  obtain ⟨t, htT, htS⟩ := hTinf.exists_notMem_finset S
  have hzH : y + t • (w : V) ∈ LinearMap.ker φ := by
    have hw' : φ (w : V) = 0 := w.2
    have hy' : φ y = 0 := hyH
    change φ (y + t • (w : V)) = 0
    rw [map_add, map_smul, hw', hy', smul_zero, add_zero]
  obtain ⟨hcl, hnot⟩ := hsub ⟨htT, hzH⟩
  rw [closure_formChamber f hf] at hcl
  have : ∃ j, ¬ 0 < f j (y + t • (w : V)) := by
    by_contra h'
    push Not at h'
    exact hnot h'
  obtain ⟨j, hj⟩ := this
  have hj0 : f j y + t * f j (w : V) = 0 := by
    have := le_antisymm (not_lt.mp hj) (hcl j)
    rwa [map_add, map_smul, smul_eq_mul] at this
  refine htS (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩)
  field_simp [hwj j]
  linarith


omit [Finite ι] [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] in
/-- **XXI.3.6.6**, `H ∩ C = ∅` for every wall `H = fᵢ⁻¹(0)` of `C`. -/
theorem ker_inter_formChamber (i : ι) : (LinearMap.ker (f i) : Set V) ∩ formChamber f = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨hH, hC⟩ ↦ (hC i).ne' hH

omit [Finite ι] [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] in
/-- **XXI.3.6.6**, first assertion: if `uᵢ` are linear forms with `uᵢ⁻¹(0) = fᵢ⁻¹(0)` (other equations
of the walls of `C`), there are signs `εᵢ = ±1` with `C = {x | εᵢ uᵢ(x) > 0}`. -/
theorem exists_sign_formChamber_eq (hf : LinearIndependent ℝ f) (u : ι → Dual ℝ V)
    (hu : ∀ i, LinearMap.ker (u i) = LinearMap.ker (f i)) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ formChamber f = formChamber fun i ↦ ε i • u i := by
  have hc (i : ι) : ∃ c : ℝ, c ≠ 0 ∧ f i = c • u i := by
    have hmem : f i ∈ Submodule.span ℝ (Set.range fun _ : Unit ↦ u i) :=
      mem_span_of_iInf_ker_le_ker (L := fun _ : Unit ↦ u i) (by simp [hu i])
    rw [Set.range_const, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, by rintro rfl; exact hf.ne_zero i (by rw [← hc, zero_smul]), hc.symm⟩
  choose c hc0 hcf using hc
  refine ⟨fun i ↦ if 0 < c i then 1 else -1, fun i ↦ by dsimp only; split_ifs <;> simp, ?_⟩
  ext x
  simp only [formChamber, mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul]
  refine forall_congr' fun i ↦ ?_
  rw [hcf i, LinearMap.smul_apply, smul_eq_mul]
  rcases (hc0 i).lt_or_gt with h | h
  · simp only [not_lt.mpr h.le, ↓reduceIte]
    constructor
    · intro hx; nlinarith
    · intro hx; nlinarith
  · simp only [h, ↓reduceIte]
    constructor
    · intro hx; nlinarith
    · intro hx; nlinarith


omit [Finite ι] [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] in
/-- **XXI.3.6.7**: the face `C_{Hᵢ} = {x | fᵢ(x) = 0, f_j(x) > 0 for j ≠ i}` of `C` along the wall
`Hᵢ = fᵢ⁻¹(0)`. -/
def formFace (i : ι) : Set V := {x | f i x = 0 ∧ ∀ j, j ≠ i → 0 < f j x}

/-- **XXI.3.6.6**: `Hᵢ ∩ C̄` is the closure of the face `C_{Hᵢ}`. -/
theorem ker_inter_closure_formChamber (hf : LinearIndependent ℝ f) (i : ι) :
    (LinearMap.ker (f i) : Set V) ∩ closure (formChamber f) = closure (formFace f i) := by
  classical
  have hcont (j : ι) : Continuous (f j) := LinearMap.continuous_of_finiteDimensional _
  rw [closure_formChamber f hf]
  refine le_antisymm ?_ ?_
  · rintro x ⟨hxH, hx⟩
    obtain ⟨y, hy⟩ := exists_eval_eq_of_linearIndependent f hf (fun j ↦ if j = i then 0 else 1)
    let g : ℝ → V := fun t ↦ x + t • y
    have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      have h := (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [g] using h
    refine mem_closure_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have hxi : f i x = 0 := hxH
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp only [g, map_add, map_smul, smul_eq_mul, hy, hxi]
      simp
    · simp only [g, map_add, map_smul, smul_eq_mul, hy, hj, ↓reduceIte, mul_one]
      exact add_pos_of_nonneg_of_pos (hx j) ht
  · refine closure_minimal ?_ ?_
    · rintro x ⟨hxi, hx⟩
      refine ⟨hxi, fun j ↦ ?_⟩
      by_cases hj : j = i
      · rw [hj, hxi]
      · exact (hx j hj).le
    · refine IsClosed.inter ?_ ?_
      · exact isClosed_eq (hcont i) continuous_const
      · rw [Set.ofPred_forall]
        exact isClosed_iInter fun j ↦ isClosed_le continuous_const (hcont j)


omit [Finite ι] [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] in
/-- The forms `f_j`, `j ≠ i`, restricted to the wall `Hᵢ = fᵢ⁻¹(0)`. -/
def faceForms (i : ι) : {j // j ≠ i} → Dual ℝ (LinearMap.ker (f i)) :=
  fun j ↦ (f j).comp (LinearMap.ker (f i)).subtype

omit [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] in
/-- The restrictions of the `f_j`, `j ≠ i`, to `Hᵢ` are linearly independent. -/
theorem linearIndependent_faceForms (hf : LinearIndependent ℝ f) (i : ι) :
    LinearIndependent ℝ (faceForms f i) := by
  classical
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  -- `∑ c_j f_j` vanishes on `ker fᵢ`, so it is a multiple of `fᵢ`
  let φ : Dual ℝ V := ∑ k : {k // k ≠ i}, c k • f k
  have hker : LinearMap.ker (f i) ≤ LinearMap.ker φ := by
    intro x hx
    have := congrArg (fun ψ : Dual ℝ (LinearMap.ker (f i)) ↦ ψ ⟨x, hx⟩) hc
    simpa [φ, faceForms, LinearMap.sum_apply] using this
  have hmem : φ ∈ Submodule.span ℝ (Set.range fun _ : Unit ↦ f i) :=
    mem_span_of_iInf_ker_le_ker (L := fun _ : Unit ↦ f i) (by simpa using hker)
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  -- so `∑ c_j f_j - a fᵢ = 0`, and independence gives `c_j = 0`
  let d : ι → ℝ := fun k ↦ if h : k = i then -a else c ⟨k, h⟩
  have hd : ∑ k, d k • f k = 0 := by
    rw [← Finset.sum_add_sum_compl {i}, Finset.sum_singleton]
    simp only [d, ↓reduceDIte, neg_smul]
    have : ∑ k ∈ ({i} : Finset ι)ᶜ, d k • f k = φ := by
      simp only [φ]
      refine Finset.sum_bij' (fun k hk ↦ ⟨k, by simpa using hk⟩) (fun k _ ↦ k) (by simp)
        (by simp) (by simp) (by simp) ?_
      intro k hk
      have hk' : k ≠ i := by simpa using hk
      simp [d, hk']
    rw [this, ← ha]
    abel
  have := Fintype.linearIndependent_iff.mp hf d hd j
  simpa [d, j.2] using this

omit [Finite ι] [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] in
/-- **XXI.3.6.6**: the face `C_{Hᵢ}` is a chamber of the wall `Hᵢ`: it is the image of the chamber
of the restricted forms `f_j|_{Hᵢ}`, `j ≠ i`, which are independent. -/
theorem formFace_eq_image (i : ι) :
    formFace f i = (LinearMap.ker (f i)).subtype '' formChamber (faceForms f i) := by
  ext x
  constructor
  · rintro ⟨hxi, hx⟩
    exact ⟨⟨x, hxi⟩, fun j ↦ hx j j.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun j hj ↦ hy ⟨j, hj⟩⟩

/-- **XXI.3.6.5**, second assertion: for `φ ≠ 0`, the hyperplane `φ⁻¹(0)` is a wall of
`C = {x | fᵢ(x) > 0}` if and only if it is one of the `fᵢ⁻¹(0)`. -/
theorem isWall_ker_iff (hf : LinearIndependent ℝ f) (φ : Dual ℝ V) :
    IsWall (formChamber f) (LinearMap.ker φ) ↔ ∃ i, LinearMap.ker φ = LinearMap.ker (f i) :=
  ⟨exists_eq_ker_of_isWall f hf, fun ⟨i, hi⟩ ↦ hi ▸ isWall_ker f hf i⟩

/-- **XXI.3.6.6**: the walls of the face `C_{Hᵢ}` (as a chamber of `Hᵢ`) are the `H_j ∩ Hᵢ`,
`j ≠ i`. -/
theorem isWall_face_iff (hf : LinearIndependent ℝ f) (i : ι)
    (φ : Dual ℝ (LinearMap.ker (f i))) :
    IsWall (formChamber (faceForms f i)) (LinearMap.ker φ) ↔
      ∃ j : {j // j ≠ i}, LinearMap.ker φ = LinearMap.ker (faceForms f i j) :=
  isWall_ker_iff (faceForms f i) (linearIndependent_faceForms f hf i) φ

end SGA.SGA3.ExposeXXI
