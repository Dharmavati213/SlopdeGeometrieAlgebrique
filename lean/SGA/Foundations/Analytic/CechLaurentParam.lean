/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CechLaurent

/-!
# Homogeneous holomorphic functions with parameters, and the Laurent projectors

Let `σ` and `τ` be finite types, `B ⊆ ℂ^τ` an open set and `d` an integer. For `I ⊆ σ` we consider the holomorphic
functions `F(z, y)` on `{z ∈ ℂ^σ | zᵢ ≠ 0 for i ∈ I} × B` that are homogeneous of degree `d` in `z`. We restrict them to
`(ℂ*)^σ × B` (`homogeneousAnalyticParam`). This is the form of the sections of `𝒪(d)` on `D₊(x_I) × B`, where
`D₊(x_I) ⊆ ℙ(σ)`.

The Laurent projectors `Pⱼ` (the part with nonnegative exponents in `zⱼ`) act on these functions
(`torusProjParam`). For fixed `y` this is the case without parameters (`CechLaurent`). If `-#σ < d < 0`, then a function
that is killed by all `Pⱼ` is `0`, and so is a function that is holomorphic on `ℂ^σ × B`.
-/

noncomputable section

open AlgebraicGeometry

namespace AnalyticGeometry

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]

/-- The set `{z | zᵢ ≠ 0 for i ∈ I} × B`, in `ℂ^(σ ⊕ τ)`. -/
def paramCone (I : Finset σ) (B : Set (τ → ℂ)) : Set (σ ⊕ τ → ℂ) :=
  {w | w ∘ Sum.inl ∈ coordCone I ∧ w ∘ Sum.inr ∈ B}

omit [Fintype σ] [DecidableEq σ] [Fintype τ] in
lemma isOpen_paramCone (I : Finset σ) {B : Set (τ → ℂ)} (hB : IsOpen B) : IsOpen (paramCone I B) :=
  ((isOpen_coordCone I).preimage (f := fun w : σ ⊕ τ → ℂ ↦ w ∘ Sum.inl)
    (continuous_pi fun i ↦ continuous_apply (Sum.inl i))).inter
    (hB.preimage (f := fun w : σ ⊕ τ → ℂ ↦ w ∘ Sum.inr) (continuous_pi fun i ↦ continuous_apply (Sum.inr i)))

omit [Fintype σ] [DecidableEq σ] [Fintype τ] in
lemma sumElim_mem_paramCone {I : Finset σ} {B : Set (τ → ℂ)} {z : σ → ℂ} {y : τ → ℂ} (hz : z ∈ coordCone I)
    (hy : y ∈ B) : Sum.elim z y ∈ paramCone I B := by
  refine ⟨?_, ?_⟩
  · rwa [Sum.elim_comp_inl]
  · rwa [Sum.elim_comp_inr]

omit [Fintype σ] [DecidableEq σ] [Fintype τ] in
lemma paramCone_anti {I J : Finset σ} (h : I ⊆ J) (B : Set (τ → ℂ)) : paramCone J B ⊆ paramCone I B :=
  fun _ hw ↦ ⟨coordCone_anti h hw.1, hw.2⟩

omit [Fintype σ] [Fintype τ] in
lemma update_comp_inl (w : σ ⊕ τ → ℂ) [DecidableEq (σ ⊕ τ)] (j : σ) (t : ℂ) :
    Function.update w (Sum.inl j) t ∘ Sum.inl = Function.update (w ∘ Sum.inl) j t :=
  Function.update_comp_eq_of_injective w Sum.inl_injective j t

omit [Fintype σ] [DecidableEq σ] [Fintype τ] in
lemma update_comp_inr (w : σ ⊕ τ → ℂ) [DecidableEq (σ ⊕ τ)] (j : σ) (t : ℂ) :
    Function.update w (Sum.inl j) t ∘ Sum.inr = w ∘ Sum.inr := by
  funext k
  simp

variable (d : ℤ) (B : Set (τ → ℂ))

/-- The functions `h(z, y)` on `(ℂ*)^σ × B` that extend to holomorphic functions on
`{z | zᵢ ≠ 0 for i ∈ I} × B`, homogeneous of degree `d` in `z`. -/
def homogeneousAnalyticParam (I : Finset σ) : AddSubgroup (coordTorus σ → B → ℂ) where
  carrier := {h | ∃ F : (σ ⊕ τ → ℂ) → ℂ, (∀ w ∈ paramCone I B, AnalyticAt ℂ F w) ∧
    (∀ c : ℂ, c ≠ 0 → ∀ z ∈ coordCone I, ∀ y ∈ B, F (Sum.elim (c • z) y) = c ^ d * F (Sum.elim z y)) ∧
      ∀ (z : coordTorus σ) (y : B), h z y = F (Sum.elim z.1 y.1)}
  zero_mem' := ⟨0, fun _ _ ↦ analyticAt_const, by simp, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro h h' ⟨F, hF, hFd, hFh⟩ ⟨F', hF', hFd', hFh'⟩
    refine ⟨F + F', fun z hz ↦ (hF z hz).add (hF' z hz), fun c hc z hz y hy ↦ ?_, fun z y ↦ ?_⟩
    · simp only [Pi.add_apply, hFd c hc z hz y hy, hFd' c hc z hz y hy, mul_add]
    · simp only [Pi.add_apply, hFh, hFh']
  neg_mem' := by
    rintro h ⟨F, hF, hFd, hFh⟩
    refine ⟨-F, fun z hz ↦ (hF z hz).neg, fun c hc z hz y hy ↦ ?_, fun z y ↦ ?_⟩
    · simp only [Pi.neg_apply, hFd c hc z hz y hy, mul_neg]
    · simp only [Pi.neg_apply, hFh]

variable {d B}

omit [DecidableEq σ] in
lemma analyticAt_sumElim (z : σ → ℂ) (y : τ → ℂ) : AnalyticAt ℂ (fun z : σ → ℂ ↦ (Sum.elim z y : σ ⊕ τ → ℂ)) z := by
  refine AnalyticAt.pi fun k ↦ ?_
  rcases k with k | k
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) k).analyticAt z
  · exact analyticAt_const

omit [DecidableEq σ] in
/-- For fixed `y` we get a homogeneous holomorphic function without parameters. -/
lemma slice_mem {I : Finset σ} {h : coordTorus σ → B → ℂ} (hh : h ∈ homogeneousAnalyticParam d B I) (y : B) :
    (fun z ↦ h z y) ∈ homogeneousAnalytic σ d I := by
  obtain ⟨F, hF, hFd, hFh⟩ := hh
  refine ⟨fun z ↦ F (Sum.elim z y.1), fun z hz ↦ ?_, fun c hc z hz ↦ hFd c hc z hz y.1 y.2, fun z ↦ hFh z y⟩
  exact AnalyticAt.comp (g := F) (hF _ (sumElim_mem_paramCone hz y.2)) (analyticAt_sumElim z y.1)

omit [DecidableEq σ] in
lemma homogeneousAnalyticParam_mono {I J : Finset σ} (h : I ⊆ J) :
    homogeneousAnalyticParam d B I ≤ homogeneousAnalyticParam d B J := by
  rintro f ⟨F, hF, hFd, hFf⟩
  exact ⟨F, fun z hz ↦ hF z (paramCone_anti h B hz), fun c hc z hz ↦ hFd c hc z (coordCone_anti h hz), hFf⟩

/-- The Laurent projector `Pⱼ` for functions with parameters. -/
def torusLaurentProjParam (j : σ) (h : coordTorus σ → B → ℂ) : coordTorus σ → B → ℂ :=
  fun z y ↦ torusLaurentProj σ j (fun z' ↦ h z' y) z

omit [Fintype σ] [Fintype τ] in
lemma laurentProj_sumElim (F : (σ ⊕ τ → ℂ) → ℂ) [DecidableEq (σ ⊕ τ)] (j : σ) (z : σ → ℂ) (y : τ → ℂ) :
    laurentProj (Sum.inl j) F (Sum.elim z y) = laurentProj j (fun z ↦ F (Sum.elim z y)) z := by
  have h (ζ : ℂ) : Function.update (Sum.elim z y : σ ⊕ τ → ℂ) (Sum.inl j) ζ =
      Sum.elim (Function.update z j ζ) y := by
    funext k
    rcases k with k | k
    · by_cases hk : k = j
      · subst hk
        simp
      · simp [hk]
    · simp
  simp only [laurentProj, laurentPlus, Sum.elim_inl, h]

/-- `Pⱼ` maps the functions on `{z | zᵢ ≠ 0 for i ∈ I} × B` to functions on the same set without the condition
`zⱼ ≠ 0`. -/
theorem torusLaurentProjParam_mem (hB : IsOpen B) {I : Finset σ} (j : σ) {h : coordTorus σ → B → ℂ}
    (hh : h ∈ homogeneousAnalyticParam d B I) :
    torusLaurentProjParam j h ∈ homogeneousAnalyticParam d B (I.erase j) := by
  classical
  obtain ⟨F, hF, hFd, hFh⟩ := hh
  refine ⟨laurentProj (Sum.inl j) F, fun w hw ↦ ?_, fun c hc z hz y hy ↦ ?_, fun z y ↦ ?_⟩
  · refine analyticAt_laurentProj (isOpen_paramCone (I.erase j) hB) (fun v hv t ↦ ⟨?_, ?_⟩) (fun v hv hvj ↦ ?_) hw
    · rw [update_comp_inl]
      exact update_mem_coordCone (Finset.notMem_erase j I) hv.1 t
    · rw [update_comp_inr]
      exact hv.2
    · exact hF v ⟨mem_coordCone_of_mem_erase hv.1 hvj, hv.2⟩
  · rw [laurentProj_sumElim, laurentProj_sumElim]
    exact laurentProj_smul_coordCone (I := I) (F := fun z ↦ F (Sum.elim z y))
      (fun z hz ↦ AnalyticAt.comp (g := F) (hF _ (sumElim_mem_paramCone hz hy)) (analyticAt_sumElim z y))
      (fun c hc z hz ↦ hFd c hc z hz y hy) j hc hz
  · rw [laurentProj_sumElim]
    exact laurentProj_torusExtend (fun z ↦ hFh z y) j z

variable (d) in
/-- The Laurent projector `Pⱼ` on the homogeneous holomorphic functions on `(ℂ*)^σ × B`. -/
def torusProjParam (hB : IsOpen B) (j : σ) :
    homogeneousAnalyticParam (σ := σ) d B Finset.univ →+ homogeneousAnalyticParam (σ := σ) d B Finset.univ :=
  AddMonoidHom.mk'
    (fun t ↦ ⟨torusLaurentProjParam j t, homogeneousAnalyticParam_mono (Finset.erase_subset j _)
      (torusLaurentProjParam_mem hB j t.2)⟩)
    fun t t' ↦ Subtype.ext (funext fun z ↦ funext fun y ↦
      congrFun (torusLaurentProj_add j (slice_mem t.2 y) (slice_mem t'.2 y)) z)

/-- The slice of a function for fixed `y`. -/
def paramSlice (y : B) (t : homogeneousAnalyticParam (σ := σ) d B Finset.univ) :
    homogeneousAnalytic σ d Finset.univ :=
  ⟨fun z ↦ t.1 z y, slice_mem t.2 y⟩

lemma paramSlice_torusProjParam (hB : IsOpen B) (j : σ) (y : B)
    (t : homogeneousAnalyticParam (σ := σ) d B Finset.univ) :
    paramSlice y (torusProjParam d hB j t) = torusProj σ d j (paramSlice y t) :=
  rfl

omit [DecidableEq σ] in
lemma ext_paramSlice {t t' : homogeneousAnalyticParam (σ := σ) d B Finset.univ}
    (h : ∀ y, paramSlice y t = paramSlice y t') : t = t' :=
  Subtype.ext (funext fun z ↦ funext fun y ↦ congrFun (congrArg Subtype.val (h y)) z)

theorem torusProjParam_mem (hB : IsOpen B) {I : Finset σ} (j : σ)
    {t : homogeneousAnalyticParam (σ := σ) d B Finset.univ}
    (ht : (t : coordTorus σ → B → ℂ) ∈ homogeneousAnalyticParam d B I) :
    (torusProjParam d hB j t : coordTorus σ → B → ℂ) ∈ homogeneousAnalyticParam d B (I.erase j) :=
  torusLaurentProjParam_mem hB j ht

theorem torusProjParam_eq_self (hB : IsOpen B) {I : Finset σ} {j : σ} (hj : j ∉ I)
    {t : homogeneousAnalyticParam (σ := σ) d B Finset.univ}
    (ht : (t : coordTorus σ → B → ℂ) ∈ homogeneousAnalyticParam d B I) : torusProjParam d hB j t = t :=
  ext_paramSlice fun y ↦ torusProj_eq_self (t := paramSlice y t) hj (slice_mem ht y)

theorem torusProjParam_torusProjParam (hB : IsOpen B) (j : σ)
    (t : homogeneousAnalyticParam (σ := σ) d B Finset.univ) :
    torusProjParam d hB j (torusProjParam d hB j t) = torusProjParam d hB j t :=
  ext_paramSlice fun y ↦ torusProj_torusProj j (paramSlice y t)

theorem torusProjParam_comm (hB : IsOpen B) (i j : σ) (t : homogeneousAnalyticParam (σ := σ) d B Finset.univ) :
    torusProjParam d hB i (torusProjParam d hB j t) = torusProjParam d hB j (torusProjParam d hB i t) :=
  ext_paramSlice fun y ↦ torusProj_comm i j (paramSlice y t)

/-- If `-#σ < d < 0`, a homogeneous function of degree `d` on `(ℂ*)^σ` with only negative exponents is `0`. -/
theorem eq_zero_of_torusProj_eq_zero (hd : -(Fintype.card σ : ℤ) < d) (hd₀ : d < 0) {t : homogeneousAnalytic σ d Finset.univ}
    (ht : ∀ j, torusProj σ d j t = 0) : t = 0 := by
  obtain ⟨F, hF, hFd, hFt⟩ := t.2
  have hT : ∀ z : σ → ℂ, (∀ k, z k ≠ 0) → z ∈ coordCone (Finset.univ : Finset σ) := fun z hz k _ ↦ hz k
  have hP : ∀ j, ∀ z : σ → ℂ, (∀ k, z k ≠ 0) → laurentProj j F z = 0 := fun j z hz ↦ by
    have := congrArg (fun s : homogeneousAnalytic σ d Finset.univ ↦ (s : coordTorus σ → ℂ) ⟨z, hz⟩) (ht j)
    rw [← torusProj_apply_eq hFt ⟨z, hz⟩]
    exact this
  obtain ⟨P, hP₁, hP₂, -, hP₃⟩ := exists_eq_eval_inv_of_laurentProj_eq_zero (fun z hz ↦ hF z (hT z hz)) hP
    (d := d) (fun c hc z hz ↦ hFd c hc z (hT z hz))
  have hP0 : P = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
    have h₁ : m.degree = (-d).toNat := by
      have := hP₁ (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.degree_eq_weight_one (R := ℕ)]
      exact this
    have h₂ : Fintype.card σ ≤ m.degree := by
      rw [Finsupp.degree_eq_sum, Fintype.card, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun k _ ↦ hP₂ m hm k
    omega
  refine Subtype.ext (funext fun z ↦ ?_)
  rw [hFt z, hP₃ z z.2, hP0, map_zero]
  rfl

omit [DecidableEq σ] in
/-- If `d < 0`, an entire homogeneous function of degree `d` is `0`. -/
theorem homogeneousAnalytic_empty_eq_bot (hd : d < 0) : homogeneousAnalytic σ d ∅ = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun h hh ↦ ?_
  classical
  obtain ⟨ℓ, hℓ, rfl⟩ := homogeneousAnalytic_empty_le hh
  have : ℓ.coeff = 0 := by
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro μ hμ
    obtain ⟨h₁, h₂⟩ := hℓ hμ
    have : 0 ≤ ∑ i, μ i := Finset.sum_nonneg fun i _ ↦ h₂ i (Finset.notMem_empty i)
    omega
  have hℓ0 : ℓ = 0 := AddMonoidAlgebra.coeff_injective this
  rw [hℓ0, map_zero]

theorem eq_zero_of_torusProjParam_eq_zero (hB : IsOpen B) (hd : -(Fintype.card σ : ℤ) < d) (hd₀ : d < 0)
    {t : homogeneousAnalyticParam (σ := σ) d B Finset.univ} (ht : ∀ j, torusProjParam d hB j t = 0) : t = 0 :=
  ext_paramSlice fun y ↦ (eq_zero_of_torusProj_eq_zero hd hd₀ fun j ↦ by
    rw [← paramSlice_torusProjParam hB, ht j]
    rfl).trans rfl

omit [DecidableEq σ] in
theorem eq_zero_of_mem_empty (hd : d < 0) {h : coordTorus σ → B → ℂ}
    (hh : h ∈ homogeneousAnalyticParam d B ∅) : h = 0 :=
  funext fun z ↦ funext fun y ↦ by
    have := slice_mem hh y
    rw [homogeneousAnalytic_empty_eq_bot hd, AddSubgroup.mem_bot] at this
    exact congrFun this z

end AnalyticGeometry
