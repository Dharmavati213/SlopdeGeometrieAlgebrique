/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.RingTheory.Cech.GradedSubcomplex
import StacksFrontier.RingTheory.LocalCohomology.FinitenessAnnihilatorCriterion
import StacksFrontier.RingTheory.LocalCohomology.HigherDegree.CohomologyWithSupportComparison
import StacksFrontier.RingTheory.LocalCohomology.CechModel

/-!
# Local cohomology of a graded module, one degree at a time

Let `R` be a graded ring, `M` a graded `R`-module, and `f₁, …, f_r` homogeneous elements of positive degree, which
generate the ideal `I`. The Čech complex of the `fᵢ` computes the cohomology of `M` with support in `V(I)`, and it is a
direct sum of complexes, one for each degree `e`.

* `exists_cechD_eq_pow_smul`: if the part of degree `e` is exact at one place for all `e` outside a bounded interval,
  then a power of each `fᵢ` kills the cohomology at this place.
* `finite_localCohomologyWithSupportIn_of_cechD`: if this holds at the places `1, …, n`, if `R` is noetherian and if
  `M` is of finite type, then the cohomology of `M` with support in `V(I)` is of finite type in the degrees `≤ n`.
-/

noncomputable section

universe u

open CategoryTheory Limits

attribute [local instance] instVAddNatIntGradedLocalizedModule HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXII

section Graded

variable {R : Type u} [CommRing R] {r : ℕ} (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] {M : Type u}
  [AddCommGroup M] [Module R M] (𝒨 : ℤ → AddSubgroup M) [DirectSum.Decomposition 𝒨]
  [SetLike.GradedSMul 𝒜 𝒨] (f : Fin r → R) {c : Fin r → ℕ}

omit [DirectSum.Decomposition 𝒨] in
/-- A homogeneous element of degree `d` raises the degree of a fraction by `d`. -/
theorem smul_mem_gradedPiece_add {g : R} {d' : ℕ} (hg : g ∈ 𝒜 d') {a : R} {d : ℕ} (ha : a ∈ 𝒜 d) {e : ℤ}
    {y : LocalizedModule.Away g M} (hy : y ∈ Stacks.GradedLocalization.gradedPiece 𝒜 𝒨 g e) :
    a • y ∈ Stacks.GradedLocalization.gradedPiece 𝒜 𝒨 g (e + d) := by
  obtain ⟨n, x, hx, rfl⟩ := (Stacks.GradedLocalization.mem_gradedPiece_iff 𝒜 𝒨 hg e y).1 hy
  rw [LocalizedModule.smul'_mk]
  refine Stacks.GradedLocalization.mk_mem_gradedPiece 𝒜 𝒨 hg ?_
  have h := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := 𝒨) ha hx
  have hd : (d +ᵥ (e + n • (d' : ℤ)) : ℤ) = e + d + n • (d' : ℤ) := by
    change (d : ℤ) + _ = _
    ring
  rwa [hd] at h

variable (hc : ∀ i, f i ∈ 𝒜 (c i))

omit [DirectSum.Decomposition 𝒨] in
include hc in
/-- A homogeneous element of degree `d` raises the degree of a Čech cochain by `d`. -/
theorem smul_mem_gradedCechTerm_add {a : R} {d : ℕ} (ha : a ∈ 𝒜 d) {e : ℤ} {p : ℕ}
    {z : Cech.cechTerm f M p} (hz : z ∈ Cech.gradedCechTerm 𝒜 𝒨 f e p) :
    a • z ∈ Cech.gradedCechTerm 𝒜 𝒨 f (e + d) p := by
  rw [Cech.mem_gradedCechTerm] at hz ⊢
  intro s
  exact smul_mem_gradedPiece_add 𝒜 𝒨
    (SetLike.prod_mem_graded 𝒜 c f fun i _ ↦ hc i) ha (hz s)

include hc in
/-- Suppose that every cocycle of degree `e` is a coboundary, if `e < -a` or `e > b`. Then `fᵢ ^ (a + b + 1)` sends
every cocycle to a coboundary, if the degree of `fᵢ` is positive. -/
theorem exists_cechD_eq_pow_smul (p a b : ℕ)
    (h : ∀ e : ℤ, (e < -a ∨ (b : ℤ) < e) → ∀ z ∈ Cech.gradedCechTerm 𝒜 𝒨 f e (p + 1),
      Cech.cechD f M (p + 1) z = 0 → ∃ w, Cech.cechD f M p w = z)
    (i : Fin r) (hi : 0 < c i) (z : Cech.cechTerm f M (p + 1)) (hz : Cech.cechD f M (p + 1) z = 0) :
    ∃ w, Cech.cechD f M p w = f i ^ (a + b + 1) • z := by
  classical
  obtain ⟨t, y, hy, -, rfl⟩ := Cech.exists_sum_mem_gradedCechTerm 𝒜 𝒨 f hc (p + 1) z
  rw [map_sum] at hz
  have hd : ∀ e ∈ t, Cech.cechD f M (p + 1) (y e) = 0 := fun e he ↦
    Cech.eq_zero_of_sum_mem_gradedCechTerm_eq_zero 𝒜 𝒨 f hc (p + 1 + 1) t
      (fun e ↦ Cech.cechD f M (p + 1) (y e))
      (fun e _ ↦ Cech.cechD_mem_gradedCechTerm 𝒜 𝒨 f hc e (p + 1) (hy e)) hz he
  have key : ∀ e : ℤ, ∃ w, e ∈ t → Cech.cechD f M p w = f i ^ (a + b + 1) • y e := by
    intro e
    by_cases he : e ∈ t
    · rcases lt_or_ge e (-a) with hlt | hge
      · obtain ⟨w, hw⟩ := h e (Or.inl hlt) (y e) (hy e) (hd e he)
        exact ⟨f i ^ (a + b + 1) • w, fun _ ↦ by rw [map_smul, hw]⟩
      · have hmem := smul_mem_gradedCechTerm_add 𝒜 𝒨 f hc
          (SetLike.pow_mem_graded (a + b + 1) (hc i)) (hy e)
        have h1 : ((a + b + 1 : ℕ) : ℤ) ≤ (((a + b + 1) • c i : ℕ) : ℤ) := by
          rw [smul_eq_mul]
          exact_mod_cast Nat.le_mul_of_pos_right _ hi
        have hlt : (b : ℤ) < e + (((a + b + 1) • c i : ℕ) : ℤ) := by omega
        obtain ⟨w, hw⟩ := h _ (Or.inr hlt) _ hmem (by rw [map_smul, hd e he, smul_zero])
        exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ absurd h he⟩
  choose w hw using key
  refine ⟨∑ e ∈ t, w e, ?_⟩
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun e he ↦ hw e he

end Graded

section Finite

/-- If every cocycle multiplied by `a` is a coboundary, then `a` kills the cohomology. -/
theorem mem_annihilator_homology {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℕ)
    (p : ℕ) (a : R)
    (h : ∀ z : K.X (p + 1), (K.d (p + 1) (p + 2)).hom z = 0 → ∃ w : K.X p, (K.d p (p + 1)).hom w = a • z) :
    a ∈ Module.annihilator R (K.homology (p + 1)) := by
  rw [Module.mem_annihilator]
  intro ξ
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (p + 1))).1 inferInstance ξ
  have hz : (K.d (p + 1) (p + 2)).hom ((K.iCycles (p + 1)).hom z) = 0 := by
    have := K.iCycles_d (p + 1) (p + 2)
    exact congrArg (fun φ ↦ φ.hom z) this
  obtain ⟨w, hw⟩ := h _ hz
  have hw' : (K.toCycles p (p + 1)).hom w = a • z := by
    refine (ModuleCat.mono_iff_injective (K.iCycles (p + 1))).1 inferInstance ?_
    have h1 := congrArg (fun φ ↦ φ.hom w) (K.toCycles_i p (p + 1))
    exact h1.trans (hw.trans (map_smul (K.iCycles (p + 1)).hom a z).symm)
  have h0 := congrArg (fun φ ↦ φ.hom w) (K.toCycles_comp_homologyπ p (p + 1))
  have h2 : (K.homologyπ (p + 1)).hom ((K.toCycles p (p + 1)).hom w) = 0 := h0
  rw [hw', map_smul] at h2
  exact h2

/-- Let `R` be noetherian, `M` of finite type, and `I` the ideal generated by `f₁, …, f_r`. Suppose that, at the places
`1, …, n` of the Čech complex, a power of each `fᵢ` sends all cocycles to coboundaries. Then the cohomology of `M` with
support in `V(I)` is of finite type in the degrees `≤ n`. -/
theorem finite_localCohomologyWithSupportIn_of_cechD {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] {r : ℕ} (f : Fin r → R) (I : Ideal R)
    (hI : Ideal.span (Set.range f) = I) (n N : ℕ)
    (h : ∀ p < n, ∀ i, ∀ z : Cech.cechTerm f M (p + 1), Cech.cechD f M (p + 1) z = 0 →
      ∃ w, Cech.cechD f M p w = f i ^ N • z) (j : ℤ) (hj : j ≤ n) :
    Module.Finite R (Stacks.LocalCohomology.localCohomologyWithSupportIn.{u, u} R
      (PrimeSpectrum.zeroLocus (I : Set R))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M)) j) := by
  have hfin : Module.Finite R (ModuleCat.of R M) := inferInstanceAs (Module.Finite R M)
  have hIFG : I.FG := IsNoetherian.noetherian I
  let H : ℤ → ModuleCat.{u} R := fun j ↦ Stacks.LocalCohomology.localCohomologyWithSupportIn.{u, u} R
      (PrimeSpectrum.zeroLocus (I : Set R))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M)) j
  -- each of them is killed by a power of `I`
  have key : ∀ p : ℕ, p ≤ n → ∃ e : ℕ, I ^ e ≤ Module.annihilator R (H p) := by
    intro p hp
    rcases p with _ | p
    · have h0 := (Stacks.LocalCohomology.finite_localCohomologyWithSupportIn_iff_exists_pow_annihilator.{u, u}
        R I (ModuleCat.of R M) 0).1 fun i hi ↦
          Stacks.LocalCohomology.finite_localCohomologyWithSupportIn_of_nonpos.{u, u} R _
            (ModuleCat.of R M) i (by exact_mod_cast hi)
      obtain ⟨e, he⟩ := h0
      exact ⟨e, he 0 le_rfl⟩
    · refine Ideal.exists_pow_le_of_le_radical_of_fg (hI ▸ Ideal.span_le.2 ?_) hIFG
      rintro _ ⟨i, rfl⟩
      refine ⟨N, ?_⟩
      let e₁ : H (p + 1 : ℕ) ≅ Stacks.LocalCohomology.localCohomologyModule R I hIFG (ModuleCat.of R M)
          ((p + 1 : ℕ) : ℤ) :=
        Stacks.LocalCohomology.localCohomologyWithSupportInIsoLocalCohomologyModule R I hIFG
          (ModuleCat.of R M) ((p + 1 : ℕ) : ℤ)
      let e₂ := Stacks.LocalCohomology.localCohomologyIsoExtendedCechHomology f (ModuleCat.of R M) I hIFG hI
          ((p + 1 : ℕ) : ℤ)
      let e₃ : (Stacks.LocalCohomology.extendedCechComplex f (ModuleCat.of R M)).homology ((p + 1 : ℕ) : ℤ) ≅
          (Cech.cechComplex f (ModuleCat.of R M : Type u)).homology (p + 1) :=
        HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat rfl
      have hmem := mem_annihilator_homology (Cech.cechComplex f (ModuleCat.of R M : Type u)) p (f i ^ N)
        fun z hz ↦ by
          have h1 : ((Cech.cechComplex f (ModuleCat.of R M : Type u)).d (p + 1) (p + 2)).hom =
              Cech.cechD f M (p + 1) := by
            rw [Cech.cechComplex_d]; rfl
          have h2 : ((Cech.cechComplex f (ModuleCat.of R M : Type u)).d p (p + 1)).hom =
              Cech.cechD f M p := by
            rw [Cech.cechComplex_d]; rfl
          rw [h1] at hz
          obtain ⟨w, hw⟩ := h p (by omega) i z hz
          exact ⟨w, by rw [h2]; exact hw⟩
      exact (LinearEquiv.annihilator_eq (e₁ ≪≫ e₂ ≪≫ e₃).toLinearEquiv).ge hmem
  choose! e he using key
  refine (Stacks.LocalCohomology.finite_localCohomologyWithSupportIn_iff_exists_pow_annihilator.{u, u}
    R I (ModuleCat.of R M) n).2 ⟨(Finset.range (n + 1)).sup e, fun i hi ↦ ?_⟩ j hj
  rcases lt_or_ge i 0 with hneg | hpos
  · have hz := Stacks.LocalCohomology.isZero_localCohomologyWithSupportIn_of_neg.{u, u}
      (PrimeSpectrum.zeroLocus (I : Set R)) (ModuleCat.of R M) i hneg
    intro a _
    rw [Module.mem_annihilator]
    intro m
    exact (ModuleCat.subsingleton_of_isZero hz).elim _ _
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    have hp : p ≤ n := by exact_mod_cast hi
    exact (Ideal.pow_le_pow_right (Finset.le_sup (f := e) (Finset.mem_range.2 (by omega)))).trans (he p hp)

end Finite

end SGA.SGA2.ExposeXII
