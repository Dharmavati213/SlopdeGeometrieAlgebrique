/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Dimension.FiniteType
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# General sections without common zero (used for XI.1.4)

Let `E ⊇ k` be a field of transcendence degree `≤ n + 1`, `k` algebraically closed, let
`(P_i)`, `(R_i)` be two finite families of `E` indexed by the same set, and `t ∈ E`. They define a
rational map from a model of `E` to a product of two projective spaces and the line. For
`C : ι → k` and `c ∈ k` we look at the section `(∑ Cᵢ Pᵢ) (∑ Cᵢ Rᵢ) (t - c)`.

* `IsGood`: the section has no zero at the centre of a valuation ring;
* `exists_general_sections`: there are `n + 2` sections such that at each valuation ring that
  contains `k` at least one of them is good.

The proof uses Krull's theorem in the ring `k[Pᵢ T₀, Rᵢ T₁, T₂, t T₂]`: each new section raises the
height of the primes that contain all of them.
-/

universe u

open MvPolynomial

namespace SGA.SGA1.ExposeXI

section Good

variable {k E ι : Type*} [Field k] [Field E] [Algebra k E] [Fintype ι]

/-- The linear combination `∑ Cᵢ Pᵢ`. -/
def linComb (P : ι → E) (C : ι → k) : E := ∑ i, C i • P i

/-- At the centre of the valuation ring `O`, the section attached to `C` and `c` has no zero. -/
def IsGood (P R : ι → E) (t : E) (O : ValuationSubring E) (C : ι → k) (c : k) : Prop :=
  linComb P C ≠ 0 ∧ linComb R C ≠ 0 ∧ t - algebraMap k E c ≠ 0 ∧
    (∀ i, P i / linComb P C ∈ O) ∧ (∀ i, R i / linComb R C ∈ O) ∧ (t - algebraMap k E c)⁻¹ ∈ O

/-- In a finite family that is not zero, some member divides all the others in a valuation ring. -/
lemma exists_dvd_all (O : ValuationSubring E) (P : ι → E) (hP : ∃ i, P i ≠ 0) :
    ∃ i₀, P i₀ ≠ 0 ∧ ∀ i, P i / P i₀ ∈ O := by
  obtain ⟨i₁, hi₁⟩ := hP
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ O.valuation (P i))
    ⟨i₁, Finset.mem_univ _⟩
  have h0 : P i₀ ≠ 0 := by
    intro h
    have := hmax i₁ (Finset.mem_univ _)
    rw [h, map_zero, le_zero_iff, map_eq_zero] at this
    exact hi₁ this
  refine ⟨i₀, h0, fun i ↦ ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (hmax i (Finset.mem_univ _)) zero_le

end Good

section Ring

-- All the statements below are about the same ring of sections.
set_option linter.unusedSectionVars false

variable {k E ι : Type u} [Field k] [Field E] [Algebra k E] [Fintype ι] (P R : ι → E) (t : E)

/-- The generators of the ring of sections. -/
noncomputable def sectionGen : ι ⊕ ι ⊕ Bool → MvPolynomial (Fin 3) E
  | .inl i => C (P i) * X 0
  | .inr (.inl i) => C (R i) * X 1
  | .inr (.inr b) => C (if b then t else 1) * X 2

variable (k) in
/-- The ring `k[Pᵢ T₀, Rᵢ T₁, T₂, t T₂]`. -/
noncomputable def sectionRing : Subalgebra k (MvPolynomial (Fin 3) E) :=
  Algebra.adjoin k (Set.range (sectionGen P R t))

lemma sectionGen_mem (x : ι ⊕ ι ⊕ Bool) : sectionGen P R t x ∈ sectionRing k P R t :=
  Algebra.subset_adjoin ⟨x, rfl⟩

/-- The generators, as elements of the ring of sections. -/
noncomputable def sectionGen' (x : ι ⊕ ι ⊕ Bool) : sectionRing k P R t :=
  ⟨sectionGen P R t x, sectionGen_mem P R t x⟩

instance sectionRing_finiteType : Algebra.FiniteType k (sectionRing k P R t) := by
  rw [← Subalgebra.fg_iff_finiteType]
  exact ⟨(Set.finite_range (sectionGen P R t)).toFinset, by
    rw [Set.Finite.coe_toFinset, sectionRing]⟩

instance sectionRing_isNoetherianRing : IsNoetherianRing (sectionRing k P R t) :=
  Algebra.FiniteType.isNoetherianRing k _

/-- A prime of the ring of sections is relevant if it is the prime of a point. -/
def IsRelevant (Q : Ideal (sectionRing k P R t)) : Prop :=
  (∃ i, sectionGen' P R t (.inl i) ∉ Q) ∧ (∃ i, sectionGen' P R t (.inr (.inl i)) ∉ Q) ∧
    ∃ b, sectionGen' P R t (.inr (.inr b)) ∉ Q

variable {P R t}

lemma IsRelevant.mono {Q Q' : Ideal (sectionRing k P R t)} (h : IsRelevant P R t Q')
    (hle : Q ≤ Q') : IsRelevant P R t Q :=
  ⟨h.1.imp fun _ hi h' ↦ hi (hle h'), h.2.1.imp fun _ hi h' ↦ hi (hle h'),
    h.2.2.imp fun _ hi h' ↦ hi (hle h')⟩

variable (P R t)

/-- The three factors of a section. -/
noncomputable def factorP (C : ι → k) : sectionRing k P R t :=
  ∑ i, C i • sectionGen' P R t (.inl i)

/-- The three factors of a section. -/
noncomputable def factorR (C : ι → k) : sectionRing k P R t :=
  ∑ i, C i • sectionGen' P R t (.inr (.inl i))

/-- The three factors of a section. -/
noncomputable def factorT (c : k) : sectionRing k P R t :=
  sectionGen' P R t (.inr (.inr true)) - c • sectionGen' P R t (.inr (.inr false))

/-- The section attached to `C` and `c`. -/
noncomputable def sectionOf (C : ι → k) (c : k) : sectionRing k P R t :=
  factorP P R t C * factorR P R t C * factorT P R t c

/-- A general section does not lie in given relevant primes. -/
lemma exists_section_notMem [Infinite k] (S : Finset (Ideal (sectionRing k P R t)))
    (hS : ∀ Q ∈ S, Q.IsPrime ∧ IsRelevant P R t Q) (x₀ : ι → k) (hx₀ : x₀ ≠ 0) :
    ∃ (C : ι → k) (c : k), ∑ i, C i * x₀ i ≠ 0 ∧ ∀ Q ∈ S, sectionOf P R t C c ∉ Q := by
  classical
  -- the linear conditions on `C`
  let fP : (ι → k) →ₗ[k] sectionRing k P R t :=
    Fintype.linearCombination k fun i ↦ sectionGen' P R t (.inl i)
  let fR : (ι → k) →ₗ[k] sectionRing k P R t :=
    Fintype.linearCombination k fun i ↦ sectionGen' P R t (.inr (.inl i))
  let f0 : (ι → k) →ₗ[k] k := Fintype.linearCombination k x₀
  let T : Finset (Submodule k (ι → k)) := insert (LinearMap.ker f0)
    (S.image (fun Q ↦ (Q.restrictScalars k).comap fP) ∪
      S.image fun Q ↦ (Q.restrictScalars k).comap fR)
  have hT : (⊤ : Submodule k (ι → k)) ∉ T := by
    intro hmem
    rcases Finset.mem_insert.1 hmem with h | h
    · obtain ⟨i, hi⟩ : ∃ i, x₀ i ≠ 0 := by
        by_contra! h0
        exact hx₀ (funext h0)
      have h1 : (Pi.single i 1 : ι → k) ∈ LinearMap.ker f0 := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at h1
      have h2 : f0 (Pi.single i 1) = x₀ i := by
        simp [f0, Fintype.linearCombination_apply_single]
      exact hi (h2.symm.trans h1)
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨Q, hQ, hQT⟩ := Finset.mem_image.1 h
      obtain ⟨i, hi⟩ := (hS Q hQ).2.1
      have h1 : (Pi.single i 1 : ι → k) ∈ (Q.restrictScalars k).comap fP := hQT ▸ Submodule.mem_top
      apply hi
      have h2 : fP (Pi.single i 1) = sectionGen' P R t (.inl i) := by
        simp [fP, Fintype.linearCombination_apply_single]
      rw [← h2]
      exact h1
    · obtain ⟨Q, hQ, hQT⟩ := Finset.mem_image.1 h
      obtain ⟨i, hi⟩ := (hS Q hQ).2.2.1
      have h1 : (Pi.single i 1 : ι → k) ∈ (Q.restrictScalars k).comap fR := hQT ▸ Submodule.mem_top
      apply hi
      have h2 : fR (Pi.single i 1) = sectionGen' P R t (.inr (.inl i)) := by
        simp [fR, Fintype.linearCombination_apply_single]
      rw [← h2]
      exact h1
  have hne := Subspace.biUnion_ne_univ_of_top_notMem hT
  obtain ⟨C, hC⟩ : ∃ C, C ∉ ⋃ p ∈ T, (p : Set (ι → k)) := by
    by_contra! hall
    exact hne (Set.eq_univ_of_forall hall)
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at hC
  -- the condition on `c`
  have hfin : (⋃ Q ∈ S, {c : k | factorT P R t c ∈ Q}).Finite := by
    refine S.finite_toSet.biUnion fun Q hQ ↦ Set.Subsingleton.finite ?_
    intro c hc c' hc'
    by_contra hne
    obtain ⟨-, -, b, hb⟩ := (hS Q hQ).2
    have h1 : sectionGen' P R t (.inr (.inr false)) ∈ Q := by
      have h2 : factorT P R t c - factorT P R t c' ∈ Q := Q.sub_mem hc hc'
      have h3 : factorT P R t c - factorT P R t c' =
          (c' - c) • sectionGen' P R t (.inr (.inr false)) := by
        simp only [factorT, sub_smul]
        ring
      rw [h3] at h2
      have h4 := Q.smul_of_tower_mem ((c' - c)⁻¹) h2
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hne)), one_smul] at h4
    have h5 : sectionGen' P R t (.inr (.inr true)) ∈ Q := by
      have h6 : sectionGen' P R t (.inr (.inr true)) = factorT P R t c +
          c • sectionGen' P R t (.inr (.inr false)) := by
        rw [factorT, sub_add_cancel]
      rw [h6]
      exact Q.add_mem hc (Q.smul_of_tower_mem c h1)
    cases b
    · exact hb h1
    · exact hb h5
  obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq] at hc
  refine ⟨C, c, ?_, fun Q hQ hmem ↦ ?_⟩
  · have := hC (LinearMap.ker f0) (Finset.mem_insert_self _ _)
    rw [LinearMap.mem_ker] at this
    simpa [f0, Fintype.linearCombination_apply] using this
  · have hp := (hS Q hQ).1
    have h1 : factorP P R t C ∉ Q := by
      intro h
      refine hC _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hQ))) ?_
      change fP C ∈ Q
      rwa [Fintype.linearCombination_apply]
    have h2 : factorR P R t C ∉ Q := by
      intro h
      refine hC _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hQ))) ?_
      change fR C ∈ Q
      rwa [Fintype.linearCombination_apply]
    rcases hp.mem_or_mem hmem with h | h
    · rcases hp.mem_or_mem h with h | h
      · exact h1 h
      · exact h2 h
    · exact hc Q hQ h

/-- There are `j` sections such that every relevant prime that contains all of them has height at
least `j`. -/
lemma exists_sections_height [Infinite k] (x₀ : ι → k) (hx₀ : x₀ ≠ 0) (j : ℕ) :
    ∃ (C : Fin j → ι → k) (c : Fin j → k), (∀ s, ∑ i, C s i * x₀ i ≠ 0) ∧
      ∀ Q : Ideal (sectionRing k P R t), Q.IsPrime → IsRelevant P R t Q →
        (∀ s, sectionOf P R t (C s) (c s) ∈ Q) → (j : ℕ∞) ≤ Q.height := by
  classical
  induction j with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun s ↦ s.elim0, fun Q _ _ _ ↦ by simp⟩
  | succ j ih =>
    obtain ⟨C, c, hx, hQ⟩ := ih
    let I : Ideal (sectionRing k P R t) :=
      Ideal.span (Set.range fun s ↦ sectionOf P R t (C s) (c s))
    have hfin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    let S : Finset (Ideal (sectionRing k P R t)) :=
      (hfin.subset (Set.sep_subset I.minimalPrimes (IsRelevant P R t))).toFinset
    have hS (Q) (hQS : Q ∈ S) : Q ∈ I.minimalPrimes ∧ IsRelevant P R t Q := by
      simpa [S] using hQS
    obtain ⟨C', c', hx', hnot⟩ := exists_section_notMem P R t S
      (fun Q hQS ↦ ⟨(hS Q hQS).1.1.1, (hS Q hQS).2⟩) x₀ hx₀
    refine ⟨Fin.snoc (α := fun _ ↦ ι → k) C C', Fin.snoc (α := fun _ ↦ k) c c', fun s ↦ ?_,
      fun Q hp hrel hmem ↦ ?_⟩
    · induction s using Fin.lastCases with
      | last => simpa using hx'
      | cast s => simpa using hx s
    · have hIQ : I ≤ Q := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨s, rfl⟩
        have := hmem s.castSucc
        simpa using this
      obtain ⟨Q', hQ', hle⟩ := Ideal.exists_minimalPrimes_le hIQ
      have hrel' := hrel.mono hle
      have hQ'S : Q' ∈ S := by simpa [S] using ⟨hQ', hrel'⟩
      have hp' : Q'.IsPrime := hQ'.1.1
      have hlast := hmem (Fin.last j)
      simp only [Fin.snoc_last] at hlast
      have hlt : Q' < Q := lt_of_le_of_ne hle fun h ↦ hnot Q' hQ'S (h ▸ hlast)
      have h1 := hQ Q' hp' hrel' fun s ↦ hQ'.1.2 (Ideal.subset_span ⟨s, rfl⟩)
      calc ((j + 1 : ℕ) : ℕ∞) = j + 1 := by push_cast; rfl
        _ ≤ Q'.height + 1 := by gcongr
        _ ≤ Q.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt

/-- The section attached to `C` and `c`, as a polynomial. -/
lemma coe_sectionOf (C : ι → k) (c : k) : (sectionOf P R t C c : MvPolynomial (Fin 3) E) =
    MvPolynomial.C (linComb P C) * X 0 * (MvPolynomial.C (linComb R C) * X 1) *
      (MvPolynomial.C (t - algebraMap k E c) * X 2) := by
  have h1 : (factorP P R t C : MvPolynomial (Fin 3) E) =
      MvPolynomial.C (linComb P C) * X 0 := by
    rw [factorP, linComb, map_sum, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change C i • (MvPolynomial.C (P i) * X 0) = _
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    rfl
  have h2 : (factorR P R t C : MvPolynomial (Fin 3) E) =
      MvPolynomial.C (linComb R C) * X 1 := by
    rw [factorR, linComb, map_sum, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change C i • (MvPolynomial.C (R i) * X 1) = _
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    rfl
  have h3 : (factorT P R t c : MvPolynomial (Fin 3) E) =
      MvPolynomial.C (t - algebraMap k E c) * X 2 := by
    change MvPolynomial.C t * X 2 - c • (MvPolynomial.C 1 * X 2) = _
    rw [map_sub, sub_mul, Algebra.smul_def, map_one, one_mul]
    rfl
  change (factorP P R t C : MvPolynomial (Fin 3) E) * factorR P R t C * factorT P R t c = _
  rw [h1, h2, h3]

/-- The transcendence degree of the ring of sections. -/
lemma ringKrullDim_sectionRing_le {n : ℕ} (htr : Algebra.trdeg k E ≤ n + 1) :
    ringKrullDim (sectionRing k P R t) ≤ (n + 4 : ℕ) := by
  obtain ⟨m, hm, hm'⟩ := Algebra.FiniteType.exists_ringKrullDim_eq_trdeg k
    (A := sectionRing k P R t)
  have h1 : Algebra.trdeg k (sectionRing k P R t) ≤ Algebra.trdeg k (MvPolynomial (Fin 3) E) :=
    trdeg_le_of_injective (sectionRing k P R t).val Subtype.val_injective
  have h2 : Algebra.trdeg k E + Algebra.trdeg E (MvPolynomial (Fin 3) E) =
      Algebra.trdeg k (MvPolynomial (Fin 3) E) := trdeg_add_eq k E
  have h3 : Algebra.trdeg E (MvPolynomial (Fin 3) E) = 3 := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  rw [hm', ← h2, h3] at h1
  have h4 : (m : Cardinal.{u}) ≤ ((n + 4 : ℕ) : Cardinal.{u}) := by
    refine h1.trans ?_
    calc Algebra.trdeg k E + 3 ≤ (n + 1) + 3 := by gcongr
      _ = ((n + 4 : ℕ) : Cardinal.{u}) := by push_cast; ring
  rw [hm]
  exact_mod_cast Nat.cast_le.1 h4

/-- **The prime of a valuation ring**: a valuation ring `O ⊇ k` gives a relevant prime of height at
most `n + 1`, which contains a section if and only if the section is not good. -/
theorem exists_prime_of_valuationSubring {n : ℕ} (htr : Algebra.trdeg k E ≤ n + 1)
    (hP : ∃ i, P i ≠ 0) (hR : ∃ i, R i ≠ 0) (O : ValuationSubring E)
    (hO : ∀ c : k, algebraMap k E c ∈ O) :
    ∃ Q : Ideal (sectionRing k P R t), Q.IsPrime ∧ IsRelevant P R t Q ∧ Q.height ≤ (n + 1 : ℕ) ∧
      ∀ C c, ¬ IsGood P R t O C c → sectionOf P R t C c ∈ Q := by
  classical
  obtain ⟨i₀, hi₀, hPO⟩ := exists_dvd_all O P hP
  obtain ⟨i₁, hi₁, hRO⟩ := exists_dvd_all O R hR
  obtain ⟨b, hb, hbO⟩ := exists_dvd_all O (fun b : Bool ↦ if b then t else 1) ⟨false, by simp⟩
  set μ : Fin 3 → E := ![P i₀, R i₁, if b then t else 1] with hμ
  have hμ0 (j : Fin 3) : μ j ≠ 0 := by
    fin_cases j
    · exact hi₀
    · exact hi₁
    · exact hb
  -- rescaling
  let φ : MvPolynomial (Fin 3) E →ₐ[E] MvPolynomial (Fin 3) E := aeval fun j ↦ C (μ j)⁻¹ * X j
  let κ := IsLocalRing.ResidueField O
  let incl : MvPolynomial (Fin 3) O →+* MvPolynomial (Fin 3) E := MvPolynomial.map O.subtype
  have hincl : Function.Injective incl := MvPolynomial.map_injective _ O.subtype_injective
  -- the image of the ring of sections consists of polynomials over `O`
  have hgen (x : ι ⊕ ι ⊕ Bool) : φ (sectionGen P R t x) ∈ incl.range := by
    rcases x with i | i | b'
    · refine ⟨C ⟨P i / P i₀, hPO i⟩ * X 0, ?_⟩
      simp only [incl, map_mul, map_C, map_X, sectionGen, φ, algHom_C, aeval_X]
      rw [← mul_assoc, MvPolynomial.algebraMap_eq, ← C_mul, ← div_eq_mul_inv]
      rfl
    · refine ⟨C ⟨R i / R i₁, hRO i⟩ * X 1, ?_⟩
      simp only [incl, map_mul, map_C, map_X, sectionGen, φ, algHom_C, aeval_X]
      rw [← mul_assoc, MvPolynomial.algebraMap_eq, ← C_mul, ← div_eq_mul_inv]
      rfl
    · refine ⟨C ⟨_, hbO b'⟩ * X 2, ?_⟩
      simp only [incl, map_mul, map_C, map_X, sectionGen, φ, algHom_C, aeval_X]
      rw [← mul_assoc, MvPolynomial.algebraMap_eq, ← C_mul, ← div_eq_mul_inv]
      rfl
  have hmem (x : sectionRing k P R t) : φ x ∈ incl.range := by
    obtain ⟨x, hx⟩ := x
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact hgen y
    | algebraMap c =>
      refine ⟨C ⟨algebraMap k E c, hO c⟩, ?_⟩
      have h1 : algebraMap k (MvPolynomial (Fin 3) E) c = C (algebraMap k E c) := rfl
      change incl _ = φ (algebraMap k (MvPolynomial (Fin 3) E) c)
      rw [h1]
      simp [incl, φ]
    | add x y _ _ hx hy =>
      change φ (x + y) ∈ _
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      change φ (x * y) ∈ _
      rw [map_mul]
      exact mul_mem hx hy
  let e : MvPolynomial (Fin 3) O ≃+* incl.range :=
    RingEquiv.ofBijective incl.rangeRestrict
      ⟨fun x y h ↦ hincl (congrArg Subtype.val h), incl.rangeRestrict_surjective⟩
  have he (y : incl.range) : incl (e.symm y) = y := congrArg Subtype.val (e.apply_symm_apply y)
  let θ : sectionRing k P R t →+* MvPolynomial (Fin 3) κ :=
    (MvPolynomial.map (IsLocalRing.residue O)).comp ((e.symm : incl.range →+* _).comp
      (((φ : MvPolynomial (Fin 3) E →+* MvPolynomial (Fin 3) E).comp
        (sectionRing k P R t).val.toRingHom).codRestrict incl.range hmem))
  have hθ (x : sectionRing k P R t) (y : MvPolynomial (Fin 3) O) (hxy : incl y = φ x) :
      θ x = MvPolynomial.map (IsLocalRing.residue O) y := by
    have h1 : e.symm ⟨φ x, hmem x⟩ = y := hincl ((he _).trans hxy.symm)
    change MvPolynomial.map (IsLocalRing.residue O) (e.symm ⟨φ x, hmem x⟩) = _
    rw [h1]
  -- the three coordinates
  let g : Fin 3 → sectionRing k P R t := ![sectionGen' P R t (.inl i₀),
    sectionGen' P R t (.inr (.inl i₁)), sectionGen' P R t (.inr (.inr b))]
  have hg (j : Fin 3) : θ (g j) = X j := by
    rw [hθ (g j) (X j), map_X]
    fin_cases j
    · simp only [incl, map_X]
      change _ = φ (C (P i₀) * X 0)
      simp only [φ, map_mul, algHom_C, aeval_X]
      rw [← mul_assoc, MvPolynomial.algebraMap_eq, ← C_mul]
      have : P i₀ * (μ 0)⁻¹ = 1 := mul_inv_cancel₀ hi₀
      rw [this, C_1, one_mul]
      rfl
    · simp only [incl, map_X]
      change _ = φ (C (R i₁) * X 1)
      simp only [φ, map_mul, algHom_C, aeval_X]
      rw [← mul_assoc, MvPolynomial.algebraMap_eq, ← C_mul]
      have : R i₁ * (μ 1)⁻¹ = 1 := mul_inv_cancel₀ hi₁
      rw [this, C_1, one_mul]
      rfl
    · simp only [incl, map_X]
      change _ = φ (C (if b then t else 1) * X 2)
      simp only [φ, map_mul, algHom_C, aeval_X]
      rw [← mul_assoc, MvPolynomial.algebraMap_eq, ← C_mul]
      have : (if b then t else 1) * (μ 2)⁻¹ = 1 := mul_inv_cancel₀ hb
      rw [this, C_1, one_mul]
      rfl
  have hgker (j : Fin 3) : g j ∉ RingHom.ker θ := by
    rw [RingHom.mem_ker, hg]
    exact X_ne_zero j
  have hprime : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
  refine ⟨RingHom.ker θ, hprime, ⟨⟨i₀, hgker 0⟩, ⟨i₁, hgker 1⟩, ⟨b, hgker 2⟩⟩, ?_, ?_⟩
  · -- the height
    have hk (c : k) : θ (algebraMap k (sectionRing k P R t) c) =
        C (IsLocalRing.residue O ⟨algebraMap k E c, hO c⟩) := by
      rw [hθ _ (C ⟨algebraMap k E c, hO c⟩), map_C]
      have h1 : ((algebraMap k (sectionRing k P R t) c : sectionRing k P R t) :
          MvPolynomial (Fin 3) E) = C (algebraMap k E c) := rfl
      rw [h1]
      simp [incl, φ]
    let kκ : k →+* κ := (IsLocalRing.residue O).comp ((algebraMap k E).codRestrict O.toSubring hO)
    have hθg (f : MvPolynomial (Fin 3) k) : θ (aeval g f) = MvPolynomial.map kκ f := by
      induction f using MvPolynomial.induction_on with
      | C c => rw [aeval_C, hk, map_C]; rfl
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
      | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, hg, map_mul, map_X]
    have hind : AlgebraicIndependent k fun j ↦ Ideal.Quotient.mk (RingHom.ker θ) (g j) := by
      rw [algebraicIndependent_iff]
      intro f hf
      have h1 : Ideal.Quotient.mk (RingHom.ker θ) (aeval g f) = 0 := by
        rw [← hf]
        exact (aeval_algebraMap_apply (sectionRing k P R t ⧸ RingHom.ker θ) g f).symm
      rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, hθg] at h1
      exact MvPolynomial.map_injective kκ kκ.injective (h1.trans (map_zero _).symm)
    have h3 := hind.lift_cardinalMk_le_trdeg
    obtain ⟨m, hm, hm'⟩ := Algebra.FiniteType.exists_ringKrullDim_eq_trdeg k
      (A := sectionRing k P R t ⧸ RingHom.ker θ)
    rw [hm'] at h3
    have h4 : 3 ≤ m := by simpa using h3
    have h5 := Algebra.FiniteType.height_add_ringKrullDim_quotient k (RingHom.ker θ)
    rw [hm] at h5
    have h6 := ringKrullDim_sectionRing_le (k := k) P R t htr
    rw [← h5] at h6
    have h7 : (RingHom.ker θ).height + (m : ℕ∞) ≤ ((n + 4 : ℕ) : ℕ∞) :=
      WithBot.coe_le_coe.1 h6
    have h8 : (RingHom.ker θ).height ≠ ⊤ := by
      intro htop
      rw [htop, top_add, top_le_iff] at h7
      exact ENat.natCast_ne_top _ h7
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 h8
    rw [← ha] at h7 ⊢
    have h9 : a + m ≤ n + 4 := by exact_mod_cast h7
    exact_mod_cast (show a ≤ n + 1 by omega)
  · -- the sections
    intro A c hbad
    have hPm (i) : P i * (P i₀)⁻¹ ∈ O := by rw [← div_eq_mul_inv]; exact hPO i
    have hRm (i) : R i * (R i₁)⁻¹ ∈ O := by rw [← div_eq_mul_inv]; exact hRO i
    have hs (c : k) {x : E} (hx : x ∈ O) : c • x ∈ O := by
      rw [Algebra.smul_def]
      exact mul_mem (hO c) hx
    have hx0 : linComb P A / P i₀ ∈ O := by
      rw [div_eq_mul_inv, linComb, Finset.sum_mul]
      exact sum_mem fun i _ ↦ by
        rw [smul_mul_assoc]
        exact hs _ (hPm i)
    have hx1 : linComb R A / R i₁ ∈ O := by
      rw [div_eq_mul_inv, linComb, Finset.sum_mul]
      exact sum_mem fun i _ ↦ by
        rw [smul_mul_assoc]
        exact hs _ (hRm i)
    have hx2 : (t - algebraMap k E c) / (if b then t else 1) ∈ O := by
      have h1 := hbO true
      have h2 := hbO false
      simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
      rw [sub_div]
      refine sub_mem h1 ?_
      rw [div_eq_mul_one_div]
      exact mul_mem (hO c) h2
    rw [RingHom.mem_ker, hθ _ (C ⟨_, hx0⟩ * X 0 * (C ⟨_, hx1⟩ * X 1) * (C ⟨_, hx2⟩ * X 2))]
    · simp only [map_mul, map_C, map_X]
      by_contra hne
      apply hbad
      -- each factor is a unit
      have hu {x : E} (hx : x ∈ O) (h : IsLocalRing.residue O ⟨x, hx⟩ ≠ 0) : x⁻¹ ∈ O ∧ x ≠ 0 := by
        rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          not_not] at h
        obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 h
        have hy' : x * (y : E) = 1 := congrArg Subtype.val hy
        refine ⟨?_, left_ne_zero_of_mul_eq_one hy'⟩
        rw [← eq_inv_of_mul_eq_one_right hy']
        exact y.2
      obtain ⟨h0, h0'⟩ := hu hx0 fun h ↦ hne (by rw [h]; simp)
      obtain ⟨h1, h1'⟩ := hu hx1 fun h ↦ hne (by rw [h]; simp)
      obtain ⟨h2, h2'⟩ := hu hx2 fun h ↦ hne (by rw [h]; simp)
      rw [inv_div] at h0 h1 h2
      have e0 : linComb P A ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at h0')
      have e1 : linComb R A ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at h1')
      have e2 : t - algebraMap k E c ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at h2')
      refine ⟨e0, e1, e2, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · have := mul_mem (hPO i) h0
        rwa [div_mul_div_cancel₀ hi₀] at this
      · have := mul_mem (hRO i) h1
        rwa [div_mul_div_cancel₀ hi₁] at this
      · have h3 := hbO false
        simp only [Bool.false_eq_true, ite_false] at h3
        have := mul_mem h3 h2
        rwa [div_mul_div_cancel₀ hb, one_div] at this
    · rw [coe_sectionOf]
      simp only [incl, map_mul, map_C, map_X, φ, algHom_C, aeval_X, MvPolynomial.algebraMap_eq]
      have e0 : C (O.subtype ⟨_, hx0⟩) = (C (linComb P A) * C (μ 0)⁻¹ : MvPolynomial (Fin 3) E) := by
        rw [← C_mul, ← div_eq_mul_inv]; rfl
      have e1 : C (O.subtype ⟨_, hx1⟩) = (C (linComb R A) * C (μ 1)⁻¹ : MvPolynomial (Fin 3) E) := by
        rw [← C_mul, ← div_eq_mul_inv]; rfl
      have e2 : C (O.subtype ⟨_, hx2⟩) =
          (C (t - algebraMap k E c) * C (μ 2)⁻¹ : MvPolynomial (Fin 3) E) := by
        rw [← C_mul, ← div_eq_mul_inv]; rfl
      rw [e0, e1, e2]
      ring

/-- **General sections without common zero**: there are `n + 2` sections such that at each
valuation ring that contains `k` at least one of them is good. Moreover the linear forms can be
chosen not to vanish at a given point `x₀`. -/
theorem exists_general_sections [Infinite k] {n : ℕ} (htr : Algebra.trdeg k E ≤ n + 1)
    (hP : ∃ i, P i ≠ 0) (hR : ∃ i, R i ≠ 0) (x₀ : ι → k) (hx₀ : x₀ ≠ 0) :
    ∃ (C : Fin (n + 2) → ι → k) (c : Fin (n + 2) → k), (∀ s, ∑ i, C s i * x₀ i ≠ 0) ∧
      ∀ O : ValuationSubring E, (∀ a : k, algebraMap k E a ∈ O) →
        ∃ s, IsGood P R t O (C s) (c s) := by
  obtain ⟨C, c, hx, hQ⟩ := exists_sections_height P R t x₀ hx₀ (n + 2)
  refine ⟨C, c, hx, fun O hO ↦ ?_⟩
  by_contra! hbad
  obtain ⟨Q, hp, hrel, hht, hmem⟩ := exists_prime_of_valuationSubring P R t htr hP hR O hO
  have h1 := (hQ Q hp hrel fun s ↦ hmem _ _ (hbad s)).trans hht
  have h2 : n + 2 ≤ n + 1 := by exact_mod_cast h1
  omega

end Ring

end SGA.SGA1.ExposeXI
