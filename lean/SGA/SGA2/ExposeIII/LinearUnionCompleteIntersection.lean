/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIII.SetTheoreticIntersection
import SGA.SGA2.ExposeIII.UnionOfSubspaces
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# SGA 2, III.3.10, the two halves put together

Let `X` be the union of two complementary linear subspaces of dimensions `p, q ≥ 2` in `k^{p+q}`. SGA says that
`X` is not a complete intersection at the origin, even as a set. Here this is proved for the embedding of `X` in
`k^{p+q}`: in the regular local ring `R` of `k^{p+q}` at the origin, no sequence `x₁, …, x_c` with
`dim R/(x₁, …, x_c) + c = dim R` cuts out `X` as a set.

The proof puts together `ringKrullDim_quotient_lt_two_of_radical_eq` (`SetTheoreticIntersection`), which gives
`dim R/(x₁, …, x_c) < 2`, and a chain of three primes of `R` containing the ideal of `X`, which gives `≥ 2`.
-/

universe u

open IsLocalRing MvPolynomial

namespace SGA.SGA2.ExposeIII

attribute [local instance] isPrime_span_X_image

variable {σ : Type u} (k : Type u) [Field k] (s : Set σ)

/-- **SGA 2 III.3.10, second paragraph**: the union `X` of the two complementary linear subspaces `X_i = 0`
(`i ∈ s`) and `X_i = 0` (`i ∉ s`) of `k^σ`, of dimensions `q = |σ - s| ≥ 2` and `p = |s| ≥ 2`, is not a complete
intersection at the origin, even as a set. Precisely: in the local ring `R` of `k^σ` at the origin (a regular
local ring), there is no list `x₁, …, x_c` of elements of the maximal ideal with
`dim R/(x₁, …, x_c) + c = dim R` and `√(x₁, …, x_c) = √(I₁ ∩ I₂)`, where `I₁`, `I₂` are the ideals of the two
subspaces.

How this differs from SGA: SGA says this for every embedding of `X` in a regular scheme; here the embedding is
the one in `k^σ`. (For another embedding, `ringKrullDim_quotient_lt_two_of_radical_eq` still applies, once the
two pieces of `X` and the dimension of `X` at the origin are known in it.) -/
theorem not_exists_setTheoreticCompleteIntersection_linearUnion [Finite σ] (hs : s.Nontrivial)
    (hs' : sᶜ.Nontrivial) :
    ¬ ∃ xs : List (Localization.AtPrime (Ideal.span ((X : σ → MvPolynomial σ k) '' Set.univ))),
      (∀ x ∈ xs, x ∈ maximalIdeal (Localization.AtPrime (Ideal.span ((X : σ → MvPolynomial σ k) '' Set.univ)))) ∧
      ringKrullDim (Localization.AtPrime (Ideal.span ((X : σ → MvPolynomial σ k) '' Set.univ)) ⧸
          Ideal.ofList xs) + xs.length =
        ringKrullDim (Localization.AtPrime (Ideal.span ((X : σ → MvPolynomial σ k) '' Set.univ))) ∧
      (Ideal.ofList xs).radical =
        ((Ideal.span ((X : σ → MvPolynomial σ k) '' s)).map (algebraMap _ _) ⊓
          (Ideal.span ((X : σ → MvPolynomial σ k) '' sᶜ)).map (algebraMap _ _)).radical := by
  rintro ⟨xs, hxs, hdim, hrad⟩
  let P (t : Set σ) : Ideal (MvPolynomial σ k) := Ideal.span ((X : σ → MvPolynomial σ k) '' t)
  let R := Localization.AtPrime (P Set.univ)
  let ι := algebraMap (MvPolynomial σ k) R
  have hle (t : Set σ) : P t ≤ P Set.univ := Ideal.span_mono (Set.image_mono (Set.subset_univ t))
  have hdisj (t : Set σ) : Disjoint ((P Set.univ).primeCompl : Set (MvPolynomial σ k)) (P t) :=
    Set.disjoint_left.2 fun _ hx hxt ↦ hx (hle t hxt)
  have hprime (t : Set σ) : ((P t).map ι).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (P Set.univ).primeCompl R _ (isPrime_span_X_image k t) (hdisj t)
  have hunder (t : Set σ) : ((P t).map ι).comap ι = P t :=
    IsLocalization.under_map_of_isPrime_disjoint (P Set.univ).primeCompl R (isPrime_span_X_image k t) (hdisj t)
  have hmem {t : Set σ} {i : σ} : ι (X i) ∈ (P t).map ι ↔ i ∈ t := by
    rw [← Ideal.mem_comap, hunder t]
    refine ⟨fun h ↦ ?_, fun h ↦ Ideal.subset_span ⟨i, h, rfl⟩⟩
    by_contra hi
    exact X_notMem_span_X_image k t hi h
  have hmono {t t' : Set σ} (h : t ⊆ t') : (P t).map ι ≤ (P t').map ι :=
    Ideal.map_mono (Ideal.span_mono (Set.image_mono h))
  have hlt' {t t' : Set σ} {i : σ} (h : t ⊆ t') (hi : i ∈ t') (hi' : i ∉ t) : (P t).map ι < (P t').map ι :=
    lt_of_le_of_ne (hmono h) fun heq ↦ hi' (hmem.1 (heq ▸ hmem.2 hi))
  obtain ⟨a, ha, b, hb, hab⟩ := hs
  obtain ⟨c, hc, -, -, -⟩ := hs'
  have hrad₂ : ((P s).map ι ⊓ (P sᶜ).map ι).radical ≤ (P sᶜ).map ι :=
    (Ideal.radical_mono inf_le_right).trans (hprime sᶜ).radical.le
  have hrad₁ : ((P s).map ι ⊓ (P sᶜ).map ι).radical ≤ (P s).map ι :=
    (Ideal.radical_mono inf_le_left).trans (hprime s).radical.le
  have hsup : maximalIdeal R ≤ ((P s).map ι ⊔ (P sᶜ).map ι).radical := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_sup]
    refine le_trans (le_of_eq ?_) Ideal.le_radical
    congr 1
    change P Set.univ = P s ⊔ P sᶜ
    simp only [P, ← Ideal.span_union, ← Set.image_union, Set.union_compl_self]
  have h₁ : ¬ (P s).map ι ≤ (Ideal.ofList xs).radical := by
    rw [hrad]
    intro h
    have := hrad₂ (h (hmem.2 ha))
    exact (hmem.1 this) ha
  have h₂ : ¬ (P sᶜ).map ι ≤ (Ideal.ofList xs).radical := by
    rw [hrad]
    intro h
    have := hrad₁ (h (hmem.2 hc))
    exact hc (hmem.1 this)
  have hlt := ringKrullDim_quotient_lt_two_of_radical_eq R xs hxs hdim _ _ hrad hsup h₁ h₂
  -- a chain of three primes containing `(x₁, …, x_c)`
  have hJ {t : Set σ} (ht : sᶜ ⊆ t) : Ideal.ofList xs ≤ (P t).map ι :=
    Ideal.le_radical.trans (hrad ▸ hrad₂.trans (hmono ht))
  have h₀₁ : sᶜ ⊆ insert a sᶜ := Set.subset_insert _ _
  have h₀₂ : sᶜ ⊆ insert b (insert a sᶜ) := h₀₁.trans (Set.subset_insert _ _)
  let pt (t : Set σ) (ht : sᶜ ⊆ t) : PrimeSpectrum.zeroLocus (R := R) (Ideal.ofList xs) :=
    ⟨⟨(P t).map ι, hprime t⟩, hJ ht⟩
  have hc₁ : pt sᶜ subset_rfl < pt (insert a sᶜ) h₀₁ :=
    hlt' h₀₁ (Set.mem_insert _ _) (fun h ↦ h ha)
  have hc₂ : pt (insert a sᶜ) h₀₁ < pt (insert b (insert a sᶜ)) h₀₂ :=
    hlt' (Set.subset_insert _ _) (Set.mem_insert _ _) (by
      rintro (h | h)
      · exact hab h.symm
      · exact h hb)
  have hge : ((2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.ofList xs) := by
    rw [ringKrullDim_quotient]
    refine Order.le_krullDim_iff.2 ⟨LTSeries.mk 2 ![pt sᶜ subset_rfl, pt _ h₀₁, pt _ h₀₂]
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_), rfl⟩
    fin_cases i
    · exact hc₁
    · exact hc₂
  exact lt_irrefl (2 : WithBot ℕ∞) (by simpa using lt_of_le_of_lt hge hlt)

end SGA.SGA2.ExposeIII
