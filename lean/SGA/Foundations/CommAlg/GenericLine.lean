/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# A general line through a point meets a hypersurface without tangency

Let `Q ∈ ℂ[x₁, …, x_N]` be squarefree and `p` a point such that `Q(p) ≠ 0` or some partial derivative of `Q` does
not vanish at `p`. Then for some `v ≠ 0` the polynomial `t ↦ Q(p + t v)` has simple roots and the same degree as
`Q` (`MvPolynomial.exists_line_separable`).

Proof: if the square of `h(V, t)` divides `Q(p + t V)`, then `h(V, a)` is constant for every `a ≠ 0`, because
`Q(p + a V)` is squarefree. So `h` is a constant times a power of `t`, and `t²` does not divide `Q(p + t V)` by the
hypothesis at `p`. By Gauss's lemma `Q(p + t V)` is squarefree over the field `ℂ(V)`, hence separable.
-/

open Polynomial

namespace MvPolynomial

variable {σ : Type*}

/-- The polynomial `t ↦ Q(p + t v)` over a `ℂ`-algebra `R`, for `p` and `v` with coordinates in `R`. -/
noncomputable def lineHom {R : Type*} [CommRing R] [Algebra ℂ R] (p v : σ → R) :
    MvPolynomial σ ℂ →ₐ[ℂ] R[X] :=
  aeval fun i => Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X

theorem eval_lineHom {R : Type*} [CommRing R] [Algebra ℂ R] (p v : σ → R) (Q : MvPolynomial σ ℂ) (a : R) :
    (lineHom p v Q).eval a = aeval (fun i => p i + v i * a) Q := by
  have h : ((Polynomial.aeval a).restrictScalars ℂ : R[X] →ₐ[ℂ] R).comp (lineHom p v) =
      aeval fun i => p i + v i * a := by
    ext i
    simp [lineHom]
  rw [← h]
  simp

theorem map_lineHom {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S)
    (p v : σ → R) (Q : MvPolynomial σ ℂ) :
    (lineHom p v Q).map (f : R →+* S) = lineHom (fun i => f (p i)) (fun i => f (v i)) Q := by
  have h : (Polynomial.mapAlgHom f).comp (lineHom p v) =
      lineHom (fun i => f (p i)) (fun i => f (v i)) := by
    ext i
    simp [lineHom]
  rw [← h]
  rfl

/-- The derivative of `Q(p + t v)`. -/
theorem derivative_lineHom {R : Type*} [CommRing R] [Algebra ℂ R] [Fintype σ] (p v : σ → R)
    (Q : MvPolynomial σ ℂ) :
    derivative (lineHom p v Q) = ∑ i, lineHom p v (pderiv i Q) * Polynomial.C (v i) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [lineHom]
  | add P Q hP hQ => simp [hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P i hP =>
    classical
    have hX : derivative (lineHom p v (X i : MvPolynomial σ ℂ)) = Polynomial.C (v i) := by
      simp [lineHom]
    have h1 : ∀ j, lineHom p v (pderiv j (P * X i)) * Polynomial.C (v j) =
        lineHom p v (pderiv j P) * Polynomial.C (v j) * lineHom p v (X i) +
          lineHom p v P * (if j = i then Polynomial.C (v i) else 0) := by
      intro j
      rw [pderiv_mul, map_add, map_mul, map_mul, pderiv_X, add_mul]
      congr 1
      · ring
      · by_cases hj : j = i
        · subst hj
          simp
        · simp [hj, Ne.symm hj]
    rw [map_mul, derivative_mul, hP, hX, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib,
      Finset.sum_mul, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]

/-- If `Q(p) ≠ 0` or some partial derivative does not vanish at `p`, then `t²` does not divide `Q(p + t V)`, with
`V` the variables. -/
theorem not_X_sq_dvd_lineHom [Fintype σ] (p : σ → ℂ) (Q : MvPolynomial σ ℂ)
    (hp : eval p Q ≠ 0 ∨ ∃ i, eval p (pderiv i Q) ≠ 0) :
    ¬ (Polynomial.X * Polynomial.X : (MvPolynomial σ ℂ)[X]) ∣
      lineHom (fun i => (C (p i) : MvPolynomial σ ℂ)) X Q := by
  rintro ⟨k, hk⟩
  have h0 : (lineHom (fun i => (C (p i) : MvPolynomial σ ℂ)) X Q).eval 0 = C (eval p Q) := by
    rw [eval_lineHom]
    have h : (aeval fun i => (C (p i) : MvPolynomial σ ℂ) + X i * 0) =
        (Algebra.ofId ℂ (MvPolynomial σ ℂ)).comp (aeval p) := by
      ext i
      simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq]
    rw [h]
    simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_eq_eval]
  rcases hp with hp | ⟨i, hp⟩
  · rw [hk] at h0
    simp only [Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at h0
    exact hp ((C_injective _ _ (h0.symm.trans C_0.symm) :))
  · have h1 : (derivative (lineHom (fun i => (C (p i) : MvPolynomial σ ℂ)) X Q)).eval 0 =
        ∑ j, C (eval p (pderiv j Q)) * X j := by
      rw [derivative_lineHom, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_lineHom]
      have h : (aeval fun i => (C (p i) : MvPolynomial σ ℂ) + X i * 0) =
          (Algebra.ofId ℂ (MvPolynomial σ ℂ)).comp (aeval p) := by
        ext i
        simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq]
      rw [h]
      simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_eq_eval]
    rw [hk] at h1
    have h2 : (derivative (Polynomial.X * Polynomial.X * k : (MvPolynomial σ ℂ)[X])).eval 0 = 0 := by
      simp [derivative_mul]
    rw [h2] at h1
    classical
    have h3 := congrArg (eval (Pi.single i 1 : σ → ℂ)) h1
    rw [map_zero, map_sum, Finset.sum_eq_single i] at h3
    · simp at h3
      exact hp h3.symm
    · intro j _ hj
      simp [hj]
    · simp

/-- Translation and dilation, as an automorphism of the polynomial ring. -/
noncomputable def affineEquiv (p : σ → ℂ) (a : ℂ) (ha : a ≠ 0) :
    MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ :=
  AlgEquiv.ofAlgHom (aeval fun i => C (p i) + X i * C a)
    (aeval fun i => C a⁻¹ * (X i - C (p i)))
    (by
      ext i
      simp only [AlgHom.comp_apply, aeval_X, map_mul, map_sub, AlgHom.id_apply, algHom_C,
        MvPolynomial.algebraMap_eq]
      rw [add_sub_cancel_left, mul_comm (X i), ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul])
    (by
      ext i
      simp only [AlgHom.comp_apply, aeval_X, map_mul, map_add, AlgHom.id_apply, algHom_C,
        MvPolynomial.algebraMap_eq]
      rw [mul_right_comm, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul, add_sub_cancel])

/-- If the square of `h` divides `Q(p + t V)`, then `h` does not depend on `t`. -/
theorem natDegree_eq_zero_of_sq_dvd_lineHom [Fintype σ] (p : σ → ℂ) (Q : MvPolynomial σ ℂ)
    (hQ : Squarefree Q) (hp : eval p Q ≠ 0 ∨ ∃ i, eval p (pderiv i Q) ≠ 0)
    (h : (MvPolynomial σ ℂ)[X])
    (hh : h * h ∣ lineHom (fun i => (C (p i) : MvPolynomial σ ℂ)) X Q) : h.natDegree = 0 := by
  classical
  -- the values of `h` at constants `a ≠ 0` are nonzero constants
  have hunit : ∀ a : ℂ, a ≠ 0 → IsUnit (h.eval (C a)) := by
    intro a ha
    have h1 : h.eval (C a) * h.eval (C a) ∣ affineEquiv p a ha Q := by
      obtain ⟨k, hk⟩ := hh
      refine ⟨k.eval (C a), ?_⟩
      rw [← Polynomial.eval_mul, ← Polynomial.eval_mul, ← hk, eval_lineHom]
      rfl
    have h2 : (affineEquiv p a ha).symm (h.eval (C a)) * (affineEquiv p a ha).symm (h.eval (C a)) ∣ Q := by
      have := map_dvd (affineEquiv p a ha).symm h1
      rwa [map_mul, AlgEquiv.symm_apply_apply] at this
    have h3 := (hQ _ h2).map (affineEquiv p a ha)
    rwa [AlgEquiv.apply_symm_apply] at h3
  -- hence the coefficients of `h` are constants
  have hcoeff : ∀ i, h.coeff i = C (coeff 0 (h.coeff i)) := by
    intro i
    ext α
    rw [coeff_C]
    split_ifs with hα
    · rw [← hα]
    · let g : ℂ[X] := ∑ j ∈ h.support, Polynomial.monomial j (coeff α (h.coeff j))
      have hg : ∀ a : ℂ, a ≠ 0 → g.eval a = 0 := by
        intro a ha
        obtain ⟨-, hdeg⟩ := isUnit_iff_totalDegree_of_isReduced.1 (hunit a ha)
        have h1 : coeff α (h.eval (C a)) = 0 := by
          rw [totalDegree_eq_zero_iff_eq_C.1 hdeg, coeff_C, ite_eq_right hα]
        rw [Polynomial.eval_eq_sum, Polynomial.sum, coeff_sum] at h1
        rw [Polynomial.eval_finsetSum, ← h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.eval_monomial, ← C_pow, mul_comm (h.coeff j), coeff_C_mul, mul_comm]
      have hg0 : g = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot g ?_
        refine Set.Infinite.mono (s := {0}ᶜ) (fun a ha => hg a ha) ?_
        exact (Set.finite_singleton (0 : ℂ)).infinite_compl
      have h3 := congrArg (fun q => Polynomial.coeff q i) hg0
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
        Finset.sum_ite_eq', Polynomial.mem_support_iff] at h3
      by_cases hi : h.coeff i = 0
      · rw [hi, coeff_zero]
      · simpa [hi] using h3
  let h0 : ℂ[X] := ∑ j ∈ h.support, Polynomial.monomial j (coeff 0 (h.coeff j))
  have hh0 : h = h0.map (C : ℂ →+* MvPolynomial σ ℂ) := by
    ext1 i
    rw [Polynomial.coeff_map, hcoeff i]
    congr 1
    simp only [h0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Polynomial.mem_support_iff]
    by_cases hi : h.coeff i = 0
    · simp [hi]
    · simp [hi]
  have hdeg : h.natDegree = h0.natDegree := by
    rw [hh0]
    exact Polynomial.natDegree_map_eq_of_injective (C_injective σ ℂ) h0
  by_contra hne
  have hne0 : h0.degree ≠ 0 := fun h' => hne (hdeg.trans (Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 h'.le))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root h0 hne0
  have ha0 : a = 0 := by
    by_contra ha0
    have h1 := hunit a ha0
    rw [hh0, Polynomial.eval_map, Polynomial.eval₂_at_apply, ha.eq_zero, C_0] at h1
    exact not_isUnit_zero h1
  subst ha0
  have h2 : (Polynomial.X : ℂ[X]) ∣ h0 := by
    have := Polynomial.dvd_iff_isRoot.2 ha
    rwa [Polynomial.C_0, sub_zero] at this
  have h3 : (Polynomial.X : (MvPolynomial σ ℂ)[X]) ∣ h := by
    rw [hh0]
    have := Polynomial.map_dvd (C : ℂ →+* MvPolynomial σ ℂ) h2
    rwa [Polynomial.map_X] at this
  exact not_X_sq_dvd_lineHom p Q hp ((mul_dvd_mul h3 h3).trans hh)

/-- `Q(p + t V)` is separable over the field of rational functions in `V`. -/
theorem separable_map_lineHom [Fintype σ] (p : σ → ℂ) (Q : MvPolynomial σ ℂ)
    (hQ : Squarefree Q) (hp : eval p Q ≠ 0 ∨ ∃ i, eval p (pderiv i Q) ≠ 0) :
    ((lineHom (fun i => (C (p i) : MvPolynomial σ ℂ)) X Q).map
      (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)))).Separable := by
  classical
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  let _ : NormalizationMonoid R := Classical.arbitrary _
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let φ : R[X] := lineHom (fun i => (C (p i) : R)) X Q
  have hφ0 : φ ≠ 0 := by
    intro h
    apply not_X_sq_dvd_lineHom p Q hp
    change _ ∣ φ
    rw [h]
    exact dvd_zero _
  change (φ.map (algebraMap R K)).Separable
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hφK : φ.map (algebraMap R K) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hφ0
  refine PerfectField.separable_iff_squarefree.2 fun g hg => ?_
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hg
    exact hφK (zero_dvd_iff.1 hg)
  -- a primitive polynomial over `R` which is proportional to `g`
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) g
  let h₀ : R[X] := IsLocalization.integerNormalization (nonZeroDivisors R) g
  have hb0 : algebraMap R K (b : R) ≠ 0 := by
    have : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hbM
    exact fun h' => this (hinj (h'.trans (map_zero _).symm))
  have hh₀ : h₀.map (algebraMap R K) = Polynomial.C (algebraMap R K b) * g := by
    rw [hb]
    ext1 i
    simp [Algebra.smul_def]
  have hh₀0 : h₀ ≠ 0 := by
    intro h'
    rw [h', Polynomial.map_zero] at hh₀
    exact mul_ne_zero (Polynomial.C_ne_zero.2 hb0) hg0 hh₀.symm
  have hcont : algebraMap R K h₀.content ≠ 0 := by
    have : h₀.content ≠ 0 := fun h' => hh₀0 (Polynomial.content_eq_zero_iff.1 h')
    exact fun h' => this (hinj (h'.trans (map_zero _).symm))
  have hprim : Polynomial.C (algebraMap R K h₀.content) * h₀.primPart.map (algebraMap R K) =
      Polynomial.C (algebraMap R K b) * g := by
    rw [← hh₀, ← Polynomial.map_C, ← Polynomial.map_mul, ← Polynomial.eq_C_content_mul_primPart]
  have hunitC : ∀ c : K, c ≠ 0 → IsUnit (Polynomial.C c : K[X]) := fun c hc =>
    Polynomial.isUnit_C.2 hc.isUnit
  have hassoc : Associated (h₀.primPart.map (algebraMap R K)) g := by
    refine (associated_unit_mul_left _ _ (hunitC _ hcont)).symm.trans ?_
    rw [hprim]
    exact associated_unit_mul_left _ _ (hunitC _ hb0)
  have hdvd : (h₀.primPart * h₀.primPart).map (algebraMap R K) ∣ φ.primPart.map (algebraMap R K) := by
    have h1 : Associated (φ.primPart.map (algebraMap R K)) (φ.map (algebraMap R K)) := by
      have hc : algebraMap R K φ.content ≠ 0 := by
        have : φ.content ≠ 0 := fun h' => hφ0 (Polynomial.content_eq_zero_iff.1 h')
        exact fun h' => this (hinj (h'.trans (map_zero _).symm))
      refine (associated_unit_mul_left _ _ (hunitC _ hc)).symm.trans ?_
      rw [← Polynomial.map_C, ← Polynomial.map_mul, ← Polynomial.eq_C_content_mul_primPart]
      exact Associated.refl _
    rw [Polynomial.map_mul, h1.dvd_iff_dvd_right, (hassoc.mul_mul hassoc).dvd_iff_dvd_left]
    exact hg
  have hsq : h₀.primPart * h₀.primPart ∣ φ :=
    (((Polynomial.isPrimitive_primPart h₀).mul
      (Polynomial.isPrimitive_primPart h₀)).dvd_of_fraction_map_dvd_fraction_map (K := K)
      hdvd).trans (Polynomial.primPart_dvd φ)
  have hdeg := natDegree_eq_zero_of_sq_dvd_lineHom p Q hQ hp _ hsq
  have hgdeg : g.natDegree = 0 := by
    rw [← Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hassoc),
      Polynomial.natDegree_map_eq_of_injective hinj, hdeg]
  rw [Polynomial.natDegree_eq_zero] at hgdeg
  obtain ⟨c, rfl⟩ := hgdeg
  exact hunitC c fun h' => hg0 (by rw [h', Polynomial.C_0])

theorem coeff_mul_eq_of_natDegree_le {R : Type*} [CommRing R] {f g : R[X]} {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    (f * g).coeff (m + n) = f.coeff m * g.coeff n := by
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hf hg]

/-- The degree of `Q(p + t v)` is at most the degree of `Q`, and the coefficient in that degree is the value at
`v` of the part of highest degree. -/
theorem lineHom_degree {R : Type*} [CommRing R] [Algebra ℂ R] (p v : σ → R) (Q : MvPolynomial σ ℂ) (d : ℕ)
    (hd : Q.totalDegree ≤ d) :
    (lineHom p v Q).natDegree ≤ d ∧
      (lineHom p v Q).coeff d = aeval v (homogeneousComponent d Q) := by
  classical
  have hmon : ∀ (α : σ →₀ ℕ) (c : ℂ), (lineHom p v (monomial α c)).natDegree ≤ α.degree ∧
      (lineHom p v (monomial α c)).coeff α.degree = aeval v (monomial α c) := by
    intro α
    induction α using Finsupp.induction with
    | zero =>
      intro c
      simp [lineHom, ← C_apply, Polynomial.algebraMap_apply]
    | single_add i n α hi hn ih =>
      intro c
      have h1 : (monomial (Finsupp.single i n + α) c : MvPolynomial σ ℂ) = X i ^ n * monomial α c := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have h2 : (lineHom p v (X i : MvPolynomial σ ℂ)).natDegree ≤ 1 := by
        simp only [lineHom, aeval_X]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
      have h3 : (lineHom p v (X i : MvPolynomial σ ℂ)).coeff 1 = v i := by
        simp [lineHom]
      have h4 : (lineHom p v (X i : MvPolynomial σ ℂ) ^ n).natDegree ≤ n := by
        refine (Polynomial.natDegree_pow_le_of_le n h2).trans ?_
        simp
      have h5 : (lineHom p v (X i : MvPolynomial σ ℂ) ^ n).coeff n = v i ^ n := by
        have := Polynomial.coeff_pow_of_natDegree_le (m := n) h2
        rwa [mul_one, h3] at this
      have hdeg : (Finsupp.single i n + α).degree = n + α.degree := by
        simp [map_add]
      rw [h1, map_mul, map_pow, hdeg]
      refine ⟨(Polynomial.natDegree_mul_le).trans (add_le_add h4 (ih c).1), ?_⟩
      rw [coeff_mul_eq_of_natDegree_le h4 (ih c).1, h5, (ih c).2]
      simp
  have hsum : lineHom p v Q = ∑ α ∈ Q.support, lineHom p v (monomial α (coeff α Q)) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
  have hle : ∀ α ∈ Q.support, α.degree ≤ d := fun α hα => (le_totalDegree hα).trans hd
  constructor
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα => ((hmon α _).1).trans (hle α hα)
  · rw [hsum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α hα => ?_
    split_ifs with h
    · rw [← h, (hmon α _).2]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (((hmon α _).1).trans_lt (lt_of_le_of_ne (hle α hα) h))

/-- Let `Q` be squarefree, and `Q(p) ≠ 0` or some partial derivative of `Q` nonzero at `p`. Then there is a direction
`v ≠ 0` such that `t ↦ Q(p + t v)` has simple roots, and the part of `Q` of highest degree does not vanish at `v`. -/
theorem exists_line_separable [Fintype σ] [Nonempty σ] (p : σ → ℂ) (Q : MvPolynomial σ ℂ)
    (hQ : Squarefree Q) (hp : eval p Q ≠ 0 ∨ ∃ i, eval p (pderiv i Q) ≠ 0) :
    ∃ v : σ → ℂ, v ≠ 0 ∧ eval v (homogeneousComponent Q.totalDegree Q) ≠ 0 ∧
      (lineHom p v Q).Separable := by
  classical
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  let φ : R[X] := lineHom (fun i => (C (p i) : R)) X Q
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R _
  obtain ⟨a, b, hab⟩ : (φ.map (algebraMap R K)).Separable := separable_map_lineHom p Q hQ hp
  -- clear denominators
  obtain ⟨s, hsM, hs⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨t, htM, ht⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  let a' : R[X] := IsLocalization.integerNormalization (nonZeroDivisors R) a
  let b' : R[X] := IsLocalization.integerNormalization (nonZeroDivisors R) b
  have key : Polynomial.C (t : R) * a' * φ + Polynomial.C (s : R) * b' * derivative φ =
      Polynomial.C ((s : R) * t) := by
    apply Polynomial.map_injective _ hinj
    have hs' : a'.map (algebraMap R K) =
        Polynomial.C (algebraMap R K s) * a := by
      rw [hs]
      ext1 i
      simp [Algebra.smul_def]
    have ht' : b'.map (algebraMap R K) =
        Polynomial.C (algebraMap R K t) * b := by
      rw [ht]
      ext1 i
      simp [Algebra.smul_def]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      hs', ht', Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, map_mul, Polynomial.C_mul]
    rw [← Polynomial.derivative_map]
    linear_combination (Polynomial.C (algebraMap R K s) *
      Polynomial.C (algebraMap R K t)) * hab
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have htop : homogeneousComponent Q.totalDegree Q ≠ 0 := by
    obtain ⟨α, hα, hdeg⟩ := Finset.exists_mem_eq_sup Q.support (support_nonempty.2 hQ0)
      (fun α => α.sum fun _ e => e)
    intro h
    have h1 := congrArg (coeff α) h
    rw [coeff_homogeneousComponent, coeff_zero, ite_eq_left] at h1
    · exact (mem_support_iff.1 hα) h1
    · rw [totalDegree, hdeg]
      rfl
  have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero hsM
  have ht0 : (t : R) ≠ 0 := nonZeroDivisors.ne_zero htM
  let i₀ : σ := Classical.arbitrary σ
  have hprod : (s : R) * t * homogeneousComponent Q.totalDegree Q * X i₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 ht0) htop) (X_ne_zero i₀)
  obtain ⟨v, hv⟩ : ∃ v : σ → ℂ, eval v ((s : R) * t * homogeneousComponent Q.totalDegree Q * X i₀) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hprod (MvPolynomial.funext fun v => by rw [hcon v, map_zero])
  rw [map_mul, map_mul, map_mul, eval_X] at hv
  refine ⟨v, fun h => hv ?_, fun h => hv ?_, ?_⟩
  · have : v i₀ = 0 := by rw [h]; rfl
    rw [this, mul_zero]
  · rw [h, mul_zero, zero_mul]
  · have hmap : φ.map ((aeval v : R →ₐ[ℂ] ℂ) : R →+* ℂ) = lineHom p v Q := by
      rw [map_lineHom]
      congr 2
      · funext i
        exact (MvPolynomial.aeval_C v (p i)).trans rfl
      · funext i
        exact MvPolynomial.aeval_X v i
    have h1 := congrArg (Polynomial.map ((aeval v : R →ₐ[ℂ] ℂ) : R →+* ℂ)) key
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, hmap] at h1
    have hc : ((aeval v : R →ₐ[ℂ] ℂ) : R →+* ℂ) ((s : R) * t) ≠ 0 := by
      intro h
      apply hv
      have h' : eval v (s : R) * eval v (t : R) = 0 := by
        rw [← map_mul, ← MvPolynomial.aeval_eq_eval]
        exact h
      rw [h', zero_mul, zero_mul]
    let f : R →+* ℂ := ((aeval v : R →ₐ[ℂ] ℂ) : R →+* ℂ)
    let c : ℂ := f ((s : R) * t)
    have h1' : (Polynomial.C (t : R)).map f * a'.map f * lineHom p v Q +
        (Polynomial.C (s : R)).map f * b'.map f * derivative (lineHom p v Q) = Polynomial.C c :=
      h1.trans (Polynomial.map_C f)
    refine ⟨Polynomial.C c⁻¹ * ((Polynomial.C (t : R)).map f * a'.map f),
      Polynomial.C c⁻¹ * ((Polynomial.C (s : R)).map f * b'.map f), ?_⟩
    have h2 : Polynomial.C c⁻¹ * Polynomial.C c = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
    linear_combination Polynomial.C c⁻¹ * h1' + h2

end MvPolynomial
