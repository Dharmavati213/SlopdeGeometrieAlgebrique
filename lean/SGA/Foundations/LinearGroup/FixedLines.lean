/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import SGA.Foundations.LinearGroup.LieKolchin

/-!
# Borel's fixed point theorem for closed cones

Let `k` be an algebraically closed field.

* `MvPolynomial.IsZariskiClosed.finite_affine_part`: a closed cone which meets a hyperplane only in `0` has finitely many points in the parallel affine
  hyperplane. (A closed set of a projective space which does not meet a hyperplane is finite.)
* `exists_fixed_line`: **Borel's fixed point theorem**, for closed sets of a projective space. Let `Γ` be a solvable group that is irreducible (connected),
  with a homomorphism to `GL n k`. Every closed stable cone that is not `0` contains an eigenvector of `Γ`.
-/

open MvPolynomial Matrix

namespace MvPolynomial

variable {k : Type*} [Field k] {σ : Type*}

/-- The value of a homogeneous polynomial at a multiple of a point. -/
lemma IsHomogeneous.eval_smul_eq {p : MvPolynomial σ k} {d : ℕ} (hp : p.IsHomogeneous d) (c : k) (z : σ → k) : eval (c • z) p = c ^ d * eval z p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have h1 : ∑ i ∈ m.support, m i = d := by
    rw [← hp (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma eval_smul_eq_sum (f : MvPolynomial σ k) (c : k) (z : σ → k) {L : ℕ} (hL : f.totalDegree < L) :
    eval (c • z) f = ∑ i ∈ Finset.range L, eval z (homogeneousComponent i f) * c ^ i := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ ↦ ((homogeneousComponent_isHomogeneous i f).eval_smul_eq c z).trans (mul_comm _ _)).trans ?_
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hL)) fun i _ hi ↦ ?_
  rw [homogeneousComponent_eq_zero i f (by rw [Finset.mem_range] at hi; lia), map_zero, zero_mul]

section Finite

variable [IsAlgClosed k] {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Let `Z` be a closed cone that meets the kernel of a linear form `φ` only in `0`. The coordinates of the points of `Z` with `φ z = 1` satisfy equations
`z j ^ M = h(z)`, where `h` is homogeneous of degree `M - 1`. -/
lemma exists_relation {Z : Set (σ → k)} (hZ : IsZariskiClosed Z) (hcone : ∀ c : k, c ≠ 0 → ∀ z ∈ Z, c • z ∈ Z) (φ : (σ → k) →ₗ[k] k)
    (hφ : ∀ z ∈ Z, φ z = 0 → z = 0) : ∃ M : ℕ, ∀ j, ∃ h : MvPolynomial σ k, h.IsHomogeneous M ∧ ∀ z ∈ Z, φ z = 1 → z j ^ (M + 1) = eval z h := by
  have := IsAlgClosed.instInfinite (K := k)
  let T : MvPolynomial σ k := ∑ j, C (φ (Pi.single j 1)) * X j
  have hT (z : σ → k) : eval z T = φ z := by
    conv_rhs => rw [pi_eq_sum_univ' z, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, eval_C, eval_X, map_smul, smul_eq_mul, mul_comm]
  let K : Ideal (MvPolynomial σ k) := vanishingIdeal k Z ⊔ Ideal.span {T}
  have hX (j : σ) : X j ∈ K.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) K, mem_vanishingIdeal_iff_eval]
    intro z hz
    have h1 (f : MvPolynomial σ k) (hf : f ∈ K) : eval z f = 0 := by
      have h2 := mem_zeroLocus_iff.mp hz f hf
      rwa [aeval_eq_eval] at h2
    have hzZ : z ∈ Z := isZariskiClosed_iff.mp hZ z fun f hf ↦ h1 f (Ideal.mem_sup_left hf)
    have h2 := h1 T (Ideal.mem_sup_right (Ideal.mem_span_singleton_self T))
    rw [hT] at h2
    rw [hφ z hzZ h2, eval_X]
    rfl
  choose N hN using hX
  let M := ∑ j, N j
  refine ⟨M, fun j ↦ ?_⟩
  have h1 : X j ^ (M + 1) ∈ K := K.pow_mem_of_pow_mem (hN j)
    ((Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_succ M))
  obtain ⟨f, hf, g', hg', hfg⟩ := Submodule.mem_sup.mp h1
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hg'
  refine ⟨homogeneousComponent M g, homogeneousComponent_isHomogeneous M g, fun z hz hz1 ↦ ?_⟩
  -- compare the polynomials in the scalar `c`
  let L := max M g.totalDegree + 1
  have hML : M < L := Nat.lt_succ_of_le (le_max_left _ _)
  let P : Polynomial k := ∑ i ∈ Finset.range L, Polynomial.C (eval z (homogeneousComponent i g)) * Polynomial.X ^ (i + 1) -
    Polynomial.C (z j ^ (M + 1)) * Polynomial.X ^ (M + 1)
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun c hc ↦ by
    change P.eval c = 0
    have h2 := congrArg (eval (c • z)) hfg
    rw [map_add, map_mul, hT, map_smul, hz1, mem_vanishingIdeal_iff_eval.mp hf _ (hcone c hc z hz), zero_add, map_pow, eval_X,
      eval_smul_eq_sum g c z (Nat.lt_succ_of_le (le_max_right M g.totalDegree)), smul_eq_mul, mul_one, Pi.smul_apply, smul_eq_mul, mul_pow] at h2
    rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm (z j ^ _),
      ← h2, Finset.sum_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pow_succ, mul_assoc])
  have h3 : P.coeff (M + 1) = eval z (homogeneousComponent M g) - z j ^ (M + 1) := by
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem M (Finset.mem_range.mpr hML) fun i _ hi ↦ by
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by lia)], Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  rw [hP0, Polynomial.coeff_zero] at h3
  exact (sub_eq_zero.mp h3.symm).symm

/-- A closed cone which meets a hyperplane only in `0` has finitely many points in the parallel affine hyperplane. -/
theorem IsZariskiClosed.finite_affine_part {Z : Set (σ → k)} (hZ : IsZariskiClosed Z) (hcone : ∀ c : k, c ≠ 0 → ∀ z ∈ Z, c • z ∈ Z)
    (φ : (σ → k) →ₗ[k] k) (hφ : ∀ z ∈ Z, φ z = 0 → z = 0) : {z | z ∈ Z ∧ φ z = 1}.Finite := by
  obtain ⟨M, hM⟩ := exists_relation hZ hcone φ hφ
  choose h hh hhz using hM
  let Z₁ : Set (σ → k) := {z | z ∈ Z ∧ φ z = 1}
  let J := vanishingIdeal k Z₁
  let A := MvPolynomial σ k ⧸ J
  let π : MvPolynomial σ k →ₐ[k] A := Ideal.Quotient.mkₐ k J
  have hrel (j : σ) : π (X j ^ (M + 1)) = π (h j) := by
    refine Ideal.Quotient.eq.mpr (mem_vanishingIdeal_iff_eval.mpr fun z hz ↦ ?_)
    rw [map_sub, map_pow, eval_X, hhz j z hz.1 hz.2, sub_self]
  -- the monomials of low degree generate the quotient
  let D := Fintype.card σ * M
  let B : Set (σ →₀ ℕ) := {m | m.degree ≤ D}
  let S : Submodule k A := Submodule.span k ((fun m ↦ π (monomial m 1)) '' B)
  have hmon (d : ℕ) : ∀ m : σ →₀ ℕ, m.degree = d → π (monomial m 1) ∈ S := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro m hm
      by_cases hmD : m.degree ≤ D
      · exact Submodule.subset_span ⟨m, hmD, rfl⟩
      · obtain ⟨j, hj⟩ : ∃ j, M + 1 ≤ m j := by
          by_contra hall
          push Not at hall
          refine hmD ?_
          rw [Finsupp.degree_eq_sum]
          refine (Finset.sum_le_sum fun j _ ↦ Nat.le_of_lt_succ (hall j)).trans ?_
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        let m' := m - Finsupp.single j (M + 1)
        have hmm : Finsupp.single j (M + 1) + m' = m := add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hj)
        have hdeg : m.degree = M + 1 + m'.degree := by
          rw [← hmm, map_add, Finsupp.degree_single]
        have h1 : (monomial m 1 : MvPolynomial σ k) = X j ^ (M + 1) * monomial m' 1 := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, hmm, one_mul]
        have h2 : h j * monomial m' 1 = ∑ e ∈ (h j).support, (h j).coeff e • (monomial (e + m') 1 : MvPolynomial σ k) := by
          conv_lhs => rw [(h j).as_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [monomial_mul_monomial, mul_one, smul_monomial, smul_eq_mul, mul_one]
        rw [h1, map_mul, hrel, ← map_mul, h2, map_sum]
        refine sum_mem fun e he ↦ ?_
        rw [map_smul]
        refine S.smul_mem _ (ih (e + m').degree ?_ _ rfl)
        have h3 : e.degree = M := by
          rw [← hh j (mem_support_iff.mp he), Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply]
          simp
        rw [map_add, h3, ← hm, hdeg]
        lia
  have hS : S = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change π p ∈ S
    rw [p.as_sum, map_sum]
    refine sum_mem fun m _ ↦ ?_
    have h1 : monomial m (p.coeff m) = p.coeff m • (monomial m 1 : MvPolynomial σ k) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul]
    exact S.smul_mem _ (hmon _ m rfl)
  have hfin : FiniteDimensional k A := by
    have hB : B.Finite := Finsupp.finite_of_degree_le D
    exact ⟨⟨(hB.image fun m ↦ π (monomial m 1)).toFinset, by
      rw [Set.Finite.coe_toFinset]
      exact hS⟩⟩
  -- the points are maps of algebras to the field
  let ε (z : Z₁) : A →ₐ[k] k := Ideal.Quotient.liftₐ J (aeval z.1) fun f hf ↦ by
    rw [aeval_eq_eval]
    exact mem_vanishingIdeal_iff_eval.mp hf z.1 z.2
  have hε : Function.Injective ε := fun z z' hzz ↦ Subtype.ext (funext fun j ↦ by
    have h1 (z : Z₁) : ε z (π (X j)) = z.1 j := by
      change aeval z.1 (X j) = _
      rw [aeval_X]
    rw [← h1 z, ← h1 z', hzz])
  have hfinH : Finite (A →ₐ[k] k) := inferInstance
  have hZ₁ : Finite Z₁ := Finite.of_injective ε hε
  exact Set.toFinite Z₁

end Finite

end MvPolynomial

/-- **Borel's fixed point theorem**, for closed sets of a projective space: let `Γ` be a solvable group which is irreducible (connected), with a homomorphism
`ρ` to `GL n k`, over an algebraically closed field. A closed cone that is stable under `Γ` and not `0` contains an eigenvector of `Γ`. -/
theorem exists_fixed_line {k : Type*} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {Γ : Type*} [Group Γ] [Group.IsSolvable Γ]
    {ρ : Γ →* GL n k} (hΓ : IsIrreducibleFor ρ (Set.univ : Set Γ)) {Z : Set (n → k)} (hZ : MvPolynomial.IsZariskiClosed Z)
    (hcone : ∀ c : k, c ≠ 0 → ∀ z ∈ Z, c • z ∈ Z) (hst : ∀ g, ∀ z ∈ Z, (ρ g : Matrix n n k) *ᵥ z ∈ Z) (hne : ∃ z ∈ Z, z ≠ 0) :
    ∃ z ∈ Z, z ≠ 0 ∧ ∀ g, ∃ c : k, (ρ g : Matrix n n k) *ᵥ z = c • z := by
  classical
  obtain ⟨x, hx, hd⟩ := exists_flag_of_isSolvable hΓ
  have hxst (g : Γ) (i : ℕ) (u : n → k) (hu : u ∈ flagOf x i) : (ρ g : Matrix n n k) *ᵥ u ∈ flagOf x i := mem_flagStabilizer.mp (hx ⟨g, rfl⟩) i u hu
  -- the first step of the flag which meets `Z`
  have hex : ∃ i, ∃ z ∈ Z, z ∈ flagOf x i ∧ z ≠ 0 := by
    obtain ⟨z, hz, hz0⟩ := hne
    refine ⟨Fintype.card n, z, hz, ?_, hz0⟩
    rw [hd]
    trivial
  obtain ⟨z₀, hz₀, hz₀U, hz₀0⟩ := Nat.find_spec hex
  have hmin := fun i ↦ Nat.find_min hex (m := i)
  rcases hi : Nat.find hex with _ | j
  · rw [hi] at hz₀U
    exact (hz₀0 hz₀U).elim
  · rw [hi] at hz₀U hmin
    have hj (z : n → k) (hz : z ∈ Z) (hzj : z ∈ flagOf x j) : z = 0 := by
      by_contra h0
      exact hmin j (Nat.lt_succ_self j) ⟨z, hz, hzj, h0⟩
    have hxj : x j ∉ flagOf x j := fun h ↦ by
      have h1 : flagOf x (j + 1) = flagOf x j := sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
      exact hz₀0 (hj z₀ hz₀ (h1 ▸ hz₀U))
    obtain ⟨φ, hφ, hφU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxj inferInstance
    have hφ0 (u : n → k) (hu : u ∈ flagOf x j) : φ u = 0 := by
      have h1 : φ u ∈ (flagOf x j).map φ := ⟨u, hu, rfl⟩
      rwa [hφU] at h1
    have hφker (u : n → k) (hu : u ∈ flagOf x (j + 1)) (hu0 : φ u = 0) : u ∈ flagOf x j := by
      obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_add, hφ0 v hv, zero_add, map_smul, smul_eq_mul] at hu0
      rw [(mul_eq_zero.mp hu0).resolve_right hφ, zero_smul, add_zero]
      exact hv
    -- the part of `Z` in this step of the flag
    let Z' : Set (n → k) := {z | z ∈ Z ∧ z ∈ flagOf x (j + 1)}
    have hZ' : MvPolynomial.IsZariskiClosed Z' := by
      have h1 := hZ.inter (isZariskiClosed_setOf_forall fun l : (flagOf x (j + 1)).dualAnnihilator ↦
        ∑ i, C (l.1 (Pi.single i 1)) * (X i : MvPolynomial n k))
      refine Eq.subst (motive := MvPolynomial.IsZariskiClosed) (Set.ext fun z ↦ and_congr_right fun _ ↦ ?_) h1
      have h2 (l : Module.Dual k (n → k)) : eval z (∑ i, C (l (Pi.single i 1)) * (X i : MvPolynomial n k)) = l z := by
        conv_rhs => rw [pi_eq_sum_univ' z, map_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, eval_C, eval_X, map_smul, smul_eq_mul, mul_comm]
      rw [Set.mem_ofPred_eq, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      simp only [h2]
      exact ⟨fun h l hl ↦ h ⟨l, hl⟩, fun h l ↦ h l.1 l.2⟩
    have hcone' : ∀ c : k, c ≠ 0 → ∀ z ∈ Z', c • z ∈ Z' := fun c hc z hz ↦ ⟨hcone c hc z hz.1, Submodule.smul_mem _ _ hz.2⟩
    have hfin := hZ'.finite_affine_part hcone' φ fun z hz hz0 ↦ hj z hz.1 (hφker z hz.2 hz0)
    have hφne (z : n → k) (hz : z ∈ Z') (hz0 : z ≠ 0) : φ z ≠ 0 := fun h ↦ hz0 (hj z hz.1 (hφker z hz.2 h))
    -- a point with `φ z = 1`
    let z : n → k := (φ z₀)⁻¹ • z₀
    have hφz₀ : φ z₀ ≠ 0 := hφne z₀ ⟨hz₀, hz₀U⟩ hz₀0
    have hz : z ∈ Z' := hcone' _ (inv_ne_zero hφz₀) _ ⟨hz₀, hz₀U⟩
    have hφz : φ z = 1 := by
      change φ ((φ z₀)⁻¹ • z₀) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hφz₀]
    have hz0 : z ≠ 0 := fun h ↦ by
      rw [h, map_zero] at hφz
      exact zero_ne_one hφz
    -- the eigenvalue modulo the smaller step
    let e (g : Γ) : k := φ ((ρ g : Matrix n n k) *ᵥ z)
    have he (g : Γ) (u : n → k) (hu : u ∈ flagOf x (j + 1)) : φ ((ρ g : Matrix n n k) *ᵥ u) = e g * φ u := by
      have h1 : u - φ u • z ∈ flagOf x j := hφker _ (sub_mem hu (Submodule.smul_mem _ _ hz.2)) (by
        rw [map_sub, map_smul, hφz, smul_eq_mul, mul_one, sub_self])
      have h2 := hφ0 _ (hxst g j _ h1)
      rw [mulVec_sub, mulVec_smul, map_sub, map_smul, sub_eq_zero, smul_eq_mul, mul_comm] at h2
      exact h2
    have hginv (g : Γ) : (ρ g⁻¹ : Matrix n n k) *ᵥ ((ρ g : Matrix n n k) *ᵥ z) = z := by
      rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mulVec]
    have heinv (g : Γ) : e g⁻¹ * e g = 1 := by
      rw [← he g⁻¹ _ (hxst g _ z hz.2), hginv, hφz]
    have hmem (g : Γ) : e g⁻¹ • ((ρ g : Matrix n n k) *ᵥ z) ∈ {z | z ∈ Z' ∧ φ z = 1} := by
      refine ⟨hcone' _ (left_ne_zero_of_mul_eq_one (heinv g)) _ ⟨hst g z hz.1, hxst g _ z hz.2⟩, ?_⟩
      rw [map_smul, smul_eq_mul]
      exact heinv g
    have hentry (l : Module.Dual k (n → k)) : (fun g ↦ l ((ρ g : Matrix n n k) *ᵥ z)) ∈ regularFunctions ρ := by
      have h1 : (fun g ↦ l ((ρ g : Matrix n n k) *ᵥ z)) = ∑ i, ∑ i', (l (Pi.single i 1) * z i') • fun g ↦ (ρ g : Matrix n n k) i i' := by
        funext g
        have h2 : (ρ g : Matrix n n k) *ᵥ z = ∑ i, (∑ i', (ρ g : Matrix n n k) i i' * z i') • (Pi.single i 1 : n → k) := by
          refine (pi_eq_sum_univ' _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
          rfl
        rw [h2, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, Finset.sum_mul, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1]
      exact sum_mem fun i _ ↦ sum_mem fun i' _ ↦ Subalgebra.smul_mem _ (entry_mem_regularFunctions i i') _
    have hreg (p : n) : (fun g ↦ e g⁻¹ * ((ρ g : Matrix n n k) *ᵥ z) p) ∈ regularFunctions ρ :=
      mul_mem (inv_mem_regularFunctions (hentry φ)) (hentry (LinearMap.proj p))
    refine ⟨z, hz.1, hz0, fun g ↦ ⟨e g, ?_⟩⟩
    have hconst : e g⁻¹ • ((ρ g : Matrix n n k) *ᵥ z) = z := by
      funext p
      have h1 := hΓ.eq_of_finite (hreg p) ((hfin.image fun z : n → k ↦ z p).subset (by
        rintro _ ⟨g, -, rfl⟩
        exact ⟨_, hmem g, rfl⟩)) (Set.mem_univ g) (Set.mem_univ 1)
      have h2 : e (1 : Γ)⁻¹ * ((ρ 1 : Matrix n n k) *ᵥ z) p = z p := by
        have h3 : e 1 = 1 := by
          change φ ((ρ 1 : Matrix n n k) *ᵥ z) = 1
          rw [map_one, Units.val_one, one_mulVec, hφz]
        rw [inv_one, h3, map_one, Units.val_one, one_mulVec, one_mul]
      exact h1.trans h2
    have h4 := congrArg (e g • ·) hconst
    rw [smul_smul, mul_comm, heinv, one_smul] at h4
    exact h4
