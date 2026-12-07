/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Data.Int.LeastGreatest
import SGA.Foundations.LinearGroup.RationalRepresentations

/-!
# Orbits of a unipotent group on a closed set

Let `U` be a closed group of matrices over an algebraically closed field, and `ρ` a rational representation of `U` by matrices that are the identity plus a part which lowers given
weights.

* `Subgroup.lowerGroup P N`: the group of the matrices that are the identity plus a part which lowers the weights.
* `MvPolynomial.substVec_sub_mem`: if such a matrix is put into a polynomial, the change has larger weight.
* `Subgroup.exists_mulVec_eq_of_dense`: **Kostant and Rosenlicht**. If an orbit of `U` is dense in a closed stable set, then it is the whole set. (So the orbits of `U` are closed.)

The proof. If another orbit is not dense, then some polynomial is zero on it, but not on the whole set. Take such a polynomial of the largest weight. It is invariant, so it is constant
on the dense orbit, and everywhere.
-/

open MvPolynomial Matrix

universe u

namespace MvPolynomial

variable {k : Type u} [Field k] {m : Type} [Fintype m] [DecidableEq m]

/-- The polynomials all of whose monomials have weight at least `a`. The variable `i` has the weight `M i`. -/
noncomputable def vecWeightGe (k : Type u) [Field k] (M : m → ℤ) (a : ℤ) : Submodule k (MvPolynomial m k) := restrictSupport k {α | a ≤ Finsupp.weight M α}

omit [Fintype m] [DecidableEq m] in
lemma mem_vecWeightGe {M : m → ℤ} {a : ℤ} {f : MvPolynomial m k} : f ∈ vecWeightGe k M a ↔ ∀ α, coeff α f ≠ 0 → a ≤ Finsupp.weight M α :=
  ⟨fun h _ hα ↦ h (mem_support_iff.mpr hα), fun h _ hα ↦ h _ (mem_support_iff.mp hα)⟩

omit [Fintype m] [DecidableEq m] in
lemma vecWeightGe_anti (M : m → ℤ) {a b : ℤ} (h : a ≤ b) : vecWeightGe k M b ≤ vecWeightGe k M a := fun _ hf ↦
  mem_vecWeightGe.mpr fun α hα ↦ h.trans (mem_vecWeightGe.mp hf α hα)

omit [Fintype m] in
lemma mul_mem_vecWeightGe {M : m → ℤ} {a b : ℤ} {f g : MvPolynomial m k} (hf : f ∈ vecWeightGe k M a) (hg : g ∈ vecWeightGe k M b) : f * g ∈ vecWeightGe k M (a + b) := by
  rw [mem_vecWeightGe] at hf hg ⊢
  intro γ hγ
  rw [coeff_mul] at hγ
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  rw [← Finset.mem_antidiagonal.mp hp, map_add]
  exact add_le_add (hf _ (left_ne_zero_of_mul hne)) (hg _ (right_ne_zero_of_mul hne))

/-- The substitution of `h x` into a polynomial in `x`. -/
noncomputable def substVec (h : Matrix m m k) : MvPolynomial m k →ₐ[k] MvPolynomial m k := aeval fun i ↦ ∑ j, C (h i j) * X j

omit [DecidableEq m] in
lemma eval_substVec (h : Matrix m m k) (x : m → k) (f : MvPolynomial m k) : eval x (substVec h f) = eval (h *ᵥ x) f := by
  have h1 : (eval x).comp (substVec h).toRingHom = eval (h *ᵥ x) := by
    refine ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
    · simp [substVec]
    · rw [RingHom.comp_apply, eval_X]
      change eval x (substVec h (X i)) = _
      rw [substVec, aeval_X, map_sum]
      simp only [map_mul, eval_C, eval_X]
      rfl
  exact congr($h1 f)

variable {M : m → ℤ} {h : Matrix m m k}

/-- If `h` is the identity plus a part that lowers the weights of vectors, then the substitution of `h` changes a polynomial by a part of larger weight. -/
lemma substVec_sub_mem (hh : ∀ i j, M j ≤ M i → h i j = (1 : Matrix m m k) i j) {a : ℤ} {f : MvPolynomial m k} (hf : f ∈ vecWeightGe k M a) :
    substVec h f - f ∈ vecWeightGe k M (a + 1) := by
  have hmul {a b : ℤ} {f g : MvPolynomial m k} (hf : f ∈ vecWeightGe k M a) (hf' : substVec h f - f ∈ vecWeightGe k M (a + 1)) (hg : g ∈ vecWeightGe k M b)
      (hg' : substVec h g - g ∈ vecWeightGe k M (b + 1)) : substVec h (f * g) - f * g ∈ vecWeightGe k M (a + b + 1) := by
    have h1 : substVec h (f * g) - f * g = (substVec h f - f) * (substVec h g - g) + (substVec h f - f) * g + f * (substVec h g - g) := by
      rw [map_mul]
      ring
    rw [h1]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact vecWeightGe_anti M (by lia) (mul_mem_vecWeightGe hf' hg')
    · exact vecWeightGe_anti M (by lia) (mul_mem_vecWeightGe hf' hg)
    · exact vecWeightGe_anti M (by lia) (mul_mem_vecWeightGe hf hg')
  have hX (i : m) : (X i : MvPolynomial m k) ∈ vecWeightGe k M (M i) := mem_vecWeightGe.mpr fun α hα ↦ by
    rw [coeff_X] at hα
    split_ifs at hα with h0
    · rw [← h0, Finsupp.weight_single, one_smul]
    · exact (hα rfl).elim
  have hX' (i : m) : substVec h (X i) - X i ∈ vecWeightGe k M (M i + 1) := by
    have h1 : substVec h (X i) - X i = ∑ j, C (h i j - (1 : Matrix m m k) i j) * X j := by
      rw [substVec, aeval_X]
      simp only [C_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i, Matrix.one_apply_eq, C_1, one_mul]
      · intro j _ hj
        rw [Matrix.one_apply_ne hj.symm, C_0, zero_mul]
      · exact fun h0 ↦ (h0 (Finset.mem_univ i)).elim
    rw [h1]
    refine sum_mem fun j _ ↦ ?_
    rcases le_or_gt (M j) (M i) with hle | hlt
    · rw [hh i j hle, sub_self, C_0, zero_mul]
      exact zero_mem _
    · rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (vecWeightGe_anti M (by lia) (hX j))
  have hpow (i : m) (e : ℕ) : (X i ^ e : MvPolynomial m k) ∈ vecWeightGe k M (e • M i) ∧ substVec h (X i ^ e) - X i ^ e ∈ vecWeightGe k M (e • M i + 1) := by
    induction e with
    | zero =>
      rw [pow_zero, zero_smul, map_one, sub_self]
      refine ⟨mem_vecWeightGe.mpr fun α hα ↦ ?_, zero_mem _⟩
      rw [coeff_one] at hα
      split_ifs at hα with h0
      · rw [← h0, map_zero]
      · exact (hα rfl).elim
    | succ e ih =>
      rw [pow_succ, succ_nsmul]
      exact ⟨mul_mem_vecWeightGe ih.1 (hX i), hmul ih.1 ih.2 (hX i) (hX' i)⟩
  have hmon (α : m →₀ ℕ) (s : Finset m) : (∏ i ∈ s, X i ^ α i : MvPolynomial m k) ∈ vecWeightGe k M (∑ i ∈ s, α i • M i) ∧
      substVec h (∏ i ∈ s, X i ^ α i) - ∏ i ∈ s, X i ^ α i ∈ vecWeightGe k M (∑ i ∈ s, α i • M i + 1) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, map_one, sub_self]
      refine ⟨mem_vecWeightGe.mpr fun β hβ ↦ ?_, zero_mem _⟩
      rw [coeff_one] at hβ
      split_ifs at hβ with h0
      · rw [← h0, map_zero]
      · exact (hβ rfl).elim
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact ⟨mul_mem_vecWeightGe (hpow i _).1 ih.1, hmul (hpow i _).1 (hpow i _).2 ih.1 ih.2⟩
  rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun α hα ↦ ?_
  have h1 := mem_vecWeightGe.mp hf α (mem_support_iff.mp hα)
  have h2 : monomial α (coeff α f) = C (coeff α f) * ∏ i, X i ^ α i := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun i ↦ pow_zero _]
  have h3 : substVec h (monomial α (coeff α f)) - monomial α (coeff α f) = coeff α f • (substVec h (∏ i, X i ^ α i) - ∏ i, X i ^ α i) := by
    rw [h2, ← smul_eq_C_mul, map_smul, smul_sub]
  rw [h3]
  refine Submodule.smul_mem _ _ (vecWeightGe_anti M ?_ (hmon α Finset.univ).2)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
  lia

end MvPolynomial

namespace Subgroup

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

lemma IsLowerFor.one (P : GL n k) (N : n → ℤ) : IsLowerFor P N 1 := fun i j _ ↦ by rw [mul_one, inv_mul_cancel, Units.val_one]

lemma IsLowerFor.mul {P : GL n k} {N : n → ℤ} {g h : GL n k} (hg : IsLowerFor P N g) (hh : IsLowerFor P N h) : IsLowerFor P N (g * h) := fun i j hij ↦ by
  have h1 : P⁻¹ * (g * h) * P = (P⁻¹ * g * P) * (P⁻¹ * h * P) := by group
  rw [h1, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hg i i le_rfl, hh i j hij, Matrix.one_apply_eq, one_mul]
  · intro l _ hl
    rcases le_or_gt (N l) (N i) with hle | hlt
    · rw [hg i l hle, Matrix.one_apply_ne hl.symm, zero_mul]
    · rw [hh l j (hij.trans hlt.le), Matrix.one_apply_ne fun h0 ↦ (hij.trans_lt hlt).ne (congrArg N h0).symm, mul_zero]
  · exact fun h0 ↦ (h0 (Finset.mem_univ i)).elim

lemma IsLowerFor.inv {P : GL n k} {N : n → ℤ} {g : GL n k} (hg : IsLowerFor P N g) : IsLowerFor P N g⁻¹ := by
  classical
  by_contra hne
  rw [IsLowerFor] at hne
  push Not at hne
  obtain ⟨i₀, j₀, hij₀, hne₀⟩ := hne
  obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i ↦ ∃ j, N j ≤ N i ∧ ((P⁻¹ * g⁻¹ * P : GL n k) : Matrix n n k) i j ≠ (1 : Matrix n n k) i j).exists_max_image N
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀, hij₀, hne₀⟩⟩
  obtain ⟨-, j, hij, hne⟩ := Finset.mem_filter.mp hi
  have h1 : (P⁻¹ * g * P) * (P⁻¹ * g⁻¹ * P) = 1 := by group
  have h2 : ((P⁻¹ * g * P : GL n k) : Matrix n n k) * ((P⁻¹ * g⁻¹ * P : GL n k) : Matrix n n k) = 1 := by rw [← Units.val_mul, h1, Units.val_one]
  refine hne ?_
  rw [← congrFun (congrFun h2 i) j, Matrix.mul_apply, Finset.sum_eq_single i, hg i i le_rfl, Matrix.one_apply_eq, one_mul]
  · intro l _ hl
    rcases le_or_gt (N l) (N i) with hle | hlt
    · rw [hg i l hle, Matrix.one_apply_ne hl.symm, zero_mul]
    · have h3 : ((P⁻¹ * g⁻¹ * P : GL n k) : Matrix n n k) l j = (1 : Matrix n n k) l j := by
        by_contra h4
        exact absurd (hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hij.trans hlt.le, h4⟩)) (not_le.mpr hlt)
      rw [h3, Matrix.one_apply_ne fun h0 ↦ (hij.trans_lt hlt).ne (congrArg N h0).symm, mul_zero]
  · exact fun h0 ↦ (h0 (Finset.mem_univ i)).elim

/-- The group of the matrices that are the identity plus a part which lowers the weights, in the basis of the columns of `P`. -/
def lowerGroup (P : GL n k) (N : n → ℤ) : Subgroup (GL n k) where
  carrier := {g | IsLowerFor P N g}
  mul_mem' := IsLowerFor.mul
  one_mem' := IsLowerFor.one P N
  inv_mem' := IsLowerFor.inv

lemma mem_lowerGroup {P : GL n k} {N : n → ℤ} {g : GL n k} : g ∈ lowerGroup P N ↔ IsLowerFor P N g := Iff.rfl

/-- The lower matrices of a closed group form a closed group. -/
lemma isZariskiClosed_inf_lowerGroup {Γ : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed) (P : GL n k) (N : n → ℤ) : (Γ ⊓ lowerGroup P N).IsZariskiClosed := by
  let F (p : {p : n × n // N p.2 ≤ N p.1}) : MvPolynomial (n × n) k :=
    (∑ i, ∑ j, C (((P⁻¹ : GL n k) : Matrix n n k) p.1.1 i * (P : Matrix n n k) j p.1.2) * X (i, j)) - C ((1 : Matrix n n k) p.1.1 p.1.2)
  refine hΓ.of_forall F fun g ↦ and_congr_right fun _ ↦ ?_
  have hF (p : {p : n × n // N p.2 ≤ N p.1}) : eval (g : Matrix n n k).coords (F p) = ((P⁻¹ * g * P : GL n k) : Matrix n n k) p.1.1 p.1.2 - (1 : Matrix n n k) p.1.1 p.1.2 := by
    rw [map_sub, eval_C, Units.val_mul, Units.val_mul, Matrix.mul_apply, map_sum]
    simp only [map_sum, map_mul, eval_C, eval_X, Matrix.mul_apply, Finset.sum_mul, Matrix.coords]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  constructor
  · intro h p
    rw [hF, h _ _ p.2, sub_self]
  · intro h i j hij
    have h1 := h ⟨(i, j), hij⟩
    rw [hF] at h1
    exact sub_eq_zero.mp h1

variable {m : Type} [Fintype m] [DecidableEq m] [IsAlgClosed k] {U : Subgroup (GL n k)}

/-- Two orbits with the same closure meet. -/
lemma IsRational.exists_mulVec_eq (hU : U.IsZariskiClosed) {ρ : U →* GL m k} (hρ : IsRational ρ) {x y : m → k}
    (h : vanishingIdeal k (Set.range fun u ↦ (ρ u : Matrix m m k) *ᵥ x) = vanishingIdeal k (Set.range fun u ↦ (ρ u : Matrix m m k) *ᵥ y)) :
    ∃ u : U, x = (ρ u : Matrix m m k) *ᵥ y := by
  obtain ⟨R, hR⟩ := hρ.exists_polynomial hU
  let P (x : m → k) (i : m) : MvPolynomial (n × n) k := ∑ j, R i j * C (x j)
  let Y : Set (n × n → k) := {z | ∃ g ∈ U, ∀ i j, (g : Matrix n n k) i j = z (i, j)}
  have hP (x : m → k) (u : U) : evalMap (P x) ((u : GL n k) : Matrix n n k).coords = (ρ u : Matrix m m k) *ᵥ x := by
    funext i
    change eval _ (∑ j, R i j * C (x j)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, eval_C]
    exact congrArg (· * x j) (hR u i j).symm
  have hY (z : n × n → k) (hz : z ∈ Y) : ∃ u : U, z = ((u : GL n k) : Matrix n n k).coords := by
    obtain ⟨g, hg, hgz⟩ := hz
    exact ⟨⟨g, hg⟩, funext fun p ↦ (hgz p.1 p.2).symm⟩
  have h1 (x : m → k) (Q : MvPolynomial m k) : (∀ z ∈ Y, eval (evalMap (P x) z) Q = 0) ↔ Q ∈ vanishingIdeal k (Set.range fun u ↦ (ρ u : Matrix m m k) *ᵥ x) := by
    rw [mem_vanishingIdeal_iff_eval, Set.forall_mem_range]
    refine ⟨fun H u ↦ ?_, fun H z hz ↦ ?_⟩
    · rw [← hP]
      exact H _ ⟨u, u.2, fun i j ↦ rfl⟩
    · obtain ⟨u, rfl⟩ := hY z hz
      rw [hP]
      exact H u
  obtain ⟨z, hz, z', hz', hzz'⟩ := exists_evalMap_eq_evalMap (Y := Y) (Y' := Y) hU hU ⟨(1 : Matrix n n k).coords, 1, one_mem _, fun i j ↦ rfl⟩ (P x) (P y) fun Q ↦ by rw [h1, h1, h]
  obtain ⟨u, rfl⟩ := hY z hz
  obtain ⟨u', rfl⟩ := hY z' hz'
  rw [hP, hP] at hzz'
  refine ⟨u⁻¹ * u', ?_⟩
  rw [map_mul, Units.val_mul, ← mulVec_mulVec, ← hzz', mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mulVec]

/-- **Kostant and Rosenlicht**: let a closed group act by matrices that are the identity plus a part which lowers the weights. If the orbit of `y` is dense in a closed stable set
(every polynomial that is zero on the orbit is zero on the set), then the orbit is the whole set. -/
theorem IsRational.exists_mulVec_eq_of_dense (hU : U.IsZariskiClosed) {ρ : U →* GL m k} (hρ : IsRational ρ) {M : m → ℤ}
    (huni : ∀ u : U, ∀ i j, M j ≤ M i → (ρ u : Matrix m m k) i j = (1 : Matrix m m k) i j) {W : Set (m → k)} (hWs : ∀ u : U, ∀ z ∈ W, (ρ u : Matrix m m k) *ᵥ z ∈ W)
    {y : m → k} (hyW : y ∈ W) (hy : ∀ f : MvPolynomial m k, (∀ u : U, eval ((ρ u : Matrix m m k) *ᵥ y) f = 0) → ∀ z ∈ W, eval z f = 0) {x : m → k} (hx : x ∈ W) :
    ∃ u : U, x = (ρ u : Matrix m m k) *ᵥ y := by
  -- the weights may be assumed to be negative
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ i, M i ≤ B := by
    rcases isEmpty_or_nonempty m with h0 | h0
    · exact ⟨0, fun i ↦ (h0.false i).elim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_max M
      exact ⟨M i, hi⟩
  let M' (i : m) : ℤ := M i - B
  have hM' (i : m) : M' i ≤ 0 := sub_nonpos.mpr (hB i)
  have huni' (u : U) (i j : m) (hij : M' j ≤ M' i) : (ρ u : Matrix m m k) i j = (1 : Matrix m m k) i j := huni u i j (by
    change M j - B ≤ M i - B at hij
    lia)
  have hwt (α : m →₀ ℕ) : Finsupp.weight M' α ≤ 0 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [nsmul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hM' i)
  let O (x : m → k) : Set (m → k) := Set.range fun u ↦ (ρ u : Matrix m m k) *ᵥ x
  have hOW {x : m → k} (hx : x ∈ W) : O x ⊆ W := by
    rintro _ ⟨u, rfl⟩
    exact hWs u x hx
  have hxO (x : m → k) : x ∈ O x := ⟨1, by
    change (ρ 1 : Matrix m m k) *ᵥ x = x
    rw [map_one, Units.val_one, one_mulVec]⟩
  have hyO (f : MvPolynomial m k) (hf : f ∈ vanishingIdeal k (O y)) : ∀ z ∈ W, eval z f = 0 := hy f fun u ↦ mem_vanishingIdeal_iff_eval.mp hf _ ⟨u, rfl⟩
  by_contra hne
  -- a polynomial that is zero on the orbit of `x`, but not on `W`
  obtain ⟨f₀, hf₀, hf₀W⟩ : ∃ f₀ ∈ vanishingIdeal k (O x), ¬ ∀ z ∈ W, eval z f₀ = 0 := by
    by_contra hall
    push Not at hall
    refine hne (hρ.exists_mulVec_eq hU (le_antisymm (fun f hf ↦ mem_vanishingIdeal_iff_eval.mpr fun z hz ↦ hall f hf z (hOW hyW hz)) fun f hf ↦ ?_))
    exact mem_vanishingIdeal_iff_eval.mpr fun z hz ↦ hyO f hf z (hOW hx hz)
  let Pr (a : ℤ) : Prop := ∃ f ∈ vanishingIdeal k (O x), f ∈ vecWeightGe k M' a ∧ ¬ ∀ z ∈ W, eval z f = 0
  have hPr : ∃ a, Pr a := by
    obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ α ∈ f₀.support, b ≤ Finsupp.weight M' α := by
      rcases f₀.support.eq_empty_or_nonempty with h0 | h0
      · exact ⟨0, fun α hα ↦ by simp [h0] at hα⟩
      · obtain ⟨α, -, hα⟩ := f₀.support.exists_min_image (fun α ↦ Finsupp.weight M' α) h0
        exact ⟨_, hα⟩
    exact ⟨b, f₀, hf₀, mem_vecWeightGe.mpr fun α hα ↦ hb α (mem_support_iff.mpr hα), hf₀W⟩
  have hbd (a : ℤ) (ha : Pr a) : a ≤ 0 := by
    obtain ⟨f, -, hf, hfW⟩ := ha
    obtain ⟨α, hα⟩ : ∃ α, coeff α f ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : f = 0 := MvPolynomial.ext _ _ fun α ↦ by rw [hall α, coeff_zero]
      exact hfW fun z _ ↦ by rw [h0, map_zero]
    exact (mem_vecWeightGe.mp hf α hα).trans (hwt α)
  obtain ⟨a, ⟨f, hfx, hfa, hfW⟩, hmax⟩ := Int.exists_greatest_of_bdd ⟨0, hbd⟩ hPr
  have hinv (u : U) (z : m → k) (hz : z ∈ W) : eval ((ρ u : Matrix m m k) *ᵥ z) f = eval z f := by
    have h1 : substVec (ρ u : Matrix m m k) f - f ∈ vecWeightGe k M' (a + 1) := substVec_sub_mem (huni' u) hfa
    have h2 : substVec (ρ u : Matrix m m k) f - f ∈ vanishingIdeal k (O x) := mem_vanishingIdeal_iff_eval.mpr fun z hz ↦ by
      obtain ⟨u', rfl⟩ := hz
      rw [map_sub, eval_substVec, mem_vanishingIdeal_iff_eval.mp hfx _ ⟨u', rfl⟩, sub_zero]
      refine mem_vanishingIdeal_iff_eval.mp hfx _ ⟨u * u', ?_⟩
      change (ρ (u * u') : Matrix m m k) *ᵥ x = _
      rw [map_mul, Units.val_mul, mulVec_mulVec]
    have h3 : ∀ z ∈ W, eval z (substVec (ρ u : Matrix m m k) f - f) = 0 := by
      by_contra h4
      have h5 := hmax (a + 1) ⟨_, h2, h1, h4⟩
      lia
    have h4 := h3 z hz
    rwa [map_sub, eval_substVec, sub_eq_zero] at h4
  have h1 : f - C (eval y f) ∈ vanishingIdeal k (O y) := mem_vanishingIdeal_iff_eval.mpr fun z hz ↦ by
    obtain ⟨u, rfl⟩ := hz
    rw [map_sub, eval_C]
    exact sub_eq_zero.mpr (hinv u y hyW)
  have h2 (z : m → k) (hz : z ∈ W) : eval z f = eval y f := by
    have h3 := hyO _ h1 z hz
    rwa [map_sub, eval_C, sub_eq_zero] at h3
  have h3 : eval x f = 0 := mem_vanishingIdeal_iff_eval.mp hfx x (hxO x)
  exact hfW fun z hz ↦ by rw [h2 z hz, ← h2 x hx, h3]

end Subgroup
