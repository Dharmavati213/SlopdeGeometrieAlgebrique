/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import SGA.Foundations.LinearGroup.ClosedOrbits

/-!
# The big cell of a linear group with a one-parameter subgroup

Let `χ i` be integers (weights), one for each coordinate. A matrix is *upper* if its entry `(i, j)` is zero for `χ i < χ j`, and *lower unipotent* if its entry
`(i, j)` is that of the identity for `χ j ≤ χ i`.

* `Matrix.cellUpper χ g`: if the principal minors `Matrix.cellMinor χ g` of `g` are not zero, `g * cellUpper χ g` is lower unipotent. The matrix `cellUpper χ g`
  is upper, and `cellLevi χ g` is its part with `χ i = χ j`.
* `Submodule.eq_of_filtrations`: linear algebra. If `N` is the image of a graded subspace `M` under a map that raises weights, and `M` the image of `N` under a
  map that lowers weights and is the identity on the weights, then `N = M`.
* `Subgroup.cellLevi_mem`: let `Γ` be a closed group that contains the diagonal matrices with entries `s ^ χ i`. If `g` is in `Γ` and the minors of `g` are not
  zero, the matrix `cellLevi χ g` is in `Γ`.
-/

open MvPolynomial Matrix

namespace Matrix

variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n] (χ : n → ℤ)

/-- The matrix `g` on the coordinates of weight at least `a`, and the identity on the others. -/
def cellBlock (a : ℤ) (g : Matrix n n k) : Matrix n n k := fun i j ↦ if a ≤ χ i then (if a ≤ χ j then g i j else 0) else (1 : Matrix n n k) i j

/-- The product of the principal minors. -/
def cellMinor (g : Matrix n n k) : k := ∏ j, (cellBlock χ (χ j) g).det

/-- The upper matrix `q` such that `g * q` is lower unipotent. -/
noncomputable def cellUpper (g : Matrix n n k) : Matrix n n k := fun i j ↦ (cellBlock χ (χ j) g)⁻¹ i j

/-- The part of a matrix with equal weights. -/
def sameWeight (g : Matrix n n k) : Matrix n n k := fun i j ↦ if χ i = χ j then g i j else 0

/-- The part of `cellUpper` with equal weights. -/
noncomputable def cellLevi (g : Matrix n n k) : Matrix n n k := sameWeight χ (cellUpper χ g)

variable {χ}

lemma isUnit_det_cellBlock {g : Matrix n n k} (hg : cellMinor χ g ≠ 0) (j : n) : IsUnit (cellBlock χ (χ j) g).det :=
  isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mp hg j (Finset.mem_univ j))

lemma cellUpper_apply_eq_zero {g : Matrix n n k} (hg : cellMinor χ g ≠ 0) {i j : n} (h : χ i < χ j) : cellUpper χ g i j = 0 := by
  have h1 := congrFun (congrFun (mul_nonsing_inv _ (isUnit_det_cellBlock hg j)) i) j
  rw [Matrix.mul_apply] at h1
  have h2 (l : n) : cellBlock χ (χ j) g i l = (1 : Matrix n n k) i l := ite_eq_right (not_le.mpr h)
  simp only [h2, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
  change (cellBlock χ (χ j) g)⁻¹ i j = 0
  rw [h1, ite_eq_right fun hij ↦ h.ne (congrArg χ hij)]

lemma mul_cellUpper_apply {g : Matrix n n k} (hg : cellMinor χ g ≠ 0) {i j : n} (h : χ j ≤ χ i) : (g * cellUpper χ g) i j = (1 : Matrix n n k) i j := by
  rw [← congrFun (congrFun (mul_nonsing_inv _ (isUnit_det_cellBlock hg j)) i) j, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [cellBlock, ite_eq_left h]
  by_cases hl : χ j ≤ χ l
  · rw [ite_eq_left hl]
    rfl
  · rw [ite_eq_right hl, cellUpper_apply_eq_zero hg (not_le.mp hl), mul_zero, zero_mul]

end Matrix

namespace MvPolynomial

variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]

/-- The substitution `x ↦ x h` in a polynomial in the entries of a matrix. -/
noncomputable def translateHom (h : Matrix n n k) : MvPolynomial (n × n) k →ₐ[k] MvPolynomial (n × n) k :=
  aeval fun p ↦ ∑ l, C (h l p.2) * X (p.1, l)

lemma translateHom_X (h : Matrix n n k) (p : n × n) : translateHom h (X p) = ∑ l, C (h l p.2) * X (p.1, l) := aeval_X _ _

lemma translateHom_mul (g h : Matrix n n k) (f : MvPolynomial (n × n) k) : translateHom (g * h) f = translateHom g (translateHom h f) := by
  have h1 : translateHom (g * h) = (translateHom g).comp (translateHom h) := by
    refine algHom_ext fun p ↦ ?_
    rw [AlgHom.comp_apply, translateHom_X, translateHom_X, map_sum]
    simp only [map_mul, algHom_C, algebraMap_eq, translateHom_X, Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [h1]
  rfl

lemma translateHom_one (f : MvPolynomial (n × n) k) : translateHom (1 : Matrix n n k) f = f := by
  have h1 : translateHom (1 : Matrix n n k) = AlgHom.id k _ := by
    refine algHom_ext fun p ↦ ?_
    rw [translateHom_X, AlgHom.id_apply, Finset.sum_eq_single p.2 (fun l _ hl ↦ by rw [Matrix.one_apply_ne hl, C_0, zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim), Matrix.one_apply_eq, C_1, one_mul]
  rw [h1]
  rfl

lemma totalDegree_translateHom_le (h : Matrix n n k) (f : MvPolynomial (n × n) k) : (translateHom h f).totalDegree ≤ f.totalDegree := by
  rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun α hα ↦ ?_
  rw [← f.as_sum, translateHom, aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hα)
  rw [Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  refine (totalDegree_pow _ _).trans ?_
  have h1 : (∑ l, C (h l p.2) * X (p.1, l) : MvPolynomial (n × n) k).totalDegree ≤ 1 := totalDegree_finsetSum_le fun l _ ↦ by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, totalDegree_X]
  exact (Nat.mul_le_mul_left _ h1).trans (mul_one _).le

/-- The polynomials all of whose monomials have weight at least `a`. The variable `(i, j)` has weight `χ j`. -/
noncomputable def weightGe (χ : n → ℤ) (a : ℤ) : Submodule k (MvPolynomial (n × n) k) := restrictSupport k {α | a ≤ Finsupp.weight (fun p : n × n ↦ χ p.2) α}

lemma mem_weightGe {χ : n → ℤ} {a : ℤ} {f : MvPolynomial (n × n) k} :
    f ∈ weightGe χ a ↔ ∀ α, coeff α f ≠ 0 → a ≤ Finsupp.weight (fun p : n × n ↦ χ p.2) α :=
  ⟨fun h _ hα ↦ h (mem_support_iff.mpr hα), fun h _ hα ↦ h _ (mem_support_iff.mp hα)⟩

lemma weightGe_anti (χ : n → ℤ) {a b : ℤ} (h : a ≤ b) : weightGe (k := k) χ b ≤ weightGe χ a := fun _ hf ↦
  mem_weightGe.mpr fun α hα ↦ h.trans (mem_weightGe.mp hf α hα)

lemma mul_mem_weightGe {χ : n → ℤ} {a b : ℤ} {f g : MvPolynomial (n × n) k} (hf : f ∈ weightGe χ a) (hg : g ∈ weightGe χ b) : f * g ∈ weightGe χ (a + b) := by
  classical
  refine mem_weightGe.mpr fun α hα ↦ ?_
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (support_mul f g (mem_support_iff.mpr hα))
  rw [map_add]
  exact add_le_add (mem_weightGe.mp hf _ (mem_support_iff.mp hβ)) (mem_weightGe.mp hg _ (mem_support_iff.mp hγ))

lemma isWeightedHomogeneous_mem_weightGe {χ : n → ℤ} {a : ℤ} {f : MvPolynomial (n × n) k} (hf : f.IsWeightedHomogeneous (fun p : n × n ↦ χ p.2) a) :
    f ∈ weightGe χ a := mem_weightGe.mpr fun _ hα ↦ (hf hα).ge

/-- A matrix that does not lower weights sends a homogeneous polynomial to its image under the part with equal weights, plus terms of larger weights. -/
lemma translateHom_of_upper {χ : n → ℤ} {h : Matrix n n k} (hh : ∀ l j, h l j ≠ 0 → χ j ≤ χ l) {a : ℤ} {f : MvPolynomial (n × n) k}
    (hf : f.IsWeightedHomogeneous (fun p : n × n ↦ χ p.2) a) :
    (translateHom (sameWeight χ h) f).IsWeightedHomogeneous (fun p : n × n ↦ χ p.2) a ∧
      translateHom h f - translateHom (sameWeight χ h) f ∈ weightGe χ (a + 1) := by
  classical
  let w (p : n × n) : ℤ := χ p.2
  let S (f : MvPolynomial (n × n) k) (a : ℤ) : Prop := (translateHom (sameWeight χ h) f).IsWeightedHomogeneous w a ∧
    translateHom h f - translateHom (sameWeight χ h) f ∈ weightGe χ (a + 1)
  have hmul {f g : MvPolynomial (n × n) k} {a b : ℤ} (hf : S f a) (hg : S g b) : S (f * g) (a + b) := by
    refine ⟨by rw [map_mul]; exact hf.1.mul hg.1, ?_⟩
    have h1 : translateHom h (f * g) - translateHom (sameWeight χ h) (f * g) =
        (translateHom h f - translateHom (sameWeight χ h) f) * translateHom h g +
          translateHom (sameWeight χ h) f * (translateHom h g - translateHom (sameWeight χ h) g) := by
      rw [map_mul, map_mul]
      ring
    have h2 : translateHom h g ∈ weightGe χ b := by
      have h3 := add_mem (weightGe_anti χ (by lia : b ≤ b + 1) hg.2) (isWeightedHomogeneous_mem_weightGe hg.1)
      rwa [sub_add_cancel] at h3
    rw [h1]
    refine add_mem ?_ ?_
    · rw [show a + b + 1 = a + 1 + b by ring]
      exact mul_mem_weightGe hf.2 h2
    · rw [add_assoc]
      exact mul_mem_weightGe (isWeightedHomogeneous_mem_weightGe hf.1) hg.2
  have hone (c : k) : S (C c) 0 := by
    refine ⟨?_, ?_⟩
    · rw [algHom_C]
      exact isWeightedHomogeneous_C w c
    · rw [algHom_C, algHom_C, sub_self]
      exact zero_mem _
  have hX (p : n × n) : S (X p) (w p) := by
    have hterm (l : n) (c : k) : (C c * X (p.1, l) : MvPolynomial (n × n) k).IsWeightedHomogeneous w (χ l) := by
      have h1 := (isWeightedHomogeneous_C w c).mul (isWeightedHomogeneous_X k w (p.1, l))
      rwa [zero_add] at h1
    constructor
    · rw [translateHom_X]
      refine IsWeightedHomogeneous.sum _ _ _ fun l _ ↦ ?_
      by_cases hl : χ l = χ p.2
      · have h1 := hterm l (sameWeight χ h l p.2)
        rwa [hl] at h1
      · rw [sameWeight, ite_eq_right hl, C_0, zero_mul]
        exact isWeightedHomogeneous_zero k w _
    · rw [translateHom_X, translateHom_X, ← Finset.sum_sub_distrib]
      refine sum_mem fun l _ ↦ ?_
      rw [← sub_mul, ← C_sub]
      by_cases hl : χ l = χ p.2
      · rw [sameWeight, ite_eq_left hl, sub_self, C_0, zero_mul]
        exact zero_mem _
      · rw [sameWeight, ite_eq_right hl, sub_zero]
        by_cases hl0 : h l p.2 = 0
        · rw [hl0, C_0, zero_mul]
          exact zero_mem _
        · refine weightGe_anti χ ?_ (isWeightedHomogeneous_mem_weightGe (hterm l (h l p.2)))
          have h1 := hh l p.2 hl0
          change χ p.2 + 1 ≤ χ l
          lia
  have hpow (p : n × n) (e : ℕ) : S (X p ^ e) (e • w p) := by
    induction e with
    | zero =>
      rw [pow_zero, zero_smul, ← C_1]
      exact hone 1
    | succ e ih =>
      rw [pow_succ, succ_nsmul]
      exact hmul ih (hX p)
  have hmon (α : n × n →₀ ℕ) (c : k) : S (monomial α c) (Finsupp.weight w α) := by
    rw [monomial_eq, Finsupp.weight_apply, ← zero_add (α.sum _)]
    refine hmul (hone c) ?_
    rw [Finsupp.prod, Finsupp.sum]
    induction α.support using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
      exact hone 1
    | insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.sum_insert hp]
      exact hmul (hpow p _) ih
  change S f a
  have hsum : ∀ s : Finset (n × n →₀ ℕ), (∀ α ∈ s, coeff α f ≠ 0) → S (∑ α ∈ s, monomial α (coeff α f)) a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_empty, map_zero]
        exact isWeightedHomogeneous_zero k w _
      · rw [Finset.sum_empty, map_zero, map_zero, sub_self]
        exact zero_mem _
    | insert α s hα ih =>
      intro hs
      have h1 := ih fun β hβ ↦ hs β (Finset.mem_insert_of_mem hβ)
      have h2 := hmon α (coeff α f)
      rw [show Finsupp.weight w α = a from hf (hs α (Finset.mem_insert_self _ _))] at h2
      rw [Finset.sum_insert hα]
      refine ⟨by rw [map_add]; exact h2.1.add h1.1, ?_⟩
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem h2.2 h1.2
  have h1 := hsum f.support fun α hα ↦ mem_support_iff.mp hα
  rwa [← f.as_sum] at h1

/-- A matrix that does not lower weights does not lower the weights of polynomials. -/
lemma translateHom_mem_weightGe {χ : n → ℤ} {h : Matrix n n k} (hh : ∀ l j, h l j ≠ 0 → χ j ≤ χ l) {a : ℤ} {f : MvPolynomial (n × n) k}
    (hf : f ∈ weightGe χ a) : translateHom h f ∈ weightGe χ a := by
  rw [f.as_sum, map_sum]
  refine sum_mem fun α hα ↦ ?_
  have h1 := translateHom_of_upper hh (isWeightedHomogeneous_monomial (fun p : n × n ↦ χ p.2) α (coeff α f) rfl)
  have h2 := mem_weightGe.mp hf α (mem_support_iff.mp hα)
  have h3 := add_mem (weightGe_anti χ (by lia) h1.2) (isWeightedHomogeneous_mem_weightGe h1.1)
  rw [sub_add_cancel] at h3
  exact weightGe_anti χ h2 h3

end MvPolynomial

/-- Let `F a` and `G a` be decreasing and increasing filtrations with `F a ⊓ G a = 0`. Let `M` be a finite dimensional subspace that is the sum of its parts in
`F a` and `G a`, for all `a`. Let `p` respect `F`, let `u` respect `G` (also its inverse) and be the identity on `F a ⊓ G (a + 1)` modulo `G a`. If `N = p M` and
`u N = M`, then `N = M`. -/
theorem Submodule.eq_of_filtrations {k A : Type*} [Field k] [AddCommGroup A] [Module k A] {F G : ℤ → Submodule k A} (hFG : ∀ a, Disjoint (F a) (G a))
    (hG : ∀ a, G a ≤ G (a + 1)) {M N : Submodule k A} [FiniteDimensional k M] (hM : ∀ a, M ≤ (M ⊓ F a) ⊔ (M ⊓ G a)) (p u : A ≃ₗ[k] A)
    (hp : ∀ a, ∀ f ∈ F a, p f ∈ F a) (hu : ∀ a, ∀ f ∈ G a, u.symm f ∈ G a) (hu' : ∀ a, ∀ f ∈ F a, f ∈ G (a + 1) → u f - f ∈ G a)
    (hpN : N = M.map (p : A →ₗ[k] A)) (huN : M = N.map (u : A →ₗ[k] A)) {a₀ : ℤ} (h₀ : N ⊓ G a₀ = ⊥) {m : ℕ} (h₁ : N ≤ G (a₀ + m)) : N = M := by
  have hNfd : FiniteDimensional k N := by
    rw [hpN]
    infer_instance
  have hfr : Module.finrank k N = Module.finrank k M := by
    rw [hpN]
    exact LinearEquiv.finrank_map_eq p M
  -- `N` is the sum of its parts
  have hN (a : ℤ) : N = (N ⊓ F a) ⊔ (N ⊓ G a) := by
    have h1 : Module.finrank k ↥(M ⊓ F a) ≤ Module.finrank k ↥(N ⊓ F a) := by
      rw [← LinearEquiv.finrank_map_eq p (M ⊓ F a)]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨hpN ▸ ⟨f, hf.1, rfl⟩, hp a f hf.2⟩
    have h2 : Module.finrank k ↥(M ⊓ G a) ≤ Module.finrank k ↥(N ⊓ G a) := by
      rw [← LinearEquiv.finrank_map_eq u.symm (M ⊓ G a)]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨f, hf, rfl⟩
      refine ⟨?_, hu a f hf.2⟩
      obtain ⟨g, hg, hgf⟩ := huN ▸ hf.1
      have h3 : u.symm f = g := by
        rw [← hgf]
        exact u.symm_apply_apply g
      change u.symm f ∈ N
      rw [h3]
      exact hg
    have hdM : Disjoint (M ⊓ F a) (M ⊓ G a) := (hFG a).mono inf_le_right inf_le_right
    have hdN : Disjoint (N ⊓ F a) (N ⊓ G a) := (hFG a).mono inf_le_right inf_le_right
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (M ⊓ F a) (M ⊓ G a)
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq (N ⊓ F a) (N ⊓ G a)
    rw [hdM.eq_bot, finrank_bot, add_zero] at h3
    rw [hdN.eq_bot, finrank_bot, add_zero] at h4
    have h5 : (M ⊓ F a) ⊔ (M ⊓ G a) = M := le_antisymm (sup_le inf_le_left inf_le_left) (hM a)
    rw [h5] at h3
    refine (Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) ?_).symm
    rw [h4, hfr, h3]
    exact add_le_add h1 h2
  have key (m : ℕ) : N ⊓ G (a₀ + m) ≤ M := by
    induction m with
    | zero =>
      rw [Nat.cast_zero, add_zero, h₀]
      exact bot_le
    | succ m ih =>
      rintro f ⟨hfN, hfG⟩
      obtain ⟨f₁, ⟨hf₁N, hf₁F⟩, f₂, hf₂, rfl⟩ := Submodule.mem_sup.mp (hN (a₀ + m) ▸ hfN)
      refine add_mem ?_ (ih hf₂)
      have hf₁G : f₁ ∈ G (a₀ + m + 1) := by
        have h1 := sub_mem hfG (show f₂ ∈ G (a₀ + (m + 1 : ℕ)) by
          rw [Nat.cast_succ, ← add_assoc]
          exact hG _ hf₂.2)
        rw [add_sub_cancel_right, Nat.cast_succ, ← add_assoc] at h1
        exact h1
      have huf : u f₁ ∈ M := by
        rw [huN]
        exact ⟨f₁, hf₁N, rfl⟩
      obtain ⟨g₁, hg₁, g₂, hg₂, hgg⟩ := Submodule.mem_sup.mp (hM (a₀ + m) huf)
      have h1 := hu' _ f₁ hf₁F hf₁G
      have h2 : f₁ - g₁ ∈ F (a₀ + m) ⊓ G (a₀ + m) := by
        refine ⟨sub_mem hf₁F hg₁.2, ?_⟩
        have h3 : f₁ - g₁ = g₂ - (u f₁ - f₁) := by
          rw [← hgg]
          abel
        rw [h3]
        exact sub_mem hg₂.2 h1
      rw [(hFG _).eq_bot, Submodule.mem_bot, sub_eq_zero] at h2
      rw [h2]
      exact hg₁.1
  have hle : N ≤ M := fun f hf ↦ key m ⟨hf, h₁ hf⟩
  exact Submodule.eq_of_le_of_finrank_le hle hfr.ge

namespace Subgroup

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {χ : n → ℤ}

/-- A matrix that is lower unipotent has an inverse. -/
lemma isUnit_of_lower_unipotent {u : Matrix n n k} (hu : ∀ i j, χ j ≤ χ i → u i j = (1 : Matrix n n k) i j) : IsUnit u := by
  classical
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (mulVecLin u)).mpr fun v hv ↦ ?_
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i ↦ v i ≠ 0).exists_max_image χ ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  refine (Finset.mem_filter.mp hi).2 ?_
  have h1 : (u *ᵥ v) i = 0 := congrFun hv i
  rw [mulVec, dotProduct, Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim), hu i i le_rfl, Matrix.one_apply_eq, one_mul] at h1
  · exact h1
  · by_cases hvj : v j = 0
    · rw [hvj, mul_zero]
    · rw [hu i j (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩)), Matrix.one_apply_ne hj.symm, zero_mul]

/-- The inverse of a matrix that does not lower weights does not lower weights. -/
lemma inv_apply_of_upper {q : Matrix n n k} (hq : IsUnit q) (h : ∀ l j, q l j ≠ 0 → χ j ≤ χ l) (l j : n) (hne : q⁻¹ l j ≠ 0) : χ j ≤ χ l := by
  have := hq.invertible
  have h1 : BlockTriangular q fun i ↦ -χ i := fun i j hij ↦ by
    by_contra h0
    have h2 := h i j h0
    lia
  by_contra hlt
  exact hne (blockTriangular_inv_of_blockTriangular h1 (by lia))

lemma eval_translateHom (x h : Matrix n n k) (f : MvPolynomial (n × n) k) : eval x.coords (translateHom h f) = eval (x * h).coords f := by
  have h1 : (eval x.coords).comp (translateHom h).toRingHom = eval (x * h).coords := by
    refine ringHom_ext (fun c ↦ ?_) fun p ↦ ?_
    · simp [translateHom]
    · rw [RingHom.comp_apply, eval_X]
      change eval x.coords (translateHom h (X p)) = _
      rw [translateHom_X, map_sum]
      simp only [map_mul, eval_C, eval_X, Matrix.coords, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  exact congr($h1 f)

/-- The substitution by an invertible matrix, as a linear equivalence. -/
noncomputable def translateEquiv {h : Matrix n n k} (hh : IsUnit h) : MvPolynomial (n × n) k ≃ₗ[k] MvPolynomial (n × n) k :=
  LinearEquiv.ofLinearMap (translateHom h).toLinearMap (translateHom h⁻¹).toLinearMap
    (LinearMap.ext fun f ↦ by
      change translateHom h (translateHom h⁻¹ f) = f
      rw [← translateHom_mul, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det h).mp hh), translateHom_one])
    (LinearMap.ext fun f ↦ by
      change translateHom h⁻¹ (translateHom h f) = f
      rw [← translateHom_mul, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det h).mp hh), translateHom_one])

/-- The value of a homogeneous polynomial at `x d`, where `d` is the diagonal matrix with the entries `s ^ χ i`. -/
lemma eval_mul_diagonal (x : Matrix n n k) (s : kˣ) {b : ℤ} {f : MvPolynomial (n × n) k} (hf : f.IsWeightedHomogeneous (fun p : n × n ↦ χ p.2) b) :
    eval (x * diagonal fun i ↦ ((s ^ χ i : kˣ) : k)).coords f = ((s ^ b : kˣ) : k) * eval x.coords f := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have h1 (p : n × n) : (x * diagonal fun i ↦ ((s ^ χ i : kˣ) : k)).coords p = x.coords p * ((s ^ χ p.2 : kˣ) : k) := Matrix.mul_diagonal _ _ _ _
  have h2 : ∏ p : n × n, ((s ^ χ p.2 : kˣ) : k) ^ α p = ((s ^ b : kˣ) : k) := by
    rw [← hf (mem_support_iff.mp hα), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp only [← Units.val_pow_eq_pow_val]
    rw [← Units.coe_prod]
    congr 1
    have h3 (T : Finset (n × n)) : ∏ p ∈ T, (s ^ χ p.2) ^ α p = s ^ ∑ p ∈ T, α p • χ p.2 := by
      induction T using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
      | insert p T hp ih => rw [Finset.prod_insert hp, Finset.sum_insert hp, zpow_add, ih, ← zpow_natCast, ← zpow_mul, mul_comm (χ p.2), nsmul_eq_mul]
    exact h3 _
  simp only [h1, mul_pow, Finset.prod_mul_distrib, h2]
  ring

/-- Let `Γ` be a closed group that contains the diagonal matrices with the entries `s ^ χ i`. If `g` is in `Γ` and its minors are not zero, then the matrix
`cellLevi χ g` is in `Γ`. -/
theorem cellLevi_mem [Infinite k] {Γ : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed)
    (hχ : ∀ s : kˣ, ∃ d ∈ Γ, (d : Matrix n n k) = diagonal fun i ↦ ((s ^ χ i : kˣ) : k)) {g : GL n k} (hg : g ∈ Γ) (hm : cellMinor χ (g : Matrix n n k) ≠ 0) :
    ∃ c ∈ Γ, (c : Matrix n n k) = cellLevi χ (g : Matrix n n k) := by
  classical
  let w (p : n × n) : ℤ := χ p.2
  let Z : Set (n × n → k) := {x | ∃ g ∈ Γ, ∀ i j, (g : Matrix n n k) i j = x (i, j)}
  let I := vanishingIdeal k Z
  have hI (f : MvPolynomial (n × n) k) : f ∈ I ↔ ∀ γ ∈ Γ, eval (γ : Matrix n n k).coords f = 0 := by
    refine mem_vanishingIdeal_iff_eval.trans ⟨fun h γ hγ ↦ h _ ⟨γ, hγ, fun i j ↦ rfl⟩, ?_⟩
    rintro h z ⟨γ, hγ, hγz⟩
    have h1 : (γ : Matrix n n k).coords = z := funext fun p ↦ hγz p.1 p.2
    rw [← h1]
    exact h γ hγ
  obtain ⟨S, hS⟩ : I.FG := IsNoetherian.noetherian _
  let m := ∑ P ∈ S, P.totalDegree
  let M : Submodule k (MvPolynomial (n × n) k) := I.restrictScalars k ⊓ restrictTotalDegree (n × n) k m
  have hMm (f : MvPolynomial (n × n) k) : f ∈ M ↔ f ∈ I ∧ f.totalDegree ≤ m := and_congr Iff.rfl (mem_restrictTotalDegree _ _ _)
  have hdfin : FiniteDimensional k (restrictTotalDegree (n × n) k m) := by
    have h1 : {α : n × n →₀ ℕ | (α.sum fun _ e ↦ e) ≤ m}.Finite := by
      refine (Finsupp.finite_of_degree_le m).subset fun α hα ↦ ?_
      change α.degree ≤ m
      rw [Finsupp.degree_apply]
      exact hα
    have : Finite {α : n × n →₀ ℕ | (α.sum fun _ e ↦ e) ≤ m} := h1
    exact Module.Finite.of_basis (basisRestrictSupport k {α : n × n →₀ ℕ | (α.sum fun _ e ↦ e) ≤ m})
  have hMfd : FiniteDimensional k M := Submodule.finiteDimensional_of_le inf_le_right
  -- homogeneous parts
  let cp (b : ℤ) (f : MvPolynomial (n × n) k) : MvPolynomial (n × n) k := weightedHomogeneousComponent w b f
  let Bs (f : MvPolynomial (n × n) k) : Finset ℤ := f.support.image (Finsupp.weight w)
  have hcp (b : ℤ) (f : MvPolynomial (n × n) k) : (cp b f).IsWeightedHomogeneous w b := weightedHomogeneousComponent_isWeightedHomogeneous b f
  have hsum (f : MvPolynomial (n × n) k) : ∑ b ∈ Bs f, cp b f = f := by
    ext α
    rw [coeff_sum]
    simp only [cp, coeff_weightedHomogeneousComponent]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_image_of_mem _ (mem_support_iff.mpr (Ne.symm hne)))
  have hcpdeg (b : ℤ) (f : MvPolynomial (n × n) k) : (cp b f).totalDegree ≤ f.totalDegree := by
    refine Finset.sup_le fun α hα ↦ ?_
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hα
    split_ifs at hα with h
    · exact le_totalDegree (mem_support_iff.mpr hα)
    · exact (hα rfl).elim
  have hlin : LinearIndependent k fun b : ℤ ↦ (fun s : kˣ ↦ ((s ^ b : kˣ) : k)) := by
    have hinj : Function.Injective fun b : ℤ ↦ (Units.coeHom k).comp (zpowGroupHom b : kˣ →* kˣ) := fun b b' hbb ↦ by
      by_contra hne
      have hne' : (b - b').natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
      have h1 (s : kˣ) : s ^ (b - b').natAbs = 1 := by
        have h2 : s ^ b = s ^ b' := Units.ext congr($hbb s)
        have h3 : s ^ (b - b') = 1 := by rw [zpow_sub, h2, mul_inv_cancel]
        rcases Int.natAbs_eq (b - b') with h4 | h4
        · rwa [h4, zpow_natCast] at h3
        · rwa [h4, zpow_neg, zpow_natCast, inv_eq_one] at h3
      have h2 : (Polynomial.X ^ (b - b').natAbs - 1 : Polynomial k) = 0 :=
        Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun s hs ↦ by
          have h3 := congrArg Units.val (h1 (Units.mk0 s hs))
          rw [Units.val_pow_eq_pow_val, Units.val_one] at h3
          change s ^ _ = 1 at h3
          change Polynomial.eval s _ = 0
          rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, h3, sub_self])
      exact (Polynomial.monic_X_pow_sub_C (1 : k) hne').ne_zero (by rw [Polynomial.C_1]; exact h2)
    exact (linearIndependent_monoidHom kˣ k).comp _ hinj
  have hcpI (f : MvPolynomial (n × n) k) (hf : f ∈ I) (b : ℤ) : cp b f ∈ I := by
    by_cases hb : b ∈ Bs f
    · refine (hI _).mpr fun γ hγ ↦ ?_
      have h1 : ∑ b ∈ Bs f, eval (γ : Matrix n n k).coords (cp b f) • (fun s : kˣ ↦ ((s ^ b : kˣ) : k)) = 0 := funext fun s ↦ by
        obtain ⟨d, hd, hds⟩ := hχ s
        have h2 := (hI f).mp hf (γ * d) (mul_mem hγ hd)
        rw [Units.val_mul, hds, ← hsum f, map_sum] at h2
        simp only [fun b ↦ eval_mul_diagonal (χ := χ) (γ : Matrix n n k) s (hcp b f)] at h2
        rw [Finset.sum_apply, Pi.zero_apply, ← h2]
        exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      exact linearIndependent_iff'.mp hlin _ _ h1 b hb
    · have h1 : cp b f = 0 := weightedHomogeneousComponent_eq_zero' b f fun α hα h ↦ hb (h ▸ Finset.mem_image_of_mem _ hα)
      rw [h1]
      exact zero_mem _
  have hcpM (f : MvPolynomial (n × n) k) (hf : f ∈ M) (b : ℤ) : cp b f ∈ M :=
    (hMm _).mpr ⟨hcpI f ((hMm f).mp hf).1 b, (hcpdeg b f).trans ((hMm f).mp hf).2⟩
  -- the filtrations
  let F (a : ℤ) : Submodule k (MvPolynomial (n × n) k) := weightGe χ a
  let G (a : ℤ) : Submodule k (MvPolynomial (n × n) k) := weightGe (fun i ↦ -χ i) (1 - a)
  have hwneg (α : n × n →₀ ℕ) : Finsupp.weight (fun p : n × n ↦ -χ p.2) α = -Finsupp.weight w α := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ smul_neg _ _
  have hF (a : ℤ) (f : MvPolynomial (n × n) k) : f ∈ F a ↔ ∀ α, coeff α f ≠ 0 → a ≤ Finsupp.weight w α := mem_weightGe
  have hG (a : ℤ) (f : MvPolynomial (n × n) k) : f ∈ G a ↔ ∀ α, coeff α f ≠ 0 → Finsupp.weight w α < a := by
    refine mem_weightGe.trans (forall_congr' fun α ↦ imp_congr_right fun _ ↦ ?_)
    rw [hwneg]
    lia
  have hFG (a : ℤ) : Disjoint (F a) (G a) := by
    rw [Submodule.disjoint_def]
    intro f hf hf'
    ext α
    rw [coeff_zero]
    by_contra hα
    exact absurd ((hF a f).mp hf α hα) (not_le.mpr ((hG a f).mp hf' α hα))
  have hcpF (b a : ℤ) (f : MvPolynomial (n × n) k) (h : a ≤ b) : cp b f ∈ F a := weightGe_anti χ h (isWeightedHomogeneous_mem_weightGe (hcp b f))
  have hcpG (b a : ℤ) (f : MvPolynomial (n × n) k) (h : b < a) : cp b f ∈ G a := (hG a _).mpr fun α hα ↦ by
    rw [hcp b f hα]
    exact h
  have hMFG (a : ℤ) : M ≤ (M ⊓ F a) ⊔ (M ⊓ G a) := fun f hf ↦ by
    rw [← hsum f]
    refine sum_mem fun b _ ↦ ?_
    rcases lt_or_ge b a with h | h
    · exact Submodule.mem_sup_right ⟨hcpM f hf b, hcpG b a f h⟩
    · exact Submodule.mem_sup_left ⟨hcpM f hf b, hcpF b a f h⟩
  -- the matrices
  let q := cellUpper χ (g : Matrix n n k)
  let u := (g : Matrix n n k) * q
  have hu (i j : n) (h : χ j ≤ χ i) : u i j = (1 : Matrix n n k) i j := mul_cellUpper_apply hm h
  have huU : IsUnit u := isUnit_of_lower_unipotent hu
  have hqU : IsUnit q := by
    have h1 : q = ((g⁻¹ : GL n k) : Matrix n n k) * u := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [h1]
    exact (g⁻¹ : GL n k).isUnit.mul huU
  have hqup (l j : n) (h : q l j ≠ 0) : χ j ≤ χ l := by
    by_contra hlt
    exact h (cellUpper_apply_eq_zero hm (not_le.mp hlt))
  have hulow (l j : n) (h : u l j ≠ 0) : -χ j ≤ -χ l := by
    by_contra hlt
    have h1 : χ j < χ l := by lia
    rw [hu l j h1.le, Matrix.one_apply_ne (fun hlj ↦ h1.ne (congrArg χ hlj).symm)] at h
    exact h rfl
  let p : MvPolynomial (n × n) k ≃ₗ[k] MvPolynomial (n × n) k := (translateEquiv hqU).symm
  let υ : MvPolynomial (n × n) k ≃ₗ[k] MvPolynomial (n × n) k := translateEquiv huU
  let N := M.map (p : MvPolynomial (n × n) k →ₗ[k] MvPolynomial (n × n) k)
  have hgM (γ : GL n k) (hγ : γ ∈ Γ) (f : MvPolynomial (n × n) k) (hf : f ∈ M) : translateHom (γ : Matrix n n k) f ∈ M := by
    rw [hMm] at hf ⊢
    refine ⟨(hI _).mpr fun γ' hγ' ↦ ?_, (totalDegree_translateHom_le _ _).trans hf.2⟩
    rw [eval_translateHom, ← Units.val_mul]
    exact (hI f).mp hf.1 _ (mul_mem hγ' hγ)
  have hdet : IsUnit q.det := (Matrix.isUnit_iff_isUnit_det q).mp hqU
  have hυp (f : MvPolynomial (n × n) k) : υ (p f) = translateHom (g : Matrix n n k) f := by
    change translateHom u (translateHom q⁻¹ f) = _
    rw [← translateHom_mul, mul_assoc, mul_nonsing_inv _ hdet, mul_one]
  have huN : M = N.map (υ : MvPolynomial (n × n) k →ₗ[k] MvPolynomial (n × n) k) := by
    refine le_antisymm (fun f hf ↦ ?_) ?_
    · refine ⟨_, ⟨translateHom ((g⁻¹ : GL n k) : Matrix n n k) f, hgM _ (inv_mem hg) f hf, rfl⟩, ?_⟩
      change υ (p _) = f
      rw [hυp, ← translateHom_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, translateHom_one]
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      change υ (p f) ∈ M
      rw [hυp]
      exact hgM g hg f hf
  -- bounds for the weights
  let K := m * ∑ j, (χ j).natAbs
  have hbound (f : MvPolynomial (n × n) k) (hf : f.totalDegree ≤ m) (α : n × n →₀ ℕ) (hα : coeff α f ≠ 0) : |Finsupp.weight w α| ≤ (K : ℤ) := by
    have h1 : ∑ p : n × n, α p ≤ m := by
      refine le_trans (le_of_eq ?_) ((le_totalDegree (mem_support_iff.mpr hα)).trans hf)
      rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 (p : n × n) : |α p • w p| ≤ ((α p * ∑ j, (χ j).natAbs : ℕ) : ℤ) := by
      rw [nsmul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun j ↦ (χ j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2)
    refine (Finset.sum_le_sum fun p _ ↦ h2 p).trans ?_
    rw [← Nat.cast_sum, ← Finset.sum_mul]
    exact_mod_cast Nat.mul_le_mul_right _ h1
  have hNdeg (f : MvPolynomial (n × n) k) (hf : f ∈ N) : f.totalDegree ≤ m := by
    obtain ⟨f', hf', rfl⟩ := hf
    exact (totalDegree_translateHom_le _ _).trans ((hMm f').mp hf').2
  have h₀ : N ⊓ G (-K) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
    ext α
    rw [coeff_zero]
    by_contra hα
    have h1 := hbound f (hNdeg f hf.1) α hα
    have h2 := (hG _ f).mp hf.2 α hα
    rw [abs_le] at h1
    lia
  have h₁ : N ≤ G (-K + (2 * K + 1 : ℕ)) := fun f hf ↦ (hG _ f).mpr fun α hα ↦ by
    have h1 := hbound f (hNdeg f hf) α hα
    rw [abs_le] at h1
    push_cast
    lia
  have hNM : N = M := by
    refine Submodule.eq_of_filtrations hFG (fun a f hf ↦ ?_) hMFG p υ (fun a f hf ↦ ?_) (fun a f hf ↦ ?_) (fun a f hf hf' ↦ ?_) rfl huN h₀ h₁
    · rw [hG] at hf ⊢
      exact fun α hα ↦ (hf α hα).trans (by lia)
    · exact translateHom_mem_weightGe (inv_apply_of_upper hqU hqup) hf
    · exact translateHom_mem_weightGe (χ := fun i ↦ -χ i) (inv_apply_of_upper (χ := fun i ↦ -χ i) huU hulow) hf
    · have hfh : f.IsWeightedHomogeneous (fun p : n × n ↦ -χ p.2) (-a) := fun α hα ↦ by
        have h1 := (hF a f).mp hf α hα
        have h2 := (hG _ f).mp hf' α hα
        rw [hwneg]
        lia
      have h1 := (translateHom_of_upper (χ := fun i ↦ -χ i) hulow hfh).2
      have h2 : sameWeight (fun i ↦ -χ i) u = 1 := by
        ext i j
        rw [sameWeight]
        split_ifs with h
        · exact hu i j (neg_injective h).ge
        · rw [Matrix.one_apply_ne fun hij ↦ h (congrArg (fun i ↦ -χ i) hij)]
      rw [h2, translateHom_one, show -a + 1 = 1 - a by ring] at h1
      exact h1
  -- the part with equal weights
  have hc (f : MvPolynomial (n × n) k) (hf : f ∈ M) : eval (cellLevi χ (g : Matrix n n k)).coords f = 0 := by
    have key (b : ℤ) : eval (cellLevi χ (g : Matrix n n k)).coords (cp b f) = 0 := by
      have h1 : translateHom q (cp b f) ∈ M := by
        have h2 : cp b f ∈ N := hNM.symm ▸ hcpM f hf b
        obtain ⟨f', hf', hff⟩ := h2
        have h3 : translateHom q (cp b f) = f' := by
          rw [← hff]
          exact (translateEquiv hqU).apply_symm_apply f'
        rw [h3]
        exact hf'
      obtain ⟨h2, h3⟩ := translateHom_of_upper hqup (hcp b f)
      have h4 : cp b (translateHom q (cp b f)) = translateHom (sameWeight χ q) (cp b f) := by
        have h5 : translateHom q (cp b f) = translateHom (sameWeight χ q) (cp b f) + (translateHom q (cp b f) - translateHom (sameWeight χ q) (cp b f)) := by
          rw [add_sub_cancel]
        have h6 : cp b (translateHom q (cp b f) - translateHom (sameWeight χ q) (cp b f)) = 0 :=
          weightedHomogeneousComponent_eq_zero' b _ fun α hα h ↦ by
            have h7 := mem_weightGe.mp h3 α (mem_support_iff.mp hα)
            change b + 1 ≤ Finsupp.weight w α at h7
            lia
        conv_lhs => rw [h5]
        refine (map_add (weightedHomogeneousComponent w b) _ _).trans ?_
        refine (congrArg₂ (· + ·) ((weightedHomogeneousComponent_of_mem h2).trans (ite_eq_left rfl)) h6).trans (add_zero _)
      have h5 := hcpM _ h1 b
      rw [h4] at h5
      have h6 := (hI _).mp ((hMm _).mp h5).1 1 (one_mem Γ)
      rw [eval_translateHom, Units.val_one, one_mul] at h6
      exact h6
    rw [← hsum f, map_sum]
    exact Finset.sum_eq_zero fun b _ ↦ key b
  have hmem {P : MvPolynomial (n × n) k} (hP : P ∈ Submodule.span (MvPolynomial (n × n) k) (S : Set (MvPolynomial (n × n) k))) : P ∈ I := hS ▸ hP
  obtain ⟨c, hcΓ, hcc⟩ := isZariskiClosed_iff.mp hΓ (cellLevi χ (g : Matrix n n k)).coords fun f hf ↦ by
    have h1 : f ∈ Ideal.span (S : Set (MvPolynomial (n × n) k)) := hS.symm ▸ hf
    induction h1 using Submodule.span_induction with
    | mem P hPS => exact hc P ((hMm P).mpr ⟨hf,
        Finset.single_le_sum (f := fun P : MvPolynomial (n × n) k ↦ P.totalDegree) (fun _ _ ↦ Nat.zero_le _) hPS⟩)
    | zero => rw [map_zero]
    | add P P' hP1 hP2 ih ih' => rw [map_add, ih (hmem hP1), ih' (hmem hP2), add_zero]
    | smul a P hP1 ih => rw [smul_eq_mul, map_mul, ih (hmem hP1), mul_zero]
  exact ⟨c, hcΓ, Matrix.ext hcc⟩

end Subgroup
