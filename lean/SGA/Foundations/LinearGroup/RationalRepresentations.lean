/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.BigCellProducts
import SGA.Foundations.LinearGroup.CartanUnipotent

/-!
# Rational representations of a closed group of matrices

Let `Γ` be a closed group of matrices over an algebraically closed field.

* `Subgroup.IsRational ρ`: the entries of the representation `ρ` are regular functions on `Γ`.
* `Subgroup.IsRational.dual`: the dual representation.
* `Subgroup.IsRational.isTorusHom`: tori of `Γ` are diagonal in some basis of the representation.
* `Subgroup.IsRational.exists_limit`: if `g` does not lower the weights of a one-parameter subgroup `σ`, then it does not lower the weights of the representation. The part of
  `g` that keeps the weights is in `Γ`, and acts by the part of `ρ(g)` that keeps the weights.
* `Subgroup.IsRational.exists_closed_orbit`: there is a closed orbit in the projective space of the representation.
* `Subgroup.exists_subquotientRep`: the representation on a quotient of two stable subspaces.
-/

open MvPolynomial Matrix

universe u

namespace Subgroup

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n] {m : Type} [Fintype m] [DecidableEq m] {Γ : Subgroup (GL n k)}

/-- A representation is rational, if its entries are regular functions. -/
def IsRational (ρ : Γ →* GL m k) : Prop := ∀ i j, (fun g ↦ (ρ g : Matrix m m k) i j) ∈ regularFunctions Γ.subtype

/-- The dual of a representation. -/
def dualRep (ρ : Γ →* GL m k) : Γ →* GL m k where
  toFun g := ⟨(ρ g⁻¹ : Matrix m m k)ᵀ, (ρ g : Matrix m m k)ᵀ, by
    rw [← transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, transpose_one], by
    rw [← transpose_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, transpose_one]⟩
  map_one' := Units.ext (by
    change (ρ 1⁻¹ : Matrix m m k)ᵀ = 1
    rw [inv_one, map_one, Units.val_one, transpose_one])
  map_mul' g h := Units.ext (by
    change (ρ (g * h)⁻¹ : Matrix m m k)ᵀ = (ρ g⁻¹ : Matrix m m k)ᵀ * (ρ h⁻¹ : Matrix m m k)ᵀ
    rw [_root_.mul_inv_rev, map_mul, Units.val_mul, transpose_mul])

lemma coe_dualRep (ρ : Γ →* GL m k) (g : Γ) : (dualRep ρ g : Matrix m m k) = (ρ g⁻¹ : Matrix m m k)ᵀ := rfl

/-- The pairing between the dual and the representation is invariant. -/
lemma dualRep_dotProduct (ρ : Γ →* GL m k) (g : Γ) (l v : m → k) : ((dualRep ρ g : Matrix m m k) *ᵥ l) ⬝ᵥ ((ρ g : Matrix m m k) *ᵥ v) = l ⬝ᵥ v := by
  rw [coe_dualRep, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mulVec]

lemma IsRational.dual {ρ : Γ →* GL m k} (h : IsRational ρ) : IsRational (dualRep ρ) := fun i j ↦ inv_mem_regularFunctions (h j i)

lemma IsRational.exists_polynomial [IsAlgClosed k] {ρ : Γ →* GL m k} (h : IsRational ρ) (hΓ : Γ.IsZariskiClosed) :
    ∃ R : m → m → MvPolynomial (n × n) k, ∀ (g : Γ) i j, (ρ g : Matrix m m k) i j = eval ((g : GL n k) : Matrix n n k).coords (R i j) := by
  choose R hR using fun i j ↦ exists_polynomial_of_mem_regularFunctions hΓ (h i j)
  exact ⟨R, fun g i j ↦ hR i j g⟩

/-- A rational representation of an irreducible group is irreducible as a set of matrices. -/
lemma IsRational.isIrreducibleFor {ρ : Γ →* GL m k} (h : IsRational ρ) (hirr : Γ.IsIrreducibleGroup) : IsIrreducibleFor ρ (Set.univ : Set Γ) :=
  IsIrreducibleFor.of_entries hirr h

/-- The restriction to a subgroup is rational. -/
lemma IsRational.comp_inclusion {ρ : Γ →* GL m k} (h : IsRational ρ) {Λ : Subgroup (GL n k)} (hΛ : Λ ≤ Γ) : IsRational (Γ := Λ) (ρ.comp (inclusion hΛ)) :=
  fun i j ↦ comp_mem_regularFunctions (h i j) (inclusion hΛ)

/-- Every function `g ↦ φ (ρ(g) v)` is a regular function. -/
lemma IsRational.dual_mulVec_mem {ρ : Γ →* GL m k} (h : IsRational ρ) (φ : (m → k) →ₗ[k] k) (v : m → k) :
    (fun g ↦ φ ((ρ g : Matrix m m k) *ᵥ v)) ∈ regularFunctions Γ.subtype := by
  have h1 : (fun g ↦ φ ((ρ g : Matrix m m k) *ᵥ v)) = ∑ i, ∑ j, (φ (Pi.single i 1) * v j) • fun g ↦ (ρ g : Matrix m m k) i j := by
    funext g
    conv_lhs => rw [pi_eq_sum_univ' ((ρ g : Matrix m m k) *ᵥ v), map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, Finset.sum_apply, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ Subalgebra.smul_mem _ (h i j) _

section Torus

variable {r : ℕ}

/-- The character `d` of a torus. -/
def torusCharacter (k : Type u) [Field k] (d : Fin r → ℤ) : (Fin r → kˣ) →* k where
  toFun t := (torusWeight t d : k)
  map_one' := by simp [torusWeight]
  map_mul' t t' := by rw [torusWeight_mul, Units.val_mul]

lemma torusWeight_add (t : Fin r → kˣ) (d d' : Fin r → ℤ) : torusWeight t (d + d') = torusWeight t d * torusWeight t d' := by
  simp only [torusWeight, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

lemma torusWeight_neg (t : Fin r → kˣ) (d : Fin r → ℤ) : torusWeight t (-d) = (torusWeight t d)⁻¹ := by
  simp only [torusWeight, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

lemma torusWeight_inv (t : Fin r → kˣ) (d : Fin r → ℤ) : torusWeight t⁻¹ d = torusWeight t (-d) := by
  simp only [torusWeight, Pi.neg_apply, zpow_neg, Pi.inv_apply, inv_zpow]

lemma torusCharacter_injective [Infinite k] : Function.Injective (torusCharacter (r := r) k) := fun d d' h ↦ funext fun c ↦ by
  by_contra hne
  obtain ⟨s, hs⟩ := exists_zpow_ne (k := k) hne
  refine hs (Units.ext ?_)
  have h1 := congr($h (Function.update 1 c s))
  change ((torusWeight (Function.update 1 c s) d : kˣ) : k) = ((torusWeight (Function.update 1 c s) d' : kˣ) : k) at h1
  rwa [torusWeight_update, torusWeight_update] at h1

lemma linearIndependent_torusWeight [Infinite k] : LinearIndependent k fun (d : Fin r → ℤ) (t : Fin r → kˣ) ↦ (torusWeight t d : k) :=
  (linearIndependent_monoidHom (Fin r → kˣ) k).comp _ torusCharacter_injective

/-- Different characters of a torus are linearly independent. -/
lemma torusWeight_coeff_eq_zero [Infinite k] (D : Finset (Fin r → ℤ)) (f : (Fin r → ℤ) → k) (h : ∀ t : Fin r → kˣ, ∑ d ∈ D, f d * (torusWeight t d : k) = 0) (d : Fin r → ℤ)
    (hd : d ∈ D) : f d = 0 := by
  have h1 := linearIndependent_torusWeight (k := k) (r := r)
  rw [linearIndependent_iff'] at h1
  refine h1 D f ?_ d hd
  funext t
  rw [Finset.sum_apply]
  exact h t

/-- The regular functions on a torus are the linear combinations of characters. -/
lemma regularFunction_torus {τ : (Fin r → kˣ) →* Γ} (hτ : IsTorusHom (Γ.subtype.comp τ)) {f : Γ → k} (hf : f ∈ regularFunctions Γ.subtype) :
    (fun t ↦ f (τ t)) ∈ Submodule.span k (Set.range fun (d : Fin r → ℤ) (t : Fin r → kˣ) ↦ (torusWeight t d : k)) := by
  let M : Submonoid ((Fin r → kˣ) → k) :=
    { carrier := Set.range fun (d : Fin r → ℤ) (t : Fin r → kˣ) ↦ (torusWeight t d : k)
      one_mem' := ⟨0, funext fun t ↦ by simp [torusWeight]⟩
      mul_mem' := by
        rintro _ _ ⟨d, rfl⟩ ⟨d', rfl⟩
        exact ⟨d + d', funext fun t ↦ by
          change (torusWeight t (d + d') : k) = (torusWeight t d : k) * (torusWeight t d' : k)
          rw [torusWeight_add, Units.val_mul]⟩ }
  have hM : Submodule.span k (Set.range fun (d : Fin r → ℤ) (t : Fin r → kˣ) ↦ (torusWeight t d : k)) = Subalgebra.toSubmodule (Algebra.adjoin k (M : Set ((Fin r → kˣ) → k))) := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
    rfl
  rw [hM]
  change _ ∈ Algebra.adjoin k (M : Set ((Fin r → kˣ) → k))
  obtain ⟨b, χ, hb⟩ := hτ
  have hmat (t : Fin r → kˣ) : ((τ t : GL n k) : Matrix n n k) = ∑ i, (torusWeight t (χ i) : k) • LinearMap.toMatrix' ((b.coord i).smulRight (b i)) := by
    have h1 : mulVecLin ((τ t : GL n k) : Matrix n n k) = mulVecLin (∑ i, (torusWeight t (χ i) : k) • LinearMap.toMatrix' ((b.coord i).smulRight (b i))) := b.ext fun j ↦ by
      have h2 := hb t j
      rw [mulVecLin_apply, mulVecLin_apply, sum_mulVec, Finset.sum_eq_single j]
      · rw [smul_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
        exact h2
      · intro i _ hij
        rw [smul_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij, zero_smul,
          smul_zero]
      · exact fun h ↦ (h (Finset.mem_univ j)).elim
    exact Matrix.mulVec_injective (funext fun v ↦ LinearMap.congr_fun h1 v)
  have hentry (ψ : (Fin r → ℤ) → Fin r → ℤ) (i j : n) :
      (fun t : Fin r → kˣ ↦ ∑ l, (torusWeight t (ψ (χ l)) : k) * LinearMap.toMatrix' ((b.coord l).smulRight (b l)) i j) ∈ Algebra.adjoin k (M : Set ((Fin r → kˣ) → k)) := by
    have h1 : (fun t : Fin r → kˣ ↦ ∑ l, (torusWeight t (ψ (χ l)) : k) * LinearMap.toMatrix' ((b.coord l).smulRight (b l)) i j) =
        ∑ l, LinearMap.toMatrix' ((b.coord l).smulRight (b l)) i j • fun t : Fin r → kˣ ↦ (torusWeight t (ψ (χ l)) : k) := by
      funext t
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h1]
    exact sum_mem fun l _ ↦ Subalgebra.smul_mem _ (Algebra.subset_adjoin (show _ ∈ Set.range _ from ⟨ψ (χ l), rfl⟩)) _
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine Eq.subst (motive := fun f ↦ f ∈ Algebra.adjoin k (M : Set ((Fin r → kˣ) → k))) (funext fun t ↦ ?_) (hentry id p.1 p.2)
      change _ = ((τ t : GL n k) : Matrix n n k) p.1 p.2
      rw [hmat, Matrix.sum_apply]
      rfl
    · refine Eq.subst (motive := fun f ↦ f ∈ Algebra.adjoin k (M : Set ((Fin r → kˣ) → k))) (funext fun t ↦ ?_) (hentry (fun d ↦ -d) p.1 p.2)
      change _ = (((τ t)⁻¹ : Γ) : GL n k).val p.1 p.2
      rw [← map_inv, hmat, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [torusWeight_inv]
      rfl
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add f h _ _ hf hh => exact add_mem hf hh
  | mul f h _ _ hf hh => exact mul_mem hf hh

/-- Tori of the group are diagonal in some basis of a rational representation. -/
theorem IsRational.isTorusHom [Infinite k] {m : ℕ} {ρ : Γ →* GL (Fin m) k} (h : IsRational ρ) {τ : (Fin r → kˣ) →* Γ} (hτ : IsTorusHom (Γ.subtype.comp τ)) : IsTorusHom (ρ.comp τ) := by
  classical
  choose c hc using fun i j ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (regularFunction_torus hτ (h i j))
  let D : Finset (Fin r → ℤ) := Finset.univ.biUnion fun p : Fin m × Fin m ↦ (c p.1 p.2).support
  let A (d : Fin r → ℤ) : Matrix (Fin m) (Fin m) k := fun i j ↦ c i j d
  have hρ (t : Fin r → kˣ) : (ρ (τ t) : Matrix (Fin m) (Fin m) k) = ∑ d ∈ D, (torusWeight t d : k) • A d := by
    ext i j
    rw [Matrix.sum_apply, ← congrFun (hc i j) t, Finsupp.sum_apply']
    have hsub : (c i j).support ⊆ D := fun d hd ↦ Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hd⟩
    refine (Finset.sum_subset hsub fun d _ hd ↦ ?_).trans (Finset.sum_congr rfl fun d _ ↦ ?_)
    · rw [Finsupp.notMem_support_iff.mp hd]
      exact zero_mul _
    · exact mul_comm (c i j d) (torusWeight t d : k)
  have hact (t : Fin r → kˣ) (v : Fin m → k) (d : Fin r → ℤ) (hd : d ∈ D) : (ρ (τ t) : Matrix (Fin m) (Fin m) k) *ᵥ (A d *ᵥ v) = (torusWeight t d : k) • (A d *ᵥ v) := by
    funext i
    let f (d' : Fin r → ℤ) : k := ((ρ (τ t) : Matrix (Fin m) (Fin m) k) *ᵥ (A d' *ᵥ v)) i - (torusWeight t d' : k) * (A d' *ᵥ v) i
    have h1 (t' : Fin r → kˣ) : ∑ d' ∈ D, f d' * (torusWeight t' d' : k) = 0 := by
      have h2 : (ρ (τ (t * t')) : Matrix (Fin m) (Fin m) k) *ᵥ v = (ρ (τ t) : Matrix (Fin m) (Fin m) k) *ᵥ ((ρ (τ t') : Matrix (Fin m) (Fin m) k) *ᵥ v) := by
        rw [map_mul, map_mul, Units.val_mul, mulVec_mulVec]
      rw [hρ (t * t'), hρ t', sum_mulVec, sum_mulVec, mulVec_sum] at h2
      have h3 := congrFun h2 i
      rw [Finset.sum_apply, Finset.sum_apply] at h3
      rw [← sub_eq_zero.mpr h3.symm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [smul_mulVec, smul_mulVec, mulVec_smul, torusWeight_mul, Units.val_mul]
      simp only [Pi.smul_apply, smul_eq_mul]
      change (((ρ (τ t) : Matrix (Fin m) (Fin m) k) *ᵥ (A d' *ᵥ v)) i - (torusWeight t d' : k) * (A d' *ᵥ v) i) * (torusWeight t' d' : k) = _
      ring
    exact sub_eq_zero.mp (torusWeight_coeff_eq_zero D f h1 d hd)
  refine isTorusHom_of_span (fun p : D × (Fin m → k) ↦ A p.1 *ᵥ p.2) (fun p ↦ p.1) (top_unique fun v _ ↦ ?_) fun t p ↦ hact t p.2 p.1 p.1.2
  have h1 : v = ∑ d ∈ D, A d *ᵥ v := by
    have h2 : (ρ (τ 1) : Matrix (Fin m) (Fin m) k) *ᵥ v = v := by rw [map_one, map_one, Units.val_one, one_mulVec]
    rw [hρ, sum_mulVec] at h2
    conv_lhs => rw [← h2]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_mulVec]
    simp [torusWeight]
  rw [h1]
  exact sum_mem fun d hd ↦ Submodule.subset_span ⟨(⟨d, hd⟩, v), rfl⟩

end Torus

section Limit

/-- A polynomial that agrees with a power, up to a constant. -/
lemma _root_.Polynomial.eval_zero_of_zpow [Infinite k] (p : Polynomial k) (c : k) (e e' : ℤ) (h : ∀ s : kˣ, p.eval (s : k) * ((s ^ e' : kˣ) : k) = ((s ^ e : kˣ) : k) * c) :
    (c ≠ 0 → e' ≤ e) ∧ p.eval 0 = if e = e' then c else 0 := by
  have hinf : {s : k | s ≠ 0}.Infinite := (Set.finite_singleton (0 : k)).infinite_compl
  by_cases hc : c = 0
  · refine ⟨fun h0 ↦ (h0 hc).elim, ?_⟩
    have h1 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun s hs ↦ by
      have h2 := h (Units.mk0 s hs)
      rw [hc, mul_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_right (Units.ne_zero _))
    rw [h1, hc, Polynomial.eval_zero, ite_self]
  have h1 (s : k) (hs : s ≠ 0) : p.eval s = ((Units.mk0 s hs ^ (e - e') : kˣ) : k) * c := by
    have h2 := h (Units.mk0 s hs)
    rw [zpow_sub, Units.val_mul, mul_right_comm, ← h2, Units.val_mk0, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rcases lt_or_ge e e' with hlt | hle
  · exfalso
    obtain ⟨d, hd⟩ : ∃ d : ℕ, e' - e = d + 1 := ⟨(e' - e - 1).toNat, by lia⟩
    have h2 : p * Polynomial.X ^ (d + 1) - Polynomial.C c = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun s hs ↦ by
      change Polynomial.eval s _ = 0
      have h3 : s ^ (d + 1) = ((Units.mk0 s hs ^ (e' - e) : kˣ) : k) := by
        rw [hd]
        norm_cast
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, h1 s hs, h3, mul_right_comm, ← Units.val_mul, ← zpow_add,
        sub_add_sub_cancel, sub_self, zpow_zero, Units.val_one, one_mul, sub_self])
    have h3 := congrArg (Polynomial.eval 0) h2
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero, pow_succ, mul_zero, mul_zero, zero_sub,
      neg_eq_zero] at h3
    exact hc h3
  · refine ⟨fun _ ↦ hle, ?_⟩
    obtain ⟨d, hd⟩ : ∃ d : ℕ, e - e' = d := ⟨(e - e').toNat, by lia⟩
    have h2 : p - Polynomial.C c * Polynomial.X ^ d = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun s hs ↦ by
      change Polynomial.eval s _ = 0
      have h3 : s ^ d = ((Units.mk0 s hs ^ (e - e') : kˣ) : k) := by
        rw [hd]
        norm_cast
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, h1 s hs, h3, mul_comm, sub_self])
    rw [sub_eq_zero.mp h2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    split_ifs with hee
    · have hd0 : d = 0 := by lia
      rw [hd0, pow_zero, mul_one]
    · have hd0 : d ≠ 0 := by lia
      rw [zero_pow hd0, mul_zero]

/-- The entries of a conjugate by a one-parameter subgroup. -/
lemma IsOneParameter.conj_apply {P : GL n k} {N : n → ℤ} {σ : kˣ → GL n k} (hσ : IsOneParameter P N σ) (g : GL n k) (s : kˣ) (i j : n) :
    ((P⁻¹ * (σ s * g * (σ s)⁻¹) * P : GL n k) : Matrix n n k) i j * ((s ^ N j : kˣ) : k) = ((s ^ N i : kˣ) : k) * ((P⁻¹ * g * P : GL n k) : Matrix n n k) i j := by
  have h1 : (P⁻¹ * (σ s * g * (σ s)⁻¹) * P) * (P⁻¹ * σ s * P) = (P⁻¹ * σ s * P) * (P⁻¹ * g * P) := by group
  have h2 : ((P⁻¹ * (σ s * g * (σ s)⁻¹) * P : GL n k) : Matrix n n k) * diagonal (fun i ↦ ((s ^ N i : kˣ) : k)) =
      diagonal (fun i ↦ ((s ^ N i : kˣ) : k)) * ((P⁻¹ * g * P : GL n k) : Matrix n n k) := by
    rw [← hσ s, ← Units.val_mul, ← Units.val_mul, h1]
  have h3 := congrFun (congrFun h2 i) j
  rw [mul_diagonal, diagonal_mul] at h3
  exact h3

variable [IsAlgClosed k]

/-- Let `g` be an element of a closed group that does not lower the weights of a one-parameter subgroup `σ`. There is an element `γ` of the group, whose matrix is the part of the matrix of
`g` that keeps the weights. In every rational representation, `g` does not lower the weights, and `γ` is the part of `g` that keeps the weights. -/
theorem exists_limit (hΓ : Γ.IsZariskiClosed) {P : GL n k} {N : n → ℤ} {σ : kˣ → GL n k} (hσ : IsOneParameter P N σ) (hσΓ : ∀ s, σ s ∈ Γ) {g : GL n k} (hg : g ∈ Γ)
    (hup : IsUpperFor P N g) : ∃ (γ : GL n k) (hγ : γ ∈ Γ),
      (∀ i j, ((P⁻¹ * γ * P : GL n k) : Matrix n n k) i j = if N i = N j then ((P⁻¹ * g * P : GL n k) : Matrix n n k) i j else 0) ∧
      (∀ F : MvPolynomial (n × n) k, (∀ s, eval ((σ s * g * (σ s)⁻¹ : GL n k) : Matrix n n k).coords F = 0) → eval (γ : Matrix n n k).coords F = 0) ∧
      ∀ {m : ℕ} {ρ : Γ →* GL (Fin m) k} (_ : IsRational ρ) {M : Fin m → ℤ} (_ : ∀ s, (ρ ⟨σ s, hσΓ s⟩ : Matrix (Fin m) (Fin m) k) = diagonal fun i ↦ ((s ^ M i : kˣ) : k)),
        (∀ i j, (ρ ⟨g, hg⟩ : Matrix (Fin m) (Fin m) k) i j ≠ 0 → M j ≤ M i) ∧
          ∀ i j, (ρ ⟨γ, hγ⟩ : Matrix (Fin m) (Fin m) k) i j = if M i = M j then (ρ ⟨g, hg⟩ : Matrix (Fin m) (Fin m) k) i j else 0 := by
  have hinf := IsAlgClosed.instInfinite (K := k)
  have hinf' : {s : k | s ≠ 0}.Infinite := (Set.finite_singleton (0 : k)).infinite_compl
  let G : Matrix n n k := ((P⁻¹ * g * P : GL n k) : Matrix n n k)
  let w (p : n × n) : Polynomial k :=
    ∑ i, ∑ j, Polynomial.C ((P : Matrix n n k) p.1 i * G i j * ((P⁻¹ : GL n k) : Matrix n n k) j p.2) * Polynomial.X ^ (N i - N j).toNat
  let E (a : k) : Matrix n n k := fun i j ↦ G i j * a ^ (N i - N j).toNat
  have hw (a : k) : (fun p ↦ (w p).eval a) = ((P : Matrix n n k) * E a * ((P⁻¹ : GL n k) : Matrix n n k)).coords := funext fun p ↦ by
    change (∑ i, ∑ j, _ : Polynomial k).eval a = ((P : Matrix n n k) * E a * ((P⁻¹ : GL n k) : Matrix n n k)) p.1 p.2
    rw [Polynomial.eval_finsetSum, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = (P : Matrix n n k) p.1 i * (G i j * a ^ (N i - N j).toNat) * _
    ring
  have hPE (h : GL n k) (a : k) (hh : ∀ i j, ((P⁻¹ * h * P : GL n k) : Matrix n n k) i j = E a i j) : (h : Matrix n n k) = (P : Matrix n n k) * E a * ((P⁻¹ : GL n k) : Matrix n n k) := by
    have h1 : ((P⁻¹ * h * P : GL n k) : Matrix n n k) = E a := Matrix.ext hh
    rw [← h1, ← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have hs (s : kˣ) : (fun p ↦ (w p).eval (s : k)) = ((σ s * g * (σ s)⁻¹ : GL n k) : Matrix n n k).coords := by
    rw [hw, hPE (σ s * g * (σ s)⁻¹) s fun i j ↦ ?_]
    have h1 := hσ.conj_apply g s i j
    change _ = G i j * (s : k) ^ (N i - N j).toNat
    rcases lt_or_ge (N i) (N j) with hlt | hle
    · have h2 : G i j = 0 := hup i j hlt
      change _ = _ * G i j at h1
      rw [h2, mul_zero] at h1
      rw [h2, zero_mul]
      exact (mul_eq_zero.mp h1).resolve_right (Units.ne_zero _)
    · have h2 : (s : k) ^ (N i - N j).toNat = ((s ^ (N i - N j) : kˣ) : k) := by
        obtain ⟨d, hd⟩ := Int.le.dest hle
        rw [← hd, add_sub_cancel_left, Int.toNat_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      refine mul_right_cancel₀ (Units.ne_zero (s ^ N j)) (h1.trans ?_)
      rw [h2]
      change ((s ^ N i : kˣ) : k) * G i j = G i j * ((s ^ (N i - N j) : kˣ) : k) * ((s ^ N j : kˣ) : k)
      rw [mul_assoc, ← Units.val_mul, ← zpow_add, sub_add_cancel, mul_comm]
  obtain ⟨γ, hγ, hγw⟩ := MvPolynomial.IsZariskiClosed.mem_of_infinite_curve hΓ w hinf' (fun s hs0 ↦ by
    have h1 := hs (Units.mk0 s hs0)
    rw [Units.val_mk0] at h1
    rw [h1]
    exact (mem_matrixSet_iff _).mpr (mul_mem (mul_mem (hσΓ _) hg) (inv_mem (hσΓ _)))) 0
  have hγE : (γ : Matrix n n k) = (P : Matrix n n k) * E 0 * ((P⁻¹ : GL n k) : Matrix n n k) := by
    ext i j
    rw [hγw i j]
    exact congrFun (hw 0) (i, j)
  have hγ0 : ((P⁻¹ * γ * P : GL n k) : Matrix n n k) = E 0 := by
    have h1 : ((P⁻¹ : GL n k) : Matrix n n k) * (P : Matrix n n k) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [Units.val_mul, Units.val_mul, hγE, mul_assoc, mul_assoc, mul_assoc, h1, mul_one, ← mul_assoc, h1, one_mul]
  refine ⟨γ, hγ, fun i j ↦ ?_, fun F hF ↦ ?_, fun {m ρ} hρ {M} hM ↦ ?_⟩
  · rw [hγ0]
    change G i j * 0 ^ (N i - N j).toNat = _
    split_ifs with h
    · rw [h, sub_self, Int.toNat_zero, pow_zero, mul_one]
    · rcases lt_or_ge (N i) (N j) with hlt | hle
      · rw [show G i j = 0 from hup i j hlt, zero_mul]
      · rw [zero_pow (by lia), mul_zero]
  · have h1 (b : k) : eval (fun p ↦ (w p).eval b) F = (aeval w F).eval b := by
      have h2 := comp_aeval_apply w (Polynomial.aeval (R := k) b) F
      rw [Polynomial.coe_aeval_eq_eval] at h2
      rw [h2]
      rfl
    have h2 : aeval w F = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (hinf'.mono fun b hb ↦ by
      change (aeval w F).eval b = 0
      have h3 := hs (Units.mk0 b hb)
      rw [Units.val_mk0] at h3
      rw [← h1, h3]
      exact hF _)
    have h3 : (γ : Matrix n n k).coords = fun p ↦ (w p).eval 0 := by rw [hw, hγE]
    rw [h3, h1, h2, Polynomial.eval_zero]
  · obtain ⟨R, hR⟩ := hρ.exists_polynomial hΓ
    have key (i j : Fin m) := Polynomial.eval_zero_of_zpow (aeval w (R i j)) ((ρ ⟨g, hg⟩ : Matrix (Fin m) (Fin m) k) i j) (M i) (M j) fun s ↦ by
      have h1 (b : k) : eval (fun p ↦ (w p).eval b) (R i j) = (aeval w (R i j)).eval b := by
        have h2 := comp_aeval_apply w (Polynomial.aeval (R := k) b) (R i j)
        rw [Polynomial.coe_aeval_eq_eval] at h2
        rw [h2]
        rfl
      have h2 := hR ⟨σ s * g * (σ s)⁻¹, mul_mem (mul_mem (hσΓ s) hg) (inv_mem (hσΓ s))⟩ i j
      rw [← h1, hs, ← h2]
      have h3 : (⟨σ s * g * (σ s)⁻¹, mul_mem (mul_mem (hσΓ s) hg) (inv_mem (hσΓ s))⟩ : Γ) * ⟨σ s, hσΓ s⟩ = ⟨σ s, hσΓ s⟩ * ⟨g, hg⟩ := Subtype.ext (by
        change σ s * g * (σ s)⁻¹ * σ s = σ s * g
        group)
      have h4 : (ρ ⟨σ s * g * (σ s)⁻¹, mul_mem (mul_mem (hσΓ s) hg) (inv_mem (hσΓ s))⟩ : Matrix (Fin m) (Fin m) k) * diagonal (fun i ↦ ((s ^ M i : kˣ) : k)) =
          diagonal (fun i ↦ ((s ^ M i : kˣ) : k)) * (ρ ⟨g, hg⟩ : Matrix (Fin m) (Fin m) k) := by
        rw [← hM s, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, h3]
      have h5 := congrFun (congrFun h4 i) j
      rw [mul_diagonal, diagonal_mul] at h5
      exact h5
    refine ⟨fun i j ↦ (key i j).1, fun i j ↦ ?_⟩
    rw [← (key i j).2, hR ⟨γ, hγ⟩ i j]
    have h1 := comp_aeval_apply w (Polynomial.aeval (R := k) (0 : k)) (R i j)
    rw [Polynomial.coe_aeval_eq_eval] at h1
    rw [h1]
    have h2 : (γ : Matrix n n k).coords = fun p ↦ (w p).eval 0 := by rw [hw, hγE]
    change eval (γ : Matrix n n k).coords (R i j) = _
    rw [h2]
    rfl

/-- An element that is the identity plus a part which lowers the weights has the same property in all rational representations. -/
theorem IsRational.of_isLowerFor (hΓ : Γ.IsZariskiClosed) {P : GL n k} {N : n → ℤ} {σ : kˣ → GL n k} (hσ : IsOneParameter P N σ) (hσΓ : ∀ s, σ s ∈ Γ) {l : GL n k} (hl : l ∈ Γ)
    (hlow : IsLowerFor P N l) {m : ℕ} {ρ : Γ →* GL (Fin m) k} (hρ : IsRational ρ) {M : Fin m → ℤ}
    (hM : ∀ s, (ρ ⟨σ s, hσΓ s⟩ : Matrix (Fin m) (Fin m) k) = diagonal fun i ↦ ((s ^ M i : kˣ) : k)) (i j : Fin m) (hij : M j ≤ M i) :
    (ρ ⟨l, hl⟩ : Matrix (Fin m) (Fin m) k) i j = (1 : Matrix (Fin m) (Fin m) k) i j := by
  obtain ⟨γ, hγ, hγ1, -, hγ2⟩ := exists_limit hΓ hσ.neg (fun s ↦ hσΓ s⁻¹) hl hlow.isUpperFor
  obtain ⟨h1, h2⟩ := hγ2 hρ (M := fun i ↦ -M i) fun s ↦ by
    rw [hM s⁻¹]
    congr 1
    funext i
    rw [inv_zpow, ← zpow_neg]
  have hγ1' : γ = 1 := by
    have h3 : P⁻¹ * γ * P = 1 := Units.ext (Matrix.ext fun i j ↦ by
      rw [hγ1 i j, Units.val_one]
      split_ifs with h
      · exact hlow i j (neg_injective h).ge
      · rw [Matrix.one_apply_ne fun h0 ↦ h (congrArg (fun i ↦ -N i) h0)])
    have h4 : γ = P * (P⁻¹ * γ * P) * P⁻¹ := by group
    rw [h4, h3, mul_one, mul_inv_cancel]
  rcases hij.lt_or_eq with hlt | heq
  · by_contra hne
    have h3 : (1 : Matrix (Fin m) (Fin m) k) i j = 0 := Matrix.one_apply_ne fun h0 ↦ hlt.ne (congrArg M h0).symm
    rw [h3] at hne
    have h4 := h1 i j hne
    lia
  · have h3 := h2 i j
    rw [ite_eq_left (by rw [heq])] at h3
    rw [← h3]
    have h4 : (⟨γ, hγ⟩ : Γ) = 1 := Subtype.ext hγ1'
    rw [h4, map_one, Units.val_one]

end Limit

section Orbits

/-- A linear condition on the vectors of `k ^ m`, as a polynomial. -/
noncomputable def formPolynomial (l : (m → k) →ₗ[k] k) : MvPolynomial m k := ∑ j, C (l (Pi.single j 1)) * X j

lemma eval_formPolynomial (l : (m → k) →ₗ[k] k) (z : m → k) : eval z (formPolynomial l) = l z := by
  conv_rhs => rw [pi_eq_sum_univ' z, map_sum]
  rw [formPolynomial, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, eval_C, eval_X, map_smul, smul_eq_mul, mul_comm]

lemma isZariskiClosed_forms (L : Set ((m → k) →ₗ[k] k)) : MvPolynomial.IsZariskiClosed {z : m → k | ∀ l ∈ L, l z = 0} := by
  have h1 := isZariskiClosed_setOf_forall fun l : L ↦ formPolynomial l.1
  refine Eq.subst (motive := MvPolynomial.IsZariskiClosed) (Set.ext fun z ↦ ?_) h1
  exact ⟨fun h l hl ↦ (eval_formPolynomial l z).symm.trans (h ⟨l, hl⟩), fun h l ↦ (eval_formPolynomial l.1 z).trans (h l.1 l.2)⟩

omit [DecidableEq m] in
/-- The closure of a set that is stable under a matrix is stable. -/
lemma mulVec_mem_zeroLocus (a : Matrix m m k) {Z : Set (m → k)} (h : ∀ z ∈ Z, a *ᵥ z ∈ Z) (z : m → k) (hz : z ∈ zeroLocus k (vanishingIdeal k Z)) :
    a *ᵥ z ∈ zeroLocus k (vanishingIdeal k Z) := by
  obtain ⟨P, hP⟩ := exists_evalMap_affine a 0
  have h1 := (isZariskiClosed_zeroLocus (vanishingIdeal k Z)).preimage P
  have h2 : evalMap P z ∈ zeroLocus k (vanishingIdeal k Z) := h1.zeroLocus_subset (Z := Z) (fun y hy ↦ by
    rw [Set.mem_preimage, hP, add_zero]
    exact zeroLocus_vanishingIdeal_le Z (h y hy)) hz
  rwa [hP, add_zero] at h2

/-- The orbit of a vector under the group and the nonzero scalars. -/
def repOrbit (ρ : Γ →* GL m k) (x : m → k) : Set (m → k) := {y | ∃ c : k, c ≠ 0 ∧ ∃ g : Γ, y = c • ((ρ g : Matrix m m k) *ᵥ x)}

lemma smul_mem_repOrbit {ρ : Γ →* GL m k} {x : m → k} {c : k} (hc : c ≠ 0) {y : m → k} (hy : y ∈ repOrbit ρ x) : c • y ∈ repOrbit ρ x := by
  obtain ⟨c', hc', g, rfl⟩ := hy
  exact ⟨c * c', mul_ne_zero hc hc', g, by rw [smul_smul]⟩

lemma mulVec_mem_repOrbit {ρ : Γ →* GL m k} {x : m → k} (g : Γ) {y : m → k} (hy : y ∈ repOrbit ρ x) : (ρ g : Matrix m m k) *ᵥ y ∈ repOrbit ρ x := by
  obtain ⟨c', hc', g', rfl⟩ := hy
  exact ⟨c', hc', g * g', by rw [mulVec_smul, mulVec_mulVec, ← Units.val_mul, ← map_mul]⟩

lemma self_mem_repOrbit (ρ : Γ →* GL m k) (x : m → k) : x ∈ repOrbit ρ x := ⟨1, one_ne_zero, 1, by rw [map_one, Units.val_one, one_mulVec, one_smul]⟩

variable [IsAlgClosed k]

/-- Two orbits with the same closure meet. -/
lemma IsRational.exists_mem_repOrbit (hΓ : Γ.IsZariskiClosed) {ρ : Γ →* GL m k} (hρ : IsRational ρ) {x y : m → k}
    (h : vanishingIdeal k (repOrbit ρ x) = vanishingIdeal k (repOrbit ρ y)) : ∃ z, z ∈ repOrbit ρ x ∧ z ∈ repOrbit ρ y := by
  obtain ⟨R, hR⟩ := hρ.exists_polynomial hΓ
  let P (x : m → k) (i : m) : MvPolynomial (Bool ⊕ n × n) k := X (Sum.inl true) * ∑ j, rename Sum.inr (R i j) * C (x j)
  let Y : Set (Bool ⊕ n × n → k) := {y | ∃ (c : Bool → k) (g : GL n k), g ∈ Γ ∧ c true * c false = 1 ∧ y = Sum.elim c (g : Matrix n n k).coords}
  have hP (x : m → k) (c : Bool → k) (g : Γ) : evalMap (P x) (Sum.elim c ((g : GL n k) : Matrix n n k).coords) = c true • ((ρ g : Matrix m m k) *ᵥ x) := by
    funext i
    change eval _ (X (Sum.inl true) * ∑ j, rename Sum.inr (R i j) * C (x j)) = _
    rw [map_mul, eval_X, Sum.elim_inl, map_sum]
    refine congrArg (c true * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_mul, eval_C, eval_rename, Sum.elim_comp_inr]
    exact congrArg (· * x j) (hR g i j).symm
  have hY : MvPolynomial.IsZariskiClosed Y := by
    have h1 := MvPolynomial.IsZariskiClosed.preimage hΓ (fun p ↦ (X (Sum.inr p) : MvPolynomial (Bool ⊕ n × n) k))
    have h2 := isZariskiClosed_setOf_forall fun _ : Unit ↦ (X (Sum.inl true) * X (Sum.inl false) - 1 : MvPolynomial (Bool ⊕ n × n) k)
    refine Eq.subst (motive := MvPolynomial.IsZariskiClosed) (Set.ext fun y ↦ ?_) (h1.inter h2)
    constructor
    · rintro ⟨⟨g, hg, hgy⟩, hy⟩
      refine ⟨fun b ↦ y (Sum.inl b), g, hg, ?_, ?_⟩
      · have h3 := hy ()
        rw [map_sub, map_mul, eval_X, eval_X, map_one, sub_eq_zero] at h3
        exact h3
      · funext s
        rcases s with b | ⟨i, j⟩
        · rfl
        · refine Eq.symm ((hgy i j).trans ?_)
          exact eval_X _
    · rintro ⟨c, g, hg, hc, rfl⟩
      refine ⟨⟨g, hg, fun i j ↦ ?_⟩, fun _ ↦ ?_⟩
      · change _ = eval _ (X (Sum.inr (i, j)))
        rw [eval_X]
        rfl
      · rw [map_sub, map_mul, eval_X, eval_X, map_one, sub_eq_zero]
        exact hc
  have himg (x : m → k) : repOrbit ρ x = evalMap (P x) '' Y := by
    ext z
    constructor
    · rintro ⟨c, hc, g, rfl⟩
      exact ⟨_, ⟨fun b ↦ if b then c else c⁻¹, g, g.2, mul_inv_cancel₀ hc, rfl⟩, hP x _ g⟩
    · rintro ⟨_, ⟨c, g, hg, hc, rfl⟩, rfl⟩
      exact ⟨c true, left_ne_zero_of_mul_eq_one hc, ⟨g, hg⟩, hP x c ⟨g, hg⟩⟩
  rw [himg, himg] at h ⊢
  have hne : Y.Nonempty := ⟨_, 1, 1, one_mem _, mul_one 1, rfl⟩
  have h1 (x : m → k) (Q : MvPolynomial m k) : (∀ z ∈ Y, eval (evalMap (P x) z) Q = 0) ↔ Q ∈ vanishingIdeal k (evalMap (P x) '' Y) := by
    rw [mem_vanishingIdeal_iff_eval, Set.forall_mem_image]
  obtain ⟨z, hz, z', hz', hzz'⟩ := exists_evalMap_eq_evalMap hY hY hne (P x) (P y) fun Q ↦ by rw [h1, h1, h]
  exact ⟨_, ⟨z, hz, rfl⟩, z', hz', hzz'.symm⟩

/-- There is a closed orbit in the projective space of a rational representation that is not zero. -/
theorem IsRational.exists_closed_orbit (hΓ : Γ.IsZariskiClosed) {ρ : Γ →* GL m k} (hρ : IsRational ρ) (hm : Nonempty m) :
    ∃ Z : Set (m → k), MvPolynomial.IsZariskiClosed Z ∧ (∀ c : k, c ≠ 0 → ∀ z ∈ Z, c • z ∈ Z) ∧ (∀ g : Γ, ∀ z ∈ Z, (ρ g : Matrix m m k) *ᵥ z ∈ Z) ∧ (∃ z ∈ Z, z ≠ 0) ∧
      ∀ x ∈ Z, x ≠ 0 → ∀ y ∈ Z, y ≠ 0 → y ∈ repOrbit ρ x := by
  let IsCone (Z : Set (m → k)) : Prop := (∀ c : k, c ≠ 0 → ∀ z ∈ Z, c • z ∈ Z) ∧ ∀ g : Γ, ∀ z ∈ Z, (ρ g : Matrix m m k) *ᵥ z ∈ Z
  let F : Set (Ideal (MvPolynomial m k)) := {I | ∃ Z : Set (m → k), MvPolynomial.IsZariskiClosed Z ∧ IsCone Z ∧ (∃ x ∈ Z, x ≠ 0) ∧ I = vanishingIdeal k Z}
  have hne : F.Nonempty := by
    obtain ⟨i⟩ := hm
    exact ⟨_, Set.univ, isZariskiClosed_univ, ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩, ⟨Pi.single i 1, trivial, fun h ↦ one_ne_zero (by
      have h1 := congrFun h i
      rwa [Pi.single_eq_same] at h1)⟩, rfl⟩
  obtain ⟨I, ⟨Z, hZ, hZs, hZ0, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherianRing (MvPolynomial m k)) F hne
  refine ⟨Z, hZ, hZs.1, hZs.2, hZ0, fun x hx hx0 y hy hy0 ↦ ?_⟩
  have key (x : m → k) (hx : x ∈ Z) (hx0 : x ≠ 0) : vanishingIdeal k (repOrbit ρ x) = vanishingIdeal k Z := by
    have hsub : repOrbit ρ x ⊆ Z := by
      rintro _ ⟨c, hc, g, rfl⟩
      exact hZs.1 c hc _ (hZs.2 g x hx)
    have h1 : vanishingIdeal k Z ≤ vanishingIdeal k (repOrbit ρ x) := vanishingIdeal_anti_mono hsub
    have h2 := zeroLocus_vanishingIdeal_le (k := k) (K := k) (repOrbit ρ x)
    have h3 : vanishingIdeal k (zeroLocus k (vanishingIdeal k (repOrbit ρ x))) = vanishingIdeal k (repOrbit ρ x) :=
      zeroLocus_vanishingIdeal_galoisConnection.u_l_u_eq_u (repOrbit ρ x)
    have h4 := hmax (vanishingIdeal k (repOrbit ρ x)) ⟨_, isZariskiClosed_zeroLocus _, ⟨fun c hc z hz ↦ ?_, fun g ↦ mulVec_mem_zeroLocus _ fun z hz ↦ mulVec_mem_repOrbit g hz⟩,
      ⟨x, h2 (self_mem_repOrbit ρ x), hx0⟩, h3.symm⟩
    · exact (eq_of_le_of_not_lt h1 h4).symm
    · have h5 := mulVec_mem_zeroLocus (c • (1 : Matrix m m k)) (Z := repOrbit ρ x) (fun z hz ↦ by
        rw [smul_mulVec, one_mulVec]
        exact smul_mem_repOrbit hc hz) z hz
      rwa [smul_mulVec, one_mulVec] at h5
  obtain ⟨z, ⟨c, hc, g, hz⟩, c', hc', g', hz'⟩ := hρ.exists_mem_repOrbit hΓ ((key x hx hx0).trans (key y hy hy0).symm)
  refine ⟨c'⁻¹ * c, mul_ne_zero (inv_ne_zero hc') hc, g'⁻¹ * g, ?_⟩
  have h1 : c' • ((ρ g' : Matrix m m k) *ᵥ y) = c • ((ρ g : Matrix m m k) *ᵥ x) := by rw [← hz, hz']
  have h2 := congrArg (fun w ↦ c'⁻¹ • ((ρ g'⁻¹ : Matrix m m k) *ᵥ w)) h1
  rw [mulVec_smul, smul_smul, inv_mul_cancel₀ hc', one_smul, mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mulVec] at h2
  rw [h2, mulVec_smul, smul_smul, mulVec_mulVec, ← Units.val_mul, ← map_mul]

end Orbits

/-- The representation on a quotient `U' / U` of two stable subspaces. -/
lemma exists_subquotientRep {U U' : Submodule k (n → k)} (hU : Γ ≤ U.stabilizerGL) (hU' : Γ ≤ U'.stabilizerGL) :
    ∃ (m : ℕ) (p : U' →ₗ[k] (Fin m → k)) (ρ : Γ →* GL (Fin m) k), Function.Surjective p ∧ (∀ v : U', p v = 0 ↔ (v : n → k) ∈ U) ∧ IsRational ρ ∧
      ∀ (g : Γ) (v : U'), (ρ g : Matrix (Fin m) (Fin m) k) *ᵥ p v = p ⟨((g : GL n k) : Matrix n n k) *ᵥ (v : n → k), hU' g.2 v v.2⟩ := by
  let W : Submodule k U' := U.comap U'.subtype
  let m := Module.finrank k (U' ⧸ W)
  let E : (U' ⧸ W) ≃ₗ[k] (Fin m → k) := (Module.finBasis k (U' ⧸ W)).equivFun
  let p : U' →ₗ[k] (Fin m → k) := E.toLinearMap ∘ₗ W.mkQ
  have hps : Function.Surjective p := E.surjective.comp W.mkQ_surjective
  have hp (v : U') : p v = 0 ↔ (v : n → k) ∈ U := by
    change E (W.mkQ v) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  let f₀ (g : Γ) : U' →ₗ[k] U' := (mulVecLin ((g : GL n k) : Matrix n n k)).restrict fun v hv ↦ hU' g.2 v hv
  let f (g : Γ) : (U' ⧸ W) →ₗ[k] (U' ⧸ W) := W.mapQ W (f₀ g) fun u hu ↦ hU g.2 (u : n → k) hu
  let F (g : Γ) : Matrix (Fin m) (Fin m) k := LinearMap.toMatrix' (E.toLinearMap ∘ₗ f g ∘ₗ E.symm.toLinearMap)
  have hF (g : Γ) (v : U') : F g *ᵥ p v = p (f₀ g v) := by
    rw [LinearMap.toMatrix'_mulVec]
    change E (f g (E.symm (E (W.mkQ v)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hext {a a' : Matrix (Fin m) (Fin m) k} (h : ∀ v, a *ᵥ p v = a' *ᵥ p v) : a = a' := by
    refine Matrix.mulVec_injective (funext fun w ↦ ?_)
    obtain ⟨v, rfl⟩ := hps w
    exact h v
  let F' : Γ →* Matrix (Fin m) (Fin m) k :=
    { toFun := F
      map_one' := hext fun v ↦ by
        rw [hF, one_mulVec]
        refine congrArg p (Subtype.ext ?_)
        change ((1 : GL n k) : Matrix n n k) *ᵥ (v : n → k) = v
        rw [Units.val_one, one_mulVec]
      map_mul' := fun g g' ↦ hext fun v ↦ by
        rw [hF, ← mulVec_mulVec, hF, hF]
        refine congrArg p (Subtype.ext ?_)
        change (((g : GL n k) * (g' : GL n k) : GL n k) : Matrix n n k) *ᵥ (v : n → k) =
          ((g : GL n k) : Matrix n n k) *ᵥ (((g' : GL n k) : Matrix n n k) *ᵥ (v : n → k))
        rw [Units.val_mul, mulVec_mulVec] }
  refine ⟨m, p, F'.toHomUnits, hps, hp, fun i j ↦ ?_, fun g v ↦ hF g v⟩
  obtain ⟨v, hv⟩ := hps (Pi.single j 1)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((LinearMap.proj i : (Fin m → k) →ₗ[k] k) ∘ₗ p)
  have h1 := dual_mulVec_mem_regularFunctions Γ.subtype φ (v : n → k)
  refine Eq.subst (motive := fun f ↦ f ∈ regularFunctions Γ.subtype) (funext fun g ↦ ?_) h1
  change φ (f₀ g v : n → k) = F g i j
  have h2 : φ (f₀ g v : n → k) = p (f₀ g v) i := congr($hφ (f₀ g v))
  rw [h2, ← hF, hv, mulVec_single_one]
  rfl

end Subgroup
