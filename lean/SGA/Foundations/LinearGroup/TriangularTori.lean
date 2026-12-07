/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import SGA.Foundations.LinearGroup.BorelSubgroups
import SGA.Foundations.LinearGroup.TorusConjugacy

/-!
# The image of a homomorphism to a torus

Let `k` be an algebraically closed field, and `B` a closed irreducible subgroup of `GL n k` which stabilizes a complete flag.

* `Subgroup.exists_torus_of_characters`: let `e` be a homomorphism from `B` to a group `(kˣ) ^ d`, given by regular functions. The image of `e` is a torus:
  it is the set of the `(t ^ m 1, …, t ^ m d)`, for some vectors of integers `m i`.
-/

open MvPolynomial Matrix

variable {k : Type*} [Field k]

section Weights

variable {r : ℕ}

lemma torusWeight_add (t : Fin r → kˣ) (v w : Fin r → ℤ) : torusWeight t (v + w) = torusWeight t v * torusWeight t w := by
  simp only [torusWeight, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

lemma torusWeight_zero (t : Fin r → kˣ) : torusWeight t 0 = 1 := by simp [torusWeight]

lemma torusWeight_smul (t : Fin r → kˣ) (a : ℤ) (v : Fin r → ℤ) : torusWeight t (a • v) = torusWeight t v ^ a := by
  simp only [torusWeight, Pi.smul_apply, smul_eq_mul, mul_comm a, zpow_mul, Finset.prod_zpow]

lemma torusWeight_sum {ι : Type*} (t : Fin r → kˣ) (s : Finset ι) (v : ι → Fin r → ℤ) : torusWeight t (∑ i ∈ s, v i) = ∏ i ∈ s, torusWeight t (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, torusWeight_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, torusWeight_add, ih]

lemma torusWeight_single (t : Fin r → kˣ) (c : Fin r) : torusWeight t (Pi.single c 1) = t c := by
  rw [torusWeight, Finset.prod_eq_single c]
  · rw [Pi.single_eq_same, zpow_one]
  · intro c' _ hc'
    rw [Pi.single_eq_of_ne hc', zpow_zero]
  · exact fun h ↦ (h (Finset.mem_univ c)).elim

lemma torusWeight_one (v : Fin r → ℤ) : torusWeight (1 : Fin r → kˣ) v = 1 := by simp [torusWeight]

/-- The homomorphism defined by a vector of integers. -/
def torusWeightHom (v : Fin r → ℤ) : (Fin r → kˣ) →* kˣ where
  toFun t := torusWeight t v
  map_one' := torusWeight_one v
  map_mul' t t' := torusWeight_mul t t' v

end Weights

namespace Subgroup

variable {n : Type} [Fintype n] [DecidableEq n]

lemma prod_zpow_mem_regularFunctions {Γ : Type*} [Group Γ] {ρ : Γ →* GL n k} {d : ℕ} (e : Γ →* (Fin d → kˣ))
    (he : ∀ i, (fun g ↦ (e g i : k)) ∈ regularFunctions ρ) (v : Fin d → ℤ) : (fun g ↦ (torusWeight (e g) v : k)) ∈ regularFunctions ρ := by
  have h1 (i : Fin d) : (fun g ↦ ((e g i ^ v i : kˣ) : k)) ∈ regularFunctions ρ := by
    rcases Int.eq_nat_or_neg (v i) with ⟨a, ha | ha⟩
    · have h2 : (fun g ↦ ((e g i ^ v i : kˣ) : k)) = (fun g ↦ (e g i : k)) ^ a := funext fun g ↦ by
        rw [ha, zpow_natCast, Units.val_pow_eq_pow_val]
        rfl
      rw [h2]
      exact pow_mem (he i) a
    · have h2 : (fun g ↦ ((e g i ^ v i : kˣ) : k)) = (fun g ↦ (e g⁻¹ i : k)) ^ a := funext fun g ↦ by
        rw [ha, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
        change _ = ((e g⁻¹ i : kˣ) : k) ^ a
        rw [map_inv, Pi.inv_apply]
      rw [h2]
      exact pow_mem (inv_mem_regularFunctions (he i)) a
  have h2 : (fun g ↦ (torusWeight (e g) v : k)) = ∏ i, fun g ↦ ((e g i ^ v i : kˣ) : k) := funext fun g ↦ by
    rw [torusWeight, Units.coe_prod, Finset.prod_apply]
  rw [h2]
  exact prod_mem fun i _ ↦ h1 i

/-- A regular function with values in the roots of unity of some order is constant on an irreducible group. -/
lemma eq_one_of_pow_eq_one {Γ : Type*} [Group Γ] {ρ : Γ →* GL n k} (hirr : IsIrreducibleFor ρ (Set.univ : Set Γ)) (χ : Γ →* kˣ)
    (hχ : (fun g ↦ (χ g : k)) ∈ regularFunctions ρ) {a : ℕ} (ha : a ≠ 0) (h : ∀ g, χ g ^ a = 1) (g : Γ) : χ g = 1 := by
  have : NeZero a := ⟨ha⟩
  have h1 := hirr.eq_of_finite hχ ((Polynomial.nthRootsFinset a (1 : k)).finite_toSet.subset (by
    rintro _ ⟨x, -, rfl⟩
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero ha)]
    change (χ x : k) ^ a = 1
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one])) (Set.mem_univ g) (Set.mem_univ 1)
  rw [map_one] at h1
  exact Units.ext h1

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Let `B` be a closed irreducible group of matrices, and `e` a homomorphism to `(kˣ) ^ d` whose coordinates are regular functions. The image of `e` is a
torus: it is the set of the `(t ^ m 1, …, t ^ m d)`, for some vectors of integers `m i`. -/
theorem exists_torus_of_characters {B : Subgroup (GL n k)} (hB : B.IsZariskiClosed) (hirr : B.IsIrreducibleGroup) {d : ℕ} (e : B →* (Fin d → kˣ))
    (he : ∀ i, (fun g ↦ (e g i : k)) ∈ regularFunctions B.subtype) : ∃ (r : ℕ) (m : Fin d → Fin r → ℤ),
      (∀ t : Fin r → kˣ, ∃ b : B, ∀ i, e b i = torusWeight t (m i)) ∧ ∀ b : B, ∃ t : Fin r → kˣ, ∀ i, e b i = torusWeight t (m i) := by
  classical
  -- the relations between the characters
  let X₀ : Submodule ℤ (Fin d → ℤ) :=
    { carrier := {v | ∀ b, torusWeight (e b) v = 1}
      add_mem' := fun {v w} hv hw b ↦ by rw [torusWeight_add, hv b, hw b, one_mul]
      zero_mem' := fun b ↦ torusWeight_zero _
      smul_mem' := fun a v hv b ↦ by rw [torusWeight_smul, hv b, one_zpow] }
  have hX₀ (v : Fin d → ℤ) : v ∈ X₀ ↔ ∀ b, torusWeight (e b) v = 1 := Iff.rfl
  have htf : Module.IsTorsionFree ℤ ((Fin d → ℤ) ⧸ X₀) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun a c hac ↦ ?_
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective X₀ c
    by_cases ha : a = 0
    · exact Or.inl ha
    refine Or.inr ((Submodule.Quotient.mk_eq_zero X₀).mpr ?_)
    rw [← map_smul] at hac
    have h1 : a • v ∈ X₀ := (Submodule.Quotient.mk_eq_zero X₀).mp hac
    refine fun b ↦ eq_one_of_pow_eq_one hirr ((torusWeightHom v).comp e) (prod_zpow_mem_regularFunctions e he v) (Int.natAbs_ne_zero.mpr ha)
      (fun g ↦ ?_) b
    have h2 := h1 g
    rw [torusWeight_smul] at h2
    change torusWeight (e g) v ^ a.natAbs = 1
    rcases Int.natAbs_eq a with h3 | h3
    · rwa [h3, zpow_natCast] at h2
    · rwa [h3, zpow_neg, zpow_natCast, inv_eq_one] at h2
  have hfree : Module.Free ℤ ((Fin d → ℤ) ⧸ X₀) := Module.free_of_finite_type_torsion_free'
  let r := Module.finrank ℤ ((Fin d → ℤ) ⧸ X₀)
  let β : Module.Basis (Fin r) ℤ ((Fin d → ℤ) ⧸ X₀) := Module.finBasis ℤ _
  let π (v : Fin d → ℤ) (c : Fin r) : ℤ := β.repr (X₀.mkQ v) c
  choose w hw using fun c ↦ Submodule.mkQ_surjective X₀ (β c)
  let m (i : Fin d) : Fin r → ℤ := π (Pi.single i 1)
  -- the characters of `B` as characters of the torus
  let ψ (v : Fin r → ℤ) : B →* kˣ := (torusWeightHom (∑ c, v c • w c)).comp e
  have hψ (v : Fin d → ℤ) (b : B) : torusWeight (e b) v = ψ (π v) b := by
    have h1 : v - ∑ c, π v c • w c ∈ X₀ := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change X₀.mkQ (v - ∑ c, π v c • w c) = 0
      rw [map_sub, map_sum, sub_eq_zero]
      simp only [map_smul, hw]
      exact (β.sum_repr _).symm
    have h2 := h1 b
    have h3 : torusWeight (e b) v = torusWeight (e b) (v - ∑ c, π v c • w c) * torusWeight (e b) (∑ c, π v c • w c) := by
      rw [← torusWeight_add, sub_add_cancel]
    rw [h3, h2, one_mul]
    rfl
  have hπψ (v : Fin r → ℤ) : π (∑ c, v c • w c) = v := by
    funext c
    change β.repr (X₀.mkQ _) c = _
    rw [map_sum]
    simp only [map_smul, hw]
    rw [β.repr_sum_self]
  have hψinj : Function.Injective ψ := fun v v' hvv ↦ by
    have h1 : ∑ c, v c • w c - ∑ c, v' c • w c ∈ X₀ := fun b ↦ by
      have h2 : ψ v b = ψ v' b := congr($hvv b)
      rw [sub_eq_add_neg, ← neg_one_smul ℤ, torusWeight_add, torusWeight_smul, zpow_neg_one, mul_inv_eq_one]
      exact h2
    have h2 : X₀.mkQ (∑ c, v c • w c) = X₀.mkQ (∑ c, v' c • w c) := by
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero X₀).mpr h1
    rw [← hπψ v, ← hπψ v']
    funext c
    change β.repr (X₀.mkQ _) c = β.repr (X₀.mkQ _) c
    rw [h2]
  have hm (v : Fin d → ℤ) (t : Fin r → kˣ) : ∏ i, torusWeight t (m i) ^ v i = torusWeight t (π v) := by
    have h1 : π v = ∑ i, v i • m i := by
      funext c
      have h2 : X₀.mkQ v = ∑ i, v i • X₀.mkQ (Pi.single i 1) := by
        conv_lhs => rw [pi_eq_sum_univ' v]
        rw [map_sum]
        simp only [map_smul]
      change β.repr (X₀.mkQ v) c = _
      rw [h2, map_sum, Finsupp.finsetSum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      rfl
    rw [h1, torusWeight_sum]
    exact Finset.prod_congr rfl fun i _ ↦ (torusWeight_smul _ _ _).symm
  refine ⟨r, m, fun t ↦ ?_, fun b ↦ ⟨fun c ↦ torusWeight (e b) (w c), fun i ↦ ?_⟩⟩
  · -- the polynomials which vanish on the image
    choose P hP using fun i ↦ exists_polynomial_of_mem_regularFunctions hB (he i)
    let Z : Set (n × n → k) := {x | ∃ g ∈ B, ∀ i j, (g : Matrix n n k) i j = x (i, j)}
    let P' (i : Fin d) : MvPolynomial (n × n) k := MvPolynomial.C (torusWeight t (m i) : k) * P i
    have hval (b : B) : evalMap P ((b : GL n k) : Matrix n n k).coords = fun i ↦ (e b i : k) := funext fun i ↦ (hP i b).symm
    have hval' (b : B) : evalMap P' ((b : GL n k) : Matrix n n k).coords = fun i ↦ (torusWeight t (m i) : k) * (e b i : k) := funext fun i ↦ by
      change eval _ (MvPolynomial.C _ * P i) = _
      rw [map_mul, eval_C, hP i b]
    -- the values of a polynomial, as combinations of characters
    have hlin : LinearIndependent k fun v : Fin r → ℤ ↦ (fun b : B ↦ (ψ v b : k)) := by
      have h1 := (linearIndependent_monoidHom B k).comp (fun v : Fin r → ℤ ↦ (Units.coeHom k).comp (ψ v)) fun v v' hvv ↦ hψinj (MonoidHom.ext fun b ↦
        Units.ext congr($hvv b))
      exact h1
    let coef (F : MvPolynomial (Fin d) k) (u : Fin r → kˣ) : (Fin r → ℤ) →₀ k :=
      ∑ α ∈ F.support, Finsupp.single (π fun i ↦ (α i : ℤ)) (F.coeff α * (torusWeight u (π fun i ↦ (α i : ℤ)) : k))
    have hcoef (F : MvPolynomial (Fin d) k) (u : Fin r → kˣ) (b : B) : eval (fun i ↦ (torusWeight u (m i) : k) * (e b i : k)) F =
        Finsupp.linearCombination k (fun v : Fin r → ℤ ↦ (fun b : B ↦ (ψ v b : k))) (coef F u) b := by
      rw [map_sum, Finset.sum_apply, eval_eq]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul, ← hψ, ← hm, mul_assoc]
      congr 1
      rw [torusWeight, Units.coe_prod, Units.coe_prod, ← Finset.prod_mul_distrib]
      have h1 : ∏ i ∈ α.support, ((torusWeight u (m i) : k) * (e b i : k)) ^ α i = ∏ i, ((torusWeight u (m i) : k) * (e b i : k)) ^ α i :=
        Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
      rw [h1]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, mul_pow]
    have hcoef0 (F : MvPolynomial (Fin d) k) (u : Fin r → kˣ) (v : Fin r → ℤ) :
        coef F u v = (torusWeight u v : k) * coef F 1 v := by
      simp only [coef]
      rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finsupp.single_apply, Finsupp.single_apply, torusWeight_one, Units.val_one, mul_one]
      split_ifs with h
      · rw [h, mul_comm]
      · rw [mul_zero]
    have hvan (F : MvPolynomial (Fin d) k) (u : Fin r → kˣ) : (∀ b : B, eval (fun i ↦ (torusWeight u (m i) : k) * (e b i : k)) F = 0) ↔
        coef F 1 = 0 := by
      have h1 : (∀ b : B, eval (fun i ↦ (torusWeight u (m i) : k) * (e b i : k)) F = 0) ↔ coef F u = 0 := by
        simp only [hcoef]
        constructor
        · exact fun h ↦ (linearIndependent_iff.mp hlin) _ (funext h)
        · intro h b
          rw [h, map_zero]
          rfl
      rw [h1]
      constructor
      · intro h
        ext v
        have h2 := hcoef0 F u v
        rw [h, Finsupp.zero_apply] at h2
        exact (mul_eq_zero.mp h2.symm).resolve_left (Units.ne_zero _)
      · intro h
        ext v
        rw [hcoef0, h, Finsupp.zero_apply, mul_zero]
    have hZval (F : MvPolynomial (Fin d) k) : (∀ z ∈ Z, eval (evalMap P z) F = 0) ↔ ∀ b : B, eval (fun i ↦ (e b i : k)) F = 0 := by
      constructor
      · intro h b
        rw [← hval]
        exact h _ ⟨b, b.2, fun i j ↦ rfl⟩
      · rintro h z ⟨g, hg, hgz⟩
        have h1 : (g : Matrix n n k).coords = z := funext fun p ↦ hgz p.1 p.2
        rw [← h1, hval ⟨g, hg⟩]
        exact h ⟨g, hg⟩
    have hZval' (F : MvPolynomial (Fin d) k) : (∀ z ∈ Z, eval (evalMap P' z) F = 0) ↔
        ∀ b : B, eval (fun i ↦ (torusWeight t (m i) : k) * (e b i : k)) F = 0 := by
      constructor
      · intro h b
        rw [← hval']
        exact h _ ⟨b, b.2, fun i j ↦ rfl⟩
      · rintro h z ⟨g, hg, hgz⟩
        have h1 : (g : Matrix n n k).coords = z := funext fun p ↦ hgz p.1 p.2
        rw [← h1, hval' ⟨g, hg⟩]
        exact h ⟨g, hg⟩
    obtain ⟨z, ⟨g, hg, hgz⟩, z', ⟨g', hg', hgz'⟩, hzz⟩ := exists_evalMap_eq_evalMap (Y := Z) (Y' := Z) hB hB
      ⟨(1 : Matrix n n k).coords, 1, one_mem _, fun i j ↦ rfl⟩ P P' fun F ↦ by
      rw [hZval, hZval', hvan F t, ← hvan F 1]
      simp only [torusWeight_one, Units.val_one, one_mul]
    have h1 : (g : Matrix n n k).coords = z := funext fun p ↦ hgz p.1 p.2
    have h2 : (g' : Matrix n n k).coords = z' := funext fun p ↦ hgz' p.1 p.2
    rw [← h1, ← h2, hval ⟨g, hg⟩, hval' ⟨g', hg'⟩] at hzz
    refine ⟨⟨g, hg⟩ * ⟨g', hg'⟩⁻¹, fun i ↦ ?_⟩
    have h3 : e ⟨g, hg⟩ i = torusWeight t (m i) * e ⟨g', hg'⟩ i := Units.ext (congrFun hzz i)
    rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, h3, mul_inv_cancel_right]
  · have h1 := hψ (Pi.single i 1) b
    rw [torusWeight_single] at h1
    rw [h1]
    change torusWeight (e b) (∑ c, m i c • w c) = _
    rw [torusWeight_sum, torusWeight]
    exact Finset.prod_congr rfl fun c _ ↦ torusWeight_smul _ _ _

end Subgroup
