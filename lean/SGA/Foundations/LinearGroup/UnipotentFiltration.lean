/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.NoncommRing
import SGA.Foundations.LinearGroup.DivisibleComplements
import SGA.Foundations.LinearGroup.StableFlags

/-!
# The unipotent part of a triangular group

Let `x` be a sequence of vectors, and `U i` the span of the first `i` vectors (`Matrix.flagOf x i`).

* `Matrix.flagShift x j`: the matrices which send `U i` to `U (i - j)` for all `i`.
* `Matrix.flagStabilizer x`: the group of the matrices that stabilize all `U i`. `Matrix.flagUnipotent x j`: the normal subgroup of the `g` such that
  `g - 1` is in `flagShift x j`.
* `exists_eigenvalues`: the eigenvalues of the elements of `flagStabilizer x`. The common kernel is `flagUnipotent x 1`.
-/

open MvPolynomial Matrix

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n]

namespace Matrix

/-- The matrices which move all steps of a flag down by `j`. -/
def flagShift (x : ℕ → n → k) (j : ℕ) : Submodule k (Matrix n n k) where
  carrier := {a | ∀ i, ∀ u ∈ flagOf x i, a *ᵥ u ∈ flagOf x (i - j)}
  add_mem' {a b} ha hb i u hu := by
    rw [add_mulVec]
    exact add_mem (ha i u hu) (hb i u hu)
  zero_mem' i u hu := by
    rw [zero_mulVec]
    exact zero_mem _
  smul_mem' c a ha i u hu := by
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ (ha i u hu)

variable {x : ℕ → n → k} {i j : ℕ}

omit [DecidableEq n] in
lemma mul_mem_flagShift {a b : Matrix n n k} (ha : a ∈ flagShift x i) (hb : b ∈ flagShift x j) : a * b ∈ flagShift x (i + j) := fun l u hu ↦ by
  rw [← mulVec_mulVec, add_comm, ← Nat.sub_sub]
  exact ha _ _ (hb l u hu)

omit [DecidableEq n] in
lemma flagShift_anti (h : i ≤ j) : flagShift x j ≤ flagShift x i := fun _ ha l u hu ↦ flagOf_mono x (Nat.sub_le_sub_left h l) (ha l u hu)

omit [DecidableEq n] in
lemma mul_mem_flagShift_left {a b : Matrix n n k} (ha : a ∈ flagShift x 0) (hb : b ∈ flagShift x j) : a * b ∈ flagShift x j := by
  have h1 := mul_mem_flagShift ha hb
  rwa [zero_add] at h1

omit [DecidableEq n] in
lemma mul_mem_flagShift_right {a b : Matrix n n k} (ha : a ∈ flagShift x j) (hb : b ∈ flagShift x 0) : a * b ∈ flagShift x j := mul_mem_flagShift ha hb

lemma eq_zero_of_mem_flagShift {d : ℕ} (hd : flagOf x d = ⊤) {a : Matrix n n k} (ha : a ∈ flagShift x d) : a = 0 := by
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  have h1 := ha d (Pi.single i 1) (hd ▸ trivial)
  rw [Nat.sub_self] at h1
  rw [show a *ᵥ Pi.single i 1 = 0 from h1, zero_mulVec]

lemma pow_mem_flagShift {a : Matrix n n k} (ha : a ∈ flagShift x 1) (e : ℕ) : a ^ e ∈ flagShift x e := by
  induction e with
  | zero =>
    intro i u hu
    rw [pow_zero, one_mulVec]
    exact hu
  | succ e ih =>
    rw [pow_succ]
    exact mul_mem_flagShift ih ha

/-- The matrices which stabilize a flag. -/
def flagStabilizer (x : ℕ → n → k) : Subgroup (GL n k) := ⨅ i, (flagOf x i).stabilizerGL

lemma mem_flagStabilizer {g : GL n k} : g ∈ flagStabilizer x ↔ (g : Matrix n n k) ∈ flagShift x 0 :=
  Subgroup.mem_iInf.trans Iff.rfl

/-- The elements `g` of the stabilizer of a flag such that `g - 1` moves all steps of the flag down by `j`. -/
def flagUnipotent (x : ℕ → n → k) (j : ℕ) : Subgroup (GL n k) where
  carrier := {g | g ∈ flagStabilizer x ∧ (g : Matrix n n k) - 1 ∈ flagShift x j}
  mul_mem' {g h} hg hh := by
    refine ⟨mul_mem hg.1 hh.1, ?_⟩
    have h1 : ((g * h : GL n k) : Matrix n n k) - 1 = ((g : Matrix n n k) - 1) * h + ((h : Matrix n n k) - 1) := by
      rw [Units.val_mul]
      noncomm_ring
    rw [h1]
    exact add_mem (mul_mem_flagShift_right hg.2 (mem_flagStabilizer.mp hh.1)) hh.2
  one_mem' := ⟨one_mem _, by
    rw [Units.val_one, sub_self]
    exact zero_mem _⟩
  inv_mem' {g} hg := by
    refine ⟨inv_mem hg.1, ?_⟩
    have h1 : ((g⁻¹ : GL n k) : Matrix n n k) - 1 = -(((g⁻¹ : GL n k) : Matrix n n k) * ((g : Matrix n n k) - 1)) := by
      rw [mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, neg_sub]
    rw [h1]
    exact neg_mem (mul_mem_flagShift_left (mem_flagStabilizer.mp (inv_mem hg.1)) hg.2)

lemma mem_flagUnipotent {g : GL n k} : g ∈ flagUnipotent x j ↔ g ∈ flagStabilizer x ∧ (g : Matrix n n k) - 1 ∈ flagShift x j := Iff.rfl

lemma flagUnipotent_anti (h : i ≤ j) : flagUnipotent x j ≤ flagUnipotent x i := fun _ hg ↦ ⟨hg.1, flagShift_anti h hg.2⟩

lemma flagUnipotent_eq_bot {d : ℕ} (hd : flagOf x d = ⊤) : flagUnipotent x d = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ Units.ext ?_
  exact sub_eq_zero.mp (eq_zero_of_mem_flagShift hd hg.2)

lemma conj_mem_flagUnipotent {g h : GL n k} (hg : g ∈ flagUnipotent x j) (hh : h ∈ flagStabilizer x) : h * g * h⁻¹ ∈ flagUnipotent x j := by
  refine ⟨mul_mem (mul_mem hh hg.1) (inv_mem hh), ?_⟩
  have h1 : ((h * g * h⁻¹ : GL n k) : Matrix n n k) - 1 = (h : Matrix n n k) * ((g : Matrix n n k) - 1) * ((h⁻¹ : GL n k) : Matrix n n k) := by
    rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [h1]
  exact mul_mem_flagShift_right (mul_mem_flagShift_left (mem_flagStabilizer.mp hh) hg.2) (mem_flagStabilizer.mp (inv_mem hh))

/-- The commutator of two unipotent elements. -/
lemma commutator_mem_flagUnipotent {g h : GL n k} (hg : g ∈ flagUnipotent x (j + 1)) (hh : h ∈ flagUnipotent x (j + 1)) :
    g * h * g⁻¹ * h⁻¹ ∈ flagUnipotent x (j + 1 + 1) := by
  refine ⟨mul_mem (mul_mem (mul_mem hg.1 hh.1) (inv_mem hg.1)) (inv_mem hh.1), ?_⟩
  have h1 : ((g * h * g⁻¹ * h⁻¹ : GL n k) : Matrix n n k) - 1 = (((g : Matrix n n k) - 1) * ((h : Matrix n n k) - 1) -
      ((h : Matrix n n k) - 1) * ((g : Matrix n n k) - 1)) * ((g⁻¹ * h⁻¹ : GL n k) : Matrix n n k) := by
    have h2 : ((g : Matrix n n k) - 1) * ((h : Matrix n n k) - 1) - ((h : Matrix n n k) - 1) * ((g : Matrix n n k) - 1) =
        ((g * h : GL n k) : Matrix n n k) - ((h * g : GL n k) : Matrix n n k) := by
      rw [Units.val_mul, Units.val_mul]
      noncomm_ring
    rw [h2, sub_mul, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← mul_assoc, mul_assoc h g, mul_inv_cancel, mul_one, mul_inv_cancel, Units.val_one]
  rw [h1]
  refine mul_mem_flagShift_right (sub_mem (flagShift_anti (by lia) (mul_mem_flagShift hg.2 hh.2)) (flagShift_anti (by lia) (mul_mem_flagShift hh.2 hg.2)))
    (mem_flagStabilizer.mp (mul_mem (inv_mem hg.1) (inv_mem hh.1)))

/-- If `g ^ m` is further down in the filtration, then `g` is so too, for `m` invertible in `k`. -/
lemma mem_flagUnipotent_of_pow {g : GL n k} (hg : g ∈ flagUnipotent x (j + 1)) {m : ℕ} (hm : (m : k) ≠ 0) (h : g ^ m ∈ flagUnipotent x (j + 1 + 1)) :
    g ∈ flagUnipotent x (j + 1 + 1) := by
  have key (e : ℕ) : ((g ^ e : GL n k) : Matrix n n k) - 1 - (e : k) • ((g : Matrix n n k) - 1) ∈ flagShift x (j + 1 + 1) := by
    induction e with
    | zero =>
      rw [pow_zero, Units.val_one, sub_self, Nat.cast_zero, zero_smul, sub_self]
      exact zero_mem _
    | succ e ih =>
      have h1 : ((g ^ (e + 1) : GL n k) : Matrix n n k) - 1 - ((e + 1 : ℕ) : k) • ((g : Matrix n n k) - 1) =
          (((g ^ e : GL n k) : Matrix n n k) - 1 - (e : k) • ((g : Matrix n n k) - 1)) +
            (((g ^ e : GL n k) : Matrix n n k) - 1) * ((g : Matrix n n k) - 1) := by
        rw [pow_succ, Units.val_mul, Nat.cast_succ, add_smul, one_smul]
        noncomm_ring
      rw [h1]
      exact add_mem ih (flagShift_anti (by lia) (mul_mem_flagShift (pow_mem hg e).2 hg.2))
  refine ⟨hg.1, ?_⟩
  have h1 := sub_mem h.2 (key m)
  rw [sub_sub_cancel] at h1
  have h2 := (flagShift x (j + 1 + 1)).smul_mem (m : k)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hm, one_smul] at h2

/-- The eigenvalues of the elements of the stabilizer of a flag: homomorphisms `e i` such that `g - e i g` sends `U (i + 1)` to `U i`. They are all equal
to `1` iff the element is unipotent. -/
lemma exists_eigenvalue (x : ℕ → n → k) (i : ℕ) : ∃ e : flagStabilizer x →* kˣ,
    (∀ g : flagStabilizer x, ∀ u ∈ flagOf x (i + 1), ((g : GL n k) : Matrix n n k) *ᵥ u - (e g : k) • u ∈ flagOf x i) ∧
      ∀ g : flagStabilizer x, (∀ u ∈ flagOf x (i + 1), ((g : GL n k) : Matrix n n k) *ᵥ u - u ∈ flagOf x i) → e g = 1 := by
  have hst (g : flagStabilizer x) (l : ℕ) (u : n → k) (hu : u ∈ flagOf x l) : ((g : GL n k) : Matrix n n k) *ᵥ u ∈ flagOf x l :=
    mem_flagStabilizer.mp g.2 l u hu
  by_cases hx : x i ∈ flagOf x i
  · refine ⟨1, fun g u hu ↦ ?_, fun _ _ ↦ rfl⟩
    have h1 : flagOf x (i + 1) = flagOf x i := sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    rw [h1] at hu
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    exact sub_mem (hst g i u hu) hu
  · obtain ⟨f, hf, hfU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    have hfU' (u : n → k) (hu : u ∈ flagOf x i) : f u = 0 := by
      have h1 : f u ∈ (flagOf x i).map f := ⟨u, hu, rfl⟩
      rwa [hfU] at h1
    have hdec (g : flagStabilizer x) : ((g : GL n k) : Matrix n n k) *ᵥ x i - (f (((g : GL n k) : Matrix n n k) *ᵥ x i) / f (x i)) • x i ∈ flagOf x i := by
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hst g (i + 1) (x i) ((le_sup_right : _ ≤ flagOf x (i + 1)) (Submodule.mem_span_singleton_self _)))
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [← huv, map_add, hfU' u hu, zero_add, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hf, add_sub_cancel_right]
      exact hu
    let e₀ : flagStabilizer x →* k :=
      { toFun g := f (((g : GL n k) : Matrix n n k) *ᵥ x i) / f (x i)
        map_one' := by
          rw [Subgroup.coe_one, Units.val_one, one_mulVec, div_self hf]
        map_mul' g h := by
          have h1 := hfU' _ (hst g i _ (hdec h))
          rw [mulVec_sub, mulVec_smul, mulVec_mulVec, map_sub, sub_eq_zero, map_smul, smul_eq_mul] at h1
          rw [Subgroup.coe_mul, Units.val_mul, h1]
          field_simp }
    refine ⟨e₀.toHomUnits, fun g u hu ↦ ?_, fun g hg ↦ Units.ext ?_⟩
    · obtain ⟨u', hu', v, hv, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have h1 : ((g : GL n k) : Matrix n n k) *ᵥ (u' + a • x i) - (e₀ g) • (u' + a • x i) = (((g : GL n k) : Matrix n n k) *ᵥ u' - e₀ g • u') +
          a • (((g : GL n k) : Matrix n n k) *ᵥ x i - e₀ g • x i) := by
        rw [mulVec_add, mulVec_smul, smul_add, smul_sub, smul_comm (e₀ g) a]
        abel
      rw [MonoidHom.coe_toHomUnits, h1]
      exact add_mem (sub_mem (hst g i u' hu') (Submodule.smul_mem _ _ hu')) (Submodule.smul_mem _ _ (hdec g))
    · have h1 := hfU' _ (hg (x i) ((le_sup_right : _ ≤ flagOf x (i + 1)) (Submodule.mem_span_singleton_self _)))
      rw [map_sub, sub_eq_zero] at h1
      rw [MonoidHom.coe_toHomUnits, Units.val_one]
      change f _ / f _ = 1
      rw [h1, div_self hf]

/-- The eigenvalues of the elements of the stabilizer of a flag, as a homomorphism. Its kernel is the unipotent part. -/
theorem exists_eigenvalues {d : ℕ} (hd : flagOf x d = ⊤) : ∃ e : flagStabilizer x →* (Fin d → kˣ), ∀ g, e g = 1 ↔ (g : GL n k) ∈ flagUnipotent x 1 := by
  choose e he he' using exists_eigenvalue x
  refine ⟨MonoidHom.pi fun i : Fin d ↦ e i, fun g ↦ ⟨fun hg ↦ ⟨g.2, fun i u hu ↦ ?_⟩, fun hg ↦ funext fun i ↦ he' i g fun u hu ↦ ?_⟩⟩
  · -- reduce to `i ≤ d`
    have key (i : ℕ) (hi : i ≤ d) (u : n → k) (hu : u ∈ flagOf x i) : (((g : GL n k) : Matrix n n k) - 1) *ᵥ u ∈ flagOf x (i - 1) := by
      rw [sub_mulVec, one_mulVec]
      cases i with
      | zero =>
        rw [show u = 0 from hu, mulVec_zero, sub_self]
        exact zero_mem _
      | succ i =>
        have h1 := he i g u hu
        rwa [show e i g = 1 from congrFun hg ⟨i, hi⟩, Units.val_one, one_smul] at h1
    rcases le_total i d with hi | hi
    · exact key i hi u hu
    · exact flagOf_mono x (Nat.sub_le_sub_right hi 1) (key d le_rfl u (hd ▸ trivial))
  · have h1 := hg.2 (i + 1) u hu
    rwa [sub_mulVec, one_mulVec] at h1

end Matrix
