/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import SGA.Foundations.LinearGroup.TorusFixedLines

/-!
# A triangular subgroup that contains all tori, up to conjugation

Let `k` be an algebraically closed field, and `Γ` a closed subgroup of `GL n k`.

* `Matrix.flagOf x i`: the span of the first `i` vectors of a sequence `x`.
* `Subgroup.exists_triangular_subgroup`: there is a closed subgroup `H` of `Γ` that stabilizes a complete flag, such that every torus of `Γ` is conjugate
  in `Γ` to a torus of `H`.

This replaces the theorem that two Borel subgroups are conjugate. `H` need not be connected.
-/

open MvPolynomial Matrix

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}

/-- The elements of `GL n k` which stabilize a subspace. -/
def Submodule.stabilizerGL (U : Submodule k (n → k)) : Subgroup (GL n k) where
  carrier := {g | ∀ u ∈ U, (g : Matrix n n k) *ᵥ u ∈ U}
  mul_mem' {g h} hg hh u hu := by
    rw [Units.val_mul, ← mulVec_mulVec]
    exact hg _ (hh u hu)
  one_mem' u hu := by
    rw [Units.val_one, one_mulVec]
    exact hu
  inv_mem' {g} hg u hu := by
    let f : U →ₗ[k] U := (mulVecLin (g : Matrix n n k)).restrict hg
    have hf : Function.Injective f := fun a b hab ↦ Subtype.ext (g.mulVecEquiv.injective (congrArg Subtype.val hab))
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hf) ⟨u, hu⟩
    have h1 : (g : Matrix n n k) *ᵥ v = u := congrArg Subtype.val hv
    rw [← h1, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    exact v.2

lemma Submodule.mem_stabilizerGL {U : Submodule k (n → k)} {g : GL n k} : g ∈ U.stabilizerGL ↔ ∀ u ∈ U, (g : Matrix n n k) *ᵥ u ∈ U := Iff.rfl

namespace Matrix

/-- The span of the first `i` vectors of a sequence. -/
def flagOf (x : ℕ → n → k) : ℕ → Submodule k (n → k)
  | 0 => ⊥
  | i + 1 => flagOf x i ⊔ Submodule.span k {x i}

omit [Fintype n] [DecidableEq n] in
lemma flagOf_succ (x : ℕ → n → k) (i : ℕ) : flagOf x (i + 1) = flagOf x i ⊔ Submodule.span k {x i} := rfl

omit [Fintype n] [DecidableEq n] in
lemma flagOf_mono (x : ℕ → n → k) : Monotone (flagOf x) := monotone_nat_of_le_succ fun _ ↦ le_sup_left

omit [Fintype n] [DecidableEq n] in
lemma flagOf_congr {x y : ℕ → n → k} {m : ℕ} (h : ∀ i < m, x i = y i) : flagOf x m = flagOf y m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [flagOf_succ, flagOf_succ, ih fun i hi ↦ h i (hi.trans m.lt_succ_self), h m m.lt_succ_self]

omit [DecidableEq n] in
lemma le_finrank_flagOf {x : ℕ → n → k} {m : ℕ} (h : ∀ i < m, x i ∉ flagOf x i) : m ≤ Module.finrank k (flagOf x m) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    refine Nat.succ_le_of_lt ((ih fun i hi ↦ h i (hi.trans m.lt_succ_self)).trans_lt (Submodule.finrank_lt_finrank_of_lt ?_))
    exact lt_of_le_of_ne le_sup_left fun heq ↦ h m m.lt_succ_self (heq ▸ (le_sup_right : _ ≤ flagOf x (m + 1)) (Submodule.mem_span_singleton_self _))

end Matrix

namespace Subgroup

variable [IsAlgClosed k]

/-- Let `H` be a closed group which stabilizes a subspace `U ≠ V`. There is a line of `V / U` whose stabilizer contains a conjugate of every torus of
`H`. -/
lemma exists_line {H : Subgroup (GL n k)} (hH : H.IsZariskiClosed) {U : Submodule k (n → k)} (hU : H ≤ U.stabilizerGL) (hUt : U ≠ ⊤) :
    ∃ x ∉ U, (H ⊓ (U ⊔ Submodule.span k {x}).stabilizerGL).IsZariskiClosed ∧ ∀ {r : ℕ} (τ : (Fin r → kˣ) →* GL n k), IsTorusHom τ →
      (∀ t, τ t ∈ H) → ∃ g ∈ H, ∀ t, g * τ t * g⁻¹ ∈ H ⊓ (U ⊔ Submodule.span k {x}).stabilizerGL := by
  have := IsAlgClosed.instInfinite (K := k)
  obtain ⟨Z, hZ, hZs, ⟨x, hx, hxU⟩, horb⟩ := exists_closed_orbit hH (fun g hg ↦ hU hg) hUt
  refine ⟨x, hxU, ?_, fun τ hτ hτH ↦ ?_⟩
  · exact hH.of_mapsTo (U ⊔ Submodule.span k {x}) ((U ⊔ Submodule.span k {x} : Submodule k (n → k)) : Set (n → k)) fun g ↦ Iff.rfl
  obtain ⟨y, hy, hyU, d, hd⟩ := hτ.exists_eigenvector hτH hZ hZs hx hxU
  obtain ⟨c, hc, g, hg, u, hu, rfl⟩ := horb x hx hxU y hy hyU
  refine ⟨g⁻¹, inv_mem hg, fun t ↦ ?_⟩
  rw [inv_inv]
  have hmem : g⁻¹ * τ t * g ∈ H := mul_mem (mul_mem (inv_mem hg) (hτH t)) hg
  refine ⟨hmem, Submodule.mem_stabilizerGL.mpr fun v hv ↦ ?_⟩
  obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv'
  rw [mulVec_add, mulVec_smul]
  refine add_mem (Submodule.mem_sup_left (hU hmem _ hu')) (Submodule.smul_mem _ _ ?_)
  -- the image of `x`
  let w : k := torusWeight t d
  have h1 : c • ((τ t : Matrix n n k) *ᵥ ((g : Matrix n n k) *ᵥ x)) = c • (w • ((g : Matrix n n k) *ᵥ x)) + (w • u - (τ t : Matrix n n k) *ᵥ u) := by
    have h2 := hd t
    rw [mulVec_add, mulVec_smul, smul_add, smul_comm] at h2
    rw [← add_sub_assoc, ← h2, add_sub_cancel_right]
  have h3 : (τ t : Matrix n n k) *ᵥ ((g : Matrix n n k) *ᵥ x) = w • ((g : Matrix n n k) *ᵥ x) + c⁻¹ • (w • u - (τ t : Matrix n n k) *ᵥ u) := by
    have h4 := congrArg (c⁻¹ • ·) h1
    simpa only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, inv_mul_cancel_left₀ hc] using h4
  have h5 : ((g⁻¹ * τ t * g : GL n k) : Matrix n n k) *ᵥ x =
      w • x + c⁻¹ • (((g⁻¹ : GL n k) : Matrix n n k) *ᵥ (w • u - (τ t : Matrix n n k) *ᵥ u)) := by
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, h3, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mulVec]
  rw [h5, add_comm]
  refine Submodule.add_mem_sup (U.smul_mem _ (hU (inv_mem hg) _ (sub_mem (U.smul_mem _ hu) (hU (hτH t) _ hu)))) ?_
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)

/-- A closed subgroup `Γ` of `GL n k` has a closed subgroup `H` which stabilizes a complete flag, such that every torus of `Γ` is conjugate in `Γ` to a
torus of `H`. -/
theorem exists_triangular_subgroup {Γ : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed) : ∃ (H : Subgroup (GL n k)) (x : ℕ → n → k), H ≤ Γ ∧
    H.IsZariskiClosed ∧ (∀ i, H ≤ (flagOf x i).stabilizerGL) ∧ flagOf x (Fintype.card n) = ⊤ ∧ ∀ {r : ℕ} (τ : (Fin r → kˣ) →* GL n k), IsTorusHom τ →
      (∀ t, τ t ∈ Γ) → ∃ g ∈ Γ, ∀ t, g * τ t * g⁻¹ ∈ H := by
  have key (m : ℕ) : ∃ (H : Subgroup (GL n k)) (x : ℕ → n → k), H ≤ Γ ∧ H.IsZariskiClosed ∧ (∀ i ≤ m, H ≤ (flagOf x i).stabilizerGL) ∧
      (∀ i < m, flagOf x i ≠ ⊤ → x i ∉ flagOf x i) ∧ ∀ {r : ℕ} (τ : (Fin r → kˣ) →* GL n k), IsTorusHom τ →
      (∀ t, τ t ∈ Γ) → ∃ g ∈ Γ, ∀ t, g * τ t * g⁻¹ ∈ H := by
    induction m with
    | zero =>
      refine ⟨Γ, 0, le_rfl, hΓ, fun i hi g hg u hu ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun τ hτ hτΓ ↦ ⟨1, one_mem _, fun t ↦ ?_⟩⟩
      · obtain rfl := Nat.le_zero.mp hi
        rw [show u = 0 from hu, mulVec_zero]
        exact zero_mem _
      · rw [one_mul, inv_one, mul_one]
        exact hτΓ t
    | succ m ih =>
      obtain ⟨H, x, hHΓ, hH, hst, hx, hτ⟩ := ih
      by_cases hU : flagOf x m = ⊤
      · refine ⟨H, x, hHΓ, hH, fun i hi ↦ ?_, fun i hi hi' ↦ ?_, hτ⟩
        · rcases Nat.le_succ_iff.mp hi with hi | rfl
          · exact hst i hi
          · have h1 : flagOf x (m + 1) = ⊤ := top_le_iff.mp (hU ▸ flagOf_mono x m.le_succ)
            rw [h1]
            exact fun g _ u _ ↦ trivial
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact hx i hi hi'
          · exact (hi' hU).elim
      · obtain ⟨v, hv, hcl, hcj⟩ := exists_line hH (hst m le_rfl) hU
        let y : ℕ → n → k := Function.update x m v
        have hy (i : ℕ) (hi : i ≤ m) : flagOf y i = flagOf x i := flagOf_congr fun j hj ↦ Function.update_of_ne (hj.trans_le hi).ne _ _
        have hym : flagOf y (m + 1) = flagOf x m ⊔ Submodule.span k {v} := by
          rw [flagOf_succ, hy m le_rfl, show y m = v from Function.update_self _ _ _]
        refine ⟨_, y, inf_le_left.trans hHΓ, hcl, fun i hi ↦ ?_, fun i hi hi' ↦ ?_, fun τ hτt hτΓ ↦ ?_⟩
        · rcases Nat.le_succ_iff.mp hi with hi | rfl
          · rw [hy i hi]
            exact inf_le_left.trans (hst i hi)
          · rw [hym]
            exact inf_le_right
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · rw [hy i hi.le] at hi' ⊢
            rw [show y i = x i from Function.update_of_ne hi.ne _ _]
            exact hx i hi hi'
          · rw [hy i le_rfl]
            rw [show y i = v from Function.update_self _ _ _]
            exact hv
        · obtain ⟨g, hg, hgt⟩ := hτ τ hτt hτΓ
          obtain ⟨g', hg', hgt'⟩ := hcj _ (hτt.conj g) hgt
          refine ⟨g' * g, mul_mem (hHΓ hg') hg, fun t ↦ ?_⟩
          have h1 : g' * g * τ t * (g' * g)⁻¹ = g' * (g * τ t * g⁻¹) * g'⁻¹ := by group
          rw [h1]
          exact hgt' t
  obtain ⟨H, x, hHΓ, hH, hst, hx, hτ⟩ := key (Fintype.card n)
  have htop : flagOf x (Fintype.card n) = ⊤ := by
    by_contra hne
    have h1 : Fintype.card n ≤ Module.finrank k (flagOf x (Fintype.card n)) :=
      le_finrank_flagOf fun i hi ↦ hx i hi fun h ↦ hne (top_le_iff.mp (h ▸ flagOf_mono x hi.le))
    refine hne (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_))
    rwa [Module.finrank_fintype_fun_eq_card]
  refine ⟨H, x, hHΓ, hH, fun i ↦ ?_, htop, hτ⟩
  rcases le_total i (Fintype.card n) with hi | hi
  · exact hst i hi
  · have h1 : flagOf x i = ⊤ := top_le_iff.mp (htop ▸ flagOf_mono x hi)
    rw [h1]
    exact fun g _ u _ ↦ trivial

end Subgroup
