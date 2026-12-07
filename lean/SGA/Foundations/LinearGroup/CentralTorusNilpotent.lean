/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.Nilpotent
import SGA.Foundations.LinearGroup.TorusUnipotent

/-!
# A connected linear group whose tori are central is nilpotent

Let `k` be an algebraically closed field, and `Γ` a closed irreducible (connected) subgroup of `GL n k`.

* `Subgroup.exists_invariant_function_ne`: regular functions that are invariant under a step `Z i` of the upper central series separate the elements of `Γ`
  from the elements of `Z i`.
* `Subgroup.IsCocomplete.upperCentralSeries_le`: if the functions on `Γ / B` are constant, then `Z i` of `B` is contained in `Z i` of `Γ`.
* `Subgroup.IsCocomplete.isNilpotent`: if the functions on `Γ / B` are constant and `B` is nilpotent, then `Γ` is nilpotent.
* `Subgroup.isNilpotent_of_central_tori`: if all tori of `Γ` are central, then `Γ` is nilpotent.
-/

open MvPolynomial Matrix
open scoped commutatorElement

/-- The commutator of two unipotent elements of a flag. -/
lemma Matrix.commutator_mem_flagUnipotent_add {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {x : ℕ → n → k} {i j : ℕ} {g h : GL n k}
    (hg : g ∈ flagUnipotent x i) (hh : h ∈ flagUnipotent x j) : ⁅g, h⁆ ∈ flagUnipotent x (i + j) := by
  rw [commutatorElement_def]
  refine ⟨mul_mem (mul_mem (mul_mem hg.1 hh.1) (inv_mem hg.1)) (inv_mem hh.1), ?_⟩
  have h1 : ((g * h * g⁻¹ * h⁻¹ : GL n k) : Matrix n n k) - 1 = (((g : Matrix n n k) - 1) * ((h : Matrix n n k) - 1) -
      ((h : Matrix n n k) - 1) * ((g : Matrix n n k) - 1)) * ((g⁻¹ * h⁻¹ : GL n k) : Matrix n n k) := by
    have h2 : ((g : Matrix n n k) - 1) * ((h : Matrix n n k) - 1) - ((h : Matrix n n k) - 1) * ((g : Matrix n n k) - 1) =
        ((g * h : GL n k) : Matrix n n k) - ((h * g : GL n k) : Matrix n n k) := by
      rw [Units.val_mul, Units.val_mul]
      noncomm_ring
    rw [h2, sub_mul, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← mul_assoc, mul_assoc h g, mul_inv_cancel, mul_one, mul_inv_cancel, Units.val_one]
  rw [h1]
  refine mul_mem_flagShift_right (sub_mem (mul_mem_flagShift hg.2 hh.2) ?_) (mem_flagStabilizer.mp (mul_mem (inv_mem hg.1) (inv_mem hh.1)))
  rw [add_comm]
  exact mul_mem_flagShift hh.2 hg.2

namespace Subgroup

section Field

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {Γ B : Subgroup (GL n k)}

/-- For an element `g` that is not in the step `Z i` of the upper central series, there is a regular function that is invariant under `Z i`, with different
values at `g` and at `1`. -/
lemma exists_invariant_function_ne (Γ : Subgroup (GL n k)) (i : ℕ) (g : Γ) (hg : g ∉ upperCentralSeries Γ i) :
    ∃ f ∈ regularFunctions Γ.subtype, (∀ a, ∀ z ∈ upperCentralSeries Γ i, f (a * z) = f a) ∧ f g ≠ f 1 := by
  induction i generalizing g with
  | zero =>
    rw [upperCentralSeries_zero, mem_bot] at hg
    obtain ⟨a, b, hab⟩ : ∃ a b, ((g : GL n k) : Matrix n n k) a b ≠ (((1 : Γ) : GL n k) : Matrix n n k) a b := by
      by_contra hall
      push Not at hall
      exact hg (Subtype.ext (Units.ext (Matrix.ext hall)))
    refine ⟨_, entry_mem_regularFunctions (ρ := Γ.subtype) a b, fun c z hz ↦ ?_, hab⟩
    rw [upperCentralSeries_zero, mem_bot] at hz
    rw [hz, mul_one]
  | succ i ih =>
    rw [mem_upperCentralSeries_succ_iff] at hg
    push Not at hg
    obtain ⟨h, hh⟩ := hg
    obtain ⟨f, hf, hfz, hfg⟩ := ih _ hh
    refine ⟨fun x ↦ f (x * h * (x⁻¹ * h⁻¹)), conj_mem_regularFunctions hf h h⁻¹, fun a z hz ↦ ?_, ?_⟩
    · -- invariance
      have h1 := mem_upperCentralSeries_succ_iff.mp hz h
      let c := a * h * (a⁻¹ * h⁻¹)
      have h2 : a * z * h * ((a * z)⁻¹ * h⁻¹) = c * (c⁻¹ * (a * ⁅z, h⁆ * a⁻¹) * c⁻¹⁻¹) := by
        simp only [c, commutatorElement_def]
        group
      change f _ = f c
      rw [h2]
      exact hfz _ _ (Normal.conj_mem inferInstance _ (Normal.conj_mem inferInstance _ h1 a) c⁻¹)
    · have h1 : g * h * (g⁻¹ * h⁻¹) = ⁅g, h⁆ := by rw [commutatorElement_def]; group
      have h2 : (1 : Γ) * h * (1⁻¹ * h⁻¹) = 1 := by group
      change f _ ≠ f _
      rw [h1, h2]
      exact hfg

/-- If the functions on `Γ / B` are constant, the step `Z i` of the upper central series of `B` is contained in the step `Z i` for `Γ`. -/
theorem IsCocomplete.upperCentralSeries_le (hBΓ : B ≤ Γ) (h : IsCocomplete Γ B) (i : ℕ) :
    upperCentralSeries B i ≤ (upperCentralSeries Γ i).comap (inclusion hBΓ) := by
  induction i with
  | zero => rw [upperCentralSeries_zero]; exact bot_le
  | succ i ih =>
    intro z hz
    let z' : Γ := inclusion hBΓ z
    refine mem_upperCentralSeries_succ_iff.mpr fun g ↦ ?_
    -- it is enough to see the inverse of the commutator
    rw [← inv_mem_iff, commutatorElement_inv]
    by_contra hg
    obtain ⟨f, hf, hfz, hfg⟩ := exists_invariant_function_ne Γ i _ hg
    refine hfg ?_
    have h1 := h (fun x ↦ f (x * z' * (x⁻¹ * z'⁻¹))) (conj_mem_regularFunctions hf z' z'⁻¹) (fun a b hb ↦ ?_) g 1
    · have e1 : g * z' * (g⁻¹ * z'⁻¹) = ⁅g, z'⁆ := by rw [commutatorElement_def]; group
      have e2 : (1 : Γ) * z' * (1⁻¹ * z'⁻¹) = 1 := by group
      change f _ = f _ at h1
      rwa [e1, e2] at h1
    · let b' : B := ⟨b, hb⟩
      have hb' : inclusion hBΓ b' = b := Subtype.ext rfl
      have h2 : ⁅b, z'⁆ ∈ upperCentralSeries Γ i := by
        have h3 := ih (inv_mem (mem_upperCentralSeries_succ_iff.mp hz b'))
        rw [commutatorElement_inv] at h3
        rw [← hb']
        have h4 : inclusion hBΓ ⁅b', z⁆ = ⁅inclusion hBΓ b', z'⁆ := map_commutatorElement _ _ _
        rw [← h4]
        exact h3
      let c := a * z' * (a⁻¹ * z'⁻¹)
      have h3 : a * b * z' * ((a * b)⁻¹ * z'⁻¹) = c * (c⁻¹ * (a * ⁅b, z'⁆ * a⁻¹) * c⁻¹⁻¹) := by
        simp only [c, commutatorElement_def]
        group
      change f _ = f c
      rw [h3]
      exact hfz _ _ (Normal.conj_mem inferInstance _ (Normal.conj_mem inferInstance _ h2 a) c⁻¹)

/-- If the functions on `Γ / B` are constant, the elements of `Γ` that commute with `B` are in the center of `Γ`. -/
theorem IsCocomplete.commute (h : IsCocomplete Γ B) {z : GL n k} (hz : z ∈ Γ) (hzB : ∀ b ∈ B, Commute z b) (g : GL n k) (hg : g ∈ Γ) :
    Commute z g := by
  let z' : Γ := ⟨z, hz⟩
  have h1 (i j : n) : (((⟨g, hg⟩ * z' * (⟨g, hg⟩⁻¹ * z'⁻¹) : Γ) : GL n k) : Matrix n n k) i j =
      (((1 * z' * (1⁻¹ * z'⁻¹) : Γ) : GL n k) : Matrix n n k) i j := by
    refine h (fun x ↦ (((x * z' * (x⁻¹ * z'⁻¹) : Γ) : GL n k) : Matrix n n k) i j)
      (conj_mem_regularFunctions (entry_mem_regularFunctions (ρ := Γ.subtype) i j) z' z'⁻¹) (fun a b hb ↦ ?_) ⟨g, hg⟩ 1
    have hbz : b * z' = z' * b := Subtype.ext (hzB b hb).eq.symm
    have h2 : a * b * z' * ((a * b)⁻¹ * z'⁻¹) = a * z' * (a⁻¹ * z'⁻¹) := by
      rw [mul_assoc a b z', hbz]
      group
    change (((a * b * z' * ((a * b)⁻¹ * z'⁻¹) : Γ) : GL n k) : Matrix n n k) i j = _
    rw [h2]
  have h2 : (⟨g, hg⟩ : Γ) * z' * (⟨g, hg⟩⁻¹ * z'⁻¹) = 1 * z' * (1⁻¹ * z'⁻¹) := Subtype.ext (Units.ext (Matrix.ext h1))
  rw [one_mul, inv_one, one_mul, mul_inv_cancel, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
  exact (congrArg Subtype.val h2).symm

/-- If the functions on `Γ / B` are constant and `B` is nilpotent, then `Γ` is nilpotent. -/
theorem IsCocomplete.isNilpotent (hBΓ : B ≤ Γ) (h : IsCocomplete Γ B) [Group.IsNilpotent B] : Group.IsNilpotent Γ := by
  obtain ⟨c, hc⟩ := Group.IsNilpotent.nilpotent B
  refine ⟨⟨c, eq_top_iff.mpr fun g _ ↦ ?_⟩⟩
  by_contra hg
  obtain ⟨f, hf, hfz, hfg⟩ := exists_invariant_function_ne Γ c g hg
  refine hfg (h f hf (fun a b hb ↦ hfz a b ?_) g 1)
  have h1 : (⟨b, hb⟩ : B) ∈ upperCentralSeries B c := hc ▸ mem_top _
  exact h.upperCentralSeries_le hBΓ c h1

end Field

/-- A group which stabilizes a complete flag is nilpotent, if every element is the product of a unipotent element and a central element of the group. -/
lemma isNilpotent_of_unipotent_mul_central {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {B : Subgroup (GL n k)} {x : ℕ → n → k} {d : ℕ}
    (hd : flagOf x d = ⊤) (h : ∀ b ∈ B, ∃ t ∈ B, (∀ a ∈ B, Commute t a) ∧ b * t⁻¹ ∈ flagUnipotent x 1) : Group.IsNilpotent B := by
  have hcomm (a b : B) : ∃ u ∈ flagUnipotent x 1, ((⁅a, b⁆ : B) : GL n k) = ⁅(a : GL n k), u⁆ := by
    obtain ⟨t, ht, htc, hu⟩ := h b b.2
    refine ⟨_, hu, ?_⟩
    have h1 : t * (a : GL n k) = a * t := htc a a.2
    have h2 : (b : GL n k) = (b : GL n k) * t⁻¹ * t := by rw [inv_mul_cancel_right]
    change ⁅(a : GL n k), (b : GL n k)⁆ = _
    rw [commutatorElement_def, commutatorElement_def]
    conv_lhs => rw [h2]
    generalize (b : GL n k) * t⁻¹ = u
    have h3 : t * (a : GL n k)⁻¹ = (a : GL n k)⁻¹ * t := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h1, mul_inv_cancel_right]
    calc (a : GL n k) * (u * t) * (a : GL n k)⁻¹ * (u * t)⁻¹ = a * u * (t * (a : GL n k)⁻¹) * t⁻¹ * u⁻¹ := by group
      _ = a * u * (a : GL n k)⁻¹ * u⁻¹ := by
        rw [h3]
        group
  have hmem (i : ℕ) (b : B) (hb : (b : GL n k) ∈ flagUnipotent x 1) (hb' : (b : GL n k) ∈ flagUnipotent x (d - i)) : b ∈ upperCentralSeries B i := by
    induction i generalizing b with
    | zero =>
      rw [Nat.sub_zero, flagUnipotent_eq_bot hd, mem_bot] at hb'
      rw [upperCentralSeries_zero, mem_bot]
      exact Subtype.ext hb'
    | succ i ih =>
      refine mem_upperCentralSeries_succ_iff.mpr fun a ↦ ?_
      obtain ⟨u, hu, hua⟩ := hcomm b a
      refine ih _ ?_ ?_
      · rw [hua]
        exact flagUnipotent_anti (Nat.le_add_left 1 1) (commutator_mem_flagUnipotent_add hb hu)
      · rw [hua]
        exact flagUnipotent_anti (by lia) (commutator_mem_flagUnipotent_add hb' hu)
  refine ⟨⟨d + 1 + 1, eq_top_iff.mpr fun b _ ↦ mem_upperCentralSeries_succ_iff.mpr fun a ↦ ?_⟩⟩
  -- a commutator is unipotent
  obtain ⟨t, ht, htc, hu⟩ := h b b.2
  have h1 : ((⁅b, a⁆ : B) : GL n k) = ⁅(b : GL n k) * t⁻¹, (a : GL n k)⁆ := by
    have h2 : (b : GL n k) = t * ((b : GL n k) * t⁻¹) := by
      rw [← mul_assoc, (htc b b.2).eq, mul_inv_cancel_right]
    change ⁅(b : GL n k), (a : GL n k)⁆ = _
    rw [commutatorElement_def, commutatorElement_def]
    conv_lhs => rw [h2]
    generalize hv : (b : GL n k) * t⁻¹ = u
    have h3 : t * (u * (a : GL n k) * u⁻¹) = u * (a : GL n k) * u⁻¹ * t := by
      rw [← hv]
      have hb1 : Commute t (b : GL n k) := htc b b.2
      exact ((hb1.mul_right (Commute.refl t).inv_right).mul_right (htc a a.2)).mul_right (hb1.mul_right (Commute.refl t).inv_right).inv_right
    calc t * u * (a : GL n k) * (t * u)⁻¹ * (a : GL n k)⁻¹ = t * (u * (a : GL n k) * u⁻¹) * t⁻¹ * (a : GL n k)⁻¹ := by group
      _ = u * (a : GL n k) * u⁻¹ * (a : GL n k)⁻¹ := by rw [h3, mul_inv_cancel_right]
  obtain ⟨t', ht', htc', hu'⟩ := h a a.2
  have h4 : ((⁅b, a⁆ : B) : GL n k) ∈ flagUnipotent x 1 := by
    obtain ⟨u, hu2, hua⟩ := hcomm b a
    rw [h1, commutatorElement_def]
    have h5 : (a : GL n k) * ((b : GL n k) * t⁻¹)⁻¹ * (a : GL n k)⁻¹ = (a : GL n k) * t'⁻¹ * ((b : GL n k) * t⁻¹)⁻¹ * ((a : GL n k) * t'⁻¹)⁻¹ := by
      have h6 : Commute t' ((b : GL n k) * t⁻¹)⁻¹ := ((htc' b b.2).mul_right (htc' t ht).inv_right).inv_right
      calc (a : GL n k) * ((b : GL n k) * t⁻¹)⁻¹ * (a : GL n k)⁻¹ =
          (a : GL n k) * t'⁻¹ * (t' * ((b : GL n k) * t⁻¹)⁻¹) * (a : GL n k)⁻¹ := by group
        _ = _ := by
          rw [h6.eq]
          group
    rw [mul_assoc, mul_assoc, ← mul_assoc (a : GL n k), h5]
    exact mul_mem hu (mul_mem (mul_mem hu' (inv_mem hu)) (inv_mem hu'))
  refine hmem (d + 1) _ h4 ?_
  rw [show d - (d + 1) = 0 by lia]
  exact flagUnipotent_anti (Nat.zero_le 1) h4

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {Γ : Subgroup (GL n k)}

/-- A closed irreducible (connected) group of matrices over an algebraically closed field is nilpotent, if all its tori are central. -/
theorem isNilpotent_of_central_tori (hΓ : Γ.IsZariskiClosed) (hirr : Γ.IsIrreducibleGroup)
    (h : ∀ {r : ℕ} (τ : (Fin r → kˣ) →* GL n k), IsTorusHom τ → (∀ t, τ t ∈ Γ) → ∀ t, ∀ g ∈ Γ, Commute (τ t) g) : Group.IsNilpotent Γ := by
  obtain ⟨B, x, hBΓ, hB, hBi, hBx, hx, hcoc, -⟩ := exists_borelSubgroup hΓ hirr
  obtain ⟨r, τ, hτ, hτB, hdec⟩ := exists_torus_mul_unipotent hB hBi hBx hx
  have hBn : Group.IsNilpotent B := isNilpotent_of_unipotent_mul_central hx fun b hb ↦ by
    obtain ⟨t, ht⟩ := hdec b hb
    exact ⟨τ t, hτB t, fun a ha ↦ h τ hτ (fun t ↦ hBΓ (hτB t)) t a (hBΓ ha), ht⟩
  exact hcoc.isNilpotent hBΓ

end Subgroup
