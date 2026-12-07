/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.CentralTorusNilpotent
import SGA.Foundations.LinearGroup.NilpotentTori

/-!
# A connected nilpotent linear group is the product of a torus and a unipotent group

Let `k` be an algebraically closed field, and `Γ` a closed irreducible (connected) subgroup of `GL n k`.

* `Subgroup.exists_torus_prod_unipotent`: if `Γ` is nilpotent, there are a central torus `T` of `Γ` and a complete flag that is stable under `Γ`, such that every
  element of `Γ` is in exactly one way the product of an element of `T` and a unipotent element of `Γ`.
* `Subgroup.exists_unipotent_flag`: if `Γ` contains no torus except the trivial ones, `Γ` is unipotent: in some basis all matrices are triangular, with `1` on
  the diagonal.
-/

open MvPolynomial Matrix

namespace Subgroup

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {Γ : Subgroup (GL n k)}

/-- A closed irreducible solvable group of matrices stabilizes a complete flag. -/
lemma exists_flag_of_isIrreducibleGroup (hirr : Γ.IsIrreducibleGroup) [Group.IsSolvable Γ] :
    ∃ x : ℕ → n → k, Γ ≤ flagStabilizer x ∧ flagOf x (Fintype.card n) = ⊤ := by
  obtain ⟨x, hx, htop⟩ := exists_flag_of_isSolvable (ρ := Γ.subtype) hirr
  rw [range_subtype] at hx
  exact ⟨x, hx, htop⟩

omit [IsAlgClosed k] in
/-- The unipotent part of a torus of a triangular group is trivial. -/
lemma eq_one_of_torus_mem_flagUnipotent {r : ℕ} {τ : (Fin r → kˣ) →* GL n k} (hτ : IsTorusHom τ) {x : ℕ → n → k} {d : ℕ} (hd : flagOf x d = ⊤)
    {t : Fin r → kˣ} (ht : τ t ∈ flagUnipotent x 1) : τ t = 1 := by
  obtain ⟨b, χ, hb⟩ := hτ
  -- a unipotent matrix has only the eigenvalue `1`
  have hpow (e : ℕ) (i : n) : ((τ t : Matrix n n k) - 1) ^ e *ᵥ b i = ((torusWeight t (χ i) : k) - 1) ^ e • b i := by
    induction e with
    | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
    | succ e ih =>
      have h1 : (torusWeight t (χ i) : k) • b i - b i = ((torusWeight t (χ i) : k) - 1) • b i := by rw [sub_smul, one_smul]
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, hb, one_mulVec, h1, smul_smul, pow_succ]
  refine Units.ext ?_
  have h1 : mulVecLin (τ t : Matrix n n k) = mulVecLin ((1 : GL n k) : Matrix n n k) := b.ext fun i ↦ by
    have h2 := hpow d i
    rw [eq_zero_of_mem_flagShift hd (pow_mem_flagShift ht.2 d), zero_mulVec] at h2
    have h3 := (smul_eq_zero.mp h2.symm).resolve_right (b.ne_zero i)
    rw [mulVecLin_apply, mulVecLin_apply, hb, Units.val_one, one_mulVec, sub_eq_zero.mp (eq_zero_of_pow_eq_zero h3), one_smul]
  exact Matrix.mulVec_injective (funext fun v ↦ LinearMap.congr_fun h1 v)

/-- A closed irreducible nilpotent group of matrices over an algebraically closed field is the product of a central torus and a unipotent group: every element
is in exactly one way the product of an element of the torus and a unipotent element. -/
theorem exists_torus_prod_unipotent (hΓ : Γ.IsZariskiClosed) (hirr : Γ.IsIrreducibleGroup) [Group.IsNilpotent Γ] :
    ∃ (r : ℕ) (τ : (Fin r → kˣ) →* GL n k) (x : ℕ → n → k), IsTorusHom τ ∧ (∀ t, τ t ∈ Γ) ∧ (∀ t, ∀ g ∈ Γ, Commute (τ t) g) ∧ Γ ≤ flagStabilizer x ∧
      flagOf x (Fintype.card n) = ⊤ ∧ ∀ g ∈ Γ, ∃! p : GL n k × GL n k, p.1 ∈ Set.range τ ∧ (p.2 ∈ Γ ∧ p.2 ∈ flagUnipotent x 1) ∧ p.1 * p.2 = g := by
  obtain ⟨x, hx, htop⟩ := exists_flag_of_isIrreducibleGroup hirr
  obtain ⟨r, τ, hτ, hτΓ, hdec⟩ := exists_torus_mul_unipotent hΓ hirr hx htop
  have hcen (t : Fin r → kˣ) (g : GL n k) (hg : g ∈ Γ) : Commute (τ t) g := by
    let τ₀ : (Fin r → kˣ) →* Γ := τ.codRestrict Γ hτΓ
    have h1 := commute_of_isNilpotent (ρ := Γ.subtype) Γ.subtype_injective (τ := τ₀) hτ ⟨g, hg⟩ t
    exact (h1.map Γ.subtype).symm
  refine ⟨r, τ, x, hτ, hτΓ, hcen, hx, htop, fun g hg ↦ ?_⟩
  obtain ⟨t, ht⟩ := hdec g hg
  refine ⟨(τ t, g * (τ t)⁻¹), ⟨⟨t, rfl⟩, ⟨mul_mem hg (inv_mem (hτΓ t)), ht⟩, ?_⟩, ?_⟩
  · change τ t * (g * (τ t)⁻¹) = g
    rw [← mul_assoc, (hcen t g hg).eq, mul_inv_cancel_right]
  · rintro ⟨a, u⟩ ⟨⟨s, rfl⟩, ⟨huΓ, hu⟩, hgu⟩
    change τ s * u = g at hgu
    -- the quotient of the two torus parts is unipotent
    have h1 : τ (s * t⁻¹) ∈ flagUnipotent x 1 := by
      have h2 : τ (s * t⁻¹) = g * (τ t)⁻¹ * u⁻¹ := by
        have h3 : Commute (τ t)⁻¹ u := (hcen t u huΓ).inv_left
        rw [← hgu, map_mul, map_inv, mul_assoc (τ s) u, ← h3.eq, ← mul_assoc, mul_inv_cancel_right]
      rw [h2]
      exact mul_mem ht (inv_mem hu)
    have h2 := eq_one_of_torus_mem_flagUnipotent hτ htop h1
    rw [map_mul, map_inv, mul_inv_eq_one] at h2
    refine Prod.ext h2 ?_
    change u = g * (τ t)⁻¹
    rw [← hgu, h2, (hcen t u huΓ).eq, mul_inv_cancel_right]

/-- A closed irreducible group of matrices over an algebraically closed field which contains only trivial tori is unipotent: in some basis all its matrices are
triangular, with `1` on the diagonal. -/
theorem exists_unipotent_flag (hΓ : Γ.IsZariskiClosed) (hirr : Γ.IsIrreducibleGroup)
    (h : ∀ {r : ℕ} (τ : (Fin r → kˣ) →* GL n k), IsTorusHom τ → (∀ t, τ t ∈ Γ) → ∀ t, τ t = 1) :
    ∃ x : ℕ → n → k, Γ ≤ flagUnipotent x 1 ∧ flagOf x (Fintype.card n) = ⊤ := by
  have hn : Group.IsNilpotent Γ := isNilpotent_of_central_tori hΓ hirr fun τ hτ hτΓ t g _ ↦ by
    rw [h τ hτ hτΓ t]
    exact Commute.one_left g
  obtain ⟨x, hx, htop⟩ := exists_flag_of_isIrreducibleGroup hirr
  obtain ⟨r, τ, hτ, hτΓ, hdec⟩ := exists_torus_mul_unipotent hΓ hirr hx htop
  refine ⟨x, fun g hg ↦ ?_, htop⟩
  obtain ⟨t, ht⟩ := hdec g hg
  rwa [h τ hτ hτΓ t, inv_one, mul_one] at ht

end Subgroup
