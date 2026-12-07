/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.CartanUnipotentRadical

/-!
# The normalizer of a torus, and normal subgroups that contain a maximal torus

Let `T` be a torus in a group of matrices.

* `Subgroup.torusNormalizer τ`: the normalizer of the torus `τ`.
* `Subgroup.exists_finite_invariant`: the centralizer of a torus has finite index in the normalizer. The elements of the normalizer permute the weights of the torus.
* `Subgroup.exists_mul_normalizer`: Frattini's argument. Let `Γ` be a closed group, `T` a maximal torus, and `N` a closed normal subgroup of `Γ` that contains `T`. Every element of
  `Γ` is the product of an element of `N` and an element of the normalizer of `T`.
* `Subgroup.le_of_torus_le`: if `Γ` is also irreducible, and `T` is its own centralizer in `Γ`, then `N = Γ`.
-/

open MvPolynomial Matrix

universe u

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

namespace Subgroup

/-- The normalizer of a torus. -/
def torusNormalizer {r : ℕ} (τ : (Fin r → kˣ) →* GL n k) : Subgroup (GL n k) where
  carrier := {w | (∀ t, w * τ t * w⁻¹ ∈ Set.range τ) ∧ ∀ t, w⁻¹ * τ t * w ∈ Set.range τ}
  mul_mem' {v w} hv hw := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨s, hs⟩ := hw.1 t
      obtain ⟨s', hs'⟩ := hv.1 s
      refine ⟨s', ?_⟩
      rw [hs', hs]
      group
    · obtain ⟨s, hs⟩ := hv.2 t
      obtain ⟨s', hs'⟩ := hw.2 s
      refine ⟨s', ?_⟩
      rw [hs', hs]
      group
  one_mem' := ⟨fun t ↦ ⟨t, by group⟩, fun t ↦ ⟨t, by group⟩⟩
  inv_mem' {w} hw := ⟨fun t ↦ by
    rw [inv_inv]
    exact hw.2 t, fun t ↦ by
    rw [inv_inv]
    exact hw.1 t⟩

variable {r : ℕ} {τ : (Fin r → kˣ) →* GL n k}

lemma mem_torusNormalizer {w : GL n k} : w ∈ torusNormalizer τ ↔ (∀ t, w * τ t * w⁻¹ ∈ Set.range τ) ∧ ∀ t, w⁻¹ * τ t * w ∈ Set.range τ := Iff.rfl

/-- The elements of the normalizer permute the weights. Elements with the same permutation are equal up to the centralizer. -/
theorem exists_finite_invariant (hτ : IsTorusHom τ) : ∃ F : GL n k → n → n, ∀ v ∈ torusNormalizer τ, ∀ w ∈ torusNormalizer τ, F v = F w → ∀ t, Commute (v⁻¹ * w) (τ t) := by
  classical
  obtain ⟨b, χ, hb⟩ := hτ
  have key (w : GL n k) (hw : w ∈ torusNormalizer τ) (i : n) : ∃ j, ∀ t, ((w * τ t * w⁻¹ : GL n k) : Matrix n n k) *ᵥ b i = (torusWeight t (χ j) : k) • b i := by
    let v : n → k := ((w⁻¹ : GL n k) : Matrix n n k) *ᵥ b i
    have hwv : (w : Matrix n n k) *ᵥ v = b i := by rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    have hv0 : v ≠ 0 := fun h ↦ b.ne_zero i (by rw [← hwv, h, mulVec_zero])
    obtain ⟨j, hj⟩ : ∃ j, b.repr v j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (b.repr.map_eq_zero_iff.mp (Finsupp.ext hall))
    refine ⟨j, fun t ↦ ?_⟩
    obtain ⟨s, hs⟩ := hw.1 t
    have h1 : (τ t : Matrix n n k) *ᵥ v = (torusWeight s (χ i) : k) • v := by
      have h2 : τ t * w⁻¹ = w⁻¹ * τ s := by
        rw [hs]
        group
      rw [mulVec_mulVec, ← Units.val_mul, h2, Units.val_mul, ← mulVec_mulVec, hb, mulVec_smul]
    have h2 : b.repr ((τ t : Matrix n n k) *ᵥ v) j = (torusWeight t (χ j) : k) * b.repr v j := by
      conv_lhs => rw [← b.sum_repr v, mulVec_sum]
      have h4 : ∑ l, (τ t : Matrix n n k) *ᵥ (b.repr v l • b l) = ∑ l, (b.repr v l * (torusWeight t (χ l) : k)) • b l :=
        Finset.sum_congr rfl fun l _ ↦ by rw [mulVec_smul, hb, smul_smul]
      rw [h4, b.repr_sum_self, mul_comm]
    rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    rw [← hs, hb, mul_right_cancel₀ hj h2]
  refine ⟨fun w i ↦ if h : w ∈ torusNormalizer τ then (key w h i).choose else i, fun v hv w hw hvw t ↦ ?_⟩
  have h1 (i : n) : (key v hv i).choose = (key w hw i).choose := by
    have h2 := congrFun hvw i
    simp only [dite_eq_left hv, dite_eq_left hw] at h2
    exact h2
  have h2 : v * τ t * v⁻¹ = w * τ t * w⁻¹ := by
    refine Units.ext ?_
    have h3 : mulVecLin ((v * τ t * v⁻¹ : GL n k) : Matrix n n k) = mulVecLin ((w * τ t * w⁻¹ : GL n k) : Matrix n n k) := b.ext fun i ↦ by
      rw [mulVecLin_apply, mulVecLin_apply, (key v hv i).choose_spec t, (key w hw i).choose_spec t, h1]
    exact Matrix.mulVec_injective (funext fun v ↦ LinearMap.congr_fun h3 v)
  have h3 : w = (v * τ t * v⁻¹)⁻¹ * w * τ t := by
    rw [h2]
    group
  change v⁻¹ * w * τ t = τ t * (v⁻¹ * w)
  have h4 : τ t * (v⁻¹ * w) = v⁻¹ * (v * τ t * v⁻¹) * w := by group
  rw [h4, h2]
  group

variable [IsAlgClosed k] {Γ N : Subgroup (GL n k)}

/-- Frattini's argument: let `τ` be a maximal torus of the group `Γ`, and `N` a closed normal subgroup that contains the torus. Every element of `Γ` is the product of an element of
`N` and an element of the normalizer of the torus. -/
theorem exists_mul_normalizer (hτ : IsTorusHom τ) (hτΓ : ∀ t, τ t ∈ Γ)
    (hmax : ∀ {r' : ℕ} (τ' : (Fin r' → kˣ) →* GL n k), IsTorusHom τ' → (∀ t, τ' t ∈ Γ) → (∀ t t', Commute (τ t) (τ' t')) → ∀ t', τ' t' ∈ Set.range τ)
    (hNΓ : N ≤ Γ) (hN : N.IsZariskiClosed) (hNn : ∀ γ ∈ Γ, ∀ g ∈ N, γ * g * γ⁻¹ ∈ N) (hτN : ∀ t, τ t ∈ N) {g : GL n k} (hg : g ∈ Γ) :
    ∃ a ∈ N, ∃ w ∈ torusNormalizer τ, g = a * w := by
  have hτcomm (t t' : Fin r → kˣ) : Commute (τ t) (τ t') := (Commute.all t t').map τ
  have hin (t) : (MulAut.conj g).toMonoidHom.comp τ t ∈ N := hNn g hg _ (hτN t)
  obtain ⟨q, hq, hcomm⟩ := exists_conj_commute hN (hτ.conj g) hτ hin hτN
  let w : GL n k := q * g
  have hwΓ : w ∈ Γ := mul_mem (hNΓ hq) hg
  have hw (t) : w * τ t * w⁻¹ = q * (MulAut.conj g).toMonoidHom.comp τ t * q⁻¹ := by
    change (q * g) * τ t * (q * g)⁻¹ = q * (g * τ t * g⁻¹) * q⁻¹
    group
  have hw1 (t) : w * τ t * w⁻¹ ∈ Set.range τ := by
    refine hmax ((MulAut.conj w).toMonoidHom.comp τ) (hτ.conj w) (fun t ↦ mul_mem (mul_mem hwΓ (hτΓ t)) (inv_mem hwΓ)) (fun t t' ↦ ?_) t
    change Commute (τ t) (w * τ t' * w⁻¹)
    rw [hw]
    exact (hcomm t' t).symm
  have hw2 (t) : w⁻¹ * τ t * w ∈ Set.range τ := by
    have h0 (t) : w⁻¹ * τ t * w = (MulAut.conj w⁻¹).toMonoidHom.comp τ t := by
      change _ = w⁻¹ * τ t * w⁻¹⁻¹
      rw [inv_inv]
    rw [h0]
    refine hmax ((MulAut.conj w⁻¹).toMonoidHom.comp τ) (hτ.conj w⁻¹) (fun t ↦ mul_mem (mul_mem (inv_mem hwΓ) (hτΓ t)) (inv_mem (inv_mem hwΓ))) (fun t t' ↦ ?_) t
    obtain ⟨s, hs⟩ := hw1 t
    have h1 : τ t = MulAut.conj w⁻¹ (τ s) := by
      rw [MulAut.conj_apply, hs]
      group
    rw [h1]
    exact (hτcomm s t').map (MulAut.conj w⁻¹)
  refine ⟨q⁻¹, inv_mem hq, w, ⟨hw1, hw2⟩, ?_⟩
  simp [w]

/-- Let `τ` be a maximal torus of a closed irreducible group `Γ`, which is its own centralizer in `Γ`. A closed normal subgroup of `Γ` that contains the torus is `Γ`. -/
theorem le_of_torus_le (hΓi : Γ.IsIrreducibleGroup) (hτ : IsTorusHom τ) (hτΓ : ∀ t, τ t ∈ Γ)
    (hmax : ∀ {r' : ℕ} (τ' : (Fin r' → kˣ) →* GL n k), IsTorusHom τ' → (∀ t, τ' t ∈ Γ) → (∀ t t', Commute (τ t) (τ' t')) → ∀ t', τ' t' ∈ Set.range τ)
    (hcen : ∀ g ∈ Γ, (∀ t, Commute g (τ t)) → g ∈ N) (hNΓ : N ≤ Γ) (hN : N.IsZariskiClosed) (hNn : ∀ γ ∈ Γ, ∀ g ∈ N, γ * g * γ⁻¹ ∈ N) (hτN : ∀ t, τ t ∈ N) : Γ ≤ N := by
  classical
  refine hΓi.le_of_relIndex_ne_zero hN ?_
  obtain ⟨F, hF⟩ := exists_finite_invariant hτ
  choose a ha w hw haw using fun g : Γ ↦ exists_mul_normalizer hτ hτΓ hmax hNΓ hN hNn hτN g.2
  have hwΓ (g : Γ) : w g ∈ Γ := by
    have h1 : w g = (a g)⁻¹ * g := by
      rw [haw g]
      group
    rw [h1]
    exact mul_mem (inv_mem (hNΓ (ha g))) g.2
  let Φ (q : Γ ⧸ N.subgroupOf Γ) : n → n := F (w q.out)
  have hΦ : Function.Injective Φ := fun p q hpq ↦ by
    have h1 := hF _ (hw p.out) _ (hw q.out) hpq
    have h2 : (w p.out)⁻¹ * w q.out ∈ N := hcen _ (mul_mem (inv_mem (hwΓ _)) (hwΓ _)) h1
    have h3 : (w p.out)⁻¹ * ((a p.out)⁻¹ * a q.out) * (w p.out)⁻¹⁻¹ ∈ N := hNn _ (inv_mem (hwΓ _)) _ (mul_mem (inv_mem (ha _)) (ha _))
    have h4 : (p.out⁻¹ * q.out : Γ) ∈ N.subgroupOf Γ := by
      rw [mem_subgroupOf]
      have h5 : ((p.out⁻¹ * q.out : Γ) : GL n k) = ((w p.out)⁻¹ * ((a p.out)⁻¹ * a q.out) * (w p.out)⁻¹⁻¹) * ((w p.out)⁻¹ * w q.out) := by
        rw [MulMemClass.coe_mul, InvMemClass.coe_inv, haw p.out, haw q.out]
        group
      rw [h5]
      exact mul_mem h3 h2
    rw [← p.out_eq, ← q.out_eq]
    exact QuotientGroup.eq.mpr h4
  have hfin : Finite (Γ ⧸ N.subgroupOf Γ) := Finite.of_injective Φ hΦ
  exact (finiteIndex_of_finite_quotient (H := N.subgroupOf Γ)).index_ne_zero

end Subgroup
