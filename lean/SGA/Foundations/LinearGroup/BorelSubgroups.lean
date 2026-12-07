/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.InvariantFunctions
import SGA.Foundations.LinearGroup.UnipotentFiltration

/-!
# Borel subgroups of a closed irreducible group of matrices

Let `k` be an algebraically closed field, and `Γ` a closed irreducible (connected) subgroup of `GL n k`.

* `Subgroup.IsCocomplete Γ B`: regular functions on `Γ` which are invariant under `B` on the right are constant. (The functions on `Γ / B` are constant. This
  is true if `Γ / B` is a projective variety.)
* `Subgroup.exists_borelSubgroup`: there is a closed irreducible subgroup `B` of `Γ` which stabilizes a complete flag, which contains every torus of `Γ` up to
  conjugation, and such that `Γ / B` has only constant functions.
-/

open MvPolynomial Matrix

namespace Subgroup

section Field

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- The composition of a regular function with a homomorphism. -/
lemma _root_.comp_mem_regularFunctions {Γ Γ' : Type*} [Group Γ] [Group Γ'] {ρ : Γ →* GL n k} {f : Γ → k} (hf : f ∈ regularFunctions ρ) (φ : Γ' →* Γ) :
    (fun g ↦ f (φ g)) ∈ regularFunctions (ρ.comp φ) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact entry_mem_regularFunctions (ρ := ρ.comp φ) p.1 p.2
    · have h1 := entry_inv_mem_regularFunctions (ρ := ρ.comp φ) p.1 p.2
      have h2 : (fun g ↦ ((ρ.comp φ) g⁻¹ : Matrix n n k) p.1 p.2) = fun g ↦ (ρ (φ g)⁻¹ : Matrix n n k) p.1 p.2 := funext fun g ↦ by
        rw [MonoidHom.comp_apply, map_inv φ]
      rwa [h2] at h1
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add f h _ _ hf hh => exact add_mem hf hh
  | mul f h _ _ hf hh => exact mul_mem hf hh

/-- The restriction of a regular function to a subgroup. -/
lemma restrict_mem_regularFunctions {Γ K : Subgroup (GL n k)} (hK : K ≤ Γ) {f : Γ → k} (hf : f ∈ regularFunctions Γ.subtype) :
    (fun g : K ↦ f (inclusion hK g)) ∈ regularFunctions K.subtype := comp_mem_regularFunctions hf (inclusion hK)

/-- The regular functions on `Γ` which are invariant under right multiplication by the elements of `B` are constant. -/
def IsCocomplete (Γ B : Subgroup (GL n k)) : Prop :=
  ∀ f ∈ regularFunctions Γ.subtype, (∀ g h : Γ, (h : GL n k) ∈ B → f (g * h) = f g) → ∀ g g' : Γ, f g = f g'

lemma isCocomplete_self (Γ : Subgroup (GL n k)) : IsCocomplete Γ Γ := fun f _ hinv g g' ↦ by
  rw [← hinv g (g⁻¹ * g') (g⁻¹ * g').2, mul_inv_cancel_left]

lemma IsCocomplete.trans {Γ K B : Subgroup (GL n k)} (hK : K ≤ Γ) (h : IsCocomplete Γ K) (h' : IsCocomplete K B) : IsCocomplete Γ B := by
  intro f hf hinv
  refine h f hf fun g a ha ↦ ?_
  have h1 := h' _ (restrict_mem_regularFunctions hK (mul_left_mem_regularFunctions hf g)) (fun b b' hb' ↦ ?_) ⟨a, ha⟩ 1
  · have h2 : inclusion hK 1 = 1 := map_one _
    change f (g * a) = f (g * inclusion hK 1) at h1
    rwa [h2, mul_one] at h1
  · change f (g * inclusion hK (b * b')) = f (g * inclusion hK b)
    rw [map_mul, ← mul_assoc]
    exact hinv _ _ hb'

/-- In an irreducible group, one may replace `B` by a subgroup of finite index. -/
lemma IsCocomplete.of_relIndex_ne_zero {Γ B N : Subgroup (GL n k)} [IsAlgClosed k] (hirr : Γ.IsIrreducibleGroup) (h : IsCocomplete Γ B) (hBΓ : B ≤ Γ)
    (hi : N.relIndex B ≠ 0) : IsCocomplete Γ N := by
  classical
  intro f hf hinv
  have hNf : (N.subgroupOf B).FiniteIndex := ⟨hi⟩
  have hfin : Finite (B ⧸ N.subgroupOf B) := finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (B ⧸ N.subgroupOf B)
  let ι : B →* Γ := inclusion hBΓ
  -- the polynomial whose zeros are the values on the cosets
  let F (c : B ⧸ N.subgroupOf B) : regularFunctions Γ.subtype := ⟨fun g ↦ f (g * ι c.out), mul_right_mem_regularFunctions hf _⟩
  let Q : Polynomial (regularFunctions Γ.subtype) := ∏ c, (Polynomial.X - Polynomial.C (F c))
  let ev (g : Γ) : regularFunctions Γ.subtype →+* k := (Pi.evalRingHom (fun _ : Γ ↦ k) g).comp (regularFunctions Γ.subtype).val.toRingHom
  have hQ (g : Γ) : Q.map (ev g) = ∏ c : B ⧸ N.subgroupOf B, (Polynomial.X - Polynomial.C (f (g * ι c.out))) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hfc (g : Γ) (b : B) : f (g * ι (QuotientGroup.mk b : B ⧸ N.subgroupOf B).out) = f (g * ι b) := by
    have h1 : b⁻¹ * (QuotientGroup.mk b : B ⧸ N.subgroupOf B).out ∈ N.subgroupOf B :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk b : B ⧸ N.subgroupOf B)).symm
    have h2 := hinv (g * ι b) (ι (b⁻¹ * (QuotientGroup.mk b : B ⧸ N.subgroupOf B).out)) h1
    rwa [mul_assoc, ← map_mul, mul_inv_cancel_left] at h2
  have hQB (g : Γ) (b : B) : Q.map (ev (g * ι b)) = Q.map (ev g) := by
    rw [hQ, hQ]
    refine Fintype.prod_equiv (MulAction.toPerm b) _ _ fun c ↦ ?_
    have h1 : MulAction.toPerm b c = (QuotientGroup.mk (b * c.out) : B ⧸ N.subgroupOf B) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [h1, hfc, mul_assoc, ← map_mul]
  have hQc (g : Γ) : Q.map (ev g) = Q.map (ev 1) := Polynomial.ext fun j ↦ by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    refine h (Q.coeff j).1 (Q.coeff j).2 (fun a b hb ↦ ?_) g 1
    have h1 := congrArg (fun q ↦ q.coeff j) (hQB a ⟨b, hb⟩)
    simp only [Polynomial.coeff_map] at h1
    exact h1
  have hroot (g : Γ) : (Q.map (ev 1)).IsRoot (f g) := by
    rw [← hQc g, hQ, Polynomial.IsRoot, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk 1)) ?_
    rw [hfc, map_one, mul_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  have hQ0 : Q.map (ev 1) ≠ 0 := by
    rw [hQ]
    exact Finset.prod_ne_zero_iff.mpr fun c _ ↦ Polynomial.X_sub_C_ne_zero _
  refine fun g g' ↦ IsIrreducibleFor.eq_of_finite hirr hf ((Q.map (ev 1)).roots.toFinset.finite_toSet.subset ?_) trivial trivial
  rintro _ ⟨x, -, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
  exact hroot x

/-- A torus in a group is in every subgroup of finite index. -/
lemma torus_mem_of_relIndex_ne_zero [IsAlgClosed k] {L N : Subgroup (GL n k)} (hi : N.relIndex L ≠ 0) {r : ℕ} (τ : (Fin r → kˣ) →* GL n k)
    (hτ : ∀ t, τ t ∈ L) (t : Fin r → kˣ) : τ t ∈ N := by
  let m := (N.relIndex L).factorial
  have hm : 0 < m := Nat.factorial_pos _
  have hroot (a : kˣ) : ∃ b : kˣ, b ^ m = a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) hm
    have hz0 : z ≠ 0 := fun h ↦ a.ne_zero (by rw [← hz, h, zero_pow hm.ne'])
    exact ⟨Units.mk0 z hz0, Units.ext hz⟩
  choose s hs using fun i ↦ hroot (t i)
  have h1 : t = s ^ m := funext fun i ↦ (hs i).symm
  have h2 : (⟨τ s, hτ s⟩ : L) ^ m ∈ N.subgroupOf L := pow_mem_of_index_ne_zero_of_dvd hi _ fun a ha ha' ↦ Nat.dvd_factorial ha ha'
  rw [h1, map_pow]
  exact h2

end Field

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

/-- Let the orbit of the line of `x` be closed. Every torus of `H` is conjugate into the stabilizer of the line. -/
lemma exists_conj_mem_stabilizer_of_orbit {H : Subgroup (GL n k)} {U : Submodule k (n → k)} (hU : H ≤ U.stabilizerGL) {Z : Set (n → k)}
    (hZ : MvPolynomial.IsZariskiClosed Z) (hZs : H.IsStableCone U Z) {x : n → k} (hx : x ∈ Z) (hxU : x ∉ U)
    (horb : ∀ y ∈ Z, y ∉ U → y ∈ coneOrbit H U x) {r : ℕ} {τ : (Fin r → kˣ) →* GL n k} (hτ : IsTorusHom τ) (hτH : ∀ t, τ t ∈ H) :
    ∃ g ∈ H, ∀ t, g * τ t * g⁻¹ ∈ H ⊓ (U ⊔ Submodule.span k {x}).stabilizerGL := by
  have := IsAlgClosed.instInfinite (K := k)
  obtain ⟨y, hy, hyU, d, hd⟩ := hτ.exists_eigenvector hτH hZ hZs hx hxU
  obtain ⟨c, hc, g, hg, u, hu, rfl⟩ := horb y hy hyU
  refine ⟨g⁻¹, inv_mem hg, fun t ↦ ?_⟩
  rw [inv_inv]
  have hmem : g⁻¹ * τ t * g ∈ H := mul_mem (mul_mem (inv_mem hg) (hτH t)) hg
  refine ⟨hmem, Submodule.mem_stabilizerGL.mpr fun v hv ↦ ?_⟩
  obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv'
  rw [mulVec_add, mulVec_smul]
  refine add_mem (Submodule.mem_sup_left (hU hmem _ hu')) (Submodule.smul_mem _ _ ?_)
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

/-- One step: let `H` be a closed irreducible group which stabilizes a subspace `U ≠ V`. There are a line of `V / U` and a closed irreducible subgroup of its
stabilizer which contains a conjugate of every torus of `H`, with constant functions on the quotient. -/
lemma exists_line_isCocomplete {H : Subgroup (GL n k)} (hH : H.IsZariskiClosed) (hirr : H.IsIrreducibleGroup) {U : Submodule k (n → k)}
    (hU : H ≤ U.stabilizerGL) (hUt : U ≠ ⊤) :
    ∃ x ∉ U, ∃ N ≤ H ⊓ (U ⊔ Submodule.span k {x}).stabilizerGL, N.IsZariskiClosed ∧ N.IsIrreducibleGroup ∧ IsCocomplete H N ∧
      ∀ {r : ℕ} (τ : (Fin r → kˣ) →* GL n k), IsTorusHom τ → (∀ t, τ t ∈ H) → ∃ g ∈ H, ∀ t, g * τ t * g⁻¹ ∈ N := by
  obtain ⟨Z, hZ, hZs, ⟨x, hx, hxU⟩, horb⟩ := exists_closed_orbit hH (fun g hg ↦ hU hg) hUt
  have hL : (H ⊓ (U ⊔ Submodule.span k {x}).stabilizerGL).IsZariskiClosed :=
    hH.of_mapsTo (U ⊔ Submodule.span k {x}) ((U ⊔ Submodule.span k {x} : Submodule k (n → k)) : Set (n → k)) fun g ↦ Iff.rfl
  obtain ⟨N, hN, hNc, hNi, hNf⟩ := exists_irreducible_finiteIndex hL
  have hcoc : IsCocomplete H (H ⊓ (U ⊔ Submodule.span k {x}).stabilizerGL) := fun f hf hinv ↦
    eq_of_invariant hH hirr hU hZ hZs hx hxU (horb x hx hxU) hf fun g h hh ↦ hinv g h ⟨h.2, hh⟩
  refine ⟨x, hxU, N, hN, hNc, hNi, hcoc.of_relIndex_ne_zero hirr inf_le_left hNf, fun τ hτ hτH ↦ ?_⟩
  obtain ⟨g, hg, hgt⟩ := exists_conj_mem_stabilizer_of_orbit hU hZ hZs hx hxU (horb x hx hxU) hτ hτH
  exact ⟨g, hg, torus_mem_of_relIndex_ne_zero hNf ((MulAut.conj g).toMonoidHom.comp τ) hgt⟩

/-- **Borel subgroups**: a closed irreducible group of matrices `Γ` over an algebraically closed field has a closed irreducible subgroup `B` which stabilizes
a complete flag, which contains a conjugate of every torus of `Γ`, and such that regular functions on `Γ / B` are constant. -/
theorem exists_borelSubgroup {Γ : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed) (hirr : Γ.IsIrreducibleGroup) :
    ∃ (B : Subgroup (GL n k)) (x : ℕ → n → k), B ≤ Γ ∧ B.IsZariskiClosed ∧ B.IsIrreducibleGroup ∧ B ≤ flagStabilizer x ∧
      flagOf x (Fintype.card n) = ⊤ ∧ IsCocomplete Γ B ∧ ∀ {r : ℕ} (τ : (Fin r → kˣ) →* GL n k), IsTorusHom τ →
      (∀ t, τ t ∈ Γ) → ∃ g ∈ Γ, ∀ t, g * τ t * g⁻¹ ∈ B := by
  have key (m : ℕ) : ∃ (H : Subgroup (GL n k)) (x : ℕ → n → k), H ≤ Γ ∧ H.IsZariskiClosed ∧ H.IsIrreducibleGroup ∧
      (∀ i ≤ m, H ≤ (flagOf x i).stabilizerGL) ∧ (∀ i < m, flagOf x i ≠ ⊤ → x i ∉ flagOf x i) ∧ IsCocomplete Γ H ∧
      ∀ {r : ℕ} (τ : (Fin r → kˣ) →* GL n k), IsTorusHom τ → (∀ t, τ t ∈ Γ) → ∃ g ∈ Γ, ∀ t, g * τ t * g⁻¹ ∈ H := by
    induction m with
    | zero =>
      refine ⟨Γ, 0, le_rfl, hΓ, hirr, fun i hi g hg u hu ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i), isCocomplete_self Γ,
        fun τ hτ hτΓ ↦ ⟨1, one_mem _, fun t ↦ ?_⟩⟩
      · obtain rfl := Nat.le_zero.mp hi
        rw [show u = 0 from hu, mulVec_zero]
        exact zero_mem _
      · rw [one_mul, inv_one, mul_one]
        exact hτΓ t
    | succ m ih =>
      obtain ⟨H, x, hHΓ, hH, hHi, hst, hx, hcoc, hτ⟩ := ih
      by_cases hU : flagOf x m = ⊤
      · refine ⟨H, x, hHΓ, hH, hHi, fun i hi ↦ ?_, fun i hi hi' ↦ ?_, hcoc, hτ⟩
        · rcases Nat.le_succ_iff.mp hi with hi | rfl
          · exact hst i hi
          · have h1 : flagOf x (m + 1) = ⊤ := top_le_iff.mp (hU ▸ flagOf_mono x m.le_succ)
            rw [h1]
            exact fun g _ u _ ↦ trivial
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact hx i hi hi'
          · exact (hi' hU).elim
      · obtain ⟨v, hv, N, hN, hNc, hNi, hNcoc, hcj⟩ := exists_line_isCocomplete hH hHi (hst m le_rfl) hU
        let y : ℕ → n → k := Function.update x m v
        have hy (i : ℕ) (hi : i ≤ m) : flagOf y i = flagOf x i := flagOf_congr fun j hj ↦ Function.update_of_ne (hj.trans_le hi).ne _ _
        have hym : flagOf y (m + 1) = flagOf x m ⊔ Submodule.span k {v} := by
          rw [flagOf_succ, hy m le_rfl, show y m = v from Function.update_self _ _ _]
        have hNH : N ≤ H := hN.trans inf_le_left
        refine ⟨N, y, hNH.trans hHΓ, hNc, hNi, fun i hi ↦ ?_, fun i hi hi' ↦ ?_, hcoc.trans hHΓ hNcoc, fun τ hτt hτΓ ↦ ?_⟩
        · rcases Nat.le_succ_iff.mp hi with hi | rfl
          · rw [hy i hi]
            exact hNH.trans (hst i hi)
          · rw [hym]
            exact hN.trans inf_le_right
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
  obtain ⟨B, x, hBΓ, hB, hBi, hst, hx, hcoc, hτ⟩ := key (Fintype.card n)
  have htop : flagOf x (Fintype.card n) = ⊤ := by
    by_contra hne
    have h1 : Fintype.card n ≤ Module.finrank k (flagOf x (Fintype.card n)) :=
      le_finrank_flagOf fun i hi ↦ hx i hi fun h ↦ hne (top_le_iff.mp (h ▸ flagOf_mono x hi.le))
    refine hne (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_))
    rwa [Module.finrank_fintype_fun_eq_card]
  refine ⟨B, x, hBΓ, hB, hBi, le_iInf fun i ↦ ?_, htop, hcoc, hτ⟩
  rcases le_total i (Fintype.card n) with hi | hi
  · exact hst i hi
  · have h1 : flagOf x i = ⊤ := top_le_iff.mp (htop ▸ flagOf_mono x hi)
    rw [h1]
    exact fun g _ u _ ↦ trivial

end Subgroup
