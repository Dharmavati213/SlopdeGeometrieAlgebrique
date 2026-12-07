/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.PrincipalCovering

/-!
# SGA 1 V.2: principal coverings over a field, and any change of base

* `IsPrincipalCovering.tensorProduct`: a principal covering with group `G` stays one after any change of base, if the order of `G` is invertible. (This is true
  without the last condition, see V.2.6. With it the proof is short.)
* `IsPrincipalCovering.isGalois_of_surjective`: the residue fields of a principal covering of a field `Q` are Galois extensions of `Q`, and their automorphisms
  come from `G` (`IsPrincipalCovering.exists_smul_eq`).
-/

universe u

open scoped TensorProduct

namespace SGA.SGA1.ExposeV

section Dual

variable {B A G : Type*} [CommRing B] [CommRing A] [Algebra B A] [Group G] [Finite G] [MulSemiringAction G A] [SMulCommClass G B A]

omit [SMulCommClass G B A] in
/-- The elements `x i`, `y i` of Chase, Harrison and Rosenberg. -/
theorem IsPrincipalCovering.exists_dual (h : IsPrincipalCovering B A G) :
    ∃ (n : ℕ) (x y : Fin n → A), ∑ i, x i * y i = 1 ∧ ∀ σ : G, σ ≠ 1 → ∑ i, x i * σ • y i = 0 :=
  exists_galois_elements fun m hm => h.inertia_eq_bot m hm.isPrime

/-- A ring extension with elements `x i`, `y i` as above is a principal covering. -/
theorem IsPrincipalCovering.of_dual [Algebra.IsInvariant B A G] (hinj : Function.Injective (algebraMap B A)) {n : ℕ} {x y : Fin n → A}
    (h1 : ∑ i, x i * y i = 1) (h2 : ∀ σ : G, σ ≠ 1 → ∑ i, x i * σ • y i = 0) : IsPrincipalCovering B A G := by
  refine IsPrincipalCovering.of_inertia_eq_bot hinj fun Q hQ g hg => ?_
  by_contra hne
  refine hQ.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have e : (1 : A) = -∑ i, x i * (g • y i - y i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, h1, h2 g hne, zero_sub, neg_neg]
  rw [e]
  exact Q.neg_mem (Q.sum_mem fun i _ => Q.mul_mem_left _ (hg _))

/-- A principal covering with group `G` of invertible order stays one after any change of base. -/
theorem IsPrincipalCovering.tensorProduct (h : IsPrincipalCovering B A G) (hG : IsUnit (Nat.card G : B)) (B' : Type*) [CommRing B'] [Algebra B B'] :
    letI := tensorAction (B := B) (A := A) B' G
    IsPrincipalCovering B' (B' ⊗[B] A) G := by
  let := tensorAction (B := B) (A := A) B' G
  have := tensorAction_smulCommClass (B := B) (A := A) B' G
  have : Fintype G := Fintype.ofFinite G
  have hinv := h.isInvariant
  let T : A →ₗ[B] B := invTrace (G := G) h.injective
  let T' : B' ⊗[B] A →ₗ[B] B' := (TensorProduct.rid B B').toLinearMap ∘ₗ T.lTensor B'
  have hT' : ∀ (b : B') (a : A), T' (b ⊗ₜ a) = T a • b := fun b a => by
    simp [T', TensorProduct.rid_tmul]
  -- the trace
  have hsum : ∀ z : B' ⊗[B] A, ∑ g : G, g • z = algebraMap B' _ (T' z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b a =>
      simp_rw [tensorAction_tmul]
      rw [← TensorProduct.tmul_sum, ← algebraMap_invTrace (B := B) h.injective a, hT', Algebra.algebraMap_eq_smul_one,
        ← TensorProduct.smul_tmul, Algebra.TensorProduct.algebraMap_apply]
      rfl
    | add z w hz hw => simp_rw [smul_add, Finset.sum_add_distrib, hz, hw, map_add]
  have hG' : IsUnit (Nat.card G : B') := by
    have := hG.map (algebraMap B B')
    rwa [map_natCast] at this
  obtain ⟨m, hm⟩ := hG'.exists_left_inv
  have hinj' : Function.Injective (algebraMap B' (B' ⊗[B] A)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have h1 : T' (b ⊗ₜ 1) = 0 := by
      have e : (b ⊗ₜ 1 : B' ⊗[B] A) = algebraMap B' _ b := rfl
      rw [e, hb, map_zero]
    have h2 : T 1 = (Nat.card G : B) := h.injective (by
      rw [algebraMap_invTrace, map_natCast, Nat.card_eq_fintype_card, ← Finset.card_univ]
      simp)
    rw [hT', h2, Algebra.smul_def, map_natCast] at h1
    exact (hG'.mul_right_eq_zero).1 h1
  have hinv' : Algebra.IsInvariant B' (B' ⊗[B] A) G := ⟨fun z hz => by
    refine ⟨m * T' z, ?_⟩
    have h1 : ∑ g : G, g • z = (Nat.card G : B' ⊗[B] A) * z := by
      simp_rw [hz]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rw [map_mul, ← hsum, h1, ← mul_assoc, ← map_natCast (algebraMap B' (B' ⊗[B] A)), ← map_mul, hm, map_one, one_mul]⟩
  obtain ⟨n, x, y, h1, h2⟩ := h.exists_dual
  refine IsPrincipalCovering.of_dual hinj' (x := fun i => 1 ⊗ₜ x i) (y := fun i => 1 ⊗ₜ y i) ?_ fun σ hσ => ?_
  · simp_rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [← TensorProduct.tmul_sum, h1]
    rfl
  · simp_rw [tensorAction_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [← TensorProduct.tmul_sum, h2 σ hσ, TensorProduct.tmul_zero]

end Dual

section Field

variable {Q : Type*} {E Ω : Type u} {G : Type*} [Field Q] [CommRing E] [Algebra Q E] [Field Ω] [Algebra Q Ω] [Group G] [Finite G] [MulSemiringAction G E]
  [SMulCommClass G Q E]

/-- The residue fields of a principal covering of a field are Galois extensions. -/
theorem IsPrincipalCovering.isGalois_of_surjective (h : IsPrincipalCovering Q E G) (p : E →ₐ[Q] Ω) (hp : Function.Surjective p) :
    FiniteDimensional Q Ω ∧ IsGalois Q Ω := by
  have : Fintype G := Fintype.ofFinite G
  have hinv := h.isInvariant
  have hfin := h.finite
  have het := h.etale
  have hfd : FiniteDimensional Q Ω := Module.Finite.of_surjective p.toLinearMap hp
  have hunr : Algebra.FormallyUnramified Q Ω := Algebra.FormallyUnramified.of_surjective p hp
  have hsep : Algebra.IsSeparable Q Ω := Algebra.FormallyUnramified.isSeparable Q Ω
  have hnor : Normal Q Ω := by
    refine ⟨fun ω => ?_⟩
    obtain ⟨e, rfl⟩ := hp ω
    obtain ⟨f, hf⟩ := Algebra.IsInvariant.charpoly_mem_lifts Q E G e
    have h1 : f.map (algebraMap Q Ω) = (MulSemiringAction.charpoly G e).map (p : E →+* Ω) := by
      rw [← hf, Polynomial.coe_mapRingHom, Polynomial.map_map]
      congr 1
      exact (p.comp_algebraMap).symm
    have h2 : (f.map (algebraMap Q Ω)).Splits := by
      rw [h1]
      exact (MulSemiringAction.splits_charpoly G e).map (p : E →+* Ω)
    have h3 : f ≠ 0 := by
      rintro rfl
      rw [Polynomial.coe_mapRingHom, Polynomial.map_zero] at hf
      have h4 : MulSemiringAction.charpoly G e ≠ 0 := by
        have : Nontrivial E := p.toRingHom.domain_nontrivial
        exact (MulSemiringAction.monic_charpoly G e).ne_zero
      exact h4 hf.symm
    have h5 : minpoly Q (p e) ∣ f := by
      refine minpoly.dvd Q _ ?_
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, h1]
      have h6 : ((MulSemiringAction.charpoly G e).map (p : E →+* Ω)).eval ((p : E →+* Ω) e) = 0 := by
        rw [Polynomial.eval_map_apply, MulSemiringAction.eval_charpoly, map_zero]
      exact h6
    exact h2.of_dvd ((Polynomial.map_ne_zero_iff (algebraMap Q Ω).injective).2 h3) (Polynomial.map_dvd _ h5)
  exact ⟨hfd, ⟨⟩⟩

/-- The automorphisms of a residue field of a principal covering come from the group. -/
theorem IsPrincipalCovering.exists_smul_eq (h : IsPrincipalCovering Q E G) (p : E →ₐ[Q] Ω) (τ : Gal(Ω/Q)) :
    ∃ g : G, ∀ e : E, τ (p e) = p (g • e) := by
  have hinv := h.isInvariant
  obtain ⟨g, hg⟩ := exists_comp_toRingHom_eq_of_comp_algebraMap_eq (B := Q) (G := G) (p : E →+* Ω) (((τ : Ω →ₐ[Q] Ω).comp p : E →ₐ[Q] Ω) : E →+* Ω) (by
    ext q
    simp)
  exact ⟨g, fun e => (RingHom.congr_fun hg e).symm⟩

end Field

end SGA.SGA1.ExposeV
