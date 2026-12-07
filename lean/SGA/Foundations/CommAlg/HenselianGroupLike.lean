/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.LocalRing.Module
import SGA.Foundations.HenselianFiniteEtale

/-!
# Group-like elements over a henselian local ring

Let `A` be a henselian local ring and `B` a commutative and cocommutative Hopf algebra over `A` with a finite basis `b q` which is
group-like modulo the maximal ideal.

* `HopfAlgebra.exists_basis_isGroupLike`: `B` has a basis of group-like elements.
* `HopfAlgebra.bijective_liftGroupLike`: then `B` is the group algebra of its group-like elements.

The proof: the dual of `B` is a commutative ring `D`. The dual basis of `b` consists of orthogonal idempotents modulo the maximal ideal.
They lift to orthogonal idempotents of `D`, because `A` is henselian. The dual basis of the lifts consists of group-like elements.
-/

universe u

open IsLocalRing TensorProduct Coalgebra WithConv

namespace HopfAlgebra

variable {A : Type u} [CommRing A] {B : Type u} [CommRing B] [HopfAlgebra A B] {Q : Type u} [Fintype Q] [DecidableEq Q]

section Dual

/-- The dual of `B`, with the convolution product. -/
abbrev ConvDual (A B : Type u) [CommRing A] [CommRing B] [HopfAlgebra A B] : Type u := WithConv (B →ₗ[A] A)

/-- The dual of `B` as a module. -/
def convDualEquiv (A B : Type u) [CommRing A] [CommRing B] [HopfAlgebra A B] : ConvDual A B ≃ₗ[A] Module.Dual A B :=
  { WithConv.equiv _ with
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- The dual basis, as a basis of the dual with the convolution product. -/
noncomputable def convDualBasis (b : Module.Basis Q A B) : Module.Basis Q A (ConvDual A B) := b.dualBasis.map (convDualEquiv A B).symm

lemma convDualBasis_apply (b : Module.Basis Q A B) (p q : Q) : (convDualBasis b p).ofConv (b q) = if q = p then 1 else 0 := by
  change b.dualBasis p (b q) = _
  rw [Module.Basis.coe_dualBasis, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

lemma eq_sum_convDualBasis (b : Module.Basis Q A B) (x : ConvDual A B) : x = ∑ r, x.ofConv (b r) • convDualBasis b r := by
  apply WithConv.ext
  refine b.ext fun q ↦ ?_
  have : (∑ r, x.ofConv (b r) • convDualBasis b r).ofConv (b q) = ∑ r, x.ofConv (b r) * (convDualBasis b r).ofConv (b q) := by
    have h1 : (∑ r, x.ofConv (b r) • convDualBasis b r).ofConv = ∑ r, x.ofConv (b r) • (convDualBasis b r).ofConv :=
      map_sum (convDualEquiv A B) _ _
    rw [h1]
    simp
  rw [this]
  simp [convDualBasis_apply]

lemma convMul_apply' (x y : ConvDual A B) (c : B) :
    (x * y).ofConv c = LinearMap.mul' A A (TensorProduct.map x.ofConv y.ofConv (comul c)) := rfl

end Dual

section Local

variable [IsLocalRing A] (b : Module.Basis Q A B)

/-- An element of the dual is zero modulo the maximal ideal if and only if its values on a basis are in the maximal ideal. -/
lemma one_tmul_eq_zero_iff (x : ConvDual A B) :
    (1 : ResidueField A) ⊗ₜ[A] x = 0 ↔ ∀ r, x.ofConv (b r) ∈ maximalIdeal A := by
  constructor
  · intro h r
    let l : ConvDual A B →ₗ[A] ResidueField A := (Algebra.linearMap A (ResidueField A)).comp
      ((LinearMap.applyₗ (b r)).comp (convDualEquiv A B).toLinearMap)
    have h1 : LinearMap.mul' A (ResidueField A) (TensorProduct.map (LinearMap.id : ResidueField A →ₗ[A] ResidueField A) l
        ((1 : ResidueField A) ⊗ₜ[A] x)) = 0 := by rw [h, map_zero, map_zero]
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, one_mul] at h1
    exact (residue_eq_zero_iff _).mp h1
  · intro h
    rw [eq_sum_convDualBasis b x, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    have h2 : algebraMap A (ResidueField A) (x.ofConv (b r)) = 0 := (residue_eq_zero_iff _).mpr (h r)
    rw [h2, TensorProduct.zero_tmul]

variable (hb : ∀ q, comul (R := A) (b q) - b q ⊗ₜ[A] b q ∈ (maximalIdeal A) • (⊤ : Submodule A (B ⊗[A] B)))
  (hc : ∀ q, counit (R := A) (b q) - 1 ∈ maximalIdeal A)

include hb in
/-- Modulo the maximal ideal, the dual basis consists of orthogonal idempotents. -/
lemma one_tmul_mul (p q : Q) : (1 : ResidueField A) ⊗ₜ[A] (convDualBasis b p * convDualBasis b q) =
    if p = q then (1 : ResidueField A) ⊗ₜ[A] convDualBasis b p else 0 := by
  have h1 : (1 : ResidueField A) ⊗ₜ[A] (convDualBasis b p * convDualBasis b q - if p = q then convDualBasis b p else 0) = 0 := by
    rw [one_tmul_eq_zero_iff b]
    intro r
    let l : B ⊗[A] B →ₗ[A] A := (LinearMap.mul' A A).comp (TensorProduct.map (convDualBasis b p).ofConv (convDualBasis b q).ofConv)
    have h2 : l (comul (R := A) (b r) - b r ⊗ₜ[A] b r) ∈ maximalIdeal A := by
      have h3 : ∀ z ∈ (maximalIdeal A) • (⊤ : Submodule A (B ⊗[A] B)), l z ∈ maximalIdeal A := fun z hz ↦ by
        induction hz using Submodule.smul_induction_on' with
        | smul a ha z _ => rw [map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ ha
        | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy
      exact h3 _ (hb r)
    have h4 : l (b r ⊗ₜ[A] b r) = (if p = q then convDualBasis b p else 0 : ConvDual A B).ofConv (b r) := by
      change (convDualBasis b p).ofConv (b r) * (convDualBasis b q).ofConv (b r) = _
      rw [convDualBasis_apply, convDualBasis_apply]
      by_cases hpq : p = q
      · subst hpq
        simp [convDualBasis_apply]
      · rw [ite_eq_right hpq]
        by_cases hr : r = p
        · subst hr
          simp [hpq]
        · simp [hr]
    rw [map_sub, h4] at h2
    exact h2
  rw [TensorProduct.tmul_sub, sub_eq_zero] at h1
  rw [h1]
  split_ifs
  · rfl
  · exact TensorProduct.tmul_zero _ _

include hc in
/-- Modulo the maximal ideal, the sum of the dual basis is `1`. -/
lemma one_tmul_sum : (1 : ResidueField A) ⊗ₜ[A] (∑ q, convDualBasis b q) = (1 : ResidueField A) ⊗ₜ[A] (1 : ConvDual A B) := by
  rw [← sub_eq_zero, ← TensorProduct.tmul_sub, one_tmul_eq_zero_iff b]
  intro r
  have h1 : (∑ q, convDualBasis b q).ofConv (b r) = 1 := by
    have h2 : (∑ q, convDualBasis b q).ofConv = ∑ q, (convDualBasis b q).ofConv := map_sum (convDualEquiv A B) _ _
    rw [h2]
    simp [convDualBasis_apply]
  have h3 : ((∑ q, convDualBasis b q) - 1).ofConv (b r) = 1 - counit (R := A) (b r) := by
    change (∑ q, convDualBasis b q).ofConv (b r) - (1 : ConvDual A B).ofConv (b r) = _
    rw [h1]
    rfl
  rw [h3, ← neg_sub]
  exact neg_mem (hc r)

end Local

section Henselian

variable [HenselianLocalRing A] [Coalgebra.IsCocomm A B] (b : Module.Basis Q A B)
  (hb : ∀ q, comul (R := A) (b q) - b q ⊗ₜ[A] b q ∈ (maximalIdeal A) • (⊤ : Submodule A (B ⊗[A] B)))
  (hc : ∀ q, counit (R := A) (b q) - 1 ∈ maximalIdeal A)

include hb hc in
/-- The dual of `B` has a basis of orthogonal idempotents with sum `1`. -/
lemma exists_orthogonal_basis : ∃ e : Module.Basis Q A (ConvDual A B),
    (∀ p q, e p * e q = if p = q then e p else 0) ∧ ∑ q, e q = 1 := by
  have hfree : Module.Free A (ConvDual A B) := .of_basis (convDualBasis b)
  have hfin : Module.Finite A (ConvDual A B) := .of_basis (convDualBasis b)
  have hfp : Module.FinitePresentation A (ConvDual A B) := Module.finitePresentation_of_projective A _
  have key {e₀ : ResidueField A ⊗[A] ConvDual A B} (he₀ : IsIdempotentElem e₀) :=
    HenselianLocalRing.existsUnique_isIdempotentElem_lift (ConvDual A B) he₀
  have hid (q : Q) : IsIdempotentElem ((1 : ResidueField A) ⊗ₜ[A] convDualBasis b q) := by
    change _ * _ = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_tmul_mul b hb, ite_eq_left rfl]
  choose e he he' using fun q ↦ (key (hid q)).exists
  have horth {p q : Q} (hpq : p ≠ q) : e p * e q = 0 := by
    have h0 : IsIdempotentElem (0 : ResidueField A ⊗[A] ConvDual A B) := mul_zero _
    refine (key h0).unique ⟨IsIdempotentElem.mul (he p) (he q), ?_⟩ ⟨mul_zero _, TensorProduct.tmul_zero _ _⟩
    have h1 := one_tmul_mul b hb p q
    rw [ite_eq_right hpq] at h1
    rw [← h1, ← mul_one (1 : ResidueField A), ← Algebra.TensorProduct.tmul_mul_tmul, he', he', Algebra.TensorProduct.tmul_mul_tmul]
  have hmul (p q : Q) : e p * e q = if p = q then e p else 0 := by
    split_ifs with h
    · subst h
      exact he p
    · exact horth h
  have hsum : ∑ q, e q = 1 := by
    have h1 : IsIdempotentElem (1 : ResidueField A ⊗[A] ConvDual A B) := mul_one _
    refine (key h1).unique ⟨?_, ?_⟩ ⟨mul_one _, rfl⟩
    · change (∑ q, e q) * (∑ q, e q) = ∑ q, e q
      simp [Finset.sum_mul_sum, hmul]
    · rw [TensorProduct.tmul_sum, Finset.sum_congr rfl fun q _ ↦ he' q, ← TensorProduct.tmul_sum, one_tmul_sum b hc]
      rfl
  -- the idempotents form a basis
  have hv : (TensorProduct.mk A (ResidueField A) (ConvDual A B) 1) ∘ e = (convDualBasis b).baseChange (ResidueField A) := by
    funext q
    rw [Function.comp_apply, Module.Basis.baseChange_apply]
    exact he' q
  obtain ⟨E, hE⟩ := Module.exists_basis_of_basis_baseChange e
    (by rw [hv]; exact ((convDualBasis b).baseChange (ResidueField A)).linearIndependent)
    (by rw [hv]; exact ((convDualBasis b).baseChange (ResidueField A)).span_eq)
    (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)
  refine ⟨E, fun p q ↦ ?_, ?_⟩
  · rw [hE, hE, hmul]
  · rw [Finset.sum_congr rfl fun q _ ↦ hE q, hsum]

include hb hc in
/-- Over a henselian local ring, a finite free Hopf algebra with a basis which is group-like modulo the maximal ideal has a basis of
group-like elements. -/
theorem exists_basis_isGroupLike : ∃ g : Module.Basis Q A B, ∀ q, IsGroupLikeElem A (g q) := by
  obtain ⟨E, hmul, hsum⟩ := exists_orthogonal_basis b hb hc
  have hfree : Module.Free A B := .of_basis b
  have hfin : Module.Finite A B := .of_basis b
  let E' : Module.Basis Q A (Module.Dual A B) := E.map (convDualEquiv A B)
  let g : Module.Basis Q A B := E'.dualBasis.map (Module.evalEquiv A B).symm
  have hg (p q : Q) : (E p).ofConv (g q) = if p = q then 1 else 0 := by
    change E' p ((Module.evalEquiv A B).symm (E'.dualBasis q)) = _
    rw [Module.apply_evalEquiv_symm_apply, Module.Basis.coe_dualBasis, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  have hrepr (z : B ⊗[A] B) (p q : Q) : (g.tensorProduct g).repr z (p, q) =
      LinearMap.mul' A A (TensorProduct.map (E p).ofConv (E q).ofConv z) := by
    let l₁ : B ⊗[A] B →ₗ[A] A := (g.tensorProduct g).coord (p, q)
    let l₂ : B ⊗[A] B →ₗ[A] A := (LinearMap.mul' A A).comp (TensorProduct.map (E p).ofConv (E q).ofConv)
    have : l₁ = l₂ := (g.tensorProduct g).ext fun r ↦ by
      change (g.tensorProduct g).coord (p, q) ((g.tensorProduct g) r) = LinearMap.mul' A A (TensorProduct.map (E p).ofConv (E q).ofConv
        ((g.tensorProduct g) r))
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Module.Basis.tensorProduct_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        hg, hg, Finsupp.single_apply]
      obtain ⟨r₁, r₂⟩ := r
      by_cases h1 : r₁ = p
      · subst h1
        by_cases h2 : r₂ = q
        · subst h2
          simp
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    exact congr($this z)
  refine ⟨g, fun r ↦ ⟨?_, ?_⟩⟩
  · have h1 : counit (R := A) (g r) = (∑ q, E q).ofConv (g r) := by
      rw [hsum]
      rfl
    rw [h1, show (∑ q, E q).ofConv = ∑ q, (E q).ofConv from map_sum (convDualEquiv A B) _ _, LinearMap.sum_apply,
      Finset.sum_congr rfl fun q _ ↦ hg q r]
    simp
  · refine (g.tensorProduct g).repr.injective (Finsupp.ext fun ⟨p, q⟩ ↦ ?_)
    rw [hrepr, hrepr, ← convMul_apply', hmul, TensorProduct.map_tmul, LinearMap.mul'_apply, hg, hg]
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl, hg]
      simp
    · rw [ite_eq_right hpq]
      by_cases hp : p = r
      · subst hp
        simp [Ne.symm hpq]
      · simp [hp]

end Henselian

section GroupAlgebra

variable [IsLocalRing A] (g : Module.Basis Q A B) (hg : ∀ q, IsGroupLikeElem A (g q))

include hg in
/-- Over a local ring, every group-like element is a member of a given basis of group-like elements. -/
lemma exists_eq_of_isGroupLike {x : B} (hx : IsGroupLikeElem A x) : ∃ q, x = g q := by
  let a (q : Q) : A := g.repr x q
  have hxa : x = ∑ q, a q • g q := (g.sum_repr x).symm
  -- the coefficients are orthogonal idempotents
  have h1 (p q : Q) : a p * a q = if p = q then a p else 0 := by
    have e1 : (g.tensorProduct g).repr (x ⊗ₜ[A] x) (p, q) = a p * a q := by
      rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
    have e2 : (g.tensorProduct g).repr (comul (R := A) x) (p, q) = if p = q then a p else 0 := by
      have e3 : comul (R := A) x = ∑ r, a r • (g.tensorProduct g) (r, r) := by
        conv_lhs => rw [hxa]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, (hg r).comul_eq_tmul_self, Module.Basis.tensorProduct_apply]
      rw [e3, map_sum, Finsupp.finsetSum_apply]
      simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      by_cases hpq : p = q
      · subst hpq
        simp
      · rw [ite_eq_right hpq]
        exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun h ↦ hpq (h.1.symm.trans h.2)
    rw [← e1, ← hx.comul_eq_tmul_self, e2]
  have h2 : ∑ q, a q = 1 := by
    have := hx.counit_eq_one
    rw [hxa, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, (hg q).counit_eq_one, smul_eq_mul, mul_one]
  obtain ⟨q, hq⟩ : ∃ q, IsUnit (a q) := by
    by_contra! h
    have h3 : ∑ q, a q ∈ maximalIdeal A := sum_mem fun q _ ↦ (mem_maximalIdeal _).mpr (h q)
    rw [h2] at h3
    exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal A).ne_top h3
  have hq1 : a q = 1 := by
    have := h1 q q
    rw [ite_eq_left rfl] at this
    exact hq.mul_left_cancel (this.trans (mul_one _).symm)
  have hp {p : Q} (hpq : p ≠ q) : a p = 0 := by
    have := h1 p q
    rwa [ite_eq_right hpq, hq1, mul_one] at this
  refine ⟨q, ?_⟩
  rw [hxa, Finset.sum_eq_single q (fun p _ h ↦ by rw [hp h, zero_smul]) (fun h ↦ (h (Finset.mem_univ q)).elim), hq1, one_smul]

include hg in
/-- A Hopf algebra over a local ring with a finite basis of group-like elements is the group algebra of its group-like elements. -/
theorem bijective_liftGroupLike : Function.Bijective (MonoidAlgebra.liftGroupLikeBialgHom (R := A) (A := B)) := by
  let γ (q : Q) : GroupLike A B := ⟨g q, hg q⟩
  have hγ : Function.Bijective γ := by
    refine ⟨fun p q h ↦ g.injective congr(($h).val), fun x ↦ ?_⟩
    obtain ⟨q, hq⟩ := exists_eq_of_isGroupLike g hg x.isGroupLikeElem_val
    exact ⟨q, GroupLike.ext hq.symm⟩
  let c : Module.Basis Q A (MonoidAlgebra A (GroupLike A B)) :=
    (MonoidAlgebra.basis (GroupLike A B) A).reindex (Equiv.ofBijective γ hγ).symm
  have hc (q : Q) : c q = MonoidAlgebra.single (γ q) 1 := by
    rw [Module.Basis.reindex_apply, MonoidAlgebra.basis_apply]
    rfl
  have hmap (q : Q) : MonoidAlgebra.liftGroupLikeBialgHom (R := A) (A := B) (c q) = g q := by
    rw [hc]
    exact (MonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  let L : MonoidAlgebra A (GroupLike A B) →ₗ[A] B := (MonoidAlgebra.liftGroupLikeBialgHom (R := A) (A := B) : _ →ₗ[A] B)
  have hL : L = (c.equiv g (Equiv.refl Q)).toLinearMap := c.ext fun q ↦ by
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply]
    exact hmap q
  have hb : Function.Bijective L := by
    rw [hL]
    exact (c.equiv g (Equiv.refl Q)).bijective
  exact hb

end GroupAlgebra

end HopfAlgebra
