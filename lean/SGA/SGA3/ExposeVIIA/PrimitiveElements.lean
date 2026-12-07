/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Bialgebra.Basic
import SGA.Foundations.LieAlgebra.RestrictedEnveloping

/-!
# SGA 3, Exposé VII_A, 5.4 and 5.5.1: the restricted enveloping algebra as a bialgebra, and its primitive elements

Let `R` be a commutative ring of characteristic `p`, and `L` a Lie `p`-algebra over `R`.

* 5.3, 5.3.1–5.3.3 are in `SGA.Foundations.LieAlgebra.RestrictedEnveloping`.
* 5.4: `comul`, `counit`, `bialgebra`: the bialgebra structure on `U_p(L)`, with `Δ(x) = x ⊗ 1 + 1 ⊗ x` on `L`. It is cocommutative (`comm_comul`).
* 5.5.1: `isPrimitive_iff`: if `L` has a basis, the primitive elements of `U_p(L)` are the elements of `L`.

The antipode of 5.4 is in `Antipode`. Missing: the sheaves of 5.5, and 5.5.3.
-/

open TensorProduct LieAlgebra LieAlgebra.PBW

namespace SGA.SGA3.ExposeVIIA

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime] {L : Type*} [LieRing L] [LieAlgebra R L] (P : PStructure R p L)

section Bialgebra

/-- The elements `x ⊗ 1 + 1 ⊗ x`, for `x` in `L`. -/
noncomputable def diag : L →ₗ⁅R⁆ P.RestrictedEnvelopingAlgebra ⊗[R] P.RestrictedEnvelopingAlgebra where
  toFun x := P.j x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] P.j x
  map_add' x y := by
    rw [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  map_smul' c x := by
    rw [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_add, RingHom.id_apply]
  map_lie' := by
    intro x y
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    abel

lemma diag_apply (x : L) : diag P x = P.j x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] P.j x := rfl

lemma diag_pow (x : L) : diag P (P.pow x) = diag P x ^ p := by
  have hc : Commute (P.j x ⊗ₜ[R] (1 : P.RestrictedEnvelopingAlgebra)) ((1 : P.RestrictedEnvelopingAlgebra) ⊗ₜ[R] P.j x) := by
    change _ * _ = _ * _
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [diag_apply, diag_apply, P.j_pow]
  obtain ⟨r, hr⟩ := hc.exists_add_pow_prime_eq (Fact.out : p.Prime)
  rw [hr, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  have h0 : (p : P.RestrictedEnvelopingAlgebra ⊗[R] P.RestrictedEnvelopingAlgebra) = 0 := by
    rw [← map_natCast (algebraMap R _), CharP.cast_eq_zero, map_zero]
  rw [h0, zero_mul, zero_mul, zero_mul, add_zero]

/-- VII_A 5.4: the comultiplication of the restricted enveloping algebra. -/
noncomputable def comul : P.RestrictedEnvelopingAlgebra →ₐ[R] P.RestrictedEnvelopingAlgebra ⊗[R] P.RestrictedEnvelopingAlgebra :=
  P.lift (diag P) (diag_pow P)

lemma comul_j (x : L) : comul P (P.j x) = P.j x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] P.j x := P.lift_j _ _ x

/-- VII_A 5.4 a): the augmentation of the restricted enveloping algebra. -/
noncomputable def counit : P.RestrictedEnvelopingAlgebra →ₐ[R] R :=
  P.lift 0 fun x ↦ by rw [LieHom.zero_apply, LieHom.zero_apply, zero_pow (Fact.out : p.Prime).ne_zero]

lemma counit_j (x : L) : counit P (P.j x) = 0 := P.lift_j _ _ x

/-- VII_A 5.4: the restricted enveloping algebra is a bialgebra. -/
@[instance_reducible] noncomputable def bialgebra : Bialgebra R P.RestrictedEnvelopingAlgebra :=
  Bialgebra.ofAlgHom (comul P) (counit P)
    (P.hom_ext fun x ↦ by
      simp only [AlgHom.comp_apply, comul_j, map_add, map_one, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.add_tmul,
        TensorProduct.tmul_add, Algebra.TensorProduct.one_def]
      change (P.j x ⊗ₜ[R] (1 ⊗ₜ[R] 1) + 1 ⊗ₜ[R] (P.j x ⊗ₜ[R] 1)) + 1 ⊗ₜ[R] (1 ⊗ₜ[R] P.j x) =
        P.j x ⊗ₜ[R] (1 ⊗ₜ[R] 1) + (1 ⊗ₜ[R] (P.j x ⊗ₜ[R] 1) + 1 ⊗ₜ[R] (1 ⊗ₜ[R] P.j x))
      rw [add_assoc])
    (P.hom_ext fun x ↦ by
      simp only [AlgHom.comp_apply, comul_j, map_add, map_one, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, counit_j, TensorProduct.zero_tmul,
        zero_add]
      rfl)
    (P.hom_ext fun x ↦ by
      simp only [AlgHom.comp_apply, comul_j, map_add, map_one, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, counit_j, TensorProduct.tmul_zero,
        add_zero]
      rfl)

/-- VII_A 5.4: the comultiplication is cocommutative. -/
theorem comm_comul (u : P.RestrictedEnvelopingAlgebra) : Algebra.TensorProduct.comm R _ _ (comul P u) = comul P u := by
  have e : ((Algebra.TensorProduct.comm R P.RestrictedEnvelopingAlgebra P.RestrictedEnvelopingAlgebra).toAlgHom).comp (comul P) = comul P :=
    P.hom_ext fun x ↦ by
      rw [AlgHom.comp_apply, comul_j, map_add]
      change Algebra.TensorProduct.comm R _ _ _ + Algebra.TensorProduct.comm R _ _ _ = _
      rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, add_comm]
  exact DFunLike.congr_fun e u

end Bialgebra

section Splittings

variable {I : Type*}

/-- The ways of splitting a word into two parts. -/
def splits : List I → List (List I × List I)
  | [] => [([], [])]
  | a :: w => (splits w).map (fun q ↦ (a :: q.1, q.2)) ++ (splits w).map fun q ↦ (q.1, a :: q.2)

lemma coe_of_mem_splits {w : List I} {q : List I × List I} (hq : q ∈ splits w) : (q.1 : Multiset I) + (q.2 : Multiset I) = w := by
  induction w generalizing q with
  | nil =>
    rw [splits, List.mem_singleton] at hq
    subst hq
    rfl
  | cons a w ih =>
    rw [splits, List.mem_append, List.mem_map, List.mem_map] at hq
    rcases hq with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.cons_add, ih hq]
    · rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.add_cons, ih hq]

lemma sublist_of_mem_splits {w : List I} {q : List I × List I} (hq : q ∈ splits w) : q.1.Sublist w ∧ q.2.Sublist w := by
  induction w generalizing q with
  | nil =>
    rw [splits, List.mem_singleton] at hq
    subst hq
    exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | cons a w ih =>
    rw [splits, List.mem_append, List.mem_map, List.mem_map] at hq
    rcases hq with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨(ih hq).1.cons_cons a, (ih hq).2.cons a⟩
    · exact ⟨(ih hq).1.cons a, (ih hq).2.cons_cons a⟩

variable [DecidableEq I]

omit [DecidableEq I] in
lemma countP_splits_nil (w : List I) : (splits w).countP (fun q ↦ q.1 = []) = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [splits, List.countP_append, List.countP_map, List.countP_map]
    have h₁ : (splits w).countP ((fun q : List I × List I ↦ decide (q.1 = [])) ∘ fun q ↦ (a :: q.1, q.2)) = 0 := by
      rw [List.countP_eq_zero]
      intro q _
      simp
    rw [h₁, zero_add]
    exact ih

/-- The number of ways to split off a single letter `i` is the number of times it occurs. -/
lemma countP_splits_singleton (w : List I) (i : I) : (splits w).countP (fun q ↦ q.1 = [i]) = w.count i := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [splits, List.countP_append, List.countP_map, List.countP_map, List.count_cons, add_comm]
    congr 1
    by_cases h : a = i
    · subst h
      rw [← countP_splits_nil w, beq_self_eq_true, ite_eq_left rfl, countP_splits_nil]
      rw [← countP_splits_nil w]
      congr 1
      funext q
      simp
    · rw [ite_eq_right (by simpa using h), List.countP_eq_zero]
      intro q _
      simp [h]

end Splittings

section Primitive

variable {I : Type*} [LinearOrder I] (b : Module.Basis I R L)

/-- The image of a word in the restricted enveloping algebra. -/
noncomputable def monp (w : List I) : P.RestrictedEnvelopingAlgebra := (w.map fun i ↦ P.j (b i)).prod

omit [LinearOrder I] in
lemma mk_mon (w : List I) : Ideal.Quotient.mk P.ideal (mon b w) = monp P b w := by
  rw [mon, map_list_prod, List.map_map]
  rfl

omit [LinearOrder I] in
/-- The comultiplication of a product of elements of the basis. -/
lemma comul_monp (w : List I) : comul P (monp P b w) = ((splits w).map fun q ↦ monp P b q.1 ⊗ₜ[R] monp P b q.2).sum := by
  induction w with
  | nil =>
    change comul P 1 = [(1 : P.RestrictedEnvelopingAlgebra) ⊗ₜ[R] (1 : P.RestrictedEnvelopingAlgebra)].sum
    rw [map_one, List.sum_singleton]
    rfl
  | cons a w ih =>
    have e (w : List I) : monp P b (a :: w) = P.j (b a) * monp P b w := by rw [monp, List.map_cons, List.prod_cons, monp]
    rw [e, map_mul, comul_j, ih, splits, List.map_append, List.sum_append, List.map_map, List.map_map, add_mul, ← List.sum_map_mul_left,
      ← List.sum_map_mul_left]
    congr 1
    · congr 1
      refine List.map_congr_left fun q _ ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Function.comp_apply, e]
    · congr 1
      refine List.map_congr_left fun q _ ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Function.comp_apply, e]

lemma monp_eq_basis {w : List I} (hw : w.Pairwise (· ≤ ·)) (hp : ∀ i, (w : Multiset I).count i < p) :
    monp P b w = P.restrictedBasis b ⟨(w : Multiset I), hp⟩ := by
  rw [P.restrictedBasis_apply, mk_mon]
  congr 1
  have h : (Multiset.sort (w : Multiset I)).Perm w := Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  exact (h.eq_of_pairwise (fun _ _ _ _ h h' ↦ le_antisymm h h') (Multiset.pairwise_sort _ _) hw).symm

/-- The coefficient of `z_i ⊗ z^(m - i)` in the comultiplication of `z^n` is the number of times `i` occurs in `m`, if `n = m`, and zero otherwise. -/
lemma coeff_comul (m n : PStructure.Restricted p I) (i : I) (hi : i ∈ m.1) (h₁ : ∀ k, ({i} : Multiset I).count k < p)
    (h₂ : ∀ k, (m.1.erase i).count k < p) :
    ((P.restrictedBasis b).tensorProduct (P.restrictedBasis b)).repr (comul P (P.restrictedBasis b n)) (⟨{i}, h₁⟩, ⟨m.1.erase i, h₂⟩) =
      if n = m then (m.1.count i : R) else 0 := by
  have hn : P.restrictedBasis b n = monp P b n.1.sort := by rw [P.restrictedBasis_apply, mk_mon]
  rw [hn, comul_monp, map_list_sum, List.map_map]
  -- the coefficient of one term
  have hterm (q : List I × List I) (hq : q ∈ splits n.1.sort) :
      ((P.restrictedBasis b).tensorProduct (P.restrictedBasis b)).repr (monp P b q.1 ⊗ₜ[R] monp P b q.2) (⟨{i}, h₁⟩, ⟨m.1.erase i, h₂⟩) =
        if n = m ∧ q.1 = [i] then 1 else 0 := by
    have hsum := coe_of_mem_splits hq
    rw [Multiset.sort_eq] at hsum
    have hc₁ : ∀ k, (q.1 : Multiset I).count k < p := fun k ↦
      lt_of_le_of_lt (Multiset.count_le_of_le k (hsum ▸ Multiset.le_add_right _ _)) (n.2 k)
    have hc₂ : ∀ k, (q.2 : Multiset I).count k < p := fun k ↦
      lt_of_le_of_lt (Multiset.count_le_of_le k (hsum ▸ Multiset.le_add_left _ _)) (n.2 k)
    obtain ⟨hs₁, hs₂⟩ := sublist_of_mem_splits hq
    have hsort := Multiset.pairwise_sort n.1 (· ≤ ·)
    rw [monp_eq_basis P b (hsort.sublist hs₁) hc₁, monp_eq_basis P b (hsort.sublist hs₂) hc₂, ← Module.Basis.tensorProduct_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Prod.mk.injEq, Subtype.mk.injEq, Subtype.mk.injEq]
    constructor
    · rintro ⟨e₁, e₂⟩
      refine ⟨Subtype.ext ?_, ?_⟩
      · rw [← hsum, e₁, e₂, Multiset.singleton_add, Multiset.cons_erase hi]
      · have : (q.1 : Multiset I) = (([i] : List I) : Multiset I) := e₁
        exact List.perm_singleton.mp (Multiset.coe_eq_coe.mp this)
    · rintro ⟨rfl, e⟩
      refine ⟨by rw [e]; rfl, ?_⟩
      rw [e] at hsum
      have : n.1 = i ::ₘ (q.2 : Multiset I) := by rw [← hsum]; rfl
      rw [this, Multiset.erase_cons_head]
  have hlist : (splits n.1.sort).map (fun q ↦ ((P.restrictedBasis b).tensorProduct (P.restrictedBasis b)).repr (monp P b q.1 ⊗ₜ[R] monp P b q.2)
      (⟨{i}, h₁⟩, ⟨m.1.erase i, h₂⟩)) = (splits n.1.sort).map fun q ↦ if n = m ∧ q.1 = [i] then (1 : R) else 0 :=
    List.map_congr_left hterm
  have happ : ∀ l : List (List I × List I), ((l.map (((P.restrictedBasis b).tensorProduct (P.restrictedBasis b)).repr ∘
      fun q ↦ monp P b q.1 ⊗ₜ[R] monp P b q.2)).sum) (⟨{i}, h₁⟩, ⟨m.1.erase i, h₂⟩) =
      (l.map fun q ↦ ((P.restrictedBasis b).tensorProduct (P.restrictedBasis b)).repr (monp P b q.1 ⊗ₜ[R] monp P b q.2)
        (⟨{i}, h₁⟩, ⟨m.1.erase i, h₂⟩)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.map_cons, List.sum_cons]; rfl
  rw [happ, hlist]
  by_cases h : n = m
  · subst h
    simp only [true_and, ite_true]
    have key : ∀ l : List (List I × List I), (l.map fun q ↦ if q.1 = [i] then (1 : R) else 0).sum = (l.countP (fun q ↦ q.1 = [i]) : R) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
        by_cases ha : a.1 = [i] <;> simp [ha, add_comm]
    rw [key, countP_splits_singleton]
    congr 1
    rw [← Multiset.coe_count, Multiset.sort_eq]
  · rw [ite_eq_right h]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    rw [ite_eq_right fun h' ↦ h h'.1]

include b in
/-- VII_A 5.5.1: let `L` be a Lie `p`-algebra with a basis. The primitive elements of the restricted enveloping algebra are the elements of `L`. With
`j_injective`, `j` is an isomorphism from `L` to the Lie `p`-algebra of the primitive elements. In SGA `L` is locally free, over any base. -/
theorem isPrimitive_iff (u : P.RestrictedEnvelopingAlgebra) : comul P u = u ⊗ₜ[R] 1 + 1 ⊗ₜ[R] u ↔ u ∈ Set.range P.j := by
  have hprime : p.Prime := Fact.out
  constructor
  · intro hu
    let B := P.restrictedBasis b
    have hone : (1 : P.RestrictedEnvelopingAlgebra) = B ⟨0, fun k ↦ by rw [Multiset.count_zero]; exact hprime.pos⟩ := by
      rw [P.restrictedBasis_apply, Multiset.sort_zero, mon_nil, map_one]
    -- the coefficients of `u`
    have hcoeff : ∀ m : PStructure.Restricted p I, m.1.card ≠ 1 → B.repr u m = 0 := by
      intro m hm
      by_cases hm0 : m.1 = 0
      · -- the constant coefficient
        have hcu : counit P u = 0 := by
          have h₂ : (TensorProduct.lid R R) ((TensorProduct.map (counit P).toLinearMap (counit P).toLinearMap) (comul P u)) = counit P u := by
            have e : (Algebra.TensorProduct.lid R R).toAlgHom.comp ((Algebra.TensorProduct.map (counit P) (counit P)).comp (comul P)) = counit P :=
              P.hom_ext fun x ↦ by
                simp [AlgHom.comp_apply, comul_j, counit_j]
            exact DFunLike.congr_fun e u
          rw [hu, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul] at h₂
          simp only [AlgHom.toLinearMap_apply, map_one, smul_eq_mul, mul_one, one_mul] at h₂
          exact add_eq_left.mp h₂
        -- the counit is the constant coefficient
        have hε : ∀ n : PStructure.Restricted p I, counit P (B n) = if n = m then 1 else 0 := by
          intro n
          rw [P.restrictedBasis_apply, mk_mon]
          by_cases hn : n = m
          · rw [ite_eq_left hn, hn, hm0, Multiset.sort_zero]
            exact map_one _
          · rw [ite_eq_right hn]
            have hne : n.1.sort ≠ [] := fun h ↦ hn (Subtype.ext (by rw [hm0, ← Multiset.sort_eq n.1 (· ≤ ·), h]; rfl))
            obtain ⟨a, w, haw⟩ := List.exists_cons_of_ne_nil hne
            rw [haw, monp, List.map_cons, List.prod_cons, map_mul, counit_j, zero_mul]
        have : counit P u = B.repr u m := by
          conv_lhs => rw [← B.linearCombination_repr u]
          rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_single m]
          · rw [map_smul, hε, ite_eq_left rfl, smul_eq_mul, mul_one]
          · intro n _ hn
            rw [map_smul, hε, ite_eq_right hn, smul_zero]
          · intro hm
            rw [Finsupp.notMem_support_iff.mp hm, zero_smul, map_zero]
        rw [← this, hcu]
      · obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hm0
        have h₁ : ∀ k, ({i} : Multiset I).count k < p := fun k ↦
          lt_of_le_of_lt (by rw [Multiset.count_singleton]; split_ifs <;> simp) hprime.one_lt
        have h₂ : ∀ k, (m.1.erase i).count k < p := fun k ↦ lt_of_le_of_lt (Multiset.count_le_of_le k (Multiset.erase_le i m.1)) (m.2 k)
        have hne : m.1.erase i ≠ 0 := by
          intro h0
          refine hm ?_
          rw [← Multiset.cons_erase hi, h0]
          rfl
        have e := congrArg (fun t ↦ (B.tensorProduct B).repr t (⟨{i}, h₁⟩, ⟨m.1.erase i, h₂⟩)) hu
        have e₁ : (B.tensorProduct B).repr (comul P u) (⟨{i}, h₁⟩, ⟨m.1.erase i, h₂⟩) = B.repr u m * (m.1.count i : R) := by
          conv_lhs => rw [← B.linearCombination_repr u]
          rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m]
          · rw [map_smul, map_smul, Finsupp.smul_apply, coeff_comul P b m m i hi h₁ h₂, ite_eq_left rfl, smul_eq_mul]
          · intro n _ hn
            rw [map_smul, map_smul, Finsupp.smul_apply, coeff_comul P b m n i hi h₁ h₂, ite_eq_right hn, smul_zero]
          · intro hm
            rw [Finsupp.notMem_support_iff.mp hm, zero_smul, map_zero, map_zero]
            rfl
        have e₂ : (B.tensorProduct B).repr (u ⊗ₜ[R] 1 + 1 ⊗ₜ[R] u) (⟨{i}, h₁⟩, ⟨m.1.erase i, h₂⟩) = 0 := by
          rw [map_add, Finsupp.add_apply, Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.tensorProduct_repr_tmul_apply, hone, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne]
          · simp
          · exact fun h ↦ Multiset.singleton_ne_zero i (congrArg Subtype.val h)
          · exact fun h ↦ hne (congrArg Subtype.val h)
        have e₃ : B.repr u m * (m.1.count i : R) = 0 := by rw [← e₁, ← e₂]; exact e
        -- the number is invertible
        have hunit : IsUnit (m.1.count i : R) := by
          have h0 : 0 < m.1.count i := Multiset.count_pos.mpr hi
          exact IsUnit.of_mul_eq_one_right _ (charInv_mul (p := p) R h0 (m.2 i))
        exact (IsUnit.mul_left_eq_zero hunit).mp e₃
    -- `u` is a combination of the elements of the basis of `L`
    have hmem : u ∈ LinearMap.range (P.j : L →ₗ[R] P.RestrictedEnvelopingAlgebra) := by
      rw [← B.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      by_cases hm : m.1.card = 1
      · obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hm
        refine Submodule.smul_mem _ _ ⟨b i, ?_⟩
        rw [P.restrictedBasis_apply, mk_mon, hi, Multiset.sort_singleton, monp, List.map_singleton, List.prod_singleton]
        rfl
      · rw [hcoeff m hm, zero_smul]
        exact zero_mem _
    exact hmem
  · rintro ⟨x, rfl⟩
    exact comul_j P x

end Primitive

end SGA.SGA3.ExposeVIIA
