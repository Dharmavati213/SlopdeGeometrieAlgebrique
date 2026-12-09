/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LieAlgebra.Restricted
import Mathlib.Algebra.Lie.Abelian

/-!
# SGA 3, Exposé XVII, 3.6 and 3.9 bis: unipotent Lie `p`-algebras

* `IsUnipotentPStructure`: **3.6**, a Lie `p`-algebra is unipotent if its `p`-map is nilpotent.
* `span_range_pow_ne_top`: **3.9 bis**, in a nonzero commutative unipotent Lie `p`-algebra of finite
  dimension, the `p`-th powers do not span everything. On a commutative algebra the `p`-map is
  `p`-semilinear (`pow_add_of_isLieAbelian`), so if the `x^(p)` spanned `𝔤`, so would the
  `x^(pⁿ)`; but they are `0` for `n` large.
-/

namespace SGA.SGA3.ExposeXVII

open LieAlgebra

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] {L : Type*} [LieRing L]
  [LieAlgebra R L]

/-- XVII 3.6: a Lie `p`-algebra is unipotent if its `p`-map is nilpotent: every `x` has
`x^(pⁿ) = 0` for some `n`. -/
def IsUnipotentPStructure (P : PStructure R p L) : Prop := ∀ x, ∃ n, P.pow^[n] x = 0

/-- In a commutative Lie algebra the nested brackets of positive length vanish. -/
lemma nestedBracket_succ_eq_zero [IsLieAbelian L] (x y : L) (n r : ℕ) :
    nestedBracket x y (n + 1) r = 0 := by
  cases r <;> simp [nestedBracket, trivial_lie_zero]

/-- On a commutative Lie `p`-algebra the `p`-map is additive. -/
lemma pow_add_of_isLieAbelian [IsLieAbelian L] (P : PStructure R p L) (x y : L) :
    P.pow (x + y) = P.pow x + P.pow y := by
  rw [P.pow_add]
  have : jacobsonSum R p x y = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hp : p - 1 = (p - 2) + 1 := by have := (Fact.out : p.Prime).two_le; omega
    rw [hp, nestedBracket_succ_eq_zero, smul_zero]
  rw [this, sub_zero]

/-- `0^(p) = 0`. -/
lemma pow_zero_eq (P : PStructure R p L) : P.pow 0 = 0 := by
  have h := P.pow_smul 0 0
  rw [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at h
  exact h

/-- On a commutative Lie `p`-algebra, the `p`-map sends the span of `S` into the span of its
image. -/
lemma pow_mem_span_image [IsLieAbelian L] (P : PStructure R p L) {S : Set L} {x : L}
    (hx : x ∈ Submodule.span R S) : P.pow x ∈ Submodule.span R (P.pow '' S) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [pow_zero_eq]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [pow_add_of_isLieAbelian]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [P.pow_smul]; exact Submodule.smul_mem _ _ hy

/-- The same for the iterates of the `p`-map. -/
lemma iterate_pow_mem_span_image [IsLieAbelian L] (P : PStructure R p L) {S : Set L} {x : L}
    (hx : x ∈ Submodule.span R S) (n : ℕ) :
    P.pow^[n] x ∈ Submodule.span R (P.pow^[n] '' S) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h := pow_mem_span_image P ih
    have e : P.pow '' (P.pow^[n] '' S) = P.pow^[n + 1] '' S := by
      rw [Set.image_image]
      exact Set.image_congr fun z _ ↦ (Function.iterate_succ_apply' _ _ _).symm
    rw [e, ← Function.iterate_succ_apply' P.pow n x] at h
    exact h

/-- **XVII 3.9 bis**: let `𝔤` be a commutative unipotent Lie `p`-algebra of finite dimension over a
field `k`, and `𝔥` the subspace spanned by the `x^(p)` (the Lie `p`-subalgebra they generate). If
`𝔤 ≠ 0`, then `𝔥 ≠ 𝔤`. -/
theorem span_range_pow_ne_top {k : Type*} [Field k] [CharP k p] [LieAlgebra k L] [IsLieAbelian L]
    [Module.Finite k L] [Nontrivial L] (P : PStructure k p L) (hP : IsUnipotentPStructure P) :
    Submodule.span k (Set.range P.pow) ≠ ⊤ := by
  intro h
  -- the `p^n`-th powers span `𝔤` for every `n`
  have key : ∀ n, Submodule.span k (Set.range P.pow^[n + 1]) = ⊤ := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have hx : x ∈ Submodule.span k (Set.range P.pow) := h ▸ Submodule.mem_top
      refine Submodule.span_le.mpr ?_ hx
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ Submodule.span k (Set.range P.pow^[n + 1]) := ih ▸ Submodule.mem_top
      have h1 := pow_mem_span_image P hy
      have e : P.pow '' Set.range P.pow^[n + 1] = Set.range P.pow^[n + 1 + 1] := by
        rw [← Set.range_comp]
        exact congrArg Set.range (funext fun z ↦ (Function.iterate_succ_apply' _ _ _).symm)
      rwa [e] at h1
  -- the `p`-map is uniformly nilpotent, on a basis hence everywhere
  let b := Module.finBasis k L
  choose N hN using fun i ↦ hP (b i)
  let M := Finset.univ.sup N
  have hzero : ∀ m, P.pow^[m] 0 = 0 := fun m ↦ Function.iterate_fixed (pow_zero_eq P) m
  have hM : ∀ x, P.pow^[M] x = 0 := by
    intro x
    have hx : x ∈ Submodule.span k (Set.range b) := b.span_eq ▸ Submodule.mem_top
    have h1 := iterate_pow_mem_span_image P hx M
    have e : P.pow^[M] '' Set.range b ⊆ {0} := by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have hle : N i ≤ M := Finset.le_sup (Finset.mem_univ i)
      rw [Set.mem_singleton_iff, ← Nat.sub_add_cancel hle, Function.iterate_add_apply, hN i,
        hzero]
    have h2 := Submodule.span_mono e h1
    rwa [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at h2
  have hbot : Submodule.span k (Set.range P.pow^[M + 1]) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    rw [Function.iterate_succ_apply', hM x, pow_zero_eq]
  exact top_ne_bot ((key M).symm.trans hbot)

end SGA.SGA3.ExposeXVII
