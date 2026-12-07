/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import StacksFrontier.RingTheory.CohenMacaulay.RegularSequence.DimensionCriterion
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# SGA 2, III.3.10, second half: a union that is not a complete intersection, even as a set

Let `R` be a regular local ring and let `I₁`, `I₂` be ideals such that `V(I₁)` and `V(I₂)` meet only in the closed
point, and neither contains the other piece of `V(I₁) ∪ V(I₂)`. If `V(I₁) ∪ V(I₂) = V(x₁, …, x_c)` with
`c = dim R - dim R/(x₁, …, x_c)`, then `dim R/(x₁, …, x_c) ≤ 1`
(`ringKrullDim_quotient_lt_two_of_radical_eq`). So the union of two complementary linear subspaces of dimensions
`p, q ≥ 2` is not a complete intersection at the origin, even as a set.

The proof is algebraic, as for the first half (`UnionOfSubspaces`). The ring `R/(x₁, …, x_c)` is Cohen–Macaulay, so
it has a regular sequence of length two, and this contradicts the existence of the two pieces
(`eq_bot_or_eq_bot_of_mul_eq_bot`).
-/

universe u

open IsLocalRing RingTheory.Sequence

namespace SGA.SGA2.ExposeIII

section TwoPieces

variable {B : Type u} [CommRing B] {f g : B} (hf : ∀ x : B, f * x = 0 → x = 0)
  (hg : ∀ x y : B, g * x = f * y → ∃ z, x = f * z)

include hf in
theorem eq_zero_of_pow_mul_eq_zero (n : ℕ) {x : B} (h : f ^ n * x = 0) : x = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine ih (hf _ ?_)
    rw [← h]
    ring

include hf hg in
theorem exists_eq_pow_mul (n : ℕ) : ∀ x y : B, g * x = f ^ n * y → ∃ z, x = f ^ n * z := by
  induction n with
  | zero => exact fun x _ _ ↦ ⟨x, by simp⟩
  | succ n ih =>
    intro x y h
    obtain ⟨x', rfl⟩ := hg x (f ^ n * y) (by rw [h]; ring)
    obtain ⟨z, rfl⟩ := ih x' y (by
      have h₁ : f * (g * x' - f ^ n * y) = 0 := by linear_combination h
      exact sub_eq_zero.1 (hf _ h₁))
    exact ⟨z, by ring⟩

include hf hg in
theorem exists_eq_pow_mul_of_pow (n k : ℕ) : ∀ x y : B, g ^ k * x = f ^ n * y → ∃ z, x = f ^ n * z := by
  induction k with
  | zero => exact fun x y h ↦ ⟨y, by simpa using h⟩
  | succ k ih =>
    intro x y h
    obtain ⟨z, hz⟩ := exists_eq_pow_mul hf hg n (g ^ k * x) y (by rw [← h]; ring)
    exact ih x z hz

include hf hg in
/-- III.3.10, algebraic form (Hartshorne, III.3.6): let `B` be a local ring with a regular sequence `f`, `g`, and let
`P`, `Q` be ideals with `P Q = 0`, such that `P + Q` contains powers of `f` and of `g`. Then `P = 0` or `Q = 0`. -/
theorem eq_bot_or_eq_bot_of_mul_eq_bot [IsLocalRing B] {P Q : Ideal B} (hPQ : P * Q = ⊥) {n k : ℕ} (hfn : f ^ n ∈ P ⊔ Q)
    (hgk : g ^ k ∈ P ⊔ Q) : P = ⊥ ∨ Q = ⊥ := by
  have hz : ∀ a ∈ P, ∀ b ∈ Q, a * b = 0 := fun a ha b hb ↦ by
    have h := Ideal.mul_mem_mul ha hb
    rwa [hPQ, Ideal.mem_bot] at h
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hfn
  have hinf : ∀ x ∈ P, x ∈ Q → x = 0 := fun x hxP hxQ ↦ by
    refine eq_zero_of_pow_mul_eq_zero hf n ?_
    rw [← hpq, add_mul, hz p hp x hxQ, mul_comm q x, hz x hxP q hq, add_zero]
  -- `p` is a multiple of `f ^ n`
  obtain ⟨b, hb, d, hd, hbd⟩ := Submodule.mem_sup.1 hgk
  obtain ⟨c, hc⟩ := exists_eq_pow_mul_of_pow hf hg n k p b (by
    have h₁ : d * p = 0 := by rw [mul_comm, hz p hp d hd]
    have h₂ : b * q = 0 := hz b hb q hq
    rw [← hbd, ← hpq]
    linear_combination h₁ - h₂)
  have h₁ : p * (1 - c) = q * c := by
    rw [← hpq] at hc
    linear_combination hc
  have h₂ : p * (1 - c) = 0 := hinf _ (P.mul_mem_right _ hp) (h₁ ▸ Q.mul_mem_right _ hq)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with hcu | hcu
  · right
    have hq0 : q = 0 := hcu.mul_left_eq_zero.1 (h₁ ▸ h₂)
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ eq_zero_of_pow_mul_eq_zero hf n ?_
    rw [← hpq, hq0, add_zero, hz p hp x hx]
  · left
    have hp0 : p = 0 := hcu.mul_left_eq_zero.1 h₂
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ eq_zero_of_pow_mul_eq_zero hf n ?_
    rw [← hpq, hp0, zero_add, mul_comm, hz x hx q hq]

end TwoPieces

section Intersection

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- III.3.10, second half, for a Cohen–Macaulay local ring `R`: suppose that `V(I₁)` and `V(I₂)` meet only in the closed
point, that neither contains `V(I₁) ∪ V(I₂)`, and that this union is `V(x₁, …, x_c)` with
`dim R/(x₁, …, x_c) + c = dim R`. Then `dim R/(x₁, …, x_c) < 2`. -/
theorem ringKrullDim_quotient_lt_two_of_isMaximalCohenMacaulay (hR : Module.IsMaximalCohenMacaulay R R)
    (xs : List R) (hxs : ∀ x ∈ xs, x ∈ maximalIdeal R)
    (hdim : ringKrullDim (R ⧸ Ideal.ofList xs) + xs.length = ringKrullDim R) (I₁ I₂ : Ideal R)
    (hrad : (Ideal.ofList xs).radical = (I₁ ⊓ I₂).radical) (hsup : maximalIdeal R ≤ (I₁ ⊔ I₂).radical)
    (h₁ : ¬ I₁ ≤ (Ideal.ofList xs).radical) (h₂ : ¬ I₂ ≤ (Ideal.ofList xs).radical) :
    ringKrullDim (R ⧸ Ideal.ofList xs) < 2 := by
  by_contra hlt
  rw [not_lt] at hlt
  let J := Ideal.ofList xs
  obtain ⟨hiff, hext⟩ :=
    Module.IsMaximalCohenMacaulay.isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim hR xs hxs
  have hreg := hiff.2 hdim
  obtain ⟨⟨ys, hys, hreg', hlen⟩, -⟩ := hext hreg
  -- two further elements
  have hlen' : 2 ≤ ys.length := by
    rw [← hdim, List.length_append, Nat.cast_add, add_comm] at hlen
    have h₃ : (2 : WithBot ℕ∞) + xs.length ≤ (ys.length : WithBot ℕ∞) + xs.length := by
      rw [hlen]
      gcongr
    have h₄ : ((2 + xs.length : ℕ) : WithBot ℕ∞) ≤ ((ys.length + xs.length : ℕ) : WithBot ℕ∞) := by
      push_cast
      exact h₃
    have h₅ : 2 + xs.length ≤ ys.length + xs.length := by exact_mod_cast h₄
    lia
  obtain ⟨f, g, zs, rfl⟩ : ∃ f g zs, ys = f :: g :: zs := by
    match ys, hlen' with
    | f :: g :: zs, _ => exact ⟨f, g, zs, rfl⟩
  have hw := (isWeaklyRegular_iff R _).1 hreg'.toIsWeaklyRegular
  have hJ : J • (⊤ : Submodule R R) = J := by rw [smul_eq_mul, Ideal.mul_top]
  -- `f` is regular modulo `J`
  have hf : ∀ x : R, f * x ∈ J → x ∈ J := by
    intro x hx
    have h₃ := hw xs.length (by simp)
    rw [List.take_left, List.getElem_append_right le_rfl] at h₃
    simp only [Nat.sub_self, List.getElem_cons_zero] at h₃
    have h₄ := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).1 h₃ x (by
      rw [smul_eq_mul, smul_eq_mul, Ideal.mul_top]
      exact hx)
    rwa [smul_eq_mul, Ideal.mul_top] at h₄
  -- `g` is regular modulo `J + (f)`
  have hg : ∀ x : R, g * x ∈ J ⊔ Ideal.span {f} → x ∈ J ⊔ Ideal.span {f} := by
    intro x hx
    have h₃ := hw (xs.length + 1) (by simp)
    have ht : (xs ++ f :: g :: zs).take (xs.length + 1) = xs ++ [f] := by
      rw [List.take_append]
      simp
    have hJf : Ideal.ofList (xs ++ [f]) = J ⊔ Ideal.span {f} := by
      rw [Ideal.ofList_append, Ideal.ofList_singleton]
    rw [ht, List.getElem_append_right (by simp)] at h₃
    have hi : xs.length + 1 - xs.length = 1 := by simp
    simp only [hi, List.getElem_cons_succ, List.getElem_cons_zero] at h₃
    have h₄ := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).1 h₃ x (by
      rw [smul_eq_mul, smul_eq_mul, Ideal.mul_top, hJf]
      exact hx)
    rwa [smul_eq_mul, Ideal.mul_top, hJf] at h₄
  -- the quotient ring
  let B := R ⧸ J
  let π : R →+* B := Ideal.Quotient.mk J
  have hJm : J ≤ maximalIdeal R := by
    refine Ideal.span_le.2 fun x hx ↦ ?_
    exact hxs x hx
  have hBnt : Nontrivial B := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal R).ne_top hJm)
  have hBl : IsLocalRing B := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have hf' : ∀ x : B, π f * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hf x (Ideal.Quotient.eq_zero_iff_mem.1 hx))
  have hg' : ∀ x y : B, π g * x = π f * y → ∃ z, x = π f * z := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hxy
    have h₃ : g * x ∈ J ⊔ Ideal.span {f} := by
      rw [← sub_add_cancel (g * x) (f * y)]
      exact add_mem (Ideal.mem_sup_left hxy)
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)))
    obtain ⟨j, hj, t, ht, hjt⟩ := Submodule.mem_sup.1 (hg x h₃)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    refine ⟨π z, ?_⟩
    rw [← map_mul, ← hjt, map_add, show π j = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add, mul_comm]
  -- powers of the two ideals with product zero
  obtain ⟨n, hn⟩ := (J.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _))
  have hI : (I₁ * I₂) ^ n ≤ J := by
    refine le_trans (Ideal.pow_right_mono ?_ n) hn
    rw [hrad]
    exact Ideal.mul_le_inf.trans Ideal.le_radical
  let P : Ideal B := (I₁ ^ n).map π
  let Q : Ideal B := (I₂ ^ n).map π
  have hPQ : P * Q = ⊥ := by
    rw [← Ideal.map_mul, ← mul_pow, eq_bot_iff]
    refine (Ideal.map_mono hI).trans ?_
    rw [Ideal.map_quotient_self]
  obtain ⟨k, hk⟩ := ((I₁ ⊔ I₂).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _))
  have hm : maximalIdeal R ^ (k * (n + n)) ≤ I₁ ^ n ⊔ I₂ ^ n := by
    rw [pow_mul]
    refine le_trans (Ideal.pow_right_mono ?_ (n + n)) Ideal.sup_pow_add_le_pow_sup_pow
    exact (Ideal.pow_right_mono hsup k).trans hk
  have hmem : ∀ a ∈ maximalIdeal R, π a ^ (k * (n + n)) ∈ P ⊔ Q := by
    intro a ha
    rw [← map_pow, ← Ideal.map_sup]
    exact Ideal.mem_map_of_mem π (hm (Ideal.pow_mem_pow ha _))
  have hne : ∀ I : Ideal R, ¬ I ≤ J.radical → (I ^ n).map π ≠ ⊥ := by
    intro I hI' h₃
    refine hI' fun x hx ↦ ⟨n, ?_⟩
    have h₄ : π (x ^ n) ∈ (I ^ n).map π := Ideal.mem_map_of_mem π (Ideal.pow_mem_pow hx n)
    rw [h₃, Ideal.mem_bot] at h₄
    exact Ideal.Quotient.eq_zero_iff_mem.1 h₄
  rcases eq_bot_or_eq_bot_of_mul_eq_bot hf' hg' hPQ (hmem f (hys f (by simp))) (hmem g (hys g (by simp)))
    with h₃ | h₃
  · exact hne I₁ h₁ h₃
  · exact hne I₂ h₂ h₃

/-- **III.3.10, second half**: let `R` be a regular local ring (the local ring at the origin of a regular scheme in
which `X` is embedded), and let `I₁`, `I₂` be ideals such that `V(I₁)` and `V(I₂)` meet only in the closed point, and
neither contains their union `X`. Let `x₁, …, x_c` be equations of the set `X` with `dim R/(x₁, …, x_c) + c = dim R`
("a complete intersection, as a set"). Then `dim R/(x₁, …, x_c) < 2`. So this is impossible for two complementary
linear subspaces of dimensions `p, q ≥ 2`, whose union has dimension `max(p, q)`. (SGA says this for linear
subspaces.) -/
theorem ringKrullDim_quotient_lt_two_of_radical_eq (R : Type u) [CommRing R] [IsRegularLocalRing R] (xs : List R)
    (hxs : ∀ x ∈ xs, x ∈ maximalIdeal R)
    (hdim : ringKrullDim (R ⧸ Ideal.ofList xs) + xs.length = ringKrullDim R) (I₁ I₂ : Ideal R)
    (hrad : (Ideal.ofList xs).radical = (I₁ ⊓ I₂).radical) (hsup : maximalIdeal R ≤ (I₁ ⊔ I₂).radical)
    (h₁ : ¬ I₁ ≤ (Ideal.ofList xs).radical) (h₂ : ¬ I₂ ≤ (Ideal.ofList xs).radical) :
    ringKrullDim (R ⧸ Ideal.ofList xs) < 2 :=
  ringKrullDim_quotient_lt_two_of_isMaximalCohenMacaulay
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).2 xs hxs hdim I₁ I₂
    hrad hsup h₁ h₂

end Intersection

end SGA.SGA2.ExposeIII
