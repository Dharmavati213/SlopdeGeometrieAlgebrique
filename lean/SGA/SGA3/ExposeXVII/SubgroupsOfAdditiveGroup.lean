/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.AdjoinRoot

/-!
# SGA 3, Exposé XVII, 1.5: the subgroups of the additive group over a field

Let `k` be a field. A closed subscheme of the additive group is defined by a polynomial `f`. It is a subgroup if, for every `k`-algebra `C`, the zeros of `f`
in `C` are a subgroup of `C` (`IsSubgroupPoly`). If `f` is not zero, we can assume that it is monic.

* `isSubgroupPoly_iff`: a monic polynomial defines a subgroup if and only if it is additive: `f(x + y) = f(x) + f(y)` in every `k`-algebra.
* `eq_X_of_charZero`: in characteristic zero, the only such polynomial is `T`. So the closed subgroups are `0` and the additive group.
* `exists_pow_of_coeff_ne_zero`: in characteristic `p`, only the powers `T ^ (p ^ n)` occur in `f`.

1.5 (iii) (the extension by `α_{p^n}`, on points and on algebras) is in
`AdditiveSubgroupExtensions`, 1.6 in `AdditiveSubgroupSplitting`.
-/

open Polynomial

universe u

namespace SGA.SGA3.ExposeXVII

variable {k : Type u} [Field k]

/-- A polynomial over a field defines a closed subgroup of the additive group, if its zeros in every `k`-algebra are a subgroup. -/
def IsSubgroupPoly (f : k[X]) : Prop :=
  ∀ (C : Type u) [CommRing C] [Algebra k C], aeval (0 : C) f = 0 ∧ (∀ x y : C, aeval x f = 0 → aeval y f = 0 → aeval (x + y) f = 0) ∧
    ∀ x : C, aeval x f = 0 → aeval (-x) f = 0

/-- A polynomial is additive if it gives additive maps of `k`-algebras. -/
def IsAdditivePoly (f : k[X]) : Prop := ∀ (C : Type u) [CommRing C] [Algebra k C] (x y : C), aeval (x + y) f = aeval x f + aeval y f

lemma IsAdditivePoly.aeval_zero {f : k[X]} (hf : IsAdditivePoly f) (C : Type u) [CommRing C] [Algebra k C] : aeval (0 : C) f = 0 := by
  have := hf C 0 0
  rwa [add_zero, left_eq_add] at this

/-- An additive polynomial defines a subgroup of the additive group. -/
theorem IsAdditivePoly.isSubgroupPoly {f : k[X]} (hf : IsAdditivePoly f) : IsSubgroupPoly f := fun C _ _ ↦
  ⟨hf.aeval_zero C, fun x y hx hy ↦ by rw [hf, hx, hy, add_zero], fun x hx ↦ by
    have := hf C x (-x)
    rw [add_neg_cancel, hf.aeval_zero, hx, zero_add] at this
    exact this.symm⟩

/-- The coefficients of `f(X + Y)` as a polynomial in `Y` are the divided derivatives of `f`. -/
lemma coeff_taylor_X (f : k[X]) (j : ℕ) : (taylor X (f.map (C : k →+* k[X]))).coeff j = hasseDeriv j f := by
  rw [taylor_coeff]
  ext n
  have e : hasseDeriv j (f.map (C : k →+* k[X])) = (hasseDeriv j f).map C := by
    ext m : 1
    rw [hasseDeriv_coeff, coeff_map, coeff_map, hasseDeriv_coeff, map_mul, map_natCast]
  rw [e, eval_map, eval₂_C_X]

/-- A polynomial whose divided derivatives are constant, with value zero at `0`, is additive. -/
lemma isAdditivePoly_of_choose {f : k[X]} (h0 : f.coeff 0 = 0) (h : ∀ n i, 0 < i → i < n → ((n.choose i : ℕ) : k) * f.coeff n = 0) : IsAdditivePoly f := by
  intro A _ _ x y
  rw [aeval_eq_sum_range, aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h0, zero_smul, zero_smul, zero_smul, add_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ', smul_add, smul_add, Finset.smul_sum]
    have hz : ∑ i ∈ Finset.range m, f.coeff (m + 1) • (x ^ (i + 1) * y ^ (m + 1 - (i + 1)) * ((m + 1).choose (i + 1) : A)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      rw [← smul_mul_assoc] 
      have e : (((m + 1).choose (i + 1) : ℕ) : A) = algebraMap k A (((m + 1).choose (i + 1) : ℕ) : k) := (map_natCast _ _).symm
      rw [e, mul_comm, ← Algebra.smul_def, smul_smul, h (m + 1) (i + 1) (Nat.succ_pos i) (by omega), zero_smul]
    rw [hz, zero_add]
    simp [add_comm]

/-- The mixed binomial coefficients, if the zeros of a monic polynomial are a subgroup. -/
lemma IsSubgroupPoly.choose_mul_coeff {f : k[X]} (hf : IsSubgroupPoly f) (hm : f.Monic) : f.coeff 0 = 0 ∧
    ∀ n i, 0 < i → i < n → ((n.choose i : ℕ) : k) * f.coeff n = 0 := by
  have h0 : f.coeff 0 = 0 := by
    have := (hf k).1
    rwa [coe_aeval_eq_eval, ← coeff_zero_eq_eval_zero] at this
  refine ⟨h0, ?_⟩
  -- the algebra `k[x, y] / (f(x), f(y))`
  let A : Type u := AdjoinRoot f
  let g : A[X] := f.map (algebraMap k A)
  have hg : g.Monic := hm.map _
  let D : Type u := AdjoinRoot g
  let x : D := algebraMap A D (AdjoinRoot.root f)
  let y : D := AdjoinRoot.root g
  have hx : aeval x f = 0 := by
    rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hy : aeval y f = 0 := by
    have h := AdjoinRoot.eval₂_root g
    rw [eval₂_map] at h
    exact h
  have hxy := (hf D).2.1 x y hx hy
  -- the polynomial `f(X + Y) - f(X) - f(Y)`
  let G : k[X][X] := taylor X (f.map (C : k →+* k[X])) - f.map C - C f
  have hG (j : ℕ) : G.coeff j = hasseDeriv j f - C (f.coeff j) - if j = 0 then f else 0 := by
    rw [coeff_sub, coeff_sub, coeff_taylor_X, coeff_map, coeff_C]
  -- its degrees are smaller than the degree of `f`
  have hd : 0 < f.natDegree := by
    refine Nat.pos_of_ne_zero fun h ↦ one_ne_zero (α := k) ?_
    have hlead : f.coeff f.natDegree = 1 := hm
    rw [← hlead, h, h0]
  have hdeg (j : ℕ) : (G.coeff j).degree < f.degree := by
    rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
    intro n hn
    rw [hG]
    by_cases hj : j = 0
    · rw [hj, ite_eq_left rfl, hasseDeriv_zero', h0, C_0, sub_zero, sub_self, coeff_zero]
    · rw [ite_eq_right hj, sub_zero, coeff_sub, hasseDeriv_coeff, coeff_C, ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  have hdegG (j : ℕ) (hj : f.natDegree ≤ j) : G.coeff j = 0 := by
    rw [hG, ite_eq_right (by omega), sub_zero]
    ext n
    rw [coeff_sub, hasseDeriv_coeff, coeff_C, coeff_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_add, Nat.choose_self, Nat.cast_one, one_mul, ite_eq_left rfl, sub_self]
    · rw [ite_eq_right hn.ne', coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  -- it is zero in the algebra
  have hGD : (G.map (AdjoinRoot.mk f : k[X] →+* A)).eval₂ (algebraMap A D) y = 0 := by
    let φ : k[X] →+* D := (algebraMap A D).comp (AdjoinRoot.mk f)
    have hφC : φ.comp C = algebraMap k D := rfl
    have hφX : φ X = x := rfl
    have hφf : φ f = 0 := by
      change algebraMap A D (AdjoinRoot.mk f f) = 0
      rw [AdjoinRoot.mk_self, map_zero]
    rw [eval₂_map]
    change eval₂ φ y (taylor X (f.map C) - f.map C - C f) = 0
    rw [eval₂_sub, eval₂_sub, taylor_apply, eval₂_comp, eval₂_map, eval₂_map, eval₂_add, eval₂_X, eval₂_C, eval₂_C, hφC, hφX, hφf, add_comm y x]
    change aeval (x + y) f - aeval y f - 0 = 0
    rw [hxy, hy, sub_zero, sub_zero]
  have hA : Nontrivial A := (AdjoinRoot.nontrivial_iff_of_monic hm).mpr (natDegree_pos_iff_degree_pos.mp hd)
  have hGA : G.map (AdjoinRoot.mk f : k[X] →+* A) = 0 := by
    by_contra hne
    refine hg.not_dvd_of_degree_lt hne ?_ (AdjoinRoot.mk_eq_zero.mp ?_)
    · rw [hm.degree_map, degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
      intro j hj
      rw [coeff_map, hdegG j hj, map_zero]
    · rw [← AdjoinRoot.aeval_eq]
      exact hGD
  have hG0 (j : ℕ) : G.coeff j = 0 := by
    have h := congrArg (fun q : A[X] ↦ q.coeff j) hGA
    rw [coeff_map, coeff_zero] at h
    exact Polynomial.eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.mp h) (hdeg j)
  intro n i hi hin
  have h := congrArg (fun q : k[X] ↦ q.coeff (n - i)) (hG0 i)
  rw [hG, ite_eq_right hi.ne', sub_zero, coeff_sub, hasseDeriv_coeff, coeff_C, ite_eq_right (by omega), sub_zero, coeff_zero,
    Nat.sub_add_cancel hin.le] at h
  exact h

/-- XVII.1.5: a monic polynomial defines a closed subgroup of the additive group if and only if it is additive. -/
theorem isSubgroupPoly_iff {f : k[X]} (hm : f.Monic) : IsSubgroupPoly f ↔ IsAdditivePoly f :=
  ⟨fun hf ↦ isAdditivePoly_of_choose (hf.choose_mul_coeff hm).1 (hf.choose_mul_coeff hm).2, fun hf ↦ hf.isSubgroupPoly⟩

/-- XVII.1.5 in characteristic zero: the only monic polynomial which defines a closed subgroup of the additive group is `T`. So the closed subgroups are `0`
and the additive group. -/
theorem eq_X_of_charZero [CharZero k] {f : k[X]} (hf : IsSubgroupPoly f) (hm : f.Monic) : f = X := by
  obtain ⟨h0, h⟩ := hf.choose_mul_coeff hm
  have hn : ∀ n, 1 < n → f.coeff n = 0 := fun n hn ↦ by
    have := h n 1 one_pos hn
    rw [Nat.choose_one_right] at this
    exact (mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hd : f.natDegree = 1 := by
    have hlead : f.coeff f.natDegree = 1 := hm
    rcases lt_trichotomy f.natDegree 1 with h' | h' | h'
    · rw [Nat.lt_one_iff.mp h', h0] at hlead
      exact absurd hlead zero_ne_one
    · exact h'
    · rw [hn _ h'] at hlead
      exact absurd hlead zero_ne_one
  ext n
  rcases Nat.lt_trichotomy n 1 with h' | rfl | h'
  · rw [Nat.lt_one_iff.mp h', h0, coeff_X_zero]
  · have hlead : f.coeff f.natDegree = 1 := hm
    rw [hd] at hlead
    rw [hlead, coeff_X_one]
  · rw [hn n h', coeff_X, ite_eq_right (by omega)]

/-- If `n` is not a power of the prime `p`, some binomial coefficient `(n choose i)` with `0 < i < n` is not divisible by `p`. -/
lemma exists_not_dvd_choose {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : 0 < n) (h : ∀ e, n ≠ p ^ e) : ∃ i, 0 < i ∧ i < n ∧ ¬ p ∣ n.choose i := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.ne_one
  have hm1 : m ≠ 1 := fun h1 ↦ h e (by rw [h1, mul_one])
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hq : 0 < p ^ e := pow_pos hp.out.pos e
  refine ⟨p ^ e, hq, by nlinarith [Nat.lt_of_le_of_ne hm0 (Ne.symm hm1)], ?_⟩
  -- compute in `𝔽_p[X]`
  have e₁ : ((1 + X : (ZMod p)[X]) ^ (p ^ e * m)).coeff (p ^ e) = ((p ^ e * m).choose (p ^ e) : ZMod p) := coeff_one_add_X_pow _ _ _
  have e₂ : (1 + X : (ZMod p)[X]) ^ (p ^ e * m) = expand (ZMod p) (p ^ e) ((1 + X) ^ m) := by
    rw [pow_mul, add_pow_char_pow, one_pow, map_pow, map_add, map_one, expand_X]
  have e₃ : (expand (ZMod p) (p ^ e) ((1 + X) ^ m)).coeff (p ^ e) = (m : ZMod p) := by
    have h₁ := coeff_expand_mul hq ((1 + X : (ZMod p)[X]) ^ m) 1
    rw [one_mul] at h₁
    rw [h₁, coeff_one_add_X_pow, Nat.choose_one_right]
  rw [e₂, e₃] at e₁
  intro hdvd
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, ZMod.natCast_eq_zero_iff] at e₁
  exact hm e₁

/-- XVII.1.5 (iii) in characteristic `p`: if a monic polynomial defines a closed subgroup of the additive group, only the powers `T ^ (p ^ n)` occur in it. -/
theorem exists_pow_of_coeff_ne_zero {p : ℕ} [Fact p.Prime] [CharP k p] {f : k[X]} (hf : IsSubgroupPoly f) (hm : f.Monic) {n : ℕ} (hn : f.coeff n ≠ 0) :
    ∃ e, n = p ^ e := by
  obtain ⟨h0, h⟩ := hf.choose_mul_coeff hm
  by_contra! hne
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h' ↦ hn (h' ▸ h0)
  obtain ⟨i, hi, hin, hdvd⟩ := exists_not_dvd_choose (p := p) hpos hne
  have := (mul_eq_zero.mp (h n i hi hin)).resolve_right hn
  exact hdvd ((CharP.cast_eq_zero_iff k p _).mp this)

end SGA.SGA3.ExposeXVII
