/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Matrix.CharP
import SGA.Foundations.LinearGroup.UnipotentFiltration

/-!
# Roots of unipotent elements, and complements of the unipotent part

Let `k` be a field, `H` a closed subgroup of `GL n k` which stabilizes a complete flag `x`, and `m` a number that is invertible in `k`.

* `Matrix.exists_root_of_mem_flagUnipotent`: a unipotent element of `H` has a root of order `m` in `H`, which is as far down in the filtration. In
  characteristic `p` the root is a power of the element. In characteristic zero it is a point of the polynomial curve `s ↦ g ^ s`.
* `Matrix.isDivisibleChain_flagUnipotent`: so the filtration of the unipotent part has abelian quotients on which `g ↦ g ^ m` is bijective.
-/

open MvPolynomial Matrix

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n]

namespace Matrix

variable {x : ℕ → n → k} {j : ℕ}

/-- In positive characteristic, some power of a unipotent matrix by a power of the characteristic is `1`. -/
lemma exists_pow_eq_one_of_mem_flagUnipotent {d : ℕ} (hd : flagOf x d = ⊤) {p : ℕ} (hp : p.Prime) [CharP k p] {g : GL n k} (hg : g ∈ flagUnipotent x 1) :
    ∃ e : ℕ, g ^ p ^ e = 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, Units.ext (Subsingleton.elim _ _)⟩
  have := Fact.mk hp
  refine ⟨d, Units.ext ?_⟩
  have h1 : (g : Matrix n n k) = 1 + ((g : Matrix n n k) - 1) := by rw [add_sub_cancel]
  rw [Units.val_pow_eq_pow_val, Units.val_one, h1, add_pow_char_pow_of_commute p d (Commute.one_left _), one_pow, add_eq_left]
  exact eq_zero_of_mem_flagShift hd (flagShift_anti (Nat.lt_pow_self hp.one_lt).le (pow_mem_flagShift hg.2 _))

/-- In characteristic zero: the entries of the matrix `g ^ s`, as polynomials in `s`. -/
noncomputable def unipotentCurve (g : Matrix n n k) (d : ℕ) : Matrix n n (Polynomial k) :=
  ∑ i ∈ Finset.range (d + 1), (Polynomial.C ((i.factorial : k)⁻¹) * descPochhammer k i) • ((g - 1) ^ i).map Polynomial.C

/-- The value of the curve `s ↦ g ^ s`. -/
noncomputable def unipotentPower (g : Matrix n n k) (d : ℕ) (s : k) : Matrix n n k :=
  ∑ i ∈ Finset.range (d + 1), ((i.factorial : k)⁻¹ * (descPochhammer k i).eval s) • (g - 1) ^ i

lemma map_unipotentCurve (g : Matrix n n k) (d : ℕ) (s : k) : (Polynomial.evalRingHom s).mapMatrix (unipotentCurve g d) = unipotentPower g d s := by
  rw [unipotentCurve, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext a b
  simp [RingHom.mapMatrix_apply]

lemma unipotentPower_natCast [CharZero k] {d : ℕ} (hd : flagOf x d = ⊤) {g : GL n k} (hg : g ∈ flagUnipotent x 1) (a : ℕ) :
    unipotentPower (g : Matrix n n k) d (a : k) = (g : Matrix n n k) ^ a := by
  have hz (i : ℕ) (hi : d ≤ i) : ((g : Matrix n n k) - 1) ^ i = 0 := eq_zero_of_mem_flagShift hd (flagShift_anti hi (pow_mem_flagShift hg.2 _))
  have hc (i : ℕ) : (i.factorial : k)⁻¹ * (descPochhammer k i).eval (a : k) = (a.choose i : k) := by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
  have h1 : (g : Matrix n n k) ^ a = ∑ i ∈ Finset.range (a + 1), (a.choose i : k) • ((g : Matrix n n k) - 1) ^ i := by
    conv_lhs => rw [show (g : Matrix n n k) = ((g : Matrix n n k) - 1) + 1 by rw [sub_add_cancel]]
    rw [(Commute.one_right _).add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
  rw [h1, unipotentPower]
  simp only [hc]
  -- add zeros to both sums
  trans ∑ i ∈ Finset.range (d + 1 + (a + 1)), (a.choose i : k) • ((g : Matrix n n k) - 1) ^ i
  · refine Finset.sum_subset (Finset.range_mono (Nat.le_add_right _ _)) fun i _ hi ↦ ?_
    rw [hz i (by rw [Finset.mem_range] at hi; lia), smul_zero]
  · refine (Finset.sum_subset (Finset.range_mono (Nat.le_add_left _ _)) fun i _ hi ↦ ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hi; lia), Nat.cast_zero, zero_smul]

lemma unipotentPower_pow [CharZero k] {d : ℕ} (hd : flagOf x d = ⊤) {g : GL n k} (hg : g ∈ flagUnipotent x 1) {m : ℕ} (hm : (m : k) ≠ 0) :
    unipotentPower (g : Matrix n n k) d (m : k)⁻¹ ^ m = g := by
  let W := unipotentCurve (g : Matrix n n k) d
  let W' : Matrix n n (Polynomial k) := (Polynomial.compRingHom (Polynomial.C (m : k) * Polynomial.X)).mapMatrix W
  have hW' (s : k) : (Polynomial.evalRingHom s).mapMatrix W' = unipotentPower (g : Matrix n n k) d (m * s) := by
    rw [← map_unipotentCurve]
    ext a b
    simp [W', W, RingHom.mapMatrix_apply, Polynomial.eval_comp]
  have hW : W ^ m = W' := by
    ext1 a b
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono ?_)
    rintro _ ⟨i, rfl⟩
    have h1 : (Polynomial.evalRingHom (i : k)).mapMatrix (W ^ m) = (Polynomial.evalRingHom (i : k)).mapMatrix W' := by
      rw [map_pow, map_unipotentCurve, unipotentPower_natCast hd hg, hW', ← Nat.cast_mul, unipotentPower_natCast hd hg, ← pow_mul, mul_comm]
    exact congrFun (congrFun h1 a) b
  have h2 := congrArg (Polynomial.evalRingHom (m : k)⁻¹).mapMatrix hW
  rw [map_pow, map_unipotentCurve, hW', mul_inv_cancel₀ hm] at h2
  rw [h2]
  have h3 := unipotentPower_natCast hd hg 1
  rwa [Nat.cast_one, pow_one] at h3

/-- A unipotent element `g` of a closed group `H` has a root of order `m` in `H`, for `m` invertible in the field. The root is as far down in the filtration
as `g`. -/
theorem exists_root_of_mem_flagUnipotent {H : Subgroup (GL n k)} (hH : H.IsZariskiClosed) (hHx : H ≤ flagStabilizer x) {d : ℕ} (hd : flagOf x d = ⊤)
    {m : ℕ} (hm : (m : k) ≠ 0) {g : GL n k} (hgH : g ∈ H) (hg : g ∈ flagUnipotent x 1) :
    ∃ y ∈ H, y ^ m = g ∧ ∀ j, g ∈ flagUnipotent x (j + 1) → y ∈ flagUnipotent x (j + 1) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp' | rfl
  · obtain ⟨e, he⟩ := exists_pow_eq_one_of_mem_flagUnipotent hd hp' hg
    have hcop : m.Coprime (orderOf g) := by
      refine Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one he) (Nat.Coprime.pow_right e ?_)
      refine ((Nat.Prime.coprime_iff_not_dvd hp').mpr fun h ↦ hm ?_).symm
      exact (CharP.cast_eq_zero_iff k p m).mpr h
    obtain ⟨q, hq⟩ := exists_pow_eq_self_of_coprime hcop
    exact ⟨g ^ q, pow_mem hgH q, by rw [← pow_mul, mul_comm, pow_mul, hq], fun j hj ↦ pow_mem hj q⟩
  · have hk : CharZero k := CharP.charP_to_charZero k
    have hclosed := MvPolynomial.IsZariskiClosed.mem_of_infinite_curve hH (fun p ↦ unipotentCurve (g : Matrix n n k) d p.1 p.2)
      (Set.infinite_range_of_injective (Nat.cast_injective (R := k))) (by
        rintro _ ⟨i, rfl⟩
        refine ⟨g ^ i, pow_mem hgH i, fun a b ↦ ?_⟩
        rw [Units.val_pow_eq_pow_val, ← unipotentPower_natCast hd hg, ← map_unipotentCurve]
        rfl) (m : k)⁻¹
    obtain ⟨y, hy, hyc⟩ := hclosed
    have hy' : (y : Matrix n n k) = unipotentPower (g : Matrix n n k) d (m : k)⁻¹ := by
      rw [← map_unipotentCurve]
      exact Matrix.ext hyc
    refine ⟨y, hy, Units.ext ?_, fun j hj ↦ ⟨hHx hy, ?_⟩⟩
    · rw [Units.val_pow_eq_pow_val, hy', unipotentPower_pow hd hg hm]
    · rw [hy', unipotentPower, Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, descPochhammer_zero, Polynomial.eval_one, mul_one,
        one_smul, pow_zero, add_sub_cancel_right]
      refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ ?_
      rw [pow_succ]
      exact flagShift_anti (Nat.le_add_left _ _) (mul_mem_flagShift (pow_mem_flagShift hg.2 i) hj.2)

/-- The filtration of the unipotent part of a triangular group, in a group `E` that maps to the stabilizer of the flag. -/
theorem isDivisibleChain_flagUnipotent {E : Type*} [Group E] (ι : E →* GL n k) (hι : ∀ e, ι e ∈ flagStabilizer x) {m : ℕ} (hm : (m : k) ≠ 0)
    (hroot : ∀ e, ι e ∈ flagUnipotent x 1 → ∃ y, y ^ m = e ∧ ∀ j, ι e ∈ flagUnipotent x (j + 1) → ι y ∈ flagUnipotent x (j + 1)) :
    Subgroup.IsDivisibleChain (fun j ↦ (flagUnipotent x (j + 1)).comap ι) m where
  normal j := ⟨fun g hg h ↦ by
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact conj_mem_flagUnipotent hg (hι h)⟩
  le j := Subgroup.comap_mono (flagUnipotent_anti (Nat.le_succ _))
  comm j g hg h hh := by
    rw [Subgroup.mem_comap, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact commutator_mem_flagUnipotent hg hh
  inj j g hg hgm := by
    rw [Subgroup.mem_comap, map_pow] at hgm
    exact mem_flagUnipotent_of_pow hg hm hgm
  surj j g hg := by
    obtain ⟨y, hy, hyj⟩ := hroot g (flagUnipotent_anti (Nat.le_add_left _ _) hg)
    refine ⟨y, hyj j hg, ?_⟩
    rw [hy, mul_inv_cancel]
    exact one_mem _

end Matrix
