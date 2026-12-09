/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.RankTwoSequences

/-!
# SGA 3, Exposé XXI, 4.2 and 4.3 for every element of `W_{α,β}`

Let `α = P.root i`, `β = P.root j` with `(p, q) = ((β, α^*), (α, β^*))` one of the four rank-2 types,
and `n = 2, 3, 4, 6`.

* `(s_β s_α)^n = 1` on all of `M'` (`coreflection_pow_eq_one_A₁A₁` … `_G₂`): on `x + a α^* + b β^*`
  the reflections act by affine maps of `(a, b)` whose coefficients are `(α, x)`, `(β, x)`, and `n`
  steps bring `(0, 0)` back to `(0, 0)`.
* In any group, if `a`, `b` are involutions with `(b a)^n = 1`, the subgroup they generate is
  `{w_0, …, w_{2n-1}}` with `w_{k+1} = a w_k` (`k` even), `b w_k` (`k` odd)
  (`exists_altProd_of_mem_closure`); and `w_1 = a`, `w_{2n-1} = b`.
* The `w_0, …, w_{2n-1}` are distinct (`injOn_altProd_A₁A₁` … `_G₂`): `w_k(x) - x` has the
  coefficients `wc p q (α, x) (β, x) k` on `α^*`, `β^*` (`seqW_eq_wc`), which are unique as
  `(α, β^*)(β, α^*) ≠ 4`, and the values at `x = α^*, β^*` are distinct (`decide`).
* So the `w_k` of 4.2 are all the elements of `W_{α,β} = ⟨s_α, s_β⟩ ⊆ GL(M')`, and 4.3 holds for
  every `w ∈ W_{α,β}`, with `w ≠ 1, s_β` (resp. `w ≠ 1, s_α`) for the strict inequality
  (`sub_of_mem_closure_A₁A₁` … `_G₂`).
-/

namespace SGA.SGA3.ExposeXXI

section Group

variable {G : Type*} [Group G] (a b : G)

/-- `w_0 = 1`, `w_{k+1} = a w_k` (`k` even) or `b w_k` (`k` odd). -/
def altProd : ℕ → G
  | 0 => 1
  | k + 1 => (if k % 2 = 0 then a else b) * altProd k

/-- `w_{2p} = (b a)^p`. -/
lemma altProd_even (p : ℕ) : altProd a b (2 * p) = (b * a) ^ p := by
  induction p with
  | zero => simp [altProd]
  | succ p ih =>
    have h1 : (2 * p + 1) % 2 ≠ 0 := by omega
    have h0 : (2 * p) % 2 = 0 := by omega
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, altProd, altProd]
    simp only [h1, h0, ↓reduceIte, ih, pow_succ', mul_assoc]

/-- `w_{2p+1} = a (b a)^p`. -/
lemma altProd_odd (p : ℕ) : altProd a b (2 * p + 1) = a * (b * a) ^ p := by
  have h0 : (2 * p) % 2 = 0 := by omega
  rw [altProd]; simp only [h0, ↓reduceIte, altProd_even]

/-- In a group, if `a` and `b` are involutions and `(b a)^n = 1`, every element of the subgroup they
generate is one of `w_0, …, w_{2n-1}`. -/
theorem exists_altProd_of_mem_closure (ha : a * a = 1) (hb : b * b = 1) {n : ℕ} (hn : 1 ≤ n)
    (hab : (b * a) ^ n = 1) (g : G) (hg : g ∈ Subgroup.closure {a, b}) :
    ∃ k < 2 * n, g = altProd a b k := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have step : ∀ x ∈ ({a, b} : Set G), ∀ k < 2 * n, ∃ k' < 2 * n, x * altProd a b k = altProd a b k' := by
    rintro x hx k hk
    rcases Nat.even_or_odd' k with ⟨p, rfl | rfl⟩ <;> rcases hx with rfl | rfl
    · exact ⟨2 * p + 1, by omega, (altProd_odd x b p).symm ▸ by rw [altProd_even]⟩
    · rcases Nat.eq_zero_or_pos p with rfl | hp
      · refine ⟨2 * (n - 1) + 1, by omega, ?_⟩
        rw [altProd_odd, altProd_even, pow_zero, mul_one]
        have : (x * a) ^ (n - 1) = a * x := by
          have h := hab
          rw [show n = (n - 1) + 1 by omega, pow_succ] at h
          calc (x * a) ^ (n - 1) = (x * a)⁻¹ := eq_inv_of_mul_eq_one_left h
            _ = a⁻¹ * x⁻¹ := mul_inv_rev _ _
            _ = a * x := by rw [ha', hb']
        rw [this, ← mul_assoc, ha, one_mul]
      · refine ⟨2 * (p - 1) + 1, by omega, ?_⟩
        rw [altProd_even, altProd_odd, show p = (p - 1) + 1 by omega, pow_succ', ← mul_assoc,
          ← mul_assoc, hb, one_mul, Nat.add_sub_cancel]
    · exact ⟨2 * p, by omega, by rw [altProd_odd, altProd_even, ← mul_assoc, ha, one_mul]⟩
    · rcases lt_or_eq_of_le (show p + 1 ≤ n by omega) with hp | hp
      · exact ⟨2 * (p + 1), by omega, by rw [altProd_odd, altProd_even, pow_succ', mul_assoc]⟩
      · refine ⟨0, by omega, ?_⟩
        rw [altProd_odd, ← mul_assoc, ← pow_succ', hp, hab]; rfl
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0, by omega, rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨k, hk, rfl⟩ := ih
    exact step x hx k hk
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨k, hk, rfl⟩ := ih
    have : x⁻¹ = x := by rcases hx with rfl | rfl <;> assumption
    rw [this]
    exact step x hx k hk

/-- `w_{2n-1} = b` when `a² = 1` and `(b a)^n = 1`. -/
lemma altProd_two_mul_sub_one (ha : a * a = 1) (hb : b * b = 1) {n : ℕ} (hn : 1 ≤ n)
    (hab : (b * a) ^ n = 1) : altProd a b (2 * n - 1) = b := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, altProd_odd]
  have h := hab
  rw [show n = (n - 1) + 1 by omega, pow_succ] at h
  have : (b * a) ^ (n - 1) = a * b :=
    calc (b * a) ^ (n - 1) = (b * a)⁻¹ := eq_inv_of_mul_eq_one_left h
      _ = a⁻¹ * b⁻¹ := mul_inv_rev _ _
      _ = a * b := by rw [ha', hb']
  rw [this, ← mul_assoc, ha, one_mul]

end Group

namespace RankTwo

/-- `s_β s_α` on `x + a α^* + b β^*`, as an affine map of `(a, b)`; `X = (α, x)`, `Y = (β, x)`. -/
def coStep (p q X Y : ℤ) (s : ℤ × ℤ) : ℤ × ℤ :=
  (-s.1 - X - q * s.2, -s.2 - Y - p * (-s.1 - X - q * s.2))

lemma coStep_iterate_A₁A₁ (X Y : ℤ) : (coStep 0 0 X Y)^[2] (0, 0) = (0, 0) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, coStep]
  ext <;> ring

lemma coStep_iterate_A₂ (X Y : ℤ) : (coStep (-1) (-1) X Y)^[3] (0, 0) = (0, 0) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, coStep]
  ext <;> ring

lemma coStep_iterate_B₂ (X Y : ℤ) : (coStep (-2) (-1) X Y)^[4] (0, 0) = (0, 0) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, coStep]
  ext <;> ring

lemma coStep_iterate_G₂ (X Y : ℤ) : (coStep (-3) (-1) X Y)^[6] (0, 0) = (0, 0) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, coStep]
  ext <;> ring

end RankTwo

open RankTwo

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (P : RootDatum ι M M') (i j : ι)

lemma coreflection_coreflection_comb (p q : ℤ) (hp : P.pairing j i = p) (hq : P.pairing i j = q)
    (x : M') (s : ℤ × ℤ) :
    P.coreflection j (P.coreflection i (x + s.1 • P.coroot i + s.2 • P.coroot j)) =
      x + (coStep p q (P.toLinearMap (P.root i) x) (P.toLinearMap (P.root j) x) s).1 • P.coroot i +
        (coStep p q (P.toLinearMap (P.root i) x) (P.toLinearMap (P.root j) x) s).2 • P.coroot j := by
  rw [RootPairing.coreflection_apply, root'_apply_eq, RootPairing.coreflection_apply, root'_apply_eq]
  simp only [map_add, map_sub, map_zsmul, RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same,
    hp, hq, coStep, smul_eq_mul]
  module


lemma coreflection_comp_iterate (p q : ℤ) (hp : P.pairing j i = p) (hq : P.pairing i j = q)
    (x : M') (m : ℕ) :
    (⇑(P.coreflection j) ∘ ⇑(P.coreflection i))^[m] x =
      x + ((coStep p q (P.toLinearMap (P.root i) x) (P.toLinearMap (P.root j) x))^[m] (0, 0)).1 •
          P.coroot i +
        ((coStep p q (P.toLinearMap (P.root i) x) (P.toLinearMap (P.root j) x))^[m] (0, 0)).2 •
          P.coroot j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Function.comp_apply,
      coreflection_coreflection_comb P i j p q hp hq]

/-- `(s_β s_α)^n = 1` on `M'`, if `n` steps of `coStep` bring `(0, 0)` back to `(0, 0)`. -/
lemma coreflection_mul_pow_eq_one (p q : ℤ) (hp : P.pairing j i = p) (hq : P.pairing i j = q)
    (n : ℕ) (h : ∀ X Y, (coStep p q X Y)^[n] (0, 0) = (0, 0)) :
    (P.coreflection j * P.coreflection i) ^ n = 1 := by
  ext x
  rw [LinearEquiv.pow_apply, show ⇑(P.coreflection j * P.coreflection i) =
    ⇑(P.coreflection j) ∘ ⇑(P.coreflection i) from rfl, coreflection_comp_iterate P i j p q hp hq,
    h]
  simp

/-- The `w_k` of 4.2 are the alternating products of `s_α`, `s_β` in `GL(M')`. -/
lemma coe_altProd_coreflection (k : ℕ) :
    ⇑(altProd (P.coreflection i) (P.coreflection j) k) = seqW P i j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [altProd, seqW.eq_2]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      rw [← ih]
      rfl
    · simp only [hk, ↓reduceIte]
      rw [← ih]
      rfl

/-- XXI.4.3 for every `w ∈ W_{α,β} = ⟨s_α, s_β⟩ ⊆ GL(M')`, from the data of one type. -/
theorem sub_of_mem_closure_of_type (p q : ℤ) (n : ℕ) (hn : 1 ≤ n) (hp : P.pairing j i = p)
    (hq : P.pairing i j = q) (hw : ∀ x, (RankTwo.w p q)^[n] x = x) (h0 : uc p q (2 * n) = 0)
    (hcoef : ∀ r < 2 * n, 0 ≤ (uc p q r).1 ∧ 0 ≤ (uc p q r).2 ∧
      (r ≠ 0 → r ≠ 2 * n - 1 → 0 < (uc p q r).1) ∧ (r ≠ 0 → r ≠ 1 → 0 < (uc p q r).2))
    (hco : ∀ X Y, (coStep p q X Y)^[n] (0, 0) = (0, 0))
    (x : M') (hα : 0 ≤ P.toLinearMap (P.root i) x) (hβ : 0 ≤ P.toLinearMap (P.root j) x)
    (g : M' ≃ₗ[ℤ] M') (hg : g ∈ Subgroup.closure {P.coreflection i, P.coreflection j}) :
    ∃ a b : ℤ, x - g x = a • P.coroot i + b • P.coroot j ∧ 0 ≤ a + b ∧
      (0 < P.toLinearMap (P.root i) x → g ≠ 1 → g ≠ P.coreflection j → 0 < a + b) ∧
      (0 < P.toLinearMap (P.root j) x → g ≠ 1 → g ≠ P.coreflection i → 0 < a + b) := by
  have ha : P.coreflection i * P.coreflection i = 1 := by rw [← sq, RootPairing.coreflection_sq]
  have hb : P.coreflection j * P.coreflection j = 1 := by rw [← sq, RootPairing.coreflection_sq]
  have hab := coreflection_mul_pow_eq_one P i j p q hp hq n hco
  obtain ⟨k, hk, rfl⟩ := exists_altProd_of_mem_closure _ _ ha hb hn hab g hg
  obtain ⟨a, b, h1, h2, h3, h4⟩ := sub_seqW_of_type P i j p q n hn hp hq hw h0 hcoef x hα hβ k
  rw [Nat.mod_eq_of_lt hk] at h3 h4
  refine ⟨a, b, by rw [coe_altProd_coreflection]; exact h1, h2, fun hx hg1 hg2 ↦ h3 hx ?_ ?_,
    fun hx hg1 hg2 ↦ h4 hx ?_ ?_⟩
  · rintro rfl; exact hg1 rfl
  · rintro rfl; exact hg2 (altProd_two_mul_sub_one _ _ ha hb hn hab)
  · rintro rfl; exact hg1 rfl
  · rintro rfl
    exact hg2 (by rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, altProd_odd, pow_zero, mul_one])

/-- **XXI.4.3, type `A₁ × A₁`**, for every `w ∈ W_{α,β}`. -/
theorem sub_of_mem_closure_A₁A₁ (hq : P.pairing i j = 0) (hp : P.pairing j i = 0) (x : M')
    (hα : 0 ≤ P.toLinearMap (P.root i) x) (hβ : 0 ≤ P.toLinearMap (P.root j) x)
    (g : M' ≃ₗ[ℤ] M') (hg : g ∈ Subgroup.closure {P.coreflection i, P.coreflection j}) :
    ∃ a b : ℤ, x - g x = a • P.coroot i + b • P.coroot j ∧ 0 ≤ a + b ∧
      (0 < P.toLinearMap (P.root i) x → g ≠ 1 → g ≠ P.coreflection j → 0 < a + b) ∧
      (0 < P.toLinearMap (P.root j) x → g ≠ 1 → g ≠ P.coreflection i → 0 < a + b) :=
  sub_of_mem_closure_of_type P i j 0 0 2 (by norm_num) hp hq w_iterate_A₁A₁ (by decide) (by decide)
    coStep_iterate_A₁A₁ x hα hβ g hg

/-- **XXI.4.3, type `A₂`**, for every `w ∈ W_{α,β}`. -/
theorem sub_of_mem_closure_A₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -1) (x : M')
    (hα : 0 ≤ P.toLinearMap (P.root i) x) (hβ : 0 ≤ P.toLinearMap (P.root j) x)
    (g : M' ≃ₗ[ℤ] M') (hg : g ∈ Subgroup.closure {P.coreflection i, P.coreflection j}) :
    ∃ a b : ℤ, x - g x = a • P.coroot i + b • P.coroot j ∧ 0 ≤ a + b ∧
      (0 < P.toLinearMap (P.root i) x → g ≠ 1 → g ≠ P.coreflection j → 0 < a + b) ∧
      (0 < P.toLinearMap (P.root j) x → g ≠ 1 → g ≠ P.coreflection i → 0 < a + b) :=
  sub_of_mem_closure_of_type P i j (-1) (-1) 3 (by norm_num) hp hq w_iterate_A₂ (by decide)
    (by decide) coStep_iterate_A₂ x hα hβ g hg

/-- **XXI.4.3, type `B₂`**, for every `w ∈ W_{α,β}`. -/
theorem sub_of_mem_closure_B₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -2) (x : M')
    (hα : 0 ≤ P.toLinearMap (P.root i) x) (hβ : 0 ≤ P.toLinearMap (P.root j) x)
    (g : M' ≃ₗ[ℤ] M') (hg : g ∈ Subgroup.closure {P.coreflection i, P.coreflection j}) :
    ∃ a b : ℤ, x - g x = a • P.coroot i + b • P.coroot j ∧ 0 ≤ a + b ∧
      (0 < P.toLinearMap (P.root i) x → g ≠ 1 → g ≠ P.coreflection j → 0 < a + b) ∧
      (0 < P.toLinearMap (P.root j) x → g ≠ 1 → g ≠ P.coreflection i → 0 < a + b) :=
  sub_of_mem_closure_of_type P i j (-2) (-1) 4 (by norm_num) hp hq w_iterate_B₂ (by decide)
    (by decide) coStep_iterate_B₂ x hα hβ g hg

/-- **XXI.4.3, type `G₂`**, for every `w ∈ W_{α,β}`. -/
theorem sub_of_mem_closure_G₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -3) (x : M')
    (hα : 0 ≤ P.toLinearMap (P.root i) x) (hβ : 0 ≤ P.toLinearMap (P.root j) x)
    (g : M' ≃ₗ[ℤ] M') (hg : g ∈ Subgroup.closure {P.coreflection i, P.coreflection j}) :
    ∃ a b : ℤ, x - g x = a • P.coroot i + b • P.coroot j ∧ 0 ≤ a + b ∧
      (0 < P.toLinearMap (P.root i) x → g ≠ 1 → g ≠ P.coreflection j → 0 < a + b) ∧
      (0 < P.toLinearMap (P.root j) x → g ≠ 1 → g ≠ P.coreflection i → 0 < a + b) :=
  sub_of_mem_closure_of_type P i j (-3) (-1) 6 (by norm_num) hp hq w_iterate_G₂ (by decide)
    (by decide) coStep_iterate_G₂ x hα hβ g hg

namespace RankTwo

/-- The coefficients of `w_k(x) - x` on `α^*`, `β^*`, with `X = (α, x)`, `Y = (β, x)`,
`p = (β, α^*)`, `q = (α, β^*)`: `s_α` and `s_β` alternate, starting with `s_α`. -/
def wc (p q X Y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 => if k % 2 = 0 then (-(wc p q X Y k).1 - X - q * (wc p q X Y k).2, (wc p q X Y k).2)
      else ((wc p q X Y k).1, -(wc p q X Y k).2 - Y - p * (wc p q X Y k).1)

/-- The four values `w_k(α^*)`, `w_k(β^*)` that separate the `w_k`. -/
def wcPair (p q : ℤ) (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) := (wc p q 2 p k, wc p q q 2 k)

end RankTwo

/-- `w_k(x) = x + a α^* + b β^*` with `(a, b) = wc p q (α, x) (β, x) k`. -/
lemma seqW_eq_wc (p q : ℤ) (hp : P.pairing j i = p) (hq : P.pairing i j = q) (x : M') (k : ℕ) :
    seqW P i j k x = x + (wc p q (P.toLinearMap (P.root i) x) (P.toLinearMap (P.root j) x) k).1 •
      P.coroot i + (wc p q (P.toLinearMap (P.root i) x) (P.toLinearMap (P.root j) x) k).2 •
      P.coroot j := by
  induction k with
  | zero => simp [seqW, wc]
  | succ k ih =>
    by_cases hk : k % 2 = 0
    · simp only [seqW, wc, hk, ↓reduceIte, Function.comp_apply, ih]
      rw [RootPairing.coreflection_apply, root'_apply_eq]
      simp only [map_add, map_zsmul, RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same,
        hq, smul_eq_mul]
      module
    · simp only [seqW, wc, hk, ↓reduceIte, Function.comp_apply, ih]
      rw [RootPairing.coreflection_apply, root'_apply_eq]
      simp only [map_add, map_zsmul, RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same,
        hp, smul_eq_mul]
      module


/-- If `(α, β^*) (β, α^*) ≠ 4`, the coefficients on `α^*`, `β^*` are unique. -/
lemma coroot_coeffs_eq (p q : ℤ) (hp : P.pairing j i = p) (hq : P.pairing i j = q) (hpq : p * q ≠ 4)
    {a b c d : ℤ} (h : a • P.coroot i + b • P.coroot j = c • P.coroot i + d • P.coroot j) :
    a = c ∧ b = d := by
  have h1 := congrArg (P.toLinearMap (P.root i)) h
  have h2 := congrArg (P.toLinearMap (P.root j)) h
  simp only [map_add, map_zsmul, RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same, hp,
    hq, smul_eq_mul] at h1 h2
  have h3 : (4 - p * q) * (a - c) = 0 := by linear_combination 2 * h1 - q * h2
  have h4 : a - c = 0 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hpq))
  refine ⟨by linarith, ?_⟩
  have h5 : 2 * (b - d) = 0 := by linear_combination h2 - p * h4
  linarith

/-- **XXI.4.2**: `w_0, …, w_{2n-1}` are distinct, if the values `w_k(α^*)`, `w_k(β^*)` are. -/
theorem injOn_altProd_of_type (p q : ℤ) (n : ℕ) (hp : P.pairing j i = p) (hq : P.pairing i j = q)
    (hpq : p * q ≠ 4) (hsep : ∀ k < 2 * n, ∀ l < 2 * n, wcPair p q k = wcPair p q l → k = l) :
    Set.InjOn (altProd (P.coreflection i) (P.coreflection j)) (Set.Iio (2 * n)) := by
  intro k hk l hl hkl
  have e (m : ℕ) (x : M') : altProd (P.coreflection i) (P.coreflection j) m x = seqW P i j m x :=
    congrFun (coe_altProd_coreflection P i j m) x
  have h1 := congrArg (fun g : M' ≃ₗ[ℤ] M' ↦ g (P.coroot i)) hkl
  have h2 := congrArg (fun g : M' ≃ₗ[ℤ] M' ↦ g (P.coroot j)) hkl
  simp only [e, seqW_eq_wc P i j p q hp hq, RootPairing.root_coroot_eq_pairing,
    RootPairing.pairing_same, hp, hq, add_assoc, add_right_inj] at h1 h2
  obtain ⟨a1, a2⟩ := coroot_coeffs_eq P i j p q hp hq hpq h1
  obtain ⟨b1, b2⟩ := coroot_coeffs_eq P i j p q hp hq hpq h2
  exact hsep k hk l hl (by simp only [wcPair, Prod.ext_iff]; exact ⟨⟨a1, a2⟩, b1, b2⟩)

/-- **XXI.4.2, type `A₁ × A₁`**: `w_0, …, w_3` are distinct. -/
theorem injOn_altProd_A₁A₁ (hq : P.pairing i j = 0) (hp : P.pairing j i = 0) :
    Set.InjOn (altProd (P.coreflection i) (P.coreflection j)) (Set.Iio (2 * 2)) :=
  injOn_altProd_of_type P i j 0 0 2 hp hq (by norm_num) (by decide)

/-- **XXI.4.2, type `B₂`**: `w_0, …, w_7` are distinct. -/
theorem injOn_altProd_B₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -2) :
    Set.InjOn (altProd (P.coreflection i) (P.coreflection j)) (Set.Iio (2 * 4)) :=
  injOn_altProd_of_type P i j (-2) (-1) 4 hp hq (by norm_num) (by decide)

/-- **XXI.4.2, type `A₂`**: `w_0, …, w_5` are distinct. -/
theorem injOn_altProd_A₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -1) :
    Set.InjOn (altProd (P.coreflection i) (P.coreflection j)) (Set.Iio (2 * 3)) :=
  injOn_altProd_of_type P i j (-1) (-1) 3 hp hq (by norm_num) (by decide)

/-- **XXI.4.2, type `G₂`**: `w_0, …, w_11` are distinct. -/
theorem injOn_altProd_G₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -3) :
    Set.InjOn (altProd (P.coreflection i) (P.coreflection j)) (Set.Iio (2 * 6)) :=
  injOn_altProd_of_type P i j (-3) (-1) 6 hp hq (by norm_num) (by decide)

end SGA.SGA3.ExposeXXI
