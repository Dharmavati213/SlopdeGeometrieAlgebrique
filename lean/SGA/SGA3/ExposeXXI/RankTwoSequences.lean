/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.RankTwoHalfSums

/-!
# SGA 3, Exposé XXI, 4.1, 4.2: the sequence `u_k` in rank 2

Let `α = P.root i`, `β = P.root j`, with `p = (β, α^*)` and `q = (α, β^*)`, and let `n` be the order
of `s_α s_β`. Put `u_0 = 0`, `u_{2m+1} = u_{2m} + (s_α s_β)^m(α)`, `u_{2m+2} = u_{2m+1} + (s_α s_β)^m s_α(β)`
(`seqU`). Then (4.1):

* (i) `u_{k+2n} = u_k`;
* (ii) `u_0 = 0`, `u_1 = α`, `u_{2n-1} = β`, `u_{2n} = 0`;
* (iii) for `1 < k < 2n - 1`, `u_k = a α + b β` with `a, b > 0`.

The reflections act on `a α + b β` by integer formulas in `(a, b)` (`reflection_root_combination_left`,
`…_right`), so `u_k` has coordinates `RankTwo.uc p q k` (`seqU_eq`), computed by the kernel. SGA's four
lists of values are `RankTwo.uc_A₁A₁`, `uc_A₂`, `uc_B₂`, `uc_G₂` (with SGA's convention `ℓ(α) ≤ ℓ(β)`:
`(p, q) = (0, 0), (-1, -1), (-2, -1), (-3, -1)` and `n = 2, 3, 4, 6`), and 4.1 itself is
`seqU_A₁A₁`, `seqU_A₂`, `seqU_B₂`, `seqU_G₂`. That `n` is the order of `s_α s_β` is not used: only
`(s_α s_β)^n = 1` on the span of `α, β` (`RankTwo.w_iterate_*`).

4.2 (`exists_sub_seqW`): with `w_{2p} = (s_β s_α)^p`, `w_{2p+1} = s_α (s_β s_α)^p` acting on `M'`,
`x - w_k(x) = n_k α^* + m_k β^*` with `n_k + m_k = (x, u_k)`, for any root datum and any `i, j`. That
`w_0, …, w_{2n-1}` are the distinct elements of `W` is not formalized.

4.3 (`sub_seqW_of_type`, `sub_seqW_A₁A₁` … `sub_seqW_G₂`), stated for the elements `w_k`: if
`(α, x), (β, x) ≥ 0`, then `a + b ≥ 0` in `x - w_k(x) = a α^* + b β^*`, and `a + b > 0` if `(α, x) > 0`
and `k ≢ 0, 2n - 1` (resp. `(β, x) > 0` and `k ≢ 0, 1`) modulo `2n`. In SGA's terms these `k` are
`w_k ∉ {1, s_β}` (resp. `w_k ∉ {1, s_α}`): `w_0 = 1`, `w_1 = s_α`, and `w_{2n-1} = s_β` because
`(s_β s_α)^n = 1`; this last identification is not proved here.
-/

namespace SGA.SGA3.ExposeXXI

namespace RankTwo

/-- `s_α` on the coordinates `(a, b)` of `a α + b β`, with `p = (β, α^*)`. -/
def sα (p : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (-x.1 - p * x.2, x.2)

/-- `s_β` on the coordinates `(a, b)` of `a α + b β`, with `q = (α, β^*)`. -/
def sβ (q : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (x.1, -x.2 - q * x.1)

/-- `s_α s_β` on coordinates. -/
def w (p q : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := sα p (sβ q x)

/-- The coordinates of `u_k`. -/
def uc (p q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 => if k % 2 = 0 then uc p q k + (w p q)^[k / 2] (1, 0)
      else uc p q k + (w p q)^[k / 2] (sα p (0, 1))

/-- XXI.4.1, type `A₁ × A₁`: `0, α, β + α, β, 0`. -/
theorem uc_A₁A₁ : (List.range 5).map (uc 0 0) = [(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)] := by
  decide

/-- XXI.4.1, type `A₂`: `0, α, β + 2α, 2β + 2α, 2β + α, β, 0`. -/
theorem uc_A₂ : (List.range 7).map (uc (-1) (-1)) =
    [(0, 0), (1, 0), (2, 1), (2, 2), (1, 2), (0, 1), (0, 0)] := by
  decide

/-- XXI.4.1, type `B₂`: `0, α, β + 3α, 2β + 4α, 3β + 4α, 3β + 3α, 2β + α, β, 0`. -/
theorem uc_B₂ : (List.range 9).map (uc (-2) (-1)) =
    [(0, 0), (1, 0), (3, 1), (4, 2), (4, 3), (3, 3), (1, 2), (0, 1), (0, 0)] := by
  decide

/-- XXI.4.1, type `G₂`: `0, α, β + 4α, 2β + 6α, 4β + 9α, 5β + 10α, 6β + 10α, 6β + 9α, 5β + 6α, 4β + 4α,
2β + α, β, 0`. -/
theorem uc_G₂ : (List.range 13).map (uc (-3) (-1)) =
    [(0, 0), (1, 0), (4, 1), (6, 2), (9, 4), (10, 5), (10, 6), (9, 6), (6, 5), (4, 4), (1, 2),
      (0, 1), (0, 0)] := by
  decide

lemma w_iterate_A₁A₁ (x : ℤ × ℤ) : (w 0 0)^[2] x = x := by
  obtain ⟨a, b⟩ := x
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, w, sα, sβ]
  ext <;> ring

lemma w_iterate_A₂ (x : ℤ × ℤ) : (w (-1) (-1))^[3] x = x := by
  obtain ⟨a, b⟩ := x
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, w, sα, sβ]
  ext <;> ring

lemma w_iterate_B₂ (x : ℤ × ℤ) : (w (-2) (-1))^[4] x = x := by
  obtain ⟨a, b⟩ := x
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, w, sα, sβ]
  ext <;> ring

lemma w_iterate_G₂ (x : ℤ × ℤ) : (w (-3) (-1))^[6] x = x := by
  obtain ⟨a, b⟩ := x
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, w, sα, sβ]
  ext <;> ring

/-- XXI.4.1 (i) on coordinates: if `(s_α s_β)^n = 1` and `u_{2n} = 0`, the sequence has period `2n`. -/
lemma uc_add_period {p q : ℤ} {n : ℕ} (hw : ∀ x, (w p q)^[n] x = x) (h0 : uc p q (2 * n) = 0)
    (k : ℕ) : uc p q (k + 2 * n) = uc p q k := by
  induction k with
  | zero => rw [Nat.zero_add, h0]; rfl
  | succ k ih =>
    have e1 : (k + 2 * n) % 2 = k % 2 := by omega
    have e2 : (k + 2 * n) / 2 = k / 2 + n := by omega
    rw [show k + 1 + 2 * n = (k + 2 * n) + 1 by omega]
    simp only [uc, e1, e2, ih, Function.iterate_add_apply, hw]

end RankTwo

open RankTwo

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (P : RootDatum ι M M') (i j : ι)

lemma reflection_root_combination_left (a b : ℤ) :
    P.reflection i (a • P.root i + b • P.root j) =
      (-a - P.pairing j i * b) • P.root i + b • P.root j := by
  rw [map_add, map_zsmul, map_zsmul, P.reflection_apply_self, P.reflection_apply_root]
  module

lemma reflection_root_combination_right (a b : ℤ) :
    P.reflection j (a • P.root i + b • P.root j) =
      a • P.root i + (-b - P.pairing i j * a) • P.root j := by
  rw [map_add, map_zsmul, map_zsmul, P.reflection_apply_self, P.reflection_apply_root]
  module

/-- The element `a α + b β` with coordinates `x = (a, b)`. -/
def rootComb (x : ℤ × ℤ) : M := x.1 • P.root i + x.2 • P.root j

lemma rootComb_add (x y : ℤ × ℤ) : rootComb P i j (x + y) = rootComb P i j x + rootComb P i j y := by
  simp only [rootComb, Prod.fst_add, Prod.snd_add, add_smul]
  abel

lemma reflection_comp_iterate (p q : ℤ) (hp : P.pairing j i = p) (hq : P.pairing i j = q) (m : ℕ)
    (x : ℤ × ℤ) : (⇑(P.reflection i) ∘ ⇑(P.reflection j))^[m] (rootComb P i j x) =
      rootComb P i j ((w p q)^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.comp_apply]
    rw [show P.reflection i (P.reflection j (rootComb P i j x)) = rootComb P i j (w p q x) by
      simp only [rootComb, reflection_root_combination_right, reflection_root_combination_left,
        w, sα, sβ, hp, hq]]
    exact ih _

/-- The sequence `u_k` of XXI.4.1. -/
def seqU : ℕ → M
  | 0 => 0
  | k + 1 => if k % 2 = 0 then
      seqU k + (⇑(P.reflection i) ∘ ⇑(P.reflection j))^[k / 2] (P.root i)
    else seqU k + (⇑(P.reflection i) ∘ ⇑(P.reflection j))^[k / 2] (P.reflection i (P.root j))

/-- `u_k = a_k α + b_k β`, with the coordinates `uc p q k`. -/
theorem seqU_eq (p q : ℤ) (hp : P.pairing j i = p) (hq : P.pairing i j = q) (k : ℕ) :
    seqU P i j k = rootComb P i j (uc p q k) := by
  have hα : P.root i = rootComb P i j (1, 0) := by simp [rootComb]
  have hβ : P.reflection i (P.root j) = rootComb P i j (sα p (0, 1)) := by
    simp [rootComb, sα, P.reflection_apply_root, hp, sub_eq_add_neg, add_comm]
  induction k with
  | zero => simp [seqU, uc, rootComb]
  | succ k ih =>
    by_cases hk : k % 2 = 0
    · simp only [seqU, uc, hk, ↓reduceIte, ih, hα, reflection_comp_iterate P i j p q hp hq, rootComb_add]
    · simp only [seqU, uc, hk, ↓reduceIte, ih, hβ, reflection_comp_iterate P i j p q hp hq,
        rootComb_add]

/-- The reflection `s_k` on `M` and the coreflection on `M'` are adjoint. -/
lemma toLinearMap_reflection_apply (k : ι) (y : M) (x : M') :
    P.toLinearMap (P.reflection k y) x = P.toLinearMap y (P.coreflection k x) := by
  simp [RootPairing.reflection_apply, RootPairing.coreflection_apply, mul_comm]

/-- `w_k` of XXI.4.2 acting on `M'`. -/
def seqW : ℕ → M' → M'
  | 0 => id
  | k + 1 => if k % 2 = 0 then P.coreflection i ∘ seqW k else P.coreflection j ∘ seqW k

/-- `w_{2p+2} = s_β s_α w_{2p}`. -/
lemma seqW_even_succ_succ (p : ℕ) :
    seqW P i j (2 * p + 2) = P.coreflection j ∘ P.coreflection i ∘ seqW P i j (2 * p) := by
  have h1 : (2 * p + 1) % 2 = 1 := by omega
  have h0 : (2 * p) % 2 = 0 := by omega
  simp only [seqW, h1, h0, one_ne_zero, ↓reduceIte]

/-- `(y, w_{2p}(x)) = ((s_α s_β)^p y, x)`. -/
lemma pair_seqW_even (p : ℕ) (y : M) (x : M') :
    P.toLinearMap y (seqW P i j (2 * p) x) =
      P.toLinearMap ((⇑(P.reflection i) ∘ ⇑(P.reflection j))^[p] y) x := by
  induction p generalizing y with
  | zero => rfl
  | succ p ih =>
    rw [show 2 * (p + 1) = 2 * p + 2 by ring, seqW_even_succ_succ, Function.comp_apply,
      Function.comp_apply, ← toLinearMap_reflection_apply, ← toLinearMap_reflection_apply, ih,
      Function.iterate_succ_apply]
    rfl

/-- `α(y)` for `y ∈ M'` is the pairing `(α, y)`. -/
lemma root'_apply_eq (l : ι) (y : M') : P.root' l y = P.toLinearMap (P.root l) y := rfl

/-- **XXI.4.2**: put `w_{2p} = (s_β s_α)^p` and `w_{2p+1} = s_α (s_β s_α)^p`, acting on `M'` (`seqW`).
For every `x ∈ M'`, `x - w_k(x) = n_k α^* + m_k β^*` with `n_k + m_k = (x, u_k)`. Here `n_k, m_k` are
integers (SGA: rational numbers). -/
theorem exists_sub_seqW (k : ℕ) (x : M') : ∃ n m : ℤ,
    x - seqW P i j k x = n • P.coroot i + m • P.coroot j ∧
      n + m = P.toLinearMap (seqU P i j k) x := by
  induction k with
  | zero => exact ⟨0, 0, by simp [seqW], by simp [seqU]⟩
  | succ k ih =>
    obtain ⟨n, m, h1, h2⟩ := ih
    rcases Nat.even_or_odd' k with ⟨p, rfl | rfl⟩
    · have hk : (2 * p) % 2 = 0 := by omega
      have hp2 : (2 * p) / 2 = p := by omega
      have hw : seqW P i j (2 * p + 1) = P.coreflection i ∘ seqW P i j (2 * p) := by
        rw [seqW.eq_2]; simp only [hk, ↓reduceIte]
      refine ⟨n + P.toLinearMap (P.root i) (seqW P i j (2 * p) x), m, ?_, ?_⟩
      · rw [hw, Function.comp_apply, RootPairing.coreflection_apply, root'_apply_eq,
          show ∀ a b c : M', a - (b - c) = (a - b) + c from fun _ _ _ ↦ by abel, h1]
        module
      · simp only [seqU, hk, hp2, ↓reduceIte, map_add, LinearMap.add_apply, ← h2,
          pair_seqW_even]
        ring
    · have hk : ¬ (2 * p + 1) % 2 = 0 := by omega
      have hp2 : (2 * p + 1) / 2 = p := by omega
      have h0 : (2 * p) % 2 = 0 := by omega
      have hw : seqW P i j (2 * p + 1) = P.coreflection i ∘ seqW P i j (2 * p) := by
        rw [seqW.eq_2]; simp only [h0, ↓reduceIte]
      have hw' : seqW P i j (2 * p + 1 + 1) = P.coreflection j ∘ seqW P i j (2 * p + 1) := by
        rw [seqW.eq_2]; simp only [hk, ↓reduceIte]
      have hu : seqU P i j (2 * p + 1 + 1) = seqU P i j (2 * p + 1) +
          (⇑(P.reflection i) ∘ ⇑(P.reflection j))^[p] (P.reflection i (P.root j)) := by
        rw [seqU.eq_2]; simp only [hk, hp2, ↓reduceIte]
      refine ⟨n, m + P.toLinearMap (P.root j) (seqW P i j (2 * p + 1) x), ?_, ?_⟩
      · rw [hw', Function.comp_apply, RootPairing.coreflection_apply, root'_apply_eq,
          show ∀ a b c : M', a - (b - c) = (a - b) + c from fun _ _ _ ↦ by abel, h1]
        module
      · rw [hu, map_add, LinearMap.add_apply, ← h2, hw, Function.comp_apply,
          ← toLinearMap_reflection_apply, pair_seqW_even]
        ring
/-- XXI.4.1 from the data of one type: `(s_α s_β)^n = 1`, the values `u_{2n-1} = β`, `u_{2n} = 0` and
the positivity of the coordinates in between. -/
theorem seqU_of_type (p q : ℤ) (n : ℕ) (hn : 1 ≤ n) (hp : P.pairing j i = p) (hq : P.pairing i j = q)
    (hw : ∀ x, (w p q)^[n] x = x) (h0 : uc p q (2 * n) = 0) (h1 : uc p q (2 * n - 1) = (0, 1))
    (hpos : ∀ k < 2 * n, 1 < k → k < 2 * n - 1 → 0 < (uc p q k).1 ∧ 0 < (uc p q k).2) :
    (∀ k, seqU P i j (k + 2 * n) = seqU P i j k) ∧ seqU P i j 0 = 0 ∧ seqU P i j 1 = P.root i ∧
      seqU P i j (2 * n - 1) = P.root j ∧ seqU P i j (2 * n) = 0 ∧
      ∀ k, 1 < k → k < 2 * n - 1 → ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ seqU P i j k = a • P.root i + b • P.root j := by
  have e := seqU_eq P i j p q hp hq
  refine ⟨fun k ↦ by rw [e, e, uc_add_period hw h0], rfl, ?_, ?_, ?_, fun k hk1 hk2 ↦ ?_⟩
  · rw [e]; simp [uc, rootComb]
  · rw [e, h1]; simp [rootComb]
  · rw [e, h0]; simp [rootComb]
  · exact ⟨_, _, (hpos k (by omega) hk1 hk2).1, (hpos k (by omega) hk1 hk2).2, e k⟩

/-- **XXI.4.1, type `A₁ × A₁`** (`n = 2`). -/
theorem seqU_A₁A₁ (hq : P.pairing i j = 0) (hp : P.pairing j i = 0) :
    (∀ k, seqU P i j (k + 2 * 2) = seqU P i j k) ∧ seqU P i j 0 = 0 ∧ seqU P i j 1 = P.root i ∧
      seqU P i j (2 * 2 - 1) = P.root j ∧ seqU P i j (2 * 2) = 0 ∧
      ∀ k, 1 < k → k < 2 * 2 - 1 → ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
        seqU P i j k = a • P.root i + b • P.root j :=
  seqU_of_type P i j 0 0 2 (by norm_num) hp hq w_iterate_A₁A₁ (by decide) (by decide) (by decide)

/-- **XXI.4.1, type `A₂`** (`n = 3`). -/
theorem seqU_A₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -1) :
    (∀ k, seqU P i j (k + 2 * 3) = seqU P i j k) ∧ seqU P i j 0 = 0 ∧ seqU P i j 1 = P.root i ∧
      seqU P i j (2 * 3 - 1) = P.root j ∧ seqU P i j (2 * 3) = 0 ∧
      ∀ k, 1 < k → k < 2 * 3 - 1 → ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
        seqU P i j k = a • P.root i + b • P.root j :=
  seqU_of_type P i j (-1) (-1) 3 (by norm_num) hp hq w_iterate_A₂ (by decide) (by decide)
    (by decide)

/-- **XXI.4.1, type `B₂`** (`n = 4`). -/
theorem seqU_B₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -2) :
    (∀ k, seqU P i j (k + 2 * 4) = seqU P i j k) ∧ seqU P i j 0 = 0 ∧ seqU P i j 1 = P.root i ∧
      seqU P i j (2 * 4 - 1) = P.root j ∧ seqU P i j (2 * 4) = 0 ∧
      ∀ k, 1 < k → k < 2 * 4 - 1 → ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
        seqU P i j k = a • P.root i + b • P.root j :=
  seqU_of_type P i j (-2) (-1) 4 (by norm_num) hp hq w_iterate_B₂ (by decide) (by decide)
    (by decide)

/-- **XXI.4.1, type `G₂`** (`n = 6`). -/
theorem seqU_G₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -3) :
    (∀ k, seqU P i j (k + 2 * 6) = seqU P i j k) ∧ seqU P i j 0 = 0 ∧ seqU P i j 1 = P.root i ∧
      seqU P i j (2 * 6 - 1) = P.root j ∧ seqU P i j (2 * 6) = 0 ∧
      ∀ k, 1 < k → k < 2 * 6 - 1 → ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
        seqU P i j k = a • P.root i + b • P.root j :=
  seqU_of_type P i j (-3) (-1) 6 (by norm_num) hp hq w_iterate_G₂ (by decide) (by decide)
    (by decide)


/-- XXI.4.3 from the data of one type: let `x ∈ M'` with `(α, x) ≥ 0` and `(β, x) ≥ 0`, and write
`x - w_k(x) = a α^* + b β^*`. Then `a + b ≥ 0`; if `(α, x) > 0`, then `a + b > 0` unless
`k ≡ 0, 2n - 1 mod 2n` (SGA: `w_k ∈ {1, s_β}`); if `(β, x) > 0`, then `a + b > 0` unless
`k ≡ 0, 1 mod 2n` (SGA: `w_k ∈ {1, s_α}`). -/
theorem sub_seqW_of_type (p q : ℤ) (n : ℕ) (hn : 1 ≤ n) (hp : P.pairing j i = p)
    (hq : P.pairing i j = q) (hw : ∀ x, (w p q)^[n] x = x) (h0 : uc p q (2 * n) = 0)
    (hcoef : ∀ r < 2 * n, 0 ≤ (uc p q r).1 ∧ 0 ≤ (uc p q r).2 ∧
      (r ≠ 0 → r ≠ 2 * n - 1 → 0 < (uc p q r).1) ∧ (r ≠ 0 → r ≠ 1 → 0 < (uc p q r).2))
    (x : M') (hα : 0 ≤ P.toLinearMap (P.root i) x) (hβ : 0 ≤ P.toLinearMap (P.root j) x)
    (k : ℕ) : ∃ a b : ℤ, x - seqW P i j k x = a • P.coroot i + b • P.coroot j ∧ 0 ≤ a + b ∧
      (0 < P.toLinearMap (P.root i) x → k % (2 * n) ≠ 0 → k % (2 * n) ≠ 2 * n - 1 → 0 < a + b) ∧
      (0 < P.toLinearMap (P.root j) x → k % (2 * n) ≠ 0 → k % (2 * n) ≠ 1 → 0 < a + b) := by
  obtain ⟨a, b, hab, hsum⟩ := exists_sub_seqW P i j k x
  have hper : seqU P i j k = rootComb P i j (uc p q (k % (2 * n))) := by
    rw [seqU_eq P i j p q hp hq, ← Nat.mod_add_div k (2 * n)]
    rw [Nat.add_mul_mod_self_left]
    induction k / (2 * n) with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, uc_add_period hw h0, ih]
  have hr := hcoef (k % (2 * n)) (Nat.mod_lt _ (by omega))
  set c := uc p q (k % (2 * n))
  have hval : a + b = c.1 * P.toLinearMap (P.root i) x + c.2 * P.toLinearMap (P.root j) x := by
    rw [hsum, hper]
    simp [rootComb]
  refine ⟨a, b, hab, ?_, fun hx h1 h2 ↦ ?_, fun hx h1 h2 ↦ ?_⟩
  · rw [hval]; exact add_nonneg (mul_nonneg hr.1 hα) (mul_nonneg hr.2.1 hβ)
  · rw [hval]; exact add_pos_of_pos_of_nonneg (mul_pos (hr.2.2.1 h1 h2) hx) (mul_nonneg hr.2.1 hβ)
  · rw [hval]; exact add_pos_of_nonneg_of_pos (mul_nonneg hr.1 hα) (mul_pos (hr.2.2.2 h1 h2) hx)

/-- **XXI.4.3, type `A₁ × A₁`**. -/
theorem sub_seqW_A₁A₁ (hq : P.pairing i j = 0) (hp : P.pairing j i = 0) (x : M')
    (hα : 0 ≤ P.toLinearMap (P.root i) x) (hβ : 0 ≤ P.toLinearMap (P.root j) x) (k : ℕ) :
    ∃ a b : ℤ, x - seqW P i j k x = a • P.coroot i + b • P.coroot j ∧ 0 ≤ a + b ∧
      (0 < P.toLinearMap (P.root i) x → k % 4 ≠ 0 → k % 4 ≠ 3 → 0 < a + b) ∧
      (0 < P.toLinearMap (P.root j) x → k % 4 ≠ 0 → k % 4 ≠ 1 → 0 < a + b) :=
  sub_seqW_of_type P i j 0 0 2 (by norm_num) hp hq w_iterate_A₁A₁ (by decide) (by decide) x hα hβ k

/-- **XXI.4.3, type `A₂`**. -/
theorem sub_seqW_A₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -1) (x : M')
    (hα : 0 ≤ P.toLinearMap (P.root i) x) (hβ : 0 ≤ P.toLinearMap (P.root j) x) (k : ℕ) :
    ∃ a b : ℤ, x - seqW P i j k x = a • P.coroot i + b • P.coroot j ∧ 0 ≤ a + b ∧
      (0 < P.toLinearMap (P.root i) x → k % 6 ≠ 0 → k % 6 ≠ 5 → 0 < a + b) ∧
      (0 < P.toLinearMap (P.root j) x → k % 6 ≠ 0 → k % 6 ≠ 1 → 0 < a + b) :=
  sub_seqW_of_type P i j (-1) (-1) 3 (by norm_num) hp hq w_iterate_A₂ (by decide) (by decide) x
    hα hβ k

/-- **XXI.4.3, type `B₂`**. -/
theorem sub_seqW_B₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -2) (x : M')
    (hα : 0 ≤ P.toLinearMap (P.root i) x) (hβ : 0 ≤ P.toLinearMap (P.root j) x) (k : ℕ) :
    ∃ a b : ℤ, x - seqW P i j k x = a • P.coroot i + b • P.coroot j ∧ 0 ≤ a + b ∧
      (0 < P.toLinearMap (P.root i) x → k % 8 ≠ 0 → k % 8 ≠ 7 → 0 < a + b) ∧
      (0 < P.toLinearMap (P.root j) x → k % 8 ≠ 0 → k % 8 ≠ 1 → 0 < a + b) :=
  sub_seqW_of_type P i j (-2) (-1) 4 (by norm_num) hp hq w_iterate_B₂ (by decide) (by decide) x
    hα hβ k

/-- **XXI.4.3, type `G₂`**. -/
theorem sub_seqW_G₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -3) (x : M')
    (hα : 0 ≤ P.toLinearMap (P.root i) x) (hβ : 0 ≤ P.toLinearMap (P.root j) x) (k : ℕ) :
    ∃ a b : ℤ, x - seqW P i j k x = a • P.coroot i + b • P.coroot j ∧ 0 ≤ a + b ∧
      (0 < P.toLinearMap (P.root i) x → k % 12 ≠ 0 → k % 12 ≠ 11 → 0 < a + b) ∧
      (0 < P.toLinearMap (P.root j) x → k % 12 ≠ 0 → k % 12 ≠ 1 → 0 < a + b) :=
  sub_seqW_of_type P i j (-3) (-1) 6 (by norm_num) hp hq w_iterate_G₂ (by decide) (by decide) x
    hα hβ k

end SGA.SGA3.ExposeXXI
