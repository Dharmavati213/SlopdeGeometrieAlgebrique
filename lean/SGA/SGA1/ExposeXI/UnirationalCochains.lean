/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalCore

/-!
# Products of cochains, and the standard form (used for XI.1.4)

* `cupTerm`: the faces of the product of a cocycle `a` of `E` and a cocycle `b` of forms, on one
  simplex; `cupTerm_sub_eq_sum`: the product with the difference of two vectors is a sum of faces;
* `dlogForm`: the form `dlog(ℓ₁/ℓ₀) ∧ … ∧ dlog(ℓ_n/ℓ_{n-1})`; `formPair_dlogForm`: its pairing with a
  vector `D_j θ/θ` is `± logDet` of `ℓ₀/ℓ_n, …, ℓ_{n-1}/ℓ_n, θ`.
-/

universe u

open KaehlerDifferential

namespace SGA.SGA1.ExposeXI

section Cup

variable {k F E : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] {n : ℕ} (D : Fin (n + 1) → Derivation k E E) (q q' : ℕ)
  (a : ℕ → E) (b : ℕ → ⋀[F]^n Ω[F⁄k])

/-- The face of index `i` of the product of two cochains. -/
noncomputable def cupTerm (i : ℕ) (w : Fin (n + 1) → E) : E :=
  if i ≤ q then a i * formPair D w (b 0) else a (q + 1) * formPair D w (b (i - q))

/-- The product of two cocycles is a cocycle. -/
lemma sum_cupTerm (ha : ∑ i ∈ Finset.range (q + 2), (-1) ^ i * a i = 0)
    (hb : ∑ i ∈ Finset.range (q' + 2), (-1 : ℤ) ^ i • b i = 0) (w : Fin (n + 1) → E) :
    ∑ i ∈ Finset.range (q + q' + 2), (-1) ^ i * cupTerm D q a b i w = 0 := by
  have hb' : ∑ i ∈ Finset.range (q' + 2), (-1 : E) ^ i * formPair D w (b i) = 0 := by
    have h := congrArg (formPair D w) hb
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul]
    push_cast
    rfl
  have e1 : q + q' + 2 = (q + 1) + (q' + 1) := by omega
  rw [e1, Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range (q + 1), (-1) ^ i * cupTerm D q a b i w =
      (∑ i ∈ Finset.range (q + 1), (-1) ^ i * a i) * formPair D w (b 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [cupTerm, ite_eq_left (by have := Finset.mem_range.1 hi; omega), mul_assoc]
  have h2 : ∑ i ∈ Finset.range (q' + 1), (-1) ^ (q + 1 + i) * cupTerm D q a b (q + 1 + i) w =
      (-1) ^ q * a (q + 1) * ∑ i ∈ Finset.range (q' + 1), (-1) ^ (i + 1) *
        formPair D w (b (i + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cupTerm, ite_eq_right (by omega), show q + 1 + i - q = i + 1 by omega,
      show q + 1 + i = q + (i + 1) by omega, pow_add]
    ring
  rw [Finset.sum_range_succ] at ha
  rw [Finset.sum_range_succ'] at hb'
  simp only [pow_zero, one_mul] at hb'
  rw [h1, h2, eq_neg_of_add_eq_zero_left ha, eq_neg_of_add_eq_zero_left hb', pow_succ]
  ring

/-- The product with the difference of two vectors is a sum of faces. -/
lemma cupTerm_sub_eq_sum (ha : ∑ i ∈ Finset.range (q + 2), (-1) ^ i * a i = 0)
    (hb : ∑ i ∈ Finset.range (q' + 2), (-1 : ℤ) ^ i • b i = 0) (w w' : Fin (n + 1) → E) :
    cupTerm D q a b (q + q' + 1) w - cupTerm D q a b (q + q' + 1) w' =
      ∑ e ∈ Finset.range (q + q' + 2), (-1) ^ (q + q') * ((-1) ^ e *
        cupTerm D q a b e (if e ≤ q + q' then w else w')) := by
  have h := sum_cupTerm D q q' a b ha hb w
  rw [Finset.sum_range_succ] at h
  rw [← Finset.mul_sum, Finset.sum_range_succ, ite_eq_right (by omega)]
  have h1 : ∑ e ∈ Finset.range (q + q' + 1), (-1) ^ e *
      cupTerm D q a b e (if e ≤ q + q' then w else w') =
      ∑ e ∈ Finset.range (q + q' + 1), (-1) ^ e * cupTerm D q a b e w := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [ite_eq_left (by have := Finset.mem_range.1 he; omega)]
  rw [h1, eq_neg_of_add_eq_zero_left h]
  have h2 : ((-1 : E) ^ (q + q')) * (-1) ^ (q + q') = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [pow_succ]
  linear_combination (cupTerm D q a b (q + q' + 1) w' - cupTerm D q a b (q + q' + 1) w) * h2

end Cup

section DLog

variable {k F E : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] {n : ℕ} (D : Fin (n + 1) → Derivation k E E) (ℓ : Fin (n + 1) → F)

/-- The form `dlog(ℓ₁/ℓ₀) ∧ … ∧ dlog(ℓ_n/ℓ_{n-1})`. -/
noncomputable def dlogForm : ⋀[F]^n Ω[F⁄k] :=
  exteriorPower.ιMulti F n fun i : Fin n ↦ (ℓ i.succ / ℓ i.castSucc)⁻¹ •
    KaehlerDifferential.D k F (ℓ i.succ / ℓ i.castSucc)

/-- The family `ℓ₀/ℓ_n, …, ℓ_{n-1}/ℓ_n, θ`. -/
noncomputable def logFamily (θ : E) : Fin (n + 1) → E :=
  Fin.snoc (α := fun _ ↦ E) (fun i : Fin n ↦ algebraMap F E (ℓ i.castSucc / ℓ (Fin.last n))) θ

lemma dlogForm_eq_smul : dlogForm (k := k) ℓ = (∏ i : Fin n, (ℓ i.succ / ℓ i.castSucc)⁻¹) •
    exteriorPower.ιMulti F n fun i : Fin n ↦
      KaehlerDifferential.D k F (ℓ i.succ / ℓ i.castSucc) := by
  rw [dlogForm]
  exact (exteriorPower.ιMulti F n).map_smul_univ _ _

/-- The change of rows between the two forms of the determinant. -/
def dlogChange (n : ℕ) (E : Type*) [Field E] : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of fun i j ↦ if j = i then (if i = Fin.last n then 1 else -1)
    else if j.val = i.val + 1 ∧ j ≠ Fin.last n then 1 else 0

lemma det_dlogChange : (dlogChange n E).det = (-1) ^ n := by
  rw [Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_castSucc]
    simp only [dlogChange, Matrix.of_apply, ite_true, mul_one]
    have : ∀ i : Fin n, (if (i.castSucc : Fin (n + 1)) = Fin.last n then (1 : E) else -1) = -1 :=
      fun i ↦ ite_eq_right (Fin.castSucc_lt_last i).ne
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    have hij' : j < i := hij
    rw [dlogChange, Matrix.of_apply, ite_eq_right hij'.ne, ite_eq_right]
    rintro ⟨h, -⟩
    have := Fin.lt_def.1 hij'
    omega

/-- **The pairing of the standard form**: it is `±` the determinant of logarithmic derivatives. -/
theorem formPair_dlogForm (hℓ : ∀ i, ℓ i ≠ 0) (θ : E) :
    formPair D (logVec D θ) (dlogForm (k := k) ℓ) = (-1) ^ n * logDet D (logFamily ℓ θ) := by
  rw [dlogForm, formPair_ιMulti_eq, logDet, ← det_dlogChange (E := E), ← Matrix.det_mul]
  congr 1
  have hp (i : Fin (n + 1)) : algebraMap F E (ℓ i) ≠ 0 := by simpa using hℓ i
  have hrow (i : Fin n) (j : Fin (n + 1)) : evalForms D ((ℓ i.succ / ℓ i.castSucc)⁻¹ •
      KaehlerDifferential.D k F (ℓ i.succ / ℓ i.castSucc)) j =
      logVec D (algebraMap F E (ℓ i.succ)) j - logVec D (algebraMap F E (ℓ i.castSucc)) j := by
    rw [map_smul, Pi.smul_apply, evalForms_D, Algebra.smul_def, ← Pi.sub_apply, ← logVec_div D
      (hp _) (hp _), logVec, map_inv₀, map_div₀]
    ring
  have hfam (i : Fin n) (j : Fin (n + 1)) : D j (logFamily ℓ θ i.castSucc) /
      logFamily ℓ θ i.castSucc = logVec D (algebraMap F E (ℓ i.castSucc)) j -
        logVec D (algebraMap F E (ℓ (Fin.last n))) j := by
    rw [← Pi.sub_apply, ← logVec_div D (hp _) (hp _), logVec, ← map_div₀]
    simp [logFamily]
  ext i j
  rw [Matrix.mul_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [pairMatrix, dlogChange, logVec, logFamily]
    · intro l _ hl
      have : dlogChange n E (Fin.last n) l = 0 := by
        rw [dlogChange, Matrix.of_apply, ite_eq_right hl, ite_eq_right]
        rintro ⟨h, -⟩
        have := l.2
        rw [Fin.val_last] at h
        omega
      rw [this, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  | cast i =>
    have hl : pairMatrix D (logVec D θ) (fun i : Fin n ↦ (ℓ i.succ / ℓ i.castSucc)⁻¹ •
        KaehlerDifferential.D k F (ℓ i.succ / ℓ i.castSucc)) i.castSucc j =
        logVec D (algebraMap F E (ℓ i.succ)) j - logVec D (algebraMap F E (ℓ i.castSucc)) j := by
      rw [← hrow i j]
      simp [pairMatrix]
    rw [hl]
    have hne : (i.succ : Fin (n + 1)) ≠ i.castSucc := (Fin.castSucc_lt_succ).ne'
    have hd : dlogChange n E i.castSucc i.castSucc = -1 := by
      rw [dlogChange, Matrix.of_apply, ite_eq_left rfl, ite_eq_right (Fin.castSucc_lt_last i).ne]
    have h0 (l : Fin (n + 1)) (hl1 : l ≠ i.castSucc) (hl2 : l ≠ i.succ) :
        dlogChange n E i.castSucc l = 0 := by
      rw [dlogChange, Matrix.of_apply, ite_eq_right hl1, ite_eq_right]
      rintro ⟨h, -⟩
      exact hl2 (Fin.ext (by rw [h]; simp))
    rw [Finset.sum_eq_add i.castSucc i.succ hne.symm
      (fun l _ hl ↦ by rw [h0 l hl.1 hl.2, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h), hd]
    rw [Matrix.of_apply, Matrix.of_apply, hfam]
    by_cases hlast : i.succ = Fin.last n
    · have h1 : dlogChange n E i.castSucc i.succ = 0 := by
        rw [dlogChange, Matrix.of_apply, ite_eq_right hne, ite_eq_right]
        rintro ⟨-, h⟩
        exact h hlast
      rw [h1, hlast]
      ring
    · have h1 : dlogChange n E i.castSucc i.succ = 1 := by
        rw [dlogChange, Matrix.of_apply, ite_eq_right hne, ite_eq_left ⟨by simp, hlast⟩]
      obtain ⟨m, hm⟩ := Fin.exists_castSucc_eq.2 hlast
      rw [h1, ← hm, hfam]
      ring

end DLog

end SGA.SGA1.ExposeXI
