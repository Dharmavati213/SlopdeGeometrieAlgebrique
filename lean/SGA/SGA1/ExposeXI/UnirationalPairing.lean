/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalFormTrace
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Forms on a subfield, evaluated on derivations (used for XI.1.4)

Let `F ⊆ E` be fields over `k`, and `D₀, …, D_n` derivations of `E`.

* `formPair D w ω`: for a form `ω` of degree `n` on `F` and a vector `w ∈ E^{n+1}`, the determinant
  whose first `n` rows come from `ω`, and whose last row is `w`;
* `formPair_ιMulti`: on `dz₁ ∧ … ∧ dz_n` and the vector `D_j θ / θ` it is `formDet`;
* `regForms R`: the forms `∑ c dz₁ ∧ … ∧ dz_n` with `c, zᵢ` in a subring `R` of `F`.
-/

universe u

open KaehlerDifferential

namespace SGA.SGA1.ExposeXI

variable {k F E : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] {n : ℕ} (D : Fin (n + 1) → Derivation k E E)

/-- The differential of an element of `F`, evaluated on the derivations. -/
noncomputable def evalForms : Ω[F⁄k] →ₗ[F] (Fin (n + 1) → E) :=
  LinearMap.pi fun j ↦ ((D j).compAlgebraMap F).liftKaehlerDifferential

lemma evalForms_D (x : F) (j : Fin (n + 1)) :
    evalForms D (KaehlerDifferential.D k F x) j = D j (algebraMap F E x) := by
  rw [evalForms, LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D]
  rfl

/-- The matrix with the first `n` rows coming from forms and the last row `w`. -/
noncomputable def pairMatrix (w : Fin (n + 1) → E) (v : Fin n → Ω[F⁄k]) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of (Fin.snoc (α := fun _ ↦ Fin (n + 1) → E) (fun i ↦ evalForms D (v i)) w)

lemma pairMatrix_update (w : Fin (n + 1) → E) (v : Fin n → Ω[F⁄k]) (i : Fin n) (x : Ω[F⁄k])
    [DecidableEq (Fin n)] :
    pairMatrix D w (Function.update v i x) =
      (pairMatrix D w v).updateRow i.castSucc (evalForms D x) := by
  ext a b
  induction a using Fin.lastCases with
  | last =>
    rw [Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne']
    simp [pairMatrix]
  | cast a =>
    by_cases h : a = i
    · subst h
      rw [Matrix.updateRow_self]
      simp [pairMatrix]
    · rw [Matrix.updateRow_ne fun h' ↦ h (Fin.castSucc_injective n h')]
      simp [pairMatrix, Function.update_of_ne h]

/-- The determinant, as an alternating map in the forms. -/
noncomputable def pairAlternating (w : Fin (n + 1) → E) :
    Ω[F⁄k] [⋀^Fin n]→ₗ[F] E where
  toFun v := (pairMatrix D w v).det
  map_update_add' v i x y := by
    rw [pairMatrix_update, pairMatrix_update, pairMatrix_update, map_add, Matrix.det_updateRow_add]
  map_update_smul' v i c x := by
    rw [pairMatrix_update, pairMatrix_update, map_smul, ← algebraMap_smul E c (evalForms D x),
      Matrix.det_updateRow_smul, Algebra.smul_def]
  map_eq_zero_of_eq' v i j hij hne := by
    refine Matrix.det_zero_of_row_eq (i := i.castSucc) (j := j.castSucc)
      (fun h ↦ hne (Fin.castSucc_injective n h)) ?_
    ext b
    simp [pairMatrix, hij]

/-- **The pairing of a form with a vector.** -/
noncomputable def formPair (w : Fin (n + 1) → E) : ⋀[F]^n Ω[F⁄k] →ₗ[F] E :=
  exteriorPower.alternatingMapLinearEquiv (pairAlternating D w)

lemma formPair_ιMulti_eq (w : Fin (n + 1) → E) (v : Fin n → Ω[F⁄k]) :
    formPair D w (exteriorPower.ιMulti F n v) = (pairMatrix D w v).det :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- The vector `D_j θ / θ`. -/
def logVec (θ : E) : Fin (n + 1) → E := fun j ↦ D j θ / θ

lemma formPair_ιMulti (θ : E) (z : Fin n → F) :
    formPair D (logVec D θ) (exteriorPower.ιMulti F n fun i ↦ KaehlerDifferential.D k F (z i)) =
      formDet D (fun i ↦ algebraMap F E (z i)) θ := by
  rw [formPair_ιMulti_eq, formDet]
  congr 1
  ext a b
  induction a using Fin.lastCases with
  | last => simp [pairMatrix, logVec]
  | cast a => simp [pairMatrix, evalForms_D]

lemma pairMatrix_eq_updateRow (w : Fin (n + 1) → E) (v : Fin n → Ω[F⁄k]) :
    pairMatrix D w v = (pairMatrix D 0 v).updateRow (Fin.last n) w := by
  ext a b
  induction a using Fin.lastCases with
  | last => simp [pairMatrix]
  | cast a =>
    rw [Matrix.updateRow_ne (Fin.castSucc_lt_last a).ne]
    simp [pairMatrix]

/-- The pairing is additive in the vector. -/
lemma formPair_add (w w' : Fin (n + 1) → E) (ω : ⋀[F]^n Ω[F⁄k]) :
    formPair D (w + w') ω = formPair D w ω + formPair D w' ω := by
  have h : pairAlternating (F := F) D (w + w') = pairAlternating D w + pairAlternating D w' := by
    ext v
    change (pairMatrix D (w + w') v).det = (pairMatrix D w v).det + (pairMatrix D w' v).det
    rw [pairMatrix_eq_updateRow D (w + w'), pairMatrix_eq_updateRow D w,
      pairMatrix_eq_updateRow D w', Matrix.det_updateRow_add]
  rw [formPair, h, map_add]
  rfl

/-- The pairing as a homomorphism in the vector. -/
noncomputable def formPairHom (ω : ⋀[F]^n Ω[F⁄k]) : (Fin (n + 1) → E) →+ E where
  toFun w := formPair D w ω
  map_zero' := by
    have := formPair_add D 0 0 ω
    rw [add_zero] at this
    exact left_eq_add.1 this
  map_add' w w' := formPair_add D w w' ω

lemma formPairHom_apply (w : Fin (n + 1) → E) (ω : ⋀[F]^n Ω[F⁄k]) :
    formPairHom D ω w = formPair D w ω := rfl

lemma formPairHom_add (ω ω' : ⋀[F]^n Ω[F⁄k]) :
    formPairHom D (ω + ω') = formPairHom D ω + formPairHom D ω' :=
  AddMonoidHom.ext fun w ↦ map_add (formPair D w) ω ω'

/-- The pairing as a homomorphism in the form, with values in homomorphisms. -/
noncomputable def formPairHom₂ : ⋀[F]^n Ω[F⁄k] →+ ((Fin (n + 1) → E) →+ E) :=
  AddMonoidHom.mk' (formPairHom D) (formPairHom_add D)

lemma formPairHom₂_apply (w : Fin (n + 1) → E) (ω : ⋀[F]^n Ω[F⁄k]) :
    formPairHom₂ D ω w = formPair D w ω := rfl

/-- Logarithmic derivatives of quotients. -/
lemma logVec_div {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    logVec D (a / b) = logVec D a - logVec D b := by
  ext j
  simp only [logVec, Pi.sub_apply, Derivation.leibniz_div, smul_eq_mul]
  field_simp

lemma logVec_inv {a : E} : logVec D a⁻¹ = -logVec D a := by
  ext j
  simp only [logVec, Pi.neg_apply, Derivation.leibniz_inv, smul_eq_mul]
  by_cases ha : a = 0
  · simp [ha]
  · field_simp

variable (k) in
/-- The forms `∑ c dz₁ ∧ … ∧ dz_n` with `c, zᵢ` in the subring `R`. -/
noncomputable def regForms (n : ℕ) (R : Subalgebra k F) : AddSubgroup (⋀[F]^n Ω[F⁄k]) :=
  AddSubgroup.closure {ω | ∃ c ∈ R, ∃ z : Fin n → F, (∀ i, z i ∈ R) ∧
    ω = c • exteriorPower.ιMulti F n fun i ↦ KaehlerDifferential.D k F (z i)}

end SGA.SGA1.ExposeXI
