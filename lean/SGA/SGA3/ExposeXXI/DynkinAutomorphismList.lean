/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.DynkinAutomorphisms
import SGA.Foundations.RootSystem.CartanClassification
import Mathlib.Data.Fintype.Perm


/-!
# SGA 3, Exposé XXI, 7.4.6: some groups `E_Δ` of the list

For a reduced adjoint root datum, `E_Δ` is the group of symmetries of the Cartan matrix
(`mem_autGroup_iff_cartan`). If the Cartan matrix is a matrix `A` of the list after a numbering of
`Δ` (`CartanRoots.HasType`), `E_Δ` is the group `matrixSymmetries A` of the permutations `σ`
with `A (σ i) (σ j) = A i j` (`permCongr_mem_autGroup_iff`, `natCard_autGroup_of_hasType`).

* `natCard_autGroup_G₂`, `natCard_autGroup_F₄`: `E_Δ` is trivial for `G₂` and `F₄`.
* `natCard_autGroup_D₄`: `E_Δ` has order `6` for `D₄` (SGA: `𝔖₃`).
* `mem_matrixSymmetries_A_iff`, `natCard_autGroup_A`: for `A_n`, `n ≥ 2`, the symmetries are the
  identity and the reversal of the chain, so `E_Δ` has order `2` (SGA: `ℤ/2`).

* `natCard_autGroup_B`, `natCard_autGroup_C`: trivial for `B_n`, `C_n`, `n ≥ 2` (their diagram is
  the chain, and the reversal moves the double link).

* `natCard_autGroup_E₆`: order `2` for `E_6`.
* `matrixSymmetries_E`, `natCard_autGroup_E`: trivial for `E_7`, `E_8` (the branch vertex, then
  the three arms of different lengths are fixed).

* `mem_matrixSymmetries_D_iff`, `natCard_autGroup_D`: for `D_n`, `n ≥ 5`, the symmetries are the
  identity and the exchange of the two short arms, so `E_Δ` has order `2`.

`G₂`, `F₄`, `D₄`, `E_6` are computed by `decide` (`E_8`, `40320` permutations, times out in the
kernel); the others are proved. This is the whole list of 7.4.6.

* `autGroupEquivSymmetries`: `E_Δ ≃* matrixSymmetries A` as groups.
* `nonempty_autGroup_mulEquiv_zmod_two`: `E_Δ ≅ ℤ/2` for `A_n` (`n ≥ 2`), `D_n` (`n ≥ 5`), `E_6`;
  `nonempty_autGroup_mulEquiv_D₄`: `E_Δ ≅ 𝔖₃` for `D₄` (the permutations of its three ends).
-/

open Matrix

namespace SGA.SGA3.ExposeXXI

/-- The symmetries of a square matrix: the permutations `σ` with `A (σ i) (σ j) = A i j`. -/
def matrixSymmetries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | A.submatrix σ σ = A}
  one_mem' := by
    change A.submatrix _ _ = A
    rfl
  mul_mem' {σ τ} hσ hτ := by
    change A.submatrix (σ * τ) (σ * τ) = A
    change A.submatrix σ σ = A at hσ
    change A.submatrix τ τ = A at hτ
    rw [Equiv.Perm.coe_mul, ← submatrix_submatrix, hσ, hτ]
  inv_mem' {σ} hσ := by
    change A.submatrix σ σ = A at hσ
    change A.submatrix ⇑(σ⁻¹ : Equiv.Perm (Fin n)) ⇑(σ⁻¹ : Equiv.Perm (Fin n)) = A
    conv_lhs => rw [← hσ]
    rw [submatrix_submatrix, Equiv.Perm.coe_inv, Equiv.self_comp_symm, submatrix_id_id]

lemma mem_matrixSymmetries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (σ : Equiv.Perm (Fin n)) :
    σ ∈ matrixSymmetries A ↔ A.submatrix σ σ = A := Iff.rfl

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'} [Fintype ι]
  [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']
  (b : P.Base)

/-- If the Cartan matrix of `Δ` is `A` after a numbering `e` of `Δ`, then `E_Δ` is the group of
symmetries of `A`, transported by `e`. -/
lemma permCongr_mem_autGroup_iff (hP : IsAdjoint P) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (e : Fin n ≃ b.support) (he : ∀ i j, cartan b (e i) (e j) = A i j) (σ : Equiv.Perm (Fin n)) :
    e.permCongr σ ∈ (dynkinDiagram P b).autGroup ↔ σ ∈ matrixSymmetries A := by
  rw [mem_autGroup_iff_cartan b hP, mem_matrixSymmetries]
  constructor
  · intro h
    ext i j
    have := h (e i) (e j)
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, he] at this
    exact this
  · intro h x y
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, he]
    exact congrFun (congrFun h i) j

/-- The order of `E_Δ` is the number of symmetries of the Cartan matrix in any numbering. -/
lemma natCard_autGroup_of_hasType (hP : IsAdjoint P) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : CartanRoots.HasType (cartan b) A) :
    Nat.card (dynkinDiagram P b).autGroup = Nat.card (matrixSymmetries A) := by
  obtain ⟨g, hg, hgA⟩ := h
  let e : Fin n ≃ b.support := Equiv.ofBijective g hg
  refine (Nat.card_congr (Equiv.subtypeEquiv e.permCongr fun σ ↦ ?_)).symm
  exact (permCongr_mem_autGroup_iff b hP e (fun i j ↦ hgA i j) σ).symm

lemma natCard_matrixSymmetries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Nat.card (matrixSymmetries A) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ A.submatrix σ σ = A).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rfl

/-- **XXI 7.4.6**: `E_Δ` is trivial for the type `G₂`. -/
theorem natCard_autGroup_G₂ (hP : IsAdjoint P)
    (h : CartanRoots.HasType (cartan b) CartanMatrix.G₂) :
    Nat.card (dynkinDiagram P b).autGroup = 1 := by
  rw [natCard_autGroup_of_hasType b hP h, natCard_matrixSymmetries]
  decide

/-- **XXI 7.4.6**: `E_Δ` is trivial for the type `F₄`. -/
theorem natCard_autGroup_F₄ (hP : IsAdjoint P)
    (h : CartanRoots.HasType (cartan b) CartanMatrix.F₄) :
    Nat.card (dynkinDiagram P b).autGroup = 1 := by
  rw [natCard_autGroup_of_hasType b hP h, natCard_matrixSymmetries]
  decide

/-- **XXI 7.4.6**: `E_Δ` has order `6` for the type `D₄` (SGA: `𝔖₃`; only the order here). -/
theorem natCard_autGroup_D₄ (hP : IsAdjoint P)
    (h : CartanRoots.HasType (cartan b) (CartanMatrix.D 4)) :
    Nat.card (dynkinDiagram P b).autGroup = 6 := by
  rw [natCard_autGroup_of_hasType b hP h, natCard_matrixSymmetries]
  decide

/-- **XXI 7.4.6**: `E_Δ` has order `2` for the type `E_6`. (`decide +kernel`, a few seconds.) -/
theorem natCard_autGroup_E₆ (hP : IsAdjoint P)
    (h : CartanRoots.HasType (cartan b) (CartanMatrix.E 6)) :
    Nat.card (dynkinDiagram P b).autGroup = 2 := by
  rw [natCard_autGroup_of_hasType b hP h, natCard_matrixSymmetries]
  decide +kernel

section TypeA

variable {n : ℕ}

/-- Two vertices of `A_n` are linked iff they are consecutive. -/
lemma A_eq_neg_one_iff (i j : Fin n) :
    CartanMatrix.A n i j = -1 ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  simp only [CartanMatrix.A, Matrix.of_apply]
  split_ifs with h1 h2
  · subst h1
    simp
  · simp [h2]
  · simp [h2]

lemma adj_of_mem {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ matrixSymmetries (CartanMatrix.A n))
    (i j : Fin n) :
    ((σ i).val + 1 = (σ j).val ∨ (σ j).val + 1 = (σ i).val) ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  rw [← A_eq_neg_one_iff, ← A_eq_neg_one_iff]
  have := congrFun (congrFun hσ i) j
  rw [Matrix.submatrix_apply] at this
  rw [this]

/-- A symmetry of `A_n` fixing the first vertex is the identity. -/
lemma eq_one_of_mem_A {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ matrixSymmetries (CartanMatrix.A n))
    (h0 : ∀ i : Fin n, i.val = 0 → (σ i).val = 0) : σ = 1 := by
  have key : ∀ m (hm : m < n), (σ ⟨m, hm⟩).val = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases m with _ | k
      · exact h0 _ rfl
      · have hk : k < n := by omega
        have hadj := (adj_of_mem hσ ⟨k, hk⟩ ⟨k + 1, hm⟩).2 (Or.inl rfl)
        rw [ih k (by omega) hk] at hadj
        rcases hadj with h | h
        · exact h.symm
        · exfalso
          rcases k with _ | l
          · omega
          · have hl : l < n := by omega
            have h2 := ih l (by omega) hl
            have h3 : σ ⟨l + 1 + 1, hm⟩ = σ ⟨l, hl⟩ := Fin.ext (by omega)
            have := congrArg Fin.val (σ.injective h3)
            simp only at this
            omega
  ext i
  exact key i.val i.isLt

lemma revPerm_mem_A : Fin.revPerm ∈ matrixSymmetries (CartanMatrix.A n) := by
  change (CartanMatrix.A n).submatrix _ _ = _
  ext i j
  simp only [Matrix.submatrix_apply, CartanMatrix.A, Matrix.of_apply, Fin.revPerm_apply,
    Fin.rev_inj, Fin.val_rev]
  split_ifs <;> omega

/-- **XXI 7.4.6** for `A_n`: the symmetries of the Cartan matrix are the identity and the
reversal of the chain. -/
theorem mem_matrixSymmetries_A_iff (σ : Equiv.Perm (Fin n)) :
    σ ∈ matrixSymmetries (CartanMatrix.A n) ↔ σ = 1 ∨ σ = Fin.revPerm := by
  constructor
  · intro hσ
    by_cases h : ∀ i : Fin n, i.val = 0 → (σ i).val = 0
    · exact Or.inl (eq_one_of_mem_A hσ h)
    · right
      push Not at h
      obtain ⟨i, hi, hσi⟩ := h
      have hlast : (σ i).val + 1 = n := by
        by_contra hne
        have hlt : (σ i).val + 1 < n := by omega
        set m := (σ i).val
        let a : Fin n := ⟨m - 1, by omega⟩
        let c : Fin n := ⟨m + 1, hlt⟩
        have hp := (adj_of_mem hσ (σ.symm a) i).1 (by
          rw [σ.apply_symm_apply]
          left
          change m - 1 + 1 = m
          omega)
        have hq := (adj_of_mem hσ (σ.symm c) i).1 (by
          rw [σ.apply_symm_apply]
          right
          rfl)
        have hpq : σ.symm a = σ.symm c := Fin.ext (by omega)
        have := congrArg Fin.val (σ.symm.injective hpq)
        simp only [a, c] at this
        omega
      have hτ : Fin.revPerm * σ ∈ matrixSymmetries (CartanMatrix.A n) :=
        mul_mem revPerm_mem_A hσ
      have h1 := eq_one_of_mem_A hτ fun j hj ↦ by
        have hji : j = i := Fin.ext (by omega)
        subst hji
        simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
        omega
      have h2 : σ = Fin.revPerm⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [h2]
      ext j
      simp [Fin.revPerm]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact revPerm_mem_A

/-- **XXI 7.4.6**: `E_Δ` has order `2` for the type `A_n`, `n ≥ 2` (SGA: `ℤ/2`). -/
theorem natCard_autGroup_A (hP : IsAdjoint P) (hn : 2 ≤ n)
    (h : CartanRoots.HasType (cartan b) (CartanMatrix.A n)) :
    Nat.card (dynkinDiagram P b).autGroup = 2 := by
  classical
  rw [natCard_autGroup_of_hasType b hP h, natCard_matrixSymmetries]
  have hne : (1 : Equiv.Perm (Fin n)) ≠ Fin.revPerm := by
    intro h1
    have := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩).val) h1
    simp only [Equiv.Perm.coe_one, id_eq, Fin.revPerm_apply, Fin.val_rev] at this
    omega
  rw [show (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      (CartanMatrix.A n).submatrix σ σ = CartanMatrix.A n) = {1, Fin.revPerm} from
    Finset.ext fun σ ↦ by
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ (mem_matrixSymmetries_A_iff σ).1 h.2,
        fun h ↦ ⟨Finset.mem_univ _, (mem_matrixSymmetries_A_iff σ).2 h⟩⟩]
  exact Finset.card_pair hne


/-- A matrix whose off-diagonal nonzero entries are those of `A_n`: its symmetries are symmetries
of `A_n`. -/
lemma mem_matrixSymmetries_A_of {X : Matrix (Fin n) (Fin n) ℤ}
    (hX : ∀ i j, CartanMatrix.A n i j = if i = j then 2 else if X i j ≠ 0 then -1 else 0)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ matrixSymmetries X) :
    σ ∈ matrixSymmetries (CartanMatrix.A n) := by
  change (CartanMatrix.A n).submatrix σ σ = _
  ext i j
  have h := congrFun (congrFun hσ i) j
  rw [Matrix.submatrix_apply] at h ⊢
  rw [hX, hX, h]
  simp only [σ.injective.eq_iff]

lemma A_eq_B (i j : Fin n) :
    CartanMatrix.A n i j = if i = j then 2 else if CartanMatrix.B n i j ≠ 0 then -1 else 0 := by
  simp only [CartanMatrix.A, CartanMatrix.B, Matrix.of_apply]
  split_ifs <;> omega

lemma A_eq_C (i j : Fin n) :
    CartanMatrix.A n i j = if i = j then 2 else if CartanMatrix.C n i j ≠ 0 then -1 else 0 := by
  simp only [CartanMatrix.A, CartanMatrix.C, Matrix.of_apply]
  split_ifs <;> omega

/-- **XXI 7.4.6** for `B_n`, `n ≥ 2`: the Cartan matrix has no symmetry but the identity. -/
theorem matrixSymmetries_B (hn : 2 ≤ n) : matrixSymmetries (CartanMatrix.B n) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ ↦ ?_
  rcases (mem_matrixSymmetries_A_iff σ).1 (mem_matrixSymmetries_A_of A_eq_B hσ) with h | h
  · exact h
  · exfalso
    subst h
    have := congrFun (congrFun hσ ⟨n - 2, by omega⟩) ⟨n - 1, by omega⟩
    simp only [Matrix.submatrix_apply, CartanMatrix.B, Matrix.of_apply, Fin.revPerm_apply,
      Fin.ext_iff, Fin.val_rev] at this
    split_ifs at this <;> omega

/-- **XXI 7.4.6** for `C_n`, `n ≥ 2`: the Cartan matrix has no symmetry but the identity. -/
theorem matrixSymmetries_C (hn : 2 ≤ n) : matrixSymmetries (CartanMatrix.C n) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ ↦ ?_
  rcases (mem_matrixSymmetries_A_iff σ).1 (mem_matrixSymmetries_A_of A_eq_C hσ) with h | h
  · exact h
  · exfalso
    subst h
    have := congrFun (congrFun hσ ⟨n - 1, by omega⟩) ⟨n - 2, by omega⟩
    simp only [Matrix.submatrix_apply, CartanMatrix.C, Matrix.of_apply, Fin.revPerm_apply,
      Fin.ext_iff, Fin.val_rev] at this
    split_ifs at this <;> omega

/-- **XXI 7.4.6**: `E_Δ` is trivial for the type `B_n`, `n ≥ 2`. -/
theorem natCard_autGroup_B (hP : IsAdjoint P) (hn : 2 ≤ n)
    (h : CartanRoots.HasType (cartan b) (CartanMatrix.B n)) :
    Nat.card (dynkinDiagram P b).autGroup = 1 := by
  rw [natCard_autGroup_of_hasType b hP h, matrixSymmetries_B hn, Subgroup.card_bot]

/-- **XXI 7.4.6**: `E_Δ` is trivial for the type `C_n`, `n ≥ 2`. -/
theorem natCard_autGroup_C (hP : IsAdjoint P) (hn : 2 ≤ n)
    (h : CartanRoots.HasType (cartan b) (CartanMatrix.C n)) :
    Nat.card (dynkinDiagram P b).autGroup = 1 := by
  rw [natCard_autGroup_of_hasType b hP h, matrixSymmetries_C hn, Subgroup.card_bot]

end TypeA

section TypeD

variable {n : ℕ}

/-- The links of the diagram `D_n`, on indices. -/
def dAdj (n a b : ℕ) : Prop :=
  (a + 1 = b ∧ b + 2 < n) ∨ (b + 1 = a ∧ a + 2 < n) ∨ (a + 3 = n ∧ (b + 2 = n ∨ b + 1 = n)) ∨
    (b + 3 = n ∧ (a + 2 = n ∨ a + 1 = n))


lemma D_eq_neg_one_iff (hn : 3 ≤ n) (i j : Fin n) :
    CartanMatrix.D n i j = -1 ↔ dAdj n i.val j.val := by
  simp only [CartanMatrix.D, Matrix.of_apply, dAdj]
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h1
    simp only [false_iff]
    omega
  · omega
  · simp only [true_iff]; omega
  · simp only [true_iff]; omega
  · simp only [true_iff]; omega
  · simp only [true_iff]; omega
  · simp only [false_iff]
    rw [Fin.ext_iff] at h1
    omega

lemma dAdj_of_mem (hn : 3 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ matrixSymmetries (CartanMatrix.D n)) (i j : Fin n) :
    dAdj n (σ i).val (σ j).val ↔ dAdj n i.val j.val := by
  rw [← D_eq_neg_one_iff hn, ← D_eq_neg_one_iff hn]
  have := congrFun (congrFun hσ i) j
  rw [Matrix.submatrix_apply] at this
  rw [this]

/-- A symmetry of `D_n`, `n ≥ 5`, fixes the end `0` of the long arm. -/
lemma val_zero_of_mem_D (hn : 5 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ matrixSymmetries (CartanMatrix.D n)) (i : Fin n) (hi : i.val = 0) :
    (σ i).val = 0 := by
  have hadj := dAdj_of_mem (by omega) hσ
  have hnb (w : Fin n) (hw : dAdj n w.val (σ i).val) : (σ.symm w).val = 1 := by
    have h := (hadj (σ.symm w) i).1 (by rwa [σ.apply_symm_apply])
    simp only [dAdj] at h
    omega
  obtain ⟨m, hm⟩ : ∃ m, (σ i).val = m := ⟨_, rfl⟩
  rw [hm]
  simp only [hm] at hnb
  by_contra h0
  by_cases hleaf : m + 2 = n ∨ m + 1 = n
  · -- `σ i` is a leaf of the fork, so `σ 1` is the branch vertex
    let one : Fin n := ⟨1, by omega⟩
    have h1 : (σ one).val + 3 = n := by
      have h := (hadj i one).2 (by simp only [dAdj, one]; omega)
      simp only [dAdj] at h
      omega
    -- the three neighbours of the branch vertex come from neighbours of `1`, which are `0`, `2`
    have hnb1 (w : Fin n) (hw : dAdj n w.val (σ one).val) :
        (σ.symm w).val = 0 ∨ (σ.symm w).val = 2 := by
      have h := (hadj (σ.symm w) one).1 (by rwa [σ.apply_symm_apply])
      simp only [dAdj, one] at h
      omega
    have ha := hnb1 ⟨n - 4, by omega⟩ (by simp only [dAdj]; omega)
    have hb := hnb1 ⟨n - 2, by omega⟩ (by simp only [dAdj]; omega)
    have hc := hnb1 ⟨n - 1, by omega⟩ (by simp only [dAdj]; omega)
    have hab : σ.symm ⟨n - 4, by omega⟩ ≠ σ.symm ⟨n - 2, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val (σ.symm.injective h); simp only at this; omega
    have hac : σ.symm ⟨n - 4, by omega⟩ ≠ σ.symm ⟨n - 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val (σ.symm.injective h); simp only at this; omega
    have hbc : σ.symm ⟨n - 2, by omega⟩ ≠ σ.symm ⟨n - 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val (σ.symm.injective h); simp only at this; omega
    rw [Ne, Fin.ext_iff] at hab hac hbc
    omega
  · -- `σ i` has two neighbours, both coming from the only neighbour `1` of `0`
    have hlt : m + 3 ≤ n := by omega
    have hpos : 0 < m := by omega
    by_cases hbr : m + 3 = n
    · have ha := hnb ⟨n - 4, by omega⟩ (by simp only [dAdj]; omega)
      have hb := hnb ⟨n - 2, by omega⟩ (by simp only [dAdj]; omega)
      have := congrArg Fin.val (σ.symm.injective (Fin.ext (ha.trans hb.symm)))
      simp only at this
      omega
    · have ha := hnb ⟨m - 1, by omega⟩ (by simp only [dAdj]; omega)
      have hb := hnb ⟨m + 1, by omega⟩ (by simp only [dAdj, true_and]; omega)
      have := congrArg Fin.val (σ.symm.injective (Fin.ext (ha.trans hb.symm)))
      simp only at this
      omega

/-- A symmetry of `D_n`, `n ≥ 5`, fixes the long arm `0, …, n - 3`. -/
lemma val_eq_of_mem_D (hn : 5 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ matrixSymmetries (CartanMatrix.D n)) :
    ∀ k (hk : k + 3 ≤ n), (σ ⟨k, by omega⟩).val = k := by
  have hadj := dAdj_of_mem (by omega) hσ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · exact val_zero_of_mem_D hn hσ _ rfl
    · have h := (hadj ⟨k, by omega⟩ ⟨k + 1, by omega⟩).2
        (by simp only [dAdj, true_and]; omega)
      rw [ih k (by omega) (by omega)] at h
      simp only [dAdj] at h
      rcases h with h | h | h | h
      · omega
      · exfalso
        rcases k with _ | l
        · omega
        · have h2 := ih l (by omega) (by omega)
          have h3 : σ ⟨l + 1 + 1, by omega⟩ = σ ⟨l, by omega⟩ := Fin.ext (by omega)
          have := congrArg Fin.val (σ.injective h3)
          simp only at this
          omega
      · omega
      · omega

lemma D_off_diag (i j : Fin n) (h : i ≠ j) :
    CartanMatrix.D n i j = -1 ∨ CartanMatrix.D n i j = 0 := by
  simp only [CartanMatrix.D, Matrix.of_apply, ite_eq_right h]
  split_ifs <;> simp

/-- A permutation which preserves the links of `D_n` is a symmetry. -/
lemma mem_matrixSymmetries_D_of (hn : 3 ≤ n) {σ : Equiv.Perm (Fin n)}
    (h : ∀ i j : Fin n, dAdj n (σ i).val (σ j).val ↔ dAdj n i.val j.val) :
    σ ∈ matrixSymmetries (CartanMatrix.D n) := by
  change (CartanMatrix.D n).submatrix _ _ = _
  ext i j
  rw [Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have h1 := (D_eq_neg_one_iff hn (σ i) (σ j)).trans
      ((h i j).trans (D_eq_neg_one_iff hn i j).symm)
    rcases D_off_diag i j hij with h2 | h2 <;>
      rcases D_off_diag (σ i) (σ j) (σ.injective.ne hij) with h3 | h3 <;> grind

lemma swap_mem_D (hn : 5 ≤ n) :
    Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ ∈
      matrixSymmetries (CartanMatrix.D n) := by
  refine mem_matrixSymmetries_D_of (by omega) fun i j ↦ ?_
  have hval (x : Fin n) : (Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ x).val =
      if x.val = n - 2 then n - 1 else if x.val = n - 1 then n - 2 else x.val := by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all [Fin.ext_iff]
  rw [hval, hval]
  simp only [dAdj]
  split_ifs <;> omega

/-- A symmetry of `D_n` fixing `0, …, n - 2` is the identity. -/
lemma eq_one_of_fix_D {σ : Equiv.Perm (Fin n)}
    (hfix : ∀ k (hk : k + 2 ≤ n), (σ ⟨k, by omega⟩).val = k) : σ = 1 := by
  ext j
  simp only [Equiv.Perm.coe_one, id_eq]
  by_cases hj : j.val + 2 ≤ n
  · exact hfix j.val hj
  · by_contra hne
    have hlt : (σ j).val + 2 ≤ n := by omega
    have h1 := hfix (σ j).val hlt
    have h2 : σ ⟨(σ j).val, by omega⟩ = σ j := Fin.ext h1
    have := congrArg Fin.val (σ.injective h2)
    simp only at this
    omega

/-- **XXI 7.4.6** for `D_n`, `n ≥ 5`: the symmetries of the Cartan matrix are the identity and
the exchange of the two short arms. -/
theorem mem_matrixSymmetries_D_iff (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ matrixSymmetries (CartanMatrix.D n) ↔
      σ = 1 ∨ σ = Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ := by
  set s := Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ with hs
  constructor
  · intro hσ
    have hfix := val_eq_of_mem_D hn hσ
    have hend : n ≤ (σ ⟨n - 2, by omega⟩).val + 2 := by
      by_contra h
      have h1 := hfix (σ ⟨n - 2, by omega⟩).val (by omega)
      have h2 : σ ⟨(σ ⟨n - 2, by omega⟩).val, by omega⟩ = σ ⟨n - 2, by omega⟩ := Fin.ext h1
      have := congrArg Fin.val (σ.injective h2)
      simp only at this
      omega
    by_cases h2 : (σ ⟨n - 2, by omega⟩).val = n - 2
    · left
      refine eq_one_of_fix_D fun k hk ↦ ?_
      by_cases hk3 : k + 3 ≤ n
      · exact hfix k hk3
      · have hk2 : k = n - 2 := by omega
        subst hk2
        exact h2
    · right
      have h3 : (σ ⟨n - 2, by omega⟩).val = n - 1 := by
        have := (σ ⟨n - 2, by omega⟩).isLt
        omega
      have hτ : s * σ = 1 := by
        refine eq_one_of_fix_D fun k hk ↦ ?_
        rw [Equiv.Perm.mul_apply, hs, Equiv.swap_apply_def]
        by_cases hk3 : k + 3 ≤ n
        · have h4 := hfix k hk3
          rw [ite_eq_right (by intro h; have := congrArg Fin.val h; simp only at this; omega),
            ite_eq_right (by intro h; have := congrArg Fin.val h; simp only at this; omega)]
          exact h4
        · have hk2 : k = n - 2 := by omega
          subst hk2
          rw [ite_eq_right (by intro h; have := congrArg Fin.val h; simp only at this; omega),
            ite_eq_left (Fin.ext h3)]
      have := eq_inv_of_mul_eq_one_right hτ
      rw [this, hs, Equiv.swap_inv]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact swap_mem_D hn

/-- **XXI 7.4.6**: `E_Δ` has order `2` for the type `D_n`, `n ≥ 5` (SGA: `ℤ/2`). -/
theorem natCard_autGroup_D (hP : IsAdjoint P) (hn : 5 ≤ n)
    (h : CartanRoots.HasType (cartan b) (CartanMatrix.D n)) :
    Nat.card (dynkinDiagram P b).autGroup = 2 := by
  classical
  rw [natCard_autGroup_of_hasType b hP h, natCard_matrixSymmetries]
  have hne : (1 : Equiv.Perm (Fin n)) ≠
      Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ := by
    intro h1
    have := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨n - 2, by omega⟩).val) h1
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left] at this
    omega
  rw [show (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      (CartanMatrix.D n).submatrix σ σ = CartanMatrix.D n) =
        {1, Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩} from
    Finset.ext fun σ ↦ by
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ (mem_matrixSymmetries_D_iff hn σ).1 h.2,
        fun h ↦ ⟨Finset.mem_univ _, (mem_matrixSymmetries_D_iff hn σ).2 h⟩⟩]
  exact Finset.card_pair hne

end TypeD

section TypeE

variable {n : ℕ}

/-- The links of the diagram `E_n`, on indices. -/
def eAdj (a b : ℕ) : Prop :=
  (a = 0 ∧ b = 2) ∨ (b = 0 ∧ a = 2) ∨ (a = 1 ∧ b = 3) ∨ (b = 1 ∧ a = 3) ∨
    (2 ≤ a ∧ a + 1 = b) ∨ (2 ≤ b ∧ b + 1 = a)


lemma E_eq_neg_one_iff (i j : Fin n) : CartanMatrix.E n i j = -1 ↔ eAdj i.val j.val := by
  simp only [CartanMatrix.E, Matrix.of_apply, eAdj]
  split_ifs with h1 h2
  · subst h1
    simp only [false_iff]
    omega
  · simp only [true_iff]
    exact h2
  · simp only [false_iff]
    exact h2

lemma eAdj_of_mem {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ matrixSymmetries (CartanMatrix.E n))
    (i j : Fin n) : eAdj (σ i).val (σ j).val ↔ eAdj i.val j.val := by
  rw [← E_eq_neg_one_iff, ← E_eq_neg_one_iff]
  have := congrFun (congrFun hσ i) j
  rw [Matrix.submatrix_apply] at this
  rw [this]

/-- For `n ≥ 7`, the Cartan matrix of `E_n` has no symmetry but the identity. -/
theorem matrixSymmetries_E (hn : 7 ≤ n) : matrixSymmetries (CartanMatrix.E n) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ ↦ ?_
  have hadj := eAdj_of_mem hσ
  let v (k : ℕ) (hk : k < n) : ℕ := (σ ⟨k, hk⟩).val
  have hinj (a b : ℕ) (ha : a < n) (hb : b < n) (h : v a ha = v b hb) : a = b := by
    have := congrArg Fin.val (σ.injective (Fin.ext h))
    simpa using this
  have hA (a b : ℕ) (ha : a < n) (hb : b < n) : eAdj (v a ha) (v b hb) ↔ eAdj a b :=
    hadj ⟨a, ha⟩ ⟨b, hb⟩
  have hpre (w : ℕ) (hw : w < n) : ∃ a, ∃ ha : a < n, v a ha = w := by
    obtain ⟨x, hx⟩ := σ.surjective ⟨w, hw⟩
    exact ⟨x.val, x.isLt, by simp only [v, Fin.eta]; rw [hx]⟩
  -- the branch vertex is fixed
  have h3 : v 3 (by omega) = 3 := by
    have e1 := (hA 3 1 (by omega) (by omega)).2 (by simp [eAdj])
    have e2 := (hA 3 2 (by omega) (by omega)).2 (by simp [eAdj])
    have e4 := (hA 3 4 (by omega) (by omega)).2 (by simp [eAdj])
    have d12 : v 1 (by omega) ≠ v 2 (by omega) := fun h ↦ by
      have := hinj 1 2 (by omega) (by omega) h; omega
    have d14 : v 1 (by omega) ≠ v 4 (by omega) := fun h ↦ by
      have := hinj 1 4 (by omega) (by omega) h; omega
    have d24 : v 2 (by omega) ≠ v 4 (by omega) := fun h ↦ by
      have := hinj 2 4 (by omega) (by omega) h; omega
    simp only [eAdj] at e1 e2 e4
    omega
  -- a vertex whose preimage is adjacent to a leaf `a` with neighbour `c` is `v c`
  have hleaf (a c : ℕ) (ha : a < n) (hc : c < n) (hac : ∀ p, eAdj p a → p = c) (w : ℕ)
      (hw : w < n) (h : eAdj w (v a ha)) : w = v c hc := by
    obtain ⟨p, hp, hpv⟩ := hpre w hw
    have h1 := (hA p a hp ha).1 (by rw [hpv]; exact h)
    have hpc := hac p h1
    subst hpc
    exact hpv.symm
  have hleaf1 := hleaf 1 3 (by omega) (by omega) (fun p h ↦ by simp only [eAdj] at h; omega)
  have hleaf0 := hleaf 0 2 (by omega) (by omega) (fun p h ↦ by simp only [eAdj] at h; omega)
  have hne (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) : v a ha ≠ v b hb :=
    fun h ↦ hab (hinj a b ha hb h)
  -- the leaf `1` is fixed
  have h1 : v 1 (by omega) = 1 := by
    have e := (hA 1 3 (by omega) (by omega)).2 (by simp [eAdj])
    rw [h3] at e
    simp only [eAdj] at e
    rcases e with e | e | e | e | e | e
    · omega
    · omega
    · exact e.1
    · omega
    · have hv : v 1 (by omega) = 2 := by omega
      have := hleaf1 0 (by omega) (by rw [hv]; simp [eAdj])
      omega
    · have hv : v 1 (by omega) = 4 := by omega
      have := hleaf1 5 (by omega) (by rw [hv]; simp [eAdj])
      omega
  -- `2` and `0` are fixed
  have h2 : v 2 (by omega) = 2 := by
    have e := (hA 2 3 (by omega) (by omega)).2 (by simp [eAdj])
    have d := hne 2 1 (by omega) (by omega) (by omega)
    rw [h3] at e
    rw [h1] at d
    simp only [eAdj] at e
    rcases e with e | e | e | e | e | e
    · omega
    · omega
    · omega
    · omega
    · omega
    · -- `v 2 = 4`: then `v 0 = 5`, whose other neighbour `6` should be `v 2`
      have e0 := (hA 0 2 (by omega) (by omega)).2 (by simp [eAdj])
      have d03 := hne 0 3 (by omega) (by omega) (by omega)
      rw [h3] at d03
      have hv2 : v 2 (by omega) = 4 := by omega
      rw [hv2] at e0
      simp only [eAdj] at e0
      have hv0 : v 0 (by omega) = 5 := by omega
      have := hleaf0 6 (by omega) (by rw [hv0]; simp [eAdj])
      omega
  have h0 : v 0 (by omega) = 0 := by
    have e := (hA 0 2 (by omega) (by omega)).2 (by simp [eAdj])
    have d := hne 0 3 (by omega) (by omega) (by omega)
    rw [h2] at e
    rw [h3] at d
    simp only [eAdj] at e
    omega
  -- the long arm, by induction
  have hall : ∀ k (hk : k < n), v k hk = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases (show k ≤ 3 ∨ 4 ≤ k by omega) with hk3 | hk4
      · interval_cases k
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      · have e := (hA (k - 1) k (by omega) hk).2 (by simp only [eAdj]; omega)
        rw [ih (k - 1) (by omega) (by omega)] at e
        have d := hne k (k - 2) hk (by omega) (by omega)
        rw [ih (k - 2) (by omega) (by omega)] at d
        have d1 := hne k 1 hk (by omega) (by omega)
        have d2 := hne k 2 hk (by omega) (by omega)
        rw [h1] at d1
        rw [h2] at d2
        simp only [eAdj] at e
        omega
  ext i
  exact hall i.val i.isLt

/-- **XXI 7.4.6**: `E_Δ` is trivial for the types `E_7` and `E_8` (and the `E_n`, `n ≥ 7`). -/
theorem natCard_autGroup_E (hP : IsAdjoint P) (hn : 7 ≤ n)
    (h : CartanRoots.HasType (cartan b) (CartanMatrix.E n)) :
    Nat.card (dynkinDiagram P b).autGroup = 1 := by
  rw [natCard_autGroup_of_hasType b hP h, matrixSymmetries_E hn, Subgroup.card_bot]

end TypeE

section Groups

/-- `E_Δ` is the group of symmetries of the Cartan matrix, transported by a numbering `e` of `Δ`. -/
noncomputable def autGroupEquivSymmetries (hP : IsAdjoint P) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (e : Fin n ≃ b.support)
    (he : ∀ i j, cartan b (e i) (e j) = A i j) :
    matrixSymmetries A ≃* (dynkinDiagram P b).autGroup :=
  (e.permCongrHom.subgroupMap (matrixSymmetries A)).trans (MulEquiv.subgroupCongr (by
    ext σ'
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact (permCongr_mem_autGroup_iff b hP e he σ).2 hσ
    · intro h
      refine ⟨e.symm.permCongr σ', ?_, ?_⟩
      · rw [← permCongr_mem_autGroup_iff b hP e he]
        convert h
        ext x
        simp
      · ext x
        simp))

/-- A group of order `2` is `ℤ/2`. -/
lemma nonempty_mulEquiv_zmod_two {G : Type*} [Group G] (h : Nat.card G = 2) :
    Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨mulEquivOfPrimeCardEq h (by simp)⟩

/-- The three ends `0, 2, 3` of the diagram `D₄`. -/
def d4Ends : Fin 3 ≃ {x : Fin 4 // x ≠ 1} where
  toFun i := ⟨![0, 2, 3] i, by fin_cases i <;> decide⟩
  invFun x := if x.1 = 0 then 0 else if x.1 = 2 then 1 else 2
  left_inv := by decide
  right_inv := by decide

lemma range_extendDomainHom_D₄ :
    (Equiv.Perm.extendDomainHom d4Ends).range = matrixSymmetries (CartanMatrix.D 4) := by
  classical
  have hle : (Equiv.Perm.extendDomainHom d4Ends).range ≤ matrixSymmetries (CartanMatrix.D 4) := by
    rintro _ ⟨τ, rfl⟩
    revert τ
    change ∀ τ : Equiv.Perm (Fin 3), (CartanMatrix.D 4).submatrix
      (Equiv.Perm.extendDomainHom d4Ends τ) (Equiv.Perm.extendDomainHom d4Ends τ) =
        CartanMatrix.D 4
    decide
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [natCard_matrixSymmetries, ← Nat.card_congr
    (MonoidHom.ofInjective (Equiv.Perm.extendDomainHom_injective d4Ends)).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm]
  decide

/-- The symmetries of `D₄` are the permutations of its three ends. -/
noncomputable def permThreeEquivSymmetriesD₄ :
    Equiv.Perm (Fin 3) ≃* matrixSymmetries (CartanMatrix.D 4) :=
  (MonoidHom.ofInjective (Equiv.Perm.extendDomainHom_injective d4Ends)).trans
    (MulEquiv.subgroupCongr range_extendDomainHom_D₄)

/-- **XXI 7.4.6**: `E_Δ` is the symmetric group `𝔖₃` for the type `D₄`. -/
theorem nonempty_autGroup_mulEquiv_D₄ (hP : IsAdjoint P)
    (h : CartanRoots.HasType (cartan b) (CartanMatrix.D 4)) :
    Nonempty ((dynkinDiagram P b).autGroup ≃* Equiv.Perm (Fin 3)) := by
  obtain ⟨g, hg, hgA⟩ := h
  exact ⟨(autGroupEquivSymmetries b hP (Equiv.ofBijective g hg) hgA).symm.trans
    permThreeEquivSymmetriesD₄.symm⟩

/-- **XXI 7.4.6**: `E_Δ` is `ℤ/2` for the types `A_n` (`n ≥ 2`), `D_n` (`n ≥ 5`) and `E_6`. -/
theorem nonempty_autGroup_mulEquiv_zmod_two (hP : IsAdjoint P) {n : ℕ}
    (h : (2 ≤ n ∧ CartanRoots.HasType (cartan b) (CartanMatrix.A n)) ∨
      (5 ≤ n ∧ CartanRoots.HasType (cartan b) (CartanMatrix.D n)) ∨
      CartanRoots.HasType (cartan b) (CartanMatrix.E 6)) :
    Nonempty ((dynkinDiagram P b).autGroup ≃* Multiplicative (ZMod 2)) := by
  refine nonempty_mulEquiv_zmod_two ?_
  rcases h with ⟨hn, h⟩ | ⟨hn, h⟩ | h
  · exact natCard_autGroup_A b hP hn h
  · exact natCard_autGroup_D b hP hn h
  · exact natCard_autGroup_E₆ b hP h

end Groups

end SGA.SGA3.ExposeXXI
