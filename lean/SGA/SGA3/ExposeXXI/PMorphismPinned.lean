/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.PMorphismTypes
import SGA.SGA3.ExposeXXI.PinnedRootData


/-!
# SGA 3, Exposé XXI, 7.5.2: the four cases of `p`-morphisms with non-constant `q`

Let `f : R' → R` be a `p`-morphism of irreducible reduced root data, pinned (`IsPinned`: the
simple roots of `R` go to those of `R'`), with `q` not constant.

* `PMorphism.q_mul_rootForm_eq`: `q(α) ℓ(α)` is constant (7.5.2, second sentence, for all pairs).
* `PMorphism.cartan_eq_transpose`: the Cartan matrix of `R'` is the transpose of that of `R`
  (from `q(α) (u(α)^*, u(β)) = q(β) (α^*, β)` and `ℓ(α) (α^*, β) = ℓ(β) (β^*, α)`).
* `PMorphism.hasType_source`: SGA's four cases: `B_n → C_n`, `C_n → B_n`, `F_4 → F_4`,
  `G_2 → G_2` (the arrow from the source's type to the target's), with `p = 2, 2, 2, 3`
  (`PMorphismTypes`).

* `PMorphism.cartan_eq_of_q_eq`: with `q` constant the Cartan matrices are equal (7.5.3).
* `PMorphism.q_eq_mul_of_lt`: with `q` not constant, `q(s) = p q(l)` for `s` shorter than `l`
  (the special rows of the table of 7.5.3).
* `PMorphism.cartan_mul_cartan_eq`: any pinned `p`-morphism preserves the number of links between
  two simple roots; in rank `2` this is 7.5.3's "same type".

SGA's further remark (that the composites are the `p`-morphisms of 6.8.6) and the table of 7.5.3
are not formalized.
-/

open Matrix

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [P.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M] [Module.Finite ℤ M']
  {ι₁ M₁ N₁ : Type*} [AddCommGroup M₁] [AddCommGroup N₁] {R₁ : RootDatum ι₁ M₁ N₁} {p : ℕ}
  [Fintype ι] [Finite ι₁] [Module.Free ℤ M₁] [Module.Free ℤ N₁]

/-- **XXI 7.5.2**: if `q` is not constant, `q(α) ℓ(α)` is constant. -/
theorem PMorphism.q_mul_rootForm_eq (f : PMorphism R₁ P p) (hp : 0 < p)
    (hP : IsIrreducibleDatum P) {i₀ j₀ : ι} (hne : f.q i₀ ≠ f.q j₀) (i : ι) :
    (f.q i : ℤ) * P.RootForm (P.root i) (P.root i) =
      f.q i₀ * P.RootForm (P.root i₀) (P.root i₀) := by
  by_cases h : f.q i = f.q i₀
  · have h1 : f.q i ≠ f.q j₀ := h ▸ hne
    rw [(f.p_eq_two_or_three hp hP h1).2, (f.p_eq_two_or_three hp hP hne).2]
  · exact (f.p_eq_two_or_three hp hP h).2

omit [P.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M] [Module.Finite ℤ M']
  [Fintype ι] [Finite ι₁] [Module.Free ℤ M₁] [Module.Free ℤ N₁] in
/-- A pinned `p`-morphism takes the simple roots of the target to simple roots of the source. -/
lemma PMorphism.indexEquiv_mem_of_isPinned {f : PMorphism R₁ P p} {b₁ : R₁.Base} {b : P.Base}
    (hpin : f.IsPinned b₁ b) (i : b.support) : f.indexEquiv i ∈ b₁.support := by
  unfold PMorphism.IsPinned at hpin
  rw [← Finset.mem_coe, ← hpin]
  exact Set.mem_image_of_mem _ i.2

omit [Fintype ι] in
/-- **XXI 7.5.2**: for a `p`-morphism of pinned root data with `q` not constant, the Cartan
matrix of the source is the transpose of that of the target. -/
theorem PMorphism.cartan_eq_transpose [Finite ι] (f : PMorphism R₁ P p) (hp : 0 < p)
    (hP : IsIrreducibleDatum P) (b₁ : R₁.Base) (b : P.Base) (hpin : f.IsPinned b₁ b)
    {i₀ j₀ : ι} (hne : f.q i₀ ≠ f.q j₀) (i j : b.support) :
    cartan b₁ ⟨f.indexEquiv i, PMorphism.indexEquiv_mem_of_isPinned hpin i⟩
      ⟨f.indexEquiv j, PMorphism.indexEquiv_mem_of_isPinned hpin j⟩ = cartan b j i := by
  have := Fintype.ofFinite ι
  have e1 := f.q_mul_pairing i j
  have e2 := f.q_mul_rootForm_eq hp hP hne i
  have e3 := f.q_mul_rootForm_eq hp hP hne j
  have e4 := ell_mul_cartan_symm b i j
  rw [cartan_apply, cartan_apply] at e4 ⊢
  have hq : (0 : ℤ) < f.q i := by exact_mod_cast f.q_pos hp i
  have hℓ : (0 : ℤ) < P.RootForm (P.root i) (P.root i) := ell_root_pos P i
  have key : ((f.q i : ℤ) * P.RootForm (P.root i) (P.root i)) *
      R₁.pairing (f.indexEquiv j) (f.indexEquiv i) =
      ((f.q i : ℤ) * P.RootForm (P.root i) (P.root i)) * P.pairing i j := by
    have e1' : (f.q i : ℤ) * R₁.pairing (f.indexEquiv j) (f.indexEquiv i) =
        f.q j * P.pairing j i := by exact_mod_cast e1
    calc ((f.q i : ℤ) * P.RootForm (P.root i) (P.root i)) *
          R₁.pairing (f.indexEquiv j) (f.indexEquiv i)
        = P.RootForm (P.root i) (P.root i) * (f.q j * P.pairing j i) := by rw [← e1']; ring
      _ = f.q j * (P.RootForm (P.root i) (P.root i) * P.pairing j i) := by ring
      _ = f.q j * (P.RootForm (P.root j) (P.root j) * P.pairing i j) := by rw [e4]
      _ = ((f.q j : ℤ) * P.RootForm (P.root j) (P.root j)) * P.pairing i j := by ring
      _ = ((f.q i : ℤ) * P.RootForm (P.root i) (P.root i)) * P.pairing i j := by rw [e2, e3]
  exact mul_left_cancel₀ (mul_pos hq hℓ).ne' key

omit [Fintype ι] in
/-- **XXI 7.5.2**: if the target of a pinned `p`-morphism with `q` not constant has type `A`, the
source has type `Aᵀ`. -/
theorem PMorphism.hasType_transpose [Finite ι] (f : PMorphism R₁ P p) (hp : 0 < p)
    (hP : IsIrreducibleDatum P) (b₁ : R₁.Base) (b : P.Base) (hpin : f.IsPinned b₁ b)
    {i₀ j₀ : ι} (hne : f.q i₀ ≠ f.q j₀) {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ}
    (h : CartanRoots.HasType (cartan b) A) : CartanRoots.HasType (cartan b₁) Aᵀ := by
  obtain ⟨g, hg, hgA⟩ := h
  refine ⟨fun k ↦ ⟨f.indexEquiv (g k), PMorphism.indexEquiv_mem_of_isPinned hpin (g k)⟩,
    ⟨fun k l hkl ↦ hg.1 (Subtype.ext (f.indexEquiv.injective (congrArg Subtype.val hkl))),
      fun x ↦ ?_⟩, fun k l ↦ ?_⟩
  · have hx : (x : ι₁) ∈ f.indexEquiv '' (b.support : Set ι) := by
      rw [show f.indexEquiv '' (b.support : Set ι) = b₁.support from hpin]
      exact x.2
    obtain ⟨y, hy, hyx⟩ := hx
    obtain ⟨k, hk⟩ := hg.2 ⟨y, hy⟩
    refine ⟨k, Subtype.ext ?_⟩
    change f.indexEquiv (g k : ι) = x
    rw [hk]
    exact hyx
  · rw [f.cartan_eq_transpose hp hP b₁ b hpin hne, hgA, Matrix.transpose_apply]

lemma hasType_transpose_F₄ : CartanRoots.HasType CartanMatrix.F₄ᵀ CartanMatrix.F₄ :=
  ⟨Fin.rev, Fin.rev_bijective, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

lemma hasType_transpose_G₂ : CartanRoots.HasType CartanMatrix.G₂ᵀ CartanMatrix.G₂ :=
  ⟨Fin.rev, Fin.rev_bijective, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

omit [Fintype ι] in
/-- **XXI 7.5.2**, the four cases: for a `p`-morphism of pinned irreducible reduced root data with
`q` not constant, if the target is of type `B_n` the source is of type `C_n`, and conversely; if
it is of type `F_4` or `G_2`, so is the source. -/
theorem PMorphism.hasType_source [Finite ι] (f : PMorphism R₁ P p) (hp : 0 < p)
    (hP : IsIrreducibleDatum P)
    (b₁ : R₁.Base) (b : P.Base) (hpin : f.IsPinned b₁ b) {i₀ j₀ : ι} (hne : f.q i₀ ≠ f.q j₀) :
    (∀ n, CartanRoots.HasType (cartan b) (CartanMatrix.B n) →
      CartanRoots.HasType (cartan b₁) (CartanMatrix.C n)) ∧
    (∀ n, CartanRoots.HasType (cartan b) (CartanMatrix.C n) →
      CartanRoots.HasType (cartan b₁) (CartanMatrix.B n)) ∧
    (CartanRoots.HasType (cartan b) CartanMatrix.F₄ →
      CartanRoots.HasType (cartan b₁) CartanMatrix.F₄) ∧
    (CartanRoots.HasType (cartan b) CartanMatrix.G₂ →
      CartanRoots.HasType (cartan b₁) CartanMatrix.G₂) := by
  refine ⟨fun n h ↦ ?_, fun n h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using f.hasType_transpose hp hP b₁ b hpin hne h
  · simpa using f.hasType_transpose hp hP b₁ b hpin hne h
  · exact (f.hasType_transpose hp hP b₁ b hpin hne h).trans hasType_transpose_F₄
  · exact (f.hasType_transpose hp hP b₁ b hpin hne h).trans hasType_transpose_G₂

omit [P.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M] [Module.Finite ℤ M']
  [Fintype ι] [Finite ι₁] [Module.Free ℤ M₁] [Module.Free ℤ N₁] in
/-- **XXI 7.5.3**: for a pinned `p`-morphism with `q` constant, the Cartan matrices of the source
and of the target are the same. With `cartan_eq_transpose`, a `p`-morphism of pinned irreducible
data preserves the Cartan matrix up to transposition. -/
theorem PMorphism.cartan_eq_of_q_eq (f : PMorphism R₁ P p) (hp : 0 < p) (b₁ : R₁.Base)
    (b : P.Base) (hpin : f.IsPinned b₁ b) (hq : ∀ i j, f.q i = f.q j) (i j : b.support) :
    cartan b₁ ⟨f.indexEquiv i, PMorphism.indexEquiv_mem_of_isPinned hpin i⟩
      ⟨f.indexEquiv j, PMorphism.indexEquiv_mem_of_isPinned hpin j⟩ = cartan b i j := by
  have e1 := f.q_mul_pairing i j
  rw [hq i j] at e1
  rw [cartan_apply, cartan_apply]
  have hq0 : (0 : ℤ) < f.q j := by exact_mod_cast f.q_pos hp j
  have e1' : (f.q j : ℤ) * R₁.pairing (f.indexEquiv j) (f.indexEquiv i) =
      f.q j * P.pairing j i := by
    exact_mod_cast e1
  exact mul_left_cancel₀ hq0.ne' e1'

omit [P.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M] [Module.Finite ℤ M']
  [Fintype ι] [Finite ι₁] [Module.Free ℤ M₁] [Module.Free ℤ N₁] in
/-- **XXI 7.5.3**: a pinned `p`-morphism preserves the number of links between two simple roots,
`(α^*, β)(β^*, α)` (the Coxeter graph). In semisimple rank `2` this number (`0, 1, 2, 3`)
determines the type (`A_1 × A_1`, `A_2`, `B_2`, `G_2`), so source and target have the same type. -/
theorem PMorphism.cartan_mul_cartan_eq (f : PMorphism R₁ P p) (hp : 0 < p) (b₁ : R₁.Base)
    (b : P.Base) (hpin : f.IsPinned b₁ b) (i j : b.support) :
    cartan b₁ ⟨f.indexEquiv i, PMorphism.indexEquiv_mem_of_isPinned hpin i⟩
        ⟨f.indexEquiv j, PMorphism.indexEquiv_mem_of_isPinned hpin j⟩ *
      cartan b₁ ⟨f.indexEquiv j, PMorphism.indexEquiv_mem_of_isPinned hpin j⟩
        ⟨f.indexEquiv i, PMorphism.indexEquiv_mem_of_isPinned hpin i⟩ =
      cartan b i j * cartan b j i := by
  have e1 := f.q_mul_pairing i j
  have e2 := f.q_mul_pairing j i
  rw [cartan_apply, cartan_apply, cartan_apply, cartan_apply]
  have hqi : (0 : ℤ) < f.q i := by exact_mod_cast f.q_pos hp i
  have hqj : (0 : ℤ) < f.q j := by exact_mod_cast f.q_pos hp j
  have e1' : (f.q i : ℤ) * R₁.pairing (f.indexEquiv j) (f.indexEquiv i) =
      f.q j * P.pairing j i := by exact_mod_cast e1
  have e2' : (f.q j : ℤ) * R₁.pairing (f.indexEquiv i) (f.indexEquiv j) =
      f.q i * P.pairing i j := by exact_mod_cast e2
  have key : ((f.q i : ℤ) * f.q j) * (R₁.pairing (f.indexEquiv j) (f.indexEquiv i) *
      R₁.pairing (f.indexEquiv i) (f.indexEquiv j)) =
      ((f.q i : ℤ) * f.q j) * (P.pairing j i * P.pairing i j) := by
    calc ((f.q i : ℤ) * f.q j) * (R₁.pairing (f.indexEquiv j) (f.indexEquiv i) *
          R₁.pairing (f.indexEquiv i) (f.indexEquiv j))
        = ((f.q i : ℤ) * R₁.pairing (f.indexEquiv j) (f.indexEquiv i)) *
          ((f.q j : ℤ) * R₁.pairing (f.indexEquiv i) (f.indexEquiv j)) := by ring
      _ = (f.q j * P.pairing j i) * (f.q i * P.pairing i j) := by rw [e1', e2']
      _ = ((f.q i : ℤ) * f.q j) * (P.pairing j i * P.pairing i j) := by ring
  exact mul_left_cancel₀ (mul_pos hqi hqj).ne' key

/-- **XXI 7.5.3**, the table in a form without types: for a `p`-morphism with `q` not constant, if
`s` is shorter than `l` then `q(s) = p q(l)` (so `ℓ(l) = p ℓ(s)`; the rows `B_2, p = 2` and
`G_2, p = 3`). -/
theorem PMorphism.q_eq_mul_of_lt (f : PMorphism R₁ P p) (hp : 0 < p) (hP : IsIrreducibleDatum P)
    {i₀ j₀ : ι} (hne : f.q i₀ ≠ f.q j₀) {s l : ι}
    (hlt : P.RootForm (P.root s) (P.root s) < P.RootForm (P.root l) (P.root l)) :
    f.q s = p * f.q l := by
  have hqℓ : (f.q s : ℤ) * P.RootForm (P.root s) (P.root s) =
      f.q l * P.RootForm (P.root l) (P.root l) :=
    (f.q_mul_rootForm_eq hp hP hne s).trans (f.q_mul_rootForm_eq hp hP hne l).symm
  have hpos : (0 : ℤ) < P.RootForm (P.root s) (P.root s) := ell_root_pos P s
  have hp23 := (f.p_eq_two_or_three hp hP hne).1
  have key (r : ℕ) (hr : P.RootForm (P.root l) (P.root l) = r * P.RootForm (P.root s) (P.root s)) :
      f.q s = r * f.q l := by
    rw [hr] at hqℓ
    have : (f.q s : ℤ) = r * f.q l :=
      mul_right_cancel₀ hpos.ne' (by rw [hqℓ]; ring)
    exact_mod_cast this
  rcases ell_cases hP s l with h | h | h | h | h
  · exact absurd h hlt.ne
  · linarith
  · linarith
  · have h2 := key 2 (by exact_mod_cast h)
    rcases hp23 with rfl | rfl
    · exact h2
    · exact absurd ⟨f.q l, h2⟩ (not_two_dvd_three_pow (f.exponent s))
  · have h3 := key 3 (by exact_mod_cast h)
    rcases hp23 with rfl | rfl
    · exact absurd ⟨f.q l, h3⟩ (not_three_dvd_two_pow (f.exponent s))
    · exact h3

end SGA.SGA3.ExposeXXI
