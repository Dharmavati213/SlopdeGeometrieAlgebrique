/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.RootLengths
import SGA.SGA3.ExposeXXI.IrreducibleProducts
import SGA.SGA3.ExposeXXI.CartanMatrices
import Mathlib.Combinatorics.SimpleGraph.Basic


/-!
# SGA 3, Exposé XXI, 7.4.1, 7.4.2: Dynkin diagram structures

* `DynkinStructure`: **7.4.1**, a set of linked pairs of distinct elements (a simple graph) and a
  map to `{1, 2, 3}`; `DynkinStructure.IsIso`, the isomorphisms.
* `DynkinStructure.autGroup`: the group `E_Δ` of its automorphisms (7.3.5, 7.4.6; the list of
  these groups for the connected types is not done).
* `dynkinDiagram P b`: **7.4.2**, the Dynkin diagram of a reduced root datum relative to a base:
  distinct simple roots are linked when not orthogonal, each with its length `long` (7.2.6).
* `isDynkinIso_of_isIso`: an isomorphism of these structures is an isomorphism in the sense of
  `IsDynkinIso` (`CartanMatrices`), which `isDynkinIso_iff` compares with the Cartan matrices
  (7.4.3). Linked roots lie in one component, where `ℓ = long · ℓ(α₀)` with one `ℓ(α₀)`.
-/

open Set

namespace SGA.SGA3.ExposeXXI

/-- **XXI 7.4.1**: a Dynkin diagram structure on a finite set `Δ`: a set of pairs of distinct
elements (the linked pairs; a simple graph) and a map from `Δ` to `{1, 2, 3}`. -/
structure DynkinStructure (Δ : Type*) where
  /-- The linked pairs. -/
  linked : SimpleGraph Δ
  /-- The lengths. -/
  length : Δ → ℚ
  length_mem : ∀ a, length a = 1 ∨ length a = 2 ∨ length a = 3

/-- An isomorphism of Dynkin diagram structures. -/
structure DynkinStructure.IsIso {Δ Δ' : Type*} (D : DynkinStructure Δ) (D' : DynkinStructure Δ')
    (u : Δ ≃ Δ') : Prop where
  linked (a b : Δ) : D.linked.Adj a b ↔ D'.linked.Adj (u a) (u b)
  length (a : Δ) : D'.length (u a) = D.length a

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'} [Fintype ι]

omit [Fintype ι] in
/-- Roots of one component have the same component. -/
lemma component_eq_of_mem [Finite ι] {i j : ι} (h : j ∈ component P i) :
    component P j = component P i :=
  congrArg Subtype.val (components_eq_of_mem (s := ⟨component P j, j, rfl⟩)
    (t := ⟨component P i, i, rfl⟩) (mem_component_self j) h)

/-- `ellMin` is constant on a component. -/
lemma ellMin_eq_of_mem {i j : ι} (h : j ∈ component P i) : ellMin P j = ellMin P i := by
  classical
  unfold ellMin
  congr 2
  · exact component_eq_of_mem h

variable [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M']
  [Module.Finite ℤ M']

variable (P) in
/-- **XXI 7.4.2**: the Dynkin diagram of `P` relative to a base `b`: two simple roots are linked
when they are distinct and not orthogonal, and each has its length (7.2.6). -/
noncomputable def dynkinDiagram (b : P.Base) : DynkinStructure b.support where
  linked :=
    { Adj := fun i j ↦ i ≠ j ∧ P.pairing i.1 j.1 ≠ 0
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, pairing_ne_zero_symm h.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  length i := long P i.1
  length_mem i := long_cases i.1

omit [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M']
  [Module.Finite ℤ M'] in
/-- `ellMin` is positive. -/
lemma ellMin_pos (i : ι) : 0 < ellMin P i := by
  obtain ⟨j, -, e, -⟩ := exists_ellMin (P := P) i
  rw [e]
  exact ell_root_pos P j

omit [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M']
  [Module.Finite ℤ M'] in
/-- `ℓ(α) = long(α) ℓ(α₀)`. -/
lemma rootForm_eq_long_mul (i : ι) :
    (P.RootForm (P.root i) (P.root i) : ℚ) = long P i * ellMin P i := by
  have h : (ellMin P i : ℚ) ≠ 0 := by exact_mod_cast (ellMin_pos i).ne'
  rw [long, div_mul_cancel₀ _ h]

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [AddCommGroup N₂] {Q : RootDatum ι₂ M₂ N₂}
  [Fintype ι₂] [Q.IsReduced] [Module.Free ℤ M₂] [Module.Finite ℤ M₂] [Module.Free ℤ N₂]
  [Module.Finite ℤ N₂]

/-- **XXI 7.4.2, 7.4.3**: an isomorphism of the Dynkin diagrams of `P` and `Q` in the sense of
7.4.1 (linked pairs and lengths) is an isomorphism in the sense of `IsDynkinIso` (linked pairs and
quotients of the lengths of linked roots), so it preserves the Cartan matrices
(`isDynkinIso_iff`). -/
theorem isDynkinIso_of_isIso {b : P.Base} {b' : Q.Base} {u : b.support ≃ b'.support}
    (h : (dynkinDiagram P b).IsIso (dynkinDiagram Q b') u) : IsDynkinIso b b' u where
  linked i j := by
    by_cases hij : i = j
    · subst hij
      rw [P.pairing_same, Q.pairing_same]
    · have := h.linked i j
      simp only [dynkinDiagram, ne_eq, hij, not_false_eq_true, true_and,
        u.injective.ne_iff] at this
      exact not_iff_not.mp this
  length i j hp := by
    have hq : Q.pairing (u i).1 (u j).1 ≠ 0 := by
      by_cases hij : i = j
      · subst hij
        rw [Q.pairing_same]
        exact two_ne_zero
      · have := (h.linked i j).mp ⟨hij, hp⟩
        exact this.2
    have hm : ellMin P j.1 = ellMin P i.1 :=
      ellMin_eq_of_mem (mem_component_of_pairing (mem_component_self _) hp)
    have hm' : ellMin Q (u j).1 = ellMin Q (u i).1 :=
      ellMin_eq_of_mem (mem_component_of_pairing (mem_component_self _) hq)
    have li := h.length i
    have lj := h.length j
    simp only [dynkinDiagram] at li lj
    have key : (P.RootForm (P.root i.1) (P.root i.1) : ℚ) *
        Q.RootForm (Q.root (u j).1) (Q.root (u j).1) =
        P.RootForm (P.root j.1) (P.root j.1) * Q.RootForm (Q.root (u i).1) (Q.root (u i).1) := by
      rw [rootForm_eq_long_mul (P := P) i.1, rootForm_eq_long_mul (P := P) j.1,
        rootForm_eq_long_mul (P := Q) (u j).1, rootForm_eq_long_mul (P := Q) (u i).1, li, lj, hm,
        hm']
      ring
    exact_mod_cast key

section Automorphisms

variable {Δ : Type*} (D : DynkinStructure Δ)

/-- **XXI 7.3.5, 7.4.6**: the group `E_Δ` of automorphisms of a Dynkin diagram structure. -/
def DynkinStructure.autGroup : Subgroup (Equiv.Perm Δ) where
  carrier := {u | D.IsIso D u}
  mul_mem' {u v} hu hv :=
    { linked := fun a b ↦ (hv.linked a b).trans (hu.linked (v a) (v b))
      length := fun a ↦ (hu.length (v a)).trans (hv.length a) }
  one_mem' :=
    { linked := fun _ _ ↦ Iff.rfl
      length := fun _ ↦ rfl }
  inv_mem' {u} hu :=
    { linked := fun a b ↦ by
        have := hu.linked (u⁻¹ a) (u⁻¹ b)
        rw [show u (u⁻¹ a) = a from u.apply_symm_apply a, show u (u⁻¹ b) = b from
          u.apply_symm_apply b] at this
        exact this.symm
      length := fun a ↦ by
        have := hu.length (u⁻¹ a)
        rw [show u (u⁻¹ a) = a from u.apply_symm_apply a] at this
        exact this.symm }

/-- Membership in `E_Δ`. -/
lemma DynkinStructure.mem_autGroup (u : Equiv.Perm Δ) : u ∈ D.autGroup ↔ D.IsIso D u := Iff.rfl

end Automorphisms

end SGA.SGA3.ExposeXXI
