/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.Decomposition
import SGA.SGA3.ExposeXXI.ClosedSets


/-!
# SGA 3, Exposé XXI, 7.2.1, 7.2.6: the length of a root

`Decomposition` states 7.2.2–7.2.5 with `ℓ(α) = P.RootForm (P.root i) (P.root i)` in place of
`long(α)`. Here SGA's length itself.

* `rootForm_subDatum_component`: `ℓ` computed in the irreducible component of `α` (the subdatum
  `component P i`) is `ℓ` computed in `P`: the coroots of the other components are orthogonal to
  `α`.
* `long`: **7.2.1, 7.2.6**, `long(α) = ℓ(α) / ℓ(α₀)` with `α₀` of smallest `ℓ` in the irreducible
  component of `α` (`ellMin`).
* `long_cases`: **7.2.3** with 7.2.6, every root of a reduced datum has length `1`, `2` or `3`.
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'} [Fintype ι]

omit [Fintype ι] in
/-- The stability of the irreducible component of `i`. -/
lemma isStable_component [Finite ι] (i : ι) : IsStable P (component P i) :=
  stable_of_isClosedSet (isSplitting_component i).isClosedSet
    (isSplitting_component i).isSymmetricSet

open Classical in
/-- `ℓ` in the irreducible component of `i` is `ℓ` in `P` (the roots of other components are
orthogonal to it). -/
lemma rootForm_subDatum_component (i : ι) (j : component P i) :
    (subDatum (component P i) (isStable_component i)).RootForm
        ((subDatum (component P i) (isStable_component i)).root j)
        ((subDatum (component P i) (isStable_component i)).root j) =
      P.RootForm (P.root j) (P.root j) := by
  rw [RootPairing.rootForm_apply_apply, RootPairing.rootForm_apply_apply]
  have hz (k : ι) (hk : k ∉ component P i) :
      P.coroot' k (P.root j) * P.coroot' k (P.root j) = 0 := by
    rw [RootPairing.root_coroot'_eq_pairing, (isSplitting_component i).pairing_eq_zero j.2 hk,
      zero_mul]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k ↦ k ∈ component P i)]
  have h0 : ∑ k : {k // k ∉ component P i},
      P.coroot' k.1 (P.root j) * P.coroot' k.1 (P.root j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hz k.1 k.2
  rw [h0, add_zero]
  rfl

open Classical in
variable (P) in
/-- The smallest value of `ℓ` on the irreducible component of `i`. -/
noncomputable def ellMin (i : ι) : ℤ :=
  (Finset.univ.filter (· ∈ component P i)).inf' ⟨i, by simp [mem_component_self]⟩
    fun j ↦ P.RootForm (P.root j) (P.root j)

variable (P) in
/-- **XXI 7.2.1, 7.2.6**: the length `long(α) = ℓ(α) / ℓ(α₀)` of a root, `α₀` a root of smallest
`ℓ` in the irreducible component of `α`. -/
noncomputable def long (i : ι) : ℚ := (P.RootForm (P.root i) (P.root i) : ℚ) / ellMin P i

open Classical in
/-- `ellMin` is attained, at a root of the component. -/
lemma exists_ellMin (i : ι) : ∃ j ∈ component P i,
    ellMin P i = P.RootForm (P.root j) (P.root j) ∧
      ∀ k ∈ component P i, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root k) (P.root k) := by
  obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ.filter (· ∈ component P i))
    ⟨i, by simp [mem_component_self]⟩ fun j ↦ P.RootForm (P.root j) (P.root j)
  refine ⟨j, (Finset.mem_filter.mp hj).2, e, fun k hk ↦ ?_⟩
  rw [← e]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

variable [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M']
  [Module.Finite ℤ M']

/-- **XXI 7.2.3**, with 7.2.6: in a reduced root datum, every root has length `1`, `2` or `3`. -/
theorem long_cases (i : ι) : long P i = 1 ∨ long P i = 2 ∨ long P i = 3 := by
  classical
  obtain ⟨j, hj, e, hmin⟩ := exists_ellMin (P := P) i
  have hQ := isIrreducibleDatum_component (P := P) i
  have hc := ell_cases hQ ⟨i, mem_component_self i⟩ ⟨j, hj⟩
  simp only [rootForm_subDatum_component] at hc
  have hpos := ell_root_pos P j
  have hle := hmin i (mem_component_self i)
  rw [long, e]
  have hpos' : (0 : ℚ) < P.RootForm (P.root j) (P.root j) := by exact_mod_cast hpos
  rcases hc with h | h | h | h | h
  · left; rw [h, div_self hpos'.ne']
  · right; left; rw [h]; push_cast; field_simp
  · right; right; rw [h]; push_cast; field_simp
  · exfalso; omega
  · exfalso; omega

end SGA.SGA3.ExposeXXI
