/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import SGA.Foundations.RootSystem.BaseChange

/-!
# SGA 3, Exposé XXI, §1: root data

A root datum is mathlib's `RootDatum ι M M'`: a root pairing over `ℤ`. Its roots and coroots are
families indexed by the same finite set `ι`. In SGA the roots are a finite subset `R` of `M`, with a
map `R → M^*`. In mathlib the coroots are pairwise distinct by definition; SGA deduces this from the
axioms (1.1.4).

* 1.1.1: the extension of scalars from `ℤ` to `ℚ` (`rationalRootPairing`).
* 1.1.2, 1.1.3, 1.1.5, 1.1.9, 1.1.11.
* 1.2.1, formulas (8), (9), (10); 1.2.4; 1.2.9 and 1.2.10 for simple reflections.

Missing: the rest of the exposé; see `notes/topics/sga3-open-items.md`.
-/

open TensorProduct

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (P : RootDatum ι M M') (i j : ι)

section Axioms

/-- XXI.1.1.1: the root pairing over `ℚ`, between `V = M ⊗ ℚ` and `V^* = M^* ⊗ ℚ`, defined by a root
datum. -/
noncomputable def rationalRootPairing [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M']
    [Module.Finite ℤ M'] : RootPairing ι ℚ (ℚ ⊗[ℤ] M) (ℚ ⊗[ℤ] M') :=
  P.extendScalars ℚ

/-- XXI.1.1.1, formula (1): `s_α(x) = x - ⟨α^*, x⟩ α`. -/
theorem reflection_apply (x : M) :
    P.reflection i x = x - P.toLinearMap x (P.coroot i) • P.root i :=
  P.reflection_apply i x

/-- XXI.1.1.2, formula (2): `s_α s_α = id`. -/
theorem reflection_reflection (x : M) : P.reflection i (P.reflection i x) = x :=
  P.reflection_same i x

/-- XXI.1.1.2, formula (3): `s_α(α) = -α`. -/
theorem reflection_root_self : P.reflection i (P.root i) = -P.root i :=
  P.reflection_apply_self i

/-- XXI.1.1.3: `R = -R`. -/
theorem exists_root_eq_neg : ∃ i' : ι, P.root i' = -P.root i :=
  ⟨P.reflectionPerm i i, by rw [P.root_reflectionPerm, P.reflection_apply_self]⟩

/-- XXI.1.1.3: `0` is not a root. -/
theorem root_ne_zero : P.root i ≠ 0 := P.ne_zero i

/-- XXI.1.1.3: `0` is not a coroot. -/
theorem coroot_ne_zero : P.coroot i ≠ 0 := P.ne_zero' i

/-- XXI.1.1.5: the dual root datum. -/
def dual : RootDatum ι M' M := P.flip

/-- XXI.1.1.9, formula (4), in `M` and `M^*` (SGA: in `V` and `V^*`): `(s_α^*(u), s_α(x)) = (u, x)`.
-/
theorem reflection_coreflection (x : M) (u : M') :
    P.toLinearMap (P.reflection i x) (P.coreflection i u) = P.toLinearMap x u := by
  have h : P.toLinearMap (P.reflection i (P.reflection i x)) u =
      P.toLinearMap (P.reflection i x) (P.coreflection i u) :=
    LinearMap.congr_fun (LinearMap.congr_fun (P.reflection_dualMap_eq_coreflection i) u)
      (P.reflection i x)
  rw [← h, P.reflection_same]

/-- XXI.1.2.10, for a reflection `w = s_β`: `s_β s_α s_β = s_{s_β(α)}`. -/
theorem reflection_conj :
    P.reflection (P.reflectionPerm i j) = P.reflection i * P.reflection j * (P.reflection i)⁻¹ := by
  rw [P.reflection_reflectionPerm, P.reflection_inv]

/-- XXI.1.2.9, for a reflection `w = s_β`: `s_β(α^*) = s_β(α)^*`. -/
theorem coreflection_coroot : P.coreflection i (P.coroot j) = P.coroot (P.reflectionPerm i j) :=
  (P.coroot_reflectionPerm i j).symm

end Axioms

section CanonicalForm

variable [Fintype ι]

/-- XXI.1.2.1, formula (6): the map `p(x) = ∑ (α^*, x) α^*`. -/
noncomputable def p : M →ₗ[ℤ] M' := P.Polarization

theorem p_apply (x : M) : p P x = ∑ i, P.toLinearMap x (P.coroot i) • P.coroot i :=
  P.Polarization_apply x

/-- XXI.1.2.1, formula (7), first part: `ℓ(x) ≥ 0`, where `ℓ(x) = (p(x), x)`. Here `ℓ(x)` is written
`P.RootForm x x`. -/
theorem ell_nonneg (x : M) : 0 ≤ P.RootForm x x := by
  rw [P.rootForm_apply_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- XXI.1.2.1, formula (7), second part: `ℓ(α) > 0` for a root `α`. -/
theorem ell_root_pos : 0 < P.RootForm (P.root i) (P.root i) := by
  rw [P.rootForm_apply_apply]
  refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
  rw [P.root_coroot'_eq_pairing, P.pairing_same]
  norm_num

/-- XXI.1.2.1, formula (8), for a reflection `w = s_α`: `(p(s_α x), s_α y) = (p(x), y)`. -/
theorem rootForm_reflection (x y : M) :
    P.RootForm (P.reflection i x) (P.reflection i y) = P.RootForm x y :=
  P.rootForm_reflection_reflection_apply i x y

/-- XXI.1.2.1, formula (9): the form `(p(x), y)` is symmetric. -/
theorem rootForm_comm (x y : M) : P.RootForm x y = P.RootForm y x := by
  rw [P.rootForm_apply_apply, P.rootForm_apply_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- XXI.1.2.1, formula (10): `ℓ(α) α^* = 2 p(α)`. -/
theorem ell_smul_coroot : P.RootForm (P.root i) (P.root i) • P.coroot i = 2 • p P (P.root i) :=
  P.rootForm_self_smul_coroot i

end CanonicalForm

end SGA.SGA3.ExposeXXI
