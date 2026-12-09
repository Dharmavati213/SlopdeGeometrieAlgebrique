/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.WeylChambers
import SGA.SGA3.ExposeXXI.ChamberWalls
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# SGA 3, Exposé XXI, 3.6.9 (ii), the end: the walls of a Weyl chamber

`V = M →ₗ[ℤ] ℝ`, for `M` free of finite rank. The simple roots of a base `Δ`, as linear forms on `V`
(`evalForm`), are linearly independent over `ℝ` (`linearIndependent_evalForm_root`: integer
coordinates, and mathlib's `linearIndependent_algebraMap_comp_iff` for `ℤ → ℝ`). So 3.6.5
(`isWall_ker_iff`) applies to `𝒞(𝒫(Δ)) = {x | α(x) > 0, α ∈ Δ}`: its walls are the hyperplanes
`α⁻¹(0)`, `α ∈ Δ` (`isWall_chamber_iff`), and `α⁻¹(0) ∩ 𝒞̄` is the closure of the face of `α`
(`ker_inter_closure_chamber`). The topology of `V` is any Hausdorff topological vector space
structure.
-/

open Set Module

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

/-- Evaluation at an element of `M`, as a linear form on `V = M →ₗ[ℤ] ℝ`. -/
def evalForm (m : M) : Dual ℝ (M →ₗ[ℤ] ℝ) where
  toFun x := x m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalForm_apply (m : M) (x : M →ₗ[ℤ] ℝ) : evalForm m x = x m := rfl

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The simple roots, as linear forms on `V = M →ₗ[ℤ] ℝ`, are linearly independent over `ℝ`. -/
theorem linearIndependent_evalForm_root (b : P.Base) :
    LinearIndependent ℝ (fun i : b.support ↦ evalForm (P.root i)) := by
  classical
  let e := Module.Free.chooseBasis ℤ M
  let a : b.support → Module.Free.ChooseBasisIndex ℤ M → ℤ := fun i k ↦ e.repr (P.root i) k
  have ha : LinearIndependent ℤ a := by
    have h1 : LinearIndependent ℤ (fun i : b.support ↦ P.root i) := b.linearIndepOn_root
    exact h1.map' (e.repr.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ _)).toLinearMap
      (LinearEquiv.ker _)
  have ha' : LinearIndependent ℝ (fun i ↦ algebraMap ℤ ℝ ∘ a i) :=
    linearIndependent_algebraMap_comp_iff.2 ha
  rw [linearIndependent_iff'] at ha' ⊢
  intro s c hc i hi
  refine ha' s c ?_ i hi
  ext k
  have := congrArg (fun φ : Dual ℝ (M →ₗ[ℤ] ℝ) ↦ φ (e.constr ℝ (Pi.single k 1))) hc
  simpa [a, Basis.constr_apply, Finsupp.sum, Pi.single_apply, Finset.sum_apply] using this

instance finiteDimensional_intLinearMap_real : FiniteDimensional ℝ (M →ₗ[ℤ] ℝ) :=
  LinearEquiv.finiteDimensional ((Module.Free.chooseBasis ℤ M).constr ℝ)

/-- **XXI.3.6.9 (ii)**, the end: for a base `Δ`, the walls of the Weyl chamber `𝒞(𝒫(Δ))` are the
hyperplanes `α⁻¹(0)`, `α ∈ Δ` (3.6.5 applied to the independent forms `α ∈ Δ`). The topology of
`V = M →ₗ[ℤ] ℝ` is any Hausdorff topological vector space structure (they are all the same). -/
theorem isWall_chamber_iff (b : P.Base) [TopologicalSpace (M →ₗ[ℤ] ℝ)]
    [IsTopologicalAddGroup (M →ₗ[ℤ] ℝ)] [ContinuousSMul ℝ (M →ₗ[ℤ] ℝ)] [T2Space (M →ₗ[ℤ] ℝ)]
    (φ : Dual ℝ (M →ₗ[ℤ] ℝ)) :
    IsWall (chamber P b.support) (LinearMap.ker φ) ↔
      ∃ i ∈ b.support, LinearMap.ker φ = LinearMap.ker (evalForm (P.root i)) := by
  have hch : chamber P b.support = formChamber (fun i : b.support ↦ evalForm (P.root i)) := by
    ext x
    simp [chamber, formChamber]
  rw [hch, isWall_ker_iff _ (linearIndependent_evalForm_root b)]
  simp

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The Weyl chamber `𝒞(𝒫(Δ))` is the chamber of the forms `α ∈ Δ`. -/
theorem chamber_eq_formChamber (b : P.Base) :
    chamber P b.support = formChamber (fun i : b.support ↦ evalForm (P.root i)) := by
  ext x
  simp [chamber, formChamber]

/-- **XXI.3.6.9 (ii)** with 3.6.6, the faces: for `α ∈ Δ`, `α⁻¹(0) ∩ 𝒞̄` is the closure of the face
`{x | α(x) = 0, β(x) > 0 for β ∈ Δ, β ≠ α}`. -/
theorem ker_inter_closure_chamber (b : P.Base) [TopologicalSpace (M →ₗ[ℤ] ℝ)]
    [IsTopologicalAddGroup (M →ₗ[ℤ] ℝ)] [ContinuousSMul ℝ (M →ₗ[ℤ] ℝ)] [T2Space (M →ₗ[ℤ] ℝ)]
    (i : b.support) :
    (LinearMap.ker (evalForm (P.root i)) : Set (M →ₗ[ℤ] ℝ)) ∩ closure (chamber P b.support) =
      closure (formFace (fun j : b.support ↦ evalForm (P.root j)) i) := by
  rw [chamber_eq_formChamber]
  exact ker_inter_closure_formChamber _ (linearIndependent_evalForm_root b) i

end SGA.SGA3.ExposeXXI
