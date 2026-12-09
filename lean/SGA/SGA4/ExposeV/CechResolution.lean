/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicCriterion

/-!
# SGA 4 V 1.10, 1.11 for sheaves: the Čech complex of an epimorphism resolves `ℤ_K`

`(C, J)` is a small site. For a locally surjective map `g : K' → K` of presheaves of sets (for
instance an epimorphism of sheaves, or the sum of an epimorphic family, 1.10), the complex
`⋯ → ℤ[K' ×_K K'] → ℤ[K']` of free abelian sheaves resolves `ℤ_K`:

* `cechChain_exactAt_succ`: it is exact in positive degrees;
* `cechOpcyclesZeroIso`: in degree `0` its cokernel is `ℤ_K`.

Both are in Stacks. Missing: a ring `A` of the topos in place of `ℤ` (SGA: `A_H = ℤ_H ⊗ A`).
-/

namespace SGA.SGA4.ExposeV

/-- **V.1.11**, positive degrees, for sheaves and `A = ℤ`: the free abelian sheaf complex of the
Čech nerve of a locally surjective map is exact in degrees `≥ 1`. -/
alias cechChain_exactAt_succ := Stacks.Cohomology.exactAt_cechNerveFreeChainComplex

/-- **V.1.11**, degree `0`, for sheaves and `A = ℤ`: the cokernel of `ℤ[K' ×_K K'] → ℤ[K']` is
`ℤ_K`. -/
noncomputable alias cechOpcyclesZeroIso := Stacks.Cohomology.cechOpcyclesZeroIso

end SGA.SGA4.ExposeV
