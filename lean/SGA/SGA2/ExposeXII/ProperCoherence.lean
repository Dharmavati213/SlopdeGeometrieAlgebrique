/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.Finiteness
import SGA.Foundations.Cohomology.TruncatedLeray

/-!
# SGA 2, Exposé XII, 5.1: coherence of the direct images along `f ∘ g`, `f` proper

SGA 2 XII.5.1: let `f : X → S` be proper, `S` locally noetherian, `U ⊆ X` open with inclusion
`g`, `h = f ∘ g` and `F` an `𝒪_U`-module. If `Rⁱ g_* F` is coherent for `i ≤ n`, then `Rⁱ h_* F`
is coherent for `i ≤ n`. SGA's proof is the Leray spectral sequence and the coherence of the
`Rᵖ f_*` of coherent modules; here it is the truncated Leray argument
`AlgebraicGeometry.isCoherent_rightDerived_comp_of_isProper`
(`SGA.Foundations.Cohomology.TruncatedLeray`: truncation triangles in `D(𝒪_X)`,
[Stacks, Tags 0D5T, 02O5]).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA2.ExposeXII

/-- **SGA 2 XII.5.1** (`ProperCoherenceStatement`): let `f : X → S` be a proper morphism of
schemes with `S` locally noetherian, `U ⊆ X` open with inclusion `g : U → X`, `h = g ≫ f`, `F` an
`𝒪_U`-module and `n ≥ 0`. If `Rⁱ g_* F` is coherent for every `i ≤ n`, then `Rⁱ h_* F` is
coherent for every `i ≤ n`. (SGA's `n` is an integer; for `n < 0` there is nothing to prove.) -/
theorem properCoherenceStatement : ProperCoherenceStatement.{u} := by
  intro X S _ f _ U F n h
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact isCoherent_rightDerived_comp_of_isProper f U.ι F n h

end SGA.SGA2.ExposeXII
