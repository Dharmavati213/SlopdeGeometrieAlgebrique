/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.LocalCohomologySheaf

/-!
# SGA 2, Exposé XII, §5: universal finiteness conditions for a non-proper morphism

SGA 2 XII.5.1: let `f : X → S` be proper, `S` locally noetherian, `U ⊆ X` open with inclusion
`g : U → X`, `h = f ∘ g` and `F` an `𝒪_U`-module. If `Rⁱg_*F` is coherent for `i ≤ n`, then
`Rⁱh_*F` is coherent for `i ≤ n`. SGA's proof is the Leray spectral sequence
`Rᵖf_*Rᵠg_*F ⇒ Rᵖ⁺ᵠh_*F` and the coherence of the `Rᵖf_*` of coherent modules (EGA III 3.2.1,
[Stacks, Tag 0D0B] in the derived form). It is recorded here as `ProperCoherenceStatement` and
proved as `properCoherenceStatement` in `SGA.SGA2.ExposeXII.ProperCoherence`, by the truncated
Leray argument `AlgebraicGeometry.isCoherent_rightDerived_comp_of_isProper`
(`SGA.Foundations.Cohomology.TruncatedLeray`).

XII.5.2–5.11 (graded finiteness over `𝒮`, Rees algebras, the universal coherence of `Rⁿg'_*` and
its consequences for the Lefschetz conditions) are not formalized; the Stacks Project has the
proper case `U = X` of 5.3 a) and 5.8 ([Stacks, Tag 0B5Q], [Stacks, Tag 0897],
[Stacks, Tag 08AW]).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA2.ExposeXII

/-- XII.5.1 (proved as `properCoherenceStatement` in `SGA.SGA2.ExposeXII.ProperCoherence`):
let `f : X → S` be a proper morphism of schemes with `S` locally
noetherian, `U ⊆ X` open with inclusion `g : U → X`, `h = g ≫ f : U → S`, `F` an `𝒪_U`-module and
`n` an integer. If `Rⁱg_*F` is coherent for every `i ≤ n`, then `Rⁱh_*F` is coherent for every
`i ≤ n`. Higher direct images are the right derived functors of `Scheme.Modules.pushforward`, and
coherence is `SheafOfModules.IsCoherent`. -/
def ProperCoherenceStatement : Prop :=
  ∀ (X S : Scheme.{u}) [IsLocallyNoetherian S] (f : X ⟶ S) [IsProper f] (U : X.Opens)
    (F : U.toScheme.Modules) (n : ℕ),
    (∀ i ≤ n, SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward U.ι).rightDerived i).obj F)) →
    ∀ i ≤ n, SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward (U.ι ≫ f)).rightDerived i).obj F)

end SGA.SGA2.ExposeXII
