/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.Etale

/-!
# SGA 4 XVIII 1.6.1 when `Y` is empty

XVIII 1.6.1: for `Y ⊂ X` closed with complement `U` and ideal `𝔪`, and `n` invertible on `X`,
`0 → j_! μ_n → 𝔾_m(𝔪) → 𝔾_m(𝔪) → 0` is exact. When `Y` is empty, `𝔪 = 𝒪_X`, `𝔾_m(𝔪) = 𝔾_m` and
`j_! μ_n = μ_n`: this is the Kummer sequence. Recorded here on the big étale site (Stacks 03PL);
SGA states the lemma for fpqc sheaves. The general case (`Y` not empty) is open.
-/

namespace SGA.SGA4.ExposeXVIII

/-- XVIII.1.6.1 with `Y = ∅`: for `n` invertible on `S`, the Kummer sequence
`0 → μ_n → 𝔾_m → 𝔾_m → 0` of abelian sheaves on the big étale site of `S` is short exact
(Stacks 03PL). -/
alias kummerSequence_shortExact_of_empty := AlgebraicGeometry.kummerSequence_shortExact_bigEtale

end SGA.SGA4.ExposeXVIII
