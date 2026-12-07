/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.AbelianProperBaseChange

/-!
# SGA 4, Exposé Vbis, 4.1.1: proper base change for topological spaces

The Stacks library proves the theorem for complexes of abelian sheaves that are bounded below.
-/

namespace SGA.SGA4.ExposeVbis

/-- Vbis.4.1.1: let `f : X → Y` be a proper map of topological spaces, and take a cartesian square
with `g : Y' → Y`. For every complex of abelian sheaves on `X` that is bounded below, the base
change map `g^* Rf_* → Rf'_* g'^*` is an isomorphism (Stacks, Tag 09V6). For one sheaf, its degree
`i` is SGA's statement on `R^i`. -/
alias isIso_properBaseChange :=
  Stacks.Cohomology.AbelianProperBaseChange.isIso_abelianBaseChange

end SGA.SGA4.ExposeVbis
