/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.AbelianProperBaseChange
import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.ProperBaseChangeAtAPoint

/-!
# SGA 4, Exposé Vbis, 4.1.1: proper base change for topological spaces

The Stacks library proves the theorem for complexes of abelian sheaves that are bounded below.
4.1.2, the case of a point, is recorded for complexes of modules on ringed spaces (Stacks 09V5).
-/

namespace SGA.SGA4.ExposeVbis

/-- Vbis.4.1.1: let `f : X → Y` be a proper map of topological spaces, and take a cartesian square
with `g : Y' → Y`. For every complex of abelian sheaves on `X` that is bounded below, the base
change map `g^* Rf_* → Rf'_* g'^*` is an isomorphism (Stacks, Tag 09V6). For one sheaf, its degree
`i` is SGA's statement on `R^i`. -/
alias isIso_properBaseChange :=
  Stacks.Cohomology.AbelianProperBaseChange.isIso_abelianBaseChange

/-- Vbis.4.1.2, for modules on ringed spaces: let `f : X → Y` be a closed separated map of ringed
spaces and `y` a point of `Y` with quasi-compact fibre. For every complex `E` of `𝒪_X`-modules
that is bounded below, the canonical map `(Rf_* E)_y → RΓ(f⁻¹(y), E|_{f⁻¹(y)})` is an isomorphism
(Stacks, Tag 09V5); its degree `i` is SGA's `(R^i f_* F)_y ≅ H^i(f⁻¹(y), F)`. SGA states it for
abelian sheaves. -/
alias isIso_properBaseChangeMap_stalk :=
  Stacks.Cohomology.ProperBaseChange.isIso_properBaseChangeMap

end SGA.SGA4.ExposeVbis
