/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.IdentityComponent
import SGA.SGA3.ExposeVIA.Homomorphisms

/-!
# SGA 3, Exposé VI_B, 3.2 (ii) c): `(G⁰)⁰ = G⁰`

* `neutralLocus_eq_univ_of_range_eq`: **3.2 (ii) c)**, for group schemes: a subgroup `H ⊂ G` given
  by an immersion, with underlying set `G⁰`, has `H⁰ = H`. By 3.2 (ii) b)
  (`image_neutralLocus_eq_of_subset`), `H⁰` and `H` have the same image `G⁰`.
* `image_neutralLocus_eq_of_mono`: **3.2 (ii) b)** for a quasi-compact monomorphism of group schemes
  locally of finite type over any base: on each fibre it is a closed immersion (VI_A 2.5.2 (c)), and
  `image_neutralLocus_eq_of_subset_of_fibres` applies.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme

namespace SGA.SGA3.ExposeVIB

variable {S : Scheme.{u}}

/-- **VI_B 3.2 (ii) c)**, for group schemes: if a subgroup `u : H ⟶ G` (an immersion) has image
`G⁰`, for instance the open subgroup scheme `G⁰` when `neutralLocus G` is open (3.4), then
`H⁰ = H`. -/
theorem neutralLocus_eq_univ_of_range_eq {H G : Over S} [GrpObj H] [GrpObj G] (u : H ⟶ G)
    [IsMonHom u] [IsImmersion u.left] (h : Set.range u.left = neutralLocus G) :
    neutralLocus H = Set.univ := by
  have e := image_neutralLocus_eq_of_subset u h.ge
  rw [← h, ← Set.image_univ] at e
  exact (Set.image_injective.mpr u.left.isEmbedding.injective) e

/-- **VI_B 3.2 (ii) b)** for monomorphisms: let `u : G ⟶ G'` be a quasi-compact homomorphism of
group schemes over `S`, locally of finite type, which is a monomorphism (`G ⊂ G'`). If
`G'⁰ ⊂ u(G)`, then `u(G⁰) = G'⁰`. On each fibre `u_s` is a closed immersion (VI_A 2.5.2 (c)). -/
theorem image_neutralLocus_eq_of_mono {G G' : Over S} [GrpObj G] [GrpObj G']
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType G'.hom] (u : G ⟶ G') [IsMonHom u]
    [QuasiCompact u.left] [Mono u] (h : neutralLocus G' ⊆ Set.range u.left) :
    u.left '' neutralLocus G = neutralLocus G' := by
  refine image_neutralLocus_eq_of_subset_of_fibres u (fun s ↦ ?_) h
  have := locallyOfFiniteType_fibre G s
  have := locallyOfFiniteType_fibre G' s
  have : QuasiCompact (fibreMap u s).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_fibreMap u s) inferInstance
  have : Mono (fibreMap u s) := inferInstanceAs (Mono ((Over.pullback _).map u))
  have := ExposeVIA.isClosedImmersion_of_mono (fibreMap u s)
  infer_instance

end SGA.SGA3.ExposeVIB
