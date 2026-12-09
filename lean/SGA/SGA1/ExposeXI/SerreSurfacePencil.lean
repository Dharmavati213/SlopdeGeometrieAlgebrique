/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.SerreSurfaceBlowup
import SGA.SGA1.ExposeXI.PencilBlowup
import StacksFrontier.AlgebraicGeometry.Blowup.PointBlowupOpenCover
import StacksFrontier.AlgebraicGeometry.Blowup.AffinePointBlowup

/-!
# Serre's surface: the pencil on the blow-up, near `a` (SGA 1, XI.3)

Let `X₁ ⟶ V` be the blow-up of Serre's surface at `a` (`SerreSurfaceBlowup`), and `U` the affine
neighbourhood of `a` on which the ideal of `a` is `(u, v)` (`exists_affine_parameters`). Near `a`
the function `f = (x/y)ⁿ` is `e⁻¹ (u/v)ⁿ`. This file shows that over `U` the global blow-up is the
blow-up of `Spec Γ(V, U)` in `(u, v)`, so that the pencil `(u : v)` is a morphism there
(`PencilBlowup`).

* `exists_blowUpSpec_isOpenImmersion`: for an affine open `U` and a closed point `a ∈ U`, the
  blow-up of `Spec Γ(V, U)` in the ideal of `a` is an open subscheme of the blow-up of `V` at `a`,
  namely the part over `U`.
* `exists_pencil`: with `(u, v)` the ideal of `a`, this open subscheme carries the morphism
  `(u : v)` to `ℙ¹_{Γ(V, U)}`, which over `D(u)` and `D(v)` is the point `(u : v)`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SGA.SGA1.ExposeXI.SerreSurface

section Chart

variable {V : Scheme.{u}} {U : V.Opens} (hU : IsAffineOpen U) {a : V} (haU : a ∈ U)

/-- The prime ideal of `Γ(V, U)` attached to `a` is the ideal of functions vanishing at `a`. -/
lemma mem_primeIdealOf_iff (s : Γ(V, U)) :
    s ∈ (hU.primeIdealOf ⟨a, haU⟩).asIdeal ↔ a ∉ V.basicOpen s := by
  rw [hU.primeIdealOf_eq_map_closedPoint]
  change (V.presheaf.germ U a haU).hom s ∈ IsLocalRing.maximalIdeal _ ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Scheme.mem_basicOpen V s a haU]

variable (ha : IsClosed ({a} : Set V))

/-- **The blow-up at `a` over an affine open `U ∋ a`.** The blow-up of `Spec Γ(V, U)` in the ideal
of `a` is the part over `U` of the blow-up `X₁ ⟶ V` of `a`: an open immersion into `X₁`, over
`U`, whose image is the inverse image of `U`. -/
theorem exists_blowUpSpec_isOpenImmersion :
    ∃ h : Stacks.Blowup.blowUpSpec (hU.primeIdealOf ⟨a, haU⟩).asIdeal ⟶ pointBlowUp a ha,
      IsOpenImmersion h ∧
      h ≫ pointBlowUpToBase a ha = Stacks.Blowup.toSpec _ ≫ hU.fromSpec ∧
      Set.range h.base = pointBlowUpToBase a ha ⁻¹' U := by
  set p := hU.primeIdealOf ⟨a, haU⟩ with hpdef
  have hjp : hU.fromSpec p = a := hU.fromSpec_primeIdealOf ⟨a, haU⟩
  have hp : IsClosed ({p} : Set (Spec Γ(V, U))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr
      (hU.primeIdealOf_isMaximal_of_isClosed _ ha)
  have hjp' : IsClosed ({hU.fromSpec p} : Set V) := hjp ▸ ha
  have hK : (pointIdeal a ha).comap hU.fromSpec =
      Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds (Spec Γ(V, U))) := by
    have e : pointIdeal a ha =
        Scheme.IdealSheafData.vanishingIdeal (⟨{hU.fromSpec p}, hjp'⟩ : Closeds V) := by
      congr 2
      exact hjp.symm
    rw [e]
    exact pointIdeal_comap_isOpenImmersion hU.fromSpec p hp hjp'
  have h1 := exists_isOpenImmersion_blowUp_comap (pointIdeal a ha) hU.fromSpec
  rw [hK] at h1
  obtain ⟨hBl, hoi, hw, hr⟩ := h1
  obtain ⟨e⟩ := nonempty_over_iso_blowUpToBase_vanishingIdeal Γ(V, U) p hp
  have hw' : e.hom.left ≫ blowUpToBase
      (Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds (Spec Γ(V, U)))) =
      Stacks.Blowup.toSpec p.asIdeal := Over.w e.hom
  have : IsIso e.hom.left := inferInstance
  refine ⟨e.hom.left ≫ hBl, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hw, ← Category.assoc, hw']
  · simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp, Set.range_comp]
    rw [e.hom.left.surjective.range_eq, Set.image_univ, hr, hU.range_fromSpec]

end Chart

section Pencil

open Stacks.Blowup

variable {V : Scheme.{u}} {U : V.Opens} (hU : IsAffineOpen U) {a : V} (haU : a ∈ U)
  (ha : IsClosed ({a} : Set V)) {u v : Γ(V, U)}
  (huv : ∀ s : Γ(V, U), s ∈ Ideal.span {u, v} ↔ a ∉ V.basicOpen s)

include huv in
/-- If a function vanishes at `a` exactly when it lies in `(u, v)`, then `(u, v)` is the ideal of
`a`. -/
lemma primeIdealOf_eq_span :
    (hU.primeIdealOf ⟨a, haU⟩).asIdeal = Ideal.span (Set.range ![u, v]) := by
  have hr : Set.range ![u, v] = {u, v} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  ext s
  rw [mem_primeIdealOf_iff, hr, huv]

include huv in
lemma mem_primeIdealOf_pencil (j : Fin 2) : ![u, v] j ∈ (hU.primeIdealOf ⟨a, haU⟩).asIdeal := by
  rw [primeIdealOf_eq_span hU haU huv]
  exact Ideal.subset_span (Set.mem_range_self j)

include huv in
/-- **XI.3, the pencil near `a`.** Let `U ∋ a` be an affine open of `V` on which the functions
vanishing at the closed point `a` form the ideal `(u, v)`. The part `π⁻¹(U)` of the blow-up
`π : X₁ ⟶ V` of `a` is the blow-up `Bl` of `Spec Γ(V, U)` in `(u, v)` (an open immersion
`h : Bl ⟶ X₁` over `U`, with image `π⁻¹(U)`), and the pencil `(u : v)` is a morphism
`Bl ⟶ ℙ¹_{Γ(V, U)}` (Stacks' `blowUpSpecToProjSpace`). Over `D(u)` and `D(v)`, where `π` is an
isomorphism, the inverse of `π` is `pencilChart` and the morphism is the point `(u : v)`.

This is the local form of SGA's "replacing `X` by the blow-up of `a`, `f` is a morphism": there
`f = e⁻¹ (u/v)ⁿ` with `e` a unit (`exists_parameters`). The morphism to `ℙ¹_k` and its gluing
with `f` off `a` are not done here. -/
theorem exists_pencil :
    ∃ h : blowUpSpec (hU.primeIdealOf ⟨a, haU⟩).asIdeal ⟶ pointBlowUp a ha,
      IsOpenImmersion h ∧ h ≫ pointBlowUpToBase a ha = toSpec _ ≫ hU.fromSpec ∧
      Set.range h.base = pointBlowUpToBase a ha ⁻¹' U ∧
      ∀ j : Fin 2,
        (Pencil.pencilChart _ ![u, v] (mem_primeIdealOf_pencil hU haU huv) j ≫ h) ≫
            pointBlowUpToBase a ha =
          Spec.map (CommRingCat.ofHom (algebraMap Γ(V, U) (Localization.Away (![u, v] j)))) ≫
            hU.fromSpec ∧
        Pencil.pencilChart _ ![u, v] (mem_primeIdealOf_pencil hU haU huv) j ≫
            blowUpSpecToProjSpace _ ![u, v] (mem_primeIdealOf_pencil hU haU huv)
              (primeIdealOf_eq_span hU haU huv) =
          Pencil.pencilPoint ![u, v] j := by
  obtain ⟨h, hoi, hw, hr⟩ := exists_blowUpSpec_isOpenImmersion hU haU ha
  refine ⟨h, hoi, hw, hr, fun j ↦ ⟨?_, Pencil.pencilChart_toProjSpace _ _ _ _ j⟩⟩
  rw [Category.assoc, hw, ← Category.assoc, Pencil.pencilChart_toSpec]

end Pencil

end SGA.SGA1.ExposeXI.SerreSurface
