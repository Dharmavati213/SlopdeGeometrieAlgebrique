/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import SGA.SGA1.ExposeVIII.TopologicalDescent

/-!
# SGA 3, Exposé VI_A, 2.6.3: closures of retrocompact open subsets

* `exists_specializes_of_mem_closure_range`: **2.6.3**, first part, for a quasi-compact morphism
  `f` (for example the inclusion of a retrocompact open subset): every point of the closure of the
  image is a specialization of a point of the image (Stacks 01K9; proved in SGA 1 VIII).
* `iInter_closure_affineOpens`: **2.6.3**, second part: in a quasi-separated scheme, the
  intersection of the closures of the affine open neighbourhoods of a maximal point `η` is the
  closure of `η` (affine opens are retrocompact, `quasiCompact_ι_of_isAffineOpen`).
-/

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace SGA.SGA3.ExposeVIA

/-- **VI_A 2.6.3**, first part: if `f` is quasi-compact (for example the inclusion of a
retrocompact open subset), every point of the closure of the image is a specialization of a point
of the image. (Proved in SGA 1 VIII, `TopologicalDescent`.) -/
alias exists_specializes_of_mem_closure_range :=
  SGA.SGA1.ExposeVIII.exists_specializes_of_mem_closure_range

/-- A point that specializes to a maximal point (the generic point of an irreducible component) is
that point. -/
lemma eq_of_specializes_of_mem_genericPoints {Y : Scheme.{u}} {v η : Y}
    (hη : η ∈ genericPoints Y) (h : v ⤳ η) : v = η := by
  have h1 : closure {η} ⊆ closure ({v} : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h))
      isClosed_closure
  have h2 : closure ({v} : Set Y) ⊆ closure {η} :=
    hη.2 isIrreducible_singleton.closure h1
  exact (h.antisymm (specializes_iff_mem_closure.mpr (h2 (subset_closure rfl)))).eq

/-- An affine open subset of a quasi-separated scheme is retrocompact. -/
lemma quasiCompact_ι_of_isAffineOpen {Y : Scheme.{u}} [QuasiSeparatedSpace Y] {V : Y.Opens}
    (hV : IsAffineOpen V) : QuasiCompact (Scheme.Opens.ι V) := by
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro W hW
  have hc : IsCompact ((V : Set Y) ∩ W) :=
    QuasiSeparatedSpace.inter_isCompact _ _ V.isOpen hV.isCompact W.isOpen
      hW.isCompact
  have hi := (Scheme.Opens.ι V).isOpenEmbedding.isInducing
  rw [← hi.isCompact_preimage_iff (by rw [Scheme.Opens.range_ι]; exact Set.inter_subset_left)] at hc
  convert hc using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  have : V.ι x ∈ Set.range V.ι := ⟨x, rfl⟩
  rwa [Scheme.Opens.range_ι] at this

/-- **VI_A 2.6.3**: in a quasi-separated scheme, the intersection of the closures of the affine open
neighbourhoods of a maximal point `η` is the closure of `η`. -/
theorem iInter_closure_affineOpens {Y : Scheme.{u}} [QuasiSeparatedSpace Y] {η : Y}
    (hη : η ∈ genericPoints Y) :
    (⋂ (U : Y.Opens) (_ : IsAffineOpen U ∧ η ∈ U), closure (U : Set Y)) = closure {η} := by
  apply subset_antisymm
  · intro y hy
    by_contra hyη
    obtain ⟨_, ⟨V, hV : IsAffineOpen V, rfl⟩, hyV, hVsub⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hyη isClosed_closure.isOpen_compl
    have hηV : η ∉ closure (V : Set Y) := by
      intro h
      have := quasiCompact_ι_of_isAffineOpen hV
      obtain ⟨v, hv⟩ := exists_specializes_of_mem_closure_range (Scheme.Opens.ι V)
        (by rwa [Scheme.Opens.range_ι])
      have e := eq_of_specializes_of_mem_genericPoints hη hv
      have : (Scheme.Opens.ι V) v ∈ (V : Set Y) := by
        rw [← Scheme.Opens.range_ι]
        exact ⟨v, rfl⟩
      exact hVsub (e ▸ this) (subset_closure rfl)
    obtain ⟨_, ⟨U, hU : IsAffineOpen U, rfl⟩, hηU, hUsub⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hηV isClosed_closure.isOpen_compl
    have hyU := Set.mem_iInter₂.mp hy U ⟨hU, hηU⟩
    obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp hyU V V.isOpen hyV
    exact hUsub hzU (subset_closure hzV)
  · exact Set.subset_iInter₂ fun U hU ↦ closure_minimal
      (Set.singleton_subset_iff.mpr (subset_closure hU.2)) isClosed_closure

end SGA.SGA3.ExposeVIA
