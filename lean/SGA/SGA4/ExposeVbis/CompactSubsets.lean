/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.ClosedMapIso
import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.FlasqueSoft

/-!
# SGA 4, Exposé Vbis, 4.1.3–4.1.5

Cohomology of a compact subset `K` of a topological space, any two points of which have disjoint neighbourhoods in the
space (Stacks, Tag 09V3).
-/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat

universe u

namespace SGA.SGA4.ExposeVbis

variable {X : TopCat.{u}} (K : Set X) (hK : IsCompact K)
  (hSep : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧ Disjoint A B)

include hK hSep

/-- Vbis 4.1.3: `colim H^i(U, F) → H^i(K, F)`, the colimit over the open neighbourhoods `U` of `K`, is an isomorphism for
all `i` (Stacks, Tag 09V3). SGA takes all neighbourhoods; the open ones are cofinal. The sheaf has values in the universe
of the space. -/
theorem isIso_colimit_cohomology_openNhds [HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    [HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology (TopCat.of K)) AddCommGrpCat.{u})]
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (i : ℕ) :
    IsIso (Stacks.Topology.cohomologyOfClosedMap K F i) :=
  Stacks.Topology.isIso_cohomologyOfClosedMap K hK hSep F i

omit hK in
/-- Vbis 4.1.4: if `A` and `B` are closed in `K` and `W` is a neighbourhood of `A ∩ B` in `X`, there are neighbourhoods `U`
of `A` and `V` of `B` with `U ∩ V ⊆ W`. Here `A` and `B` are only assumed compact (closed subsets of the compact `K` are
compact), and all neighbourhoods are open. -/
theorem exists_isOpen_inter_subset {A B W : Set X} (hA : IsCompact A) (hB : IsCompact B) (hAK : A ⊆ K) (hBK : B ⊆ K)
    (hW : IsOpen W) (hAB : A ∩ B ⊆ W) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ U ∩ V ⊆ W := by
  have h : SeparatedNhds (A \ W) B := by
    rw [separatedNhds_iff_disjoint, (hA.diff hW).disjoint_nhdsSet_left]
    intro x hx
    rw [hB.disjoint_nhdsSet_right]
    intro y hy
    obtain ⟨P, Q, hP, hQ, hxP, hyQ, hPQ⟩ := hSep x (hAK hx.1) y (hBK hy)
      fun hxy => hx.2 (hAB ⟨hx.1, hxy ▸ hy⟩)
    exact Filter.disjoint_of_disjoint_of_mem hPQ (hP.mem_nhds hxP) (hQ.mem_nhds hyQ)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := h
  refine ⟨U ∪ W, V, hU.union hW, hV, fun x hx => ?_, hBV, ?_⟩
  · by_cases hxW : x ∈ W
    · exact Or.inr hxW
    · exact Or.inl (hAU ⟨hx, hxW⟩)
  · rintro x ⟨hx | hx, hxV⟩
    · exact (Set.disjoint_left.1 hUV hx hxV).elim
    · exact hx

/-- Vbis 4.1.5: if `F` is flasque, then `F|K` is soft: a section of `F|K` on an open neighbourhood in `K` of a closed
subset `A` of `K` agrees near `A` with a section over `K`. (SGA: a section over `A` extends to `K`.) -/
theorem isSoft_restrict_of_isFlasque (F : X.Sheaf AddCommGrpCat.{u}) [TopCat.Sheaf.IsFlasque F] :
    Stacks.Topology.IsSoft
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} (Stacks.subsetInclusion X K)).obj F) :=
  Stacks.Topology.isSoft_pullback_of_isFlasque F hK hSep

end SGA.SGA4.ExposeVbis
