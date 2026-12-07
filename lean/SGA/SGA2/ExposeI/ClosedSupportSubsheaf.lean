/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.ExtensionByZero

/-!
# SGA 2, Exposé I, 1.2: the subsheaf `i_!(G)` of `i_*(G)`

Let `Z` be a subspace of `X`, `i : Z → X` the inclusion and `G` an abelian sheaf on `Z`. SGA 2 I.1.2
says that the sections of `i_*(G)` over `U` (that is, the sections of `G` over `U ∩ Z`) whose
support is closed in `U` are the sections over `U` of a subsheaf `i_!(G)` of `i_*(G)`.

* `closedSupportSubgroup i G U`: the group of these sections over `U`;
* `map_mem_closedSupportSubgroup`: they are stable under restriction;
* `mem_closedSupportSubgroup_of_cover`: being such a section is a local property on `U`.

Together these are the assertion of I.1.2. (A subsheaf is determined by its sections, so it is
unique.)
-/

universe u

open CategoryTheory TopCat TopologicalSpace Opposite Topology

namespace SGA.SGA2.ExposeI

variable {X Z : TopCat.{u}} (i : Z ⟶ X) (G : Sheaf AddCommGrpCat.{u} Z)

/-- The points of `U` over which the section `s ∈ Γ(U, i_*G) = Γ(i⁻¹U, G)` has support. -/
def supportIn (U : Opens X) (s : G.presheaf.obj (op ((Opens.map i).obj U))) : Set X :=
  {x | ∃ (z : Z) (hz : z ∈ (Opens.map i).obj U), i z = x ∧
    G.presheaf.germ ((Opens.map i).obj U) z hz s ≠ 0}

/-- The support of `s` is closed in `U`: it is the trace on `U` of a closed subset of `X`. -/
def HasClosedSupport (U : Opens X) (s : G.presheaf.obj (op ((Opens.map i).obj U))) : Prop :=
  IsOpen ((U : Set X) \ supportIn i G U s)

variable {i G}

theorem supportIn_subset (U : Opens X) (s : G.presheaf.obj (op ((Opens.map i).obj U))) :
    supportIn i G U s ⊆ U := by
  rintro _ ⟨z, hz, rfl, -⟩
  exact hz

/-- The support is compatible with restriction. -/
theorem supportIn_map {U V : Opens X} (h : V ≤ U)
    (s : G.presheaf.obj (op ((Opens.map i).obj U))) :
    supportIn i G V (G.presheaf.map ((Opens.map i).map (homOfLE h)).op s) =
      supportIn i G U s ∩ V := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl, hne⟩
    rw [G.presheaf.germ_res_apply] at hne
    exact ⟨⟨z, h hz, rfl, hne⟩, hz⟩
  · rintro ⟨⟨z, hz, rfl, hne⟩, hV⟩
    have hV' : z ∈ (Opens.map i).obj V := hV
    refine ⟨z, hV', rfl, ?_⟩
    rw [G.presheaf.germ_res_apply ((Opens.map i).map (homOfLE h)) z hV' s]
    exact hne

/-- In the subspace, the support of a section is closed in the domain of the section. -/
theorem exists_isOpen_preimage_eq (hi : IsInducing i) (U : Opens X)
    (s : G.presheaf.obj (op ((Opens.map i).obj U))) :
    ∃ W : Set X, IsOpen W ∧ ∀ (z : Z) (hz : z ∈ (Opens.map i).obj U),
      i z ∈ W ↔ G.presheaf.germ ((Opens.map i).obj U) z hz s = 0 := by
  have hopen : IsOpen {z : Z | ∃ hz : z ∈ (Opens.map i).obj U,
      G.presheaf.germ ((Opens.map i).obj U) z hz s = 0} := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨hz, h0⟩
    obtain ⟨W, hzW, iU, iV, hW⟩ := G.presheaf.germ_eq z hz hz s 0 (by rw [h0, map_zero])
    refine ⟨W, fun w hw ↦ ⟨iU.le hw, ?_⟩, W.isOpen, hzW⟩
    rw [← G.presheaf.germ_res_apply iU w hw, hW, map_zero, map_zero]
  obtain ⟨W, hW, hWe⟩ := hi.isOpen_iff.mp hopen
  refine ⟨W, hW, fun z hz ↦ ?_⟩
  have h1 : i z ∈ W ↔ ∃ hz : z ∈ (Opens.map i).obj U,
      G.presheaf.germ ((Opens.map i).obj U) z hz s = 0 := by
    change z ∈ i ⁻¹' W ↔ _
    rw [hWe]
    exact Iff.rfl
  exact h1.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hz, h⟩⟩

/-- I.1.2: the group of the sections of `i_*(G)` over `U` whose support is closed in `U`. -/
def closedSupportSubgroup (hi : IsInducing i) (G : Sheaf AddCommGrpCat.{u} Z) (U : Opens X) :
    AddSubgroup (G.presheaf.obj (op ((Opens.map i).obj U))) where
  carrier := {s | HasClosedSupport i G U s}
  zero_mem' := by
    show IsOpen _
    have : supportIn i G U 0 = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro _ ⟨z, hz, rfl, hne⟩
      exact hne (map_zero _)
    rw [this, Set.sdiff_empty]
    exact U.isOpen
  neg_mem' := by
    intro s hs
    have : supportIn i G U (-s) = supportIn i G U s := by
      ext x
      simp only [supportIn, Set.mem_ofPred_eq, map_neg, ne_eq, neg_eq_zero]
    show IsOpen _
    rw [this]
    exact hs
  add_mem' := by
    intro s t hs ht
    obtain ⟨W, hW, hWe⟩ := exists_isOpen_preimage_eq hi U (s + t)
    have key : (U : Set X) \ supportIn i G U (s + t) =
        ((U : Set X) \ supportIn i G U s ∩ ((U : Set X) \ supportIn i G U t)) ∪ (U ∩ W) := by
      ext x
      constructor
      · rintro ⟨hxU, hx⟩
        by_cases hx' : x ∈ supportIn i G U s ∪ supportIn i G U t
        · obtain ⟨z, hz, rfl⟩ : ∃ (z : Z) (_ : z ∈ (Opens.map i).obj U), i z = x := by
            rcases hx' with ⟨z, hz, h, -⟩ | ⟨z, hz, h, -⟩ <;> exact ⟨z, hz, h⟩
          refine Or.inr ⟨hxU, (hWe z hz).mpr ?_⟩
          by_contra hne
          exact hx ⟨z, hz, rfl, hne⟩
        · exact Or.inl ⟨⟨hxU, fun h ↦ hx' (Or.inl h)⟩, ⟨hxU, fun h ↦ hx' (Or.inr h)⟩⟩
      · rintro (⟨⟨hxU, hs'⟩, -, ht'⟩ | ⟨hxU, hxW⟩)
        · refine ⟨hxU, ?_⟩
          rintro ⟨z, hz, rfl, hne⟩
          refine hne ?_
          have h1 : G.presheaf.germ ((Opens.map i).obj U) z hz s = 0 := by
            by_contra h
            exact hs' ⟨z, hz, rfl, h⟩
          have h2 : G.presheaf.germ ((Opens.map i).obj U) z hz t = 0 := by
            by_contra h
            exact ht' ⟨z, hz, rfl, h⟩
          rw [map_add, h1, h2, add_zero]
        · refine ⟨hxU, ?_⟩
          rintro ⟨z, hz, rfl, hne⟩
          exact hne ((hWe z hz).mp hxW)
    show IsOpen _
    rw [key]
    exact (IsOpen.inter hs ht).union (U.isOpen.inter hW)

/-- I.1.2: the sections with closed support are stable under restriction. -/
theorem map_mem_closedSupportSubgroup (hi : IsInducing i)
    {U V : Opens X} (h : V ≤ U) {s : G.presheaf.obj (op ((Opens.map i).obj U))}
    (hs : s ∈ closedSupportSubgroup hi G U) :
    G.presheaf.map ((Opens.map i).map (homOfLE h)).op s ∈ closedSupportSubgroup hi G V := by
  show IsOpen _
  rw [supportIn_map h s]
  have : (V : Set X) \ (supportIn i G U s ∩ V) = ((U : Set X) \ supportIn i G U s) ∩ V := by
    ext x
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h h1, fun h3 ↦ h2 ⟨h3, h1⟩⟩, h1⟩,
      fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, fun h4 ↦ h2 h4.1⟩⟩
  rw [this]
  exact IsOpen.inter hs V.isOpen

/-- **I.1.2**: to have closed support is a local property: a section of `i_*(G)` over `U` whose
restrictions to the members of an open cover of `U` have closed support has closed support. With
`map_mem_closedSupportSubgroup` this says that the sections with closed support are the sections of
a subsheaf of `i_*(G)`. -/
theorem mem_closedSupportSubgroup_of_cover (hi : IsInducing i)
    {ι : Type*} (U : Opens X) (V : ι → Opens X) (hV : ∀ j, V j ≤ U)
    (hcov : ∀ x ∈ U, ∃ j, x ∈ V j) (s : G.presheaf.obj (op ((Opens.map i).obj U)))
    (hs : ∀ j, G.presheaf.map ((Opens.map i).map (homOfLE (hV j))).op s ∈
      closedSupportSubgroup hi G (V j)) :
    s ∈ closedSupportSubgroup hi G U := by
  have : (U : Set X) \ supportIn i G U s = ⋃ j, (V j : Set X) \ supportIn i G (V j)
      (G.presheaf.map ((Opens.map i).map (homOfLE (hV j))).op s) := by
    ext x
    simp only [Set.mem_iUnion, supportIn_map]
    constructor
    · rintro ⟨hxU, hx⟩
      obtain ⟨j, hj⟩ := hcov x hxU
      exact ⟨j, hj, fun h ↦ hx h.1⟩
    · rintro ⟨j, hj, hx⟩
      exact ⟨hV j hj, fun h ↦ hx ⟨h, hj⟩⟩
  show IsOpen _
  rw [this]
  exact isOpen_iUnion hs

end SGA.SGA2.ExposeI
