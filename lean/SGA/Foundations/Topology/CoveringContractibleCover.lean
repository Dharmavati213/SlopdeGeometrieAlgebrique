/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Open covers of a covering space

Let `p : P → Y` be a covering map with finite fibres, over a locally path-connected space. Let `U` be a finite open
cover of `Y` such that the members and their pairwise intersections are empty or contractible and three different
members do not meet. The sheets over the members form an open cover of `P` with the same properties
(`IsCoveringMap.exists_contractible_cover`).
-/

open Topology Set

namespace IsCoveringMap

variable {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] {p : P → Y}

/-- A section through a given point, over an open set which is simply connected. -/
theorem exists_section (hp : IsCoveringMap p) [LocallyPathConnectedSpace Y] {U : Set Y} (hU : IsOpen U)
    (hc : ContractibleSpace U) (e : P) (he : p e ∈ U) :
    ∃ s : C(U, P), (∀ y, p (s y) = y) ∧ s ⟨p e, he⟩ = e := by
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨s, ⟨h1, h2⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (f := ⟨fun y : U => (y : Y), continuous_subtype_val⟩) (a₀ := ⟨p e, he⟩) (e₀ := e) rfl
  exact ⟨s, fun y => congrFun h2 y, h1⟩

/-- Two sections over a connected set which agree at one point agree. -/
theorem section_eq (hp : IsCoveringMap p) {U : Set Y} (hU : PreconnectedSpace U) (s s' : U → P)
    (hs : Continuous s) (hs' : Continuous s') (h : ∀ y, p (s y) = y) (h' : ∀ y, p (s' y) = y) (y : U)
    (hy : s y = s' y) : s = s' :=
  hp.eq_of_comp_eq hs hs' (funext fun z => (h z).trans (h' z).symm) y hy

/-- A section over an open set is an open embedding. -/
theorem isOpenEmbedding_section (hp : IsCoveringMap p) {U : Set Y} (hU : IsOpen U) (s : U → P)
    (hs : Continuous s) (h : ∀ y, p (s y) = y) : IsOpenEmbedding s := by
  have h1 : IsOpenEmbedding (p ∘ s) := by
    have : p ∘ s = fun y : U => (y : Y) := funext h
    rw [this]
    exact hU.isOpenEmbedding_subtypeVal
  exact hp.isLocalHomeomorph.isOpenEmbedding_of_comp h1 hs

/-- The sheets over the members of a good open cover form a good open cover. -/
theorem exists_contractible_cover (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite)
    [LocallyPathConnectedSpace Y] {ι : Type} [Finite ι] (U : ι → Set Y) (hUo : ∀ k, IsOpen (U k))
    (hcov : (⋃ k, U k) = univ) (h1 : ∀ k, (U k).Nonempty → ContractibleSpace (U k))
    (h2 : ∀ k l, k ≠ l → (U k ∩ U l).Nonempty → ContractibleSpace ↥(U k ∩ U l))
    (h3 : ∀ k l m, k ≠ l → l ≠ m → k ≠ m → U k ∩ U l ∩ U m = ∅) :
    ∃ (κ : Type) (_ : Finite κ) (V : κ → Set P), (∀ k, IsOpen (V k)) ∧ (⋃ k, V k) = univ ∧
      (∀ S : Finset κ, 2 < S.card → ⋂ k ∈ S, V k = ∅) ∧
      ∀ S : Finset κ, S.Nonempty → (⋂ k ∈ S, V k).Nonempty → ContractibleSpace ↥(⋂ k ∈ S, V k) := by
  classical
  let ι' := {k : ι // (U k).Nonempty}
  choose y hy using fun k : ι' => k.2
  have hcU : ∀ k : ι', ContractibleSpace (U k.1) := fun k => h1 k.1 k.2
  let κ := Σ k : ι', {e : P // p e = y k}
  have hfibre : ∀ k : ι', Finite {e : P // p e = y k} := fun k => (hfin (y k)).to_subtype
  have hκ : Finite κ := inferInstance
  choose s hs hsa using fun a : κ => hp.exists_section (hUo a.1.1) (hcU a.1) a.2.1
    (by rw [a.2.2]; exact hy a.1)
  have hemb : ∀ a : κ, IsOpenEmbedding (s a) := fun a =>
    hp.isOpenEmbedding_section (hUo a.1.1) (s a) (s a).continuous (hs a)
  -- through every point there is a sheet
  have hsheet : ∀ (k : ι') (e : P), p e ∈ U k.1 → ∃ a : κ, a.1 = k ∧ e ∈ range (s a) := by
    intro k e he
    obtain ⟨t, ht, hte⟩ := hp.exists_section (hUo k.1) (hcU k) e he
    let a : κ := ⟨k, t ⟨y k, hy k⟩, ht _⟩
    refine ⟨a, rfl, ⟨p e, he⟩, ?_⟩
    have : PreconnectedSpace (U k.1) := inferInstance
    have h := hp.section_eq this (s a) t (s a).continuous t.continuous (hs a) ht ⟨y k, hy k⟩ (by
      have h' := hsa a
      have hpt : (⟨p a.2.1, by rw [a.2.2]; exact hy a.1⟩ : U a.1.1) = ⟨y k, hy k⟩ := Subtype.ext a.2.2
      rw [hpt] at h'
      exact h')
    rw [h]
    exact hte
  -- sheets over the same member are equal or disjoint
  have hsame : ∀ a b : κ, a.1 = b.1 → (range (s a) ∩ range (s b)).Nonempty → a = b := by
    rintro ⟨k, a⟩ ⟨l, b⟩ hkl ⟨e, ⟨z, hz⟩, ⟨z', hz'⟩⟩
    obtain rfl : k = l := hkl
    have hzz : z = z' := by
      apply Subtype.ext
      rw [← hs ⟨k, a⟩ z, ← hs ⟨k, b⟩ z', hz, hz']
    subst hzz
    have : PreconnectedSpace (U k.1) := inferInstance
    have h := hp.section_eq this (s ⟨k, a⟩) (s ⟨k, b⟩) (s ⟨k, a⟩).continuous
      (s ⟨k, b⟩).continuous (hs ⟨k, a⟩) (hs ⟨k, b⟩) z
      (hz.trans hz'.symm)
    have h4 := hsa ⟨k, a⟩
    have h5 := hsa ⟨k, b⟩
    have hpt : ∀ c : {e : P // p e = y k}, (⟨p c.1, by rw [c.2]; exact hy k⟩ : U k.1) = ⟨y k, hy k⟩ :=
      fun c => Subtype.ext c.2
    rw [hpt a] at h4
    rw [hpt b] at h5
    rw [Sigma.mk.inj_iff]
    refine ⟨rfl, heq_of_eq (Subtype.ext ?_)⟩
    rw [← h4, ← h5]
    exact congrFun h _
  refine ⟨κ, hκ, fun a => range (s a), fun a => (hemb a).isOpen_range, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun e => ?_
    have he : p e ∈ ⋃ k, U k := hcov ▸ mem_univ _
    obtain ⟨k, hk⟩ := mem_iUnion.1 he
    obtain ⟨a, -, ha⟩ := hsheet ⟨k, _, hk⟩ e hk
    exact mem_iUnion.2 ⟨a, ha⟩
  · intro S hS
    by_contra hne
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 hne
    have he' : ∀ a ∈ S, e ∈ range (s a) := fun a ha => mem_iInter₂.1 he a ha
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hS
    have hmem : ∀ a ∈ S, p e ∈ U a.1.1 := fun a ha => by
      obtain ⟨z, rfl⟩ := he' a ha
      rw [hs]
      exact z.2
    have hdist : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.1.1 ≠ b.1.1 := fun a ha b hb hab h =>
      hab (hsame a b (Subtype.ext h) ⟨e, he' a ha, he' b hb⟩)
    have := h3 _ _ _ (hdist a ha b hb hab) (hdist b hb c hc hbc) (hdist a ha c hc hac)
    exact (this ▸ ⟨⟨hmem a ha, hmem b hb⟩, hmem c hc⟩ : p e ∈ (∅ : Set Y))
  · intro S hSne hne
    obtain ⟨e, he⟩ := hne
    have he' : ∀ a ∈ S, e ∈ range (s a) := fun a ha => mem_iInter₂.1 he a ha
    obtain ⟨a, ha⟩ := hSne
    by_cases hS : ∃ b ∈ S, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hS
      have hkl : a.1.1 ≠ b.1.1 := fun h => hba
        (hsame a b (Subtype.ext h) ⟨e, he' a ha, he' b hb⟩).symm
      have hea : p e ∈ U a.1.1 := by
        obtain ⟨z, rfl⟩ := he' a ha
        rw [hs]
        exact z.2
      have heb : p e ∈ U b.1.1 := by
        obtain ⟨z, rfl⟩ := he' b hb
        rw [hs]
        exact z.2
      have hc := h2 _ _ hkl ⟨p e, hea, heb⟩
      -- the two sections agree on the intersection
      let sa : ↥(U a.1.1 ∩ U b.1.1) → P := fun z => s a ⟨z.1, z.2.1⟩
      let sb : ↥(U a.1.1 ∩ U b.1.1) → P := fun z => s b ⟨z.1, z.2.2⟩
      have hsac : Continuous sa := (s a).continuous.comp (continuous_subtype_val.subtype_mk _)
      have hsbc : Continuous sb := (s b).continuous.comp (continuous_subtype_val.subtype_mk _)
      have hpre : PreconnectedSpace ↥(U a.1.1 ∩ U b.1.1) := inferInstance
      have hab : sa = sb := by
        refine hp.section_eq hpre sa sb hsac hsbc (fun z => hs a _) (fun z => hs b _) ⟨p e, hea, heb⟩ ?_
        obtain ⟨z, hz⟩ := he' a ha
        obtain ⟨z', hz'⟩ := he' b hb
        have h4 : z = ⟨p e, hea⟩ := Subtype.ext (by rw [← hs a z, hz])
        have h5 : z' = ⟨p e, heb⟩ := Subtype.ext (by rw [← hs b z', hz'])
        change s a ⟨p e, hea⟩ = s b ⟨p e, heb⟩
        rw [← h4, ← h5, hz, hz']
      have hset : (⋂ k ∈ S, range (s k)) = range sa := by
        ext x
        constructor
        · intro hx
          obtain ⟨z, rfl⟩ := mem_iInter₂.1 hx a ha
          obtain ⟨z', hz'⟩ := mem_iInter₂.1 hx b hb
          have : (z : Y) = z' := by rw [← hs a z, ← hs b z', hz']
          exact ⟨⟨z.1, z.2, this ▸ z'.2⟩, rfl⟩
        · rintro ⟨z, rfl⟩
          refine mem_iInter₂.2 fun c hcS => ?_
          by_cases hca : c = a
          · subst hca
            exact ⟨⟨z.1, z.2.1⟩, rfl⟩
          · by_cases hcb : c = b
            · subst hcb
              exact ⟨⟨z.1, z.2.2⟩, (congrFun hab z).symm⟩
            · exfalso
              have hac : a.1.1 ≠ c.1.1 := fun h => hca
                (hsame a c (Subtype.ext h) ⟨e, he' a ha, he' c hcS⟩).symm
              have hbc : b.1.1 ≠ c.1.1 := fun h => hcb
                (hsame b c (Subtype.ext h) ⟨e, he' b hb, he' c hcS⟩).symm
              have hec : p e ∈ U c.1.1 := by
                obtain ⟨z, rfl⟩ := he' c hcS
                rw [hs]
                exact z.2
              have := h3 _ _ _ hkl hbc hac
              exact (this ▸ ⟨⟨hea, heb⟩, hec⟩ : p e ∈ (∅ : Set Y))
      have hsemb : IsOpenEmbedding sa := hp.isOpenEmbedding_section ((hUo _).inter (hUo _)) sa hsac
        (fun z => hs a _)
      rw [hset]
      exact hsemb.isEmbedding.toHomeomorph.symm.contractibleSpace_iff.2 hc
    · push Not at hS
      have hset : (⋂ k ∈ S, range (s k)) = range (s a) := by
        ext x
        constructor
        · exact fun hx => mem_iInter₂.1 hx a ha
        · intro hx
          refine mem_iInter₂.2 fun c hcS => ?_
          rw [hS c hcS]
          exact hx
      rw [hset]
      exact (hemb a).isEmbedding.toHomeomorph.symm.contractibleSpace_iff.2 (hcU a.1)

end IsCoveringMap
