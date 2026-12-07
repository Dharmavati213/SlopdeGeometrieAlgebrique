/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Picard.IntegralSubscheme
import SGA.SGA1.ExposeXIII.TameExactSequence

/-!
# Constructible sheaves on a noetherian scheme

* `isConstructibleSheaf_of_generic`: a sheaf of sets on a noetherian scheme is constructible if, on each integral closed subscheme, it is locally constant with finite values
  over a nonempty open subset.

This is a part of SGA 4 IX 2.4. It is a tool for "`f_* F` is constructible" in XIII 3.1, which is not proved yet.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (ConstantValue etalePullback etalePushforward IsLocallyConstantFiniteSheaf IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Criterion

variable {Y : Scheme.{u}} [IsNoetherian Y] {F : Sheaf Y.smallEtaleTopology (Type u)}

/-- A closed subset is cut into finitely many locally closed pieces, on which `F` is locally constant with finite values. -/
def IsCutInPieces (F : Sheaf Y.smallEtaleTopology (Type u)) (T : Set Y) : Prop :=
  ∃ (n : ℕ) (Z : Fin n → Scheme.{u}) (i : ∀ j, Z j ⟶ Y), (∀ j, IsImmersion (i j)) ∧ (∀ j, Topology.IsConstructible (Set.range (i j))) ∧
    Pairwise (fun j k ↦ Disjoint (Set.range (i j)) (Set.range (i k))) ∧ (⋃ j, Set.range (i j)) = T ∧ ∀ j, IsLocallyConstantFiniteSheaf ((etalePullback (i j)).obj F)

omit [AlgebraicGeometry.IsNoetherian Y] in
/-- One more piece. -/
lemma IsCutInPieces.cons {T : Set Y} (H : IsCutInPieces F T) {Z₀ : Scheme.{u}} (i₀ : Z₀ ⟶ Y) (h₁ : IsImmersion i₀) (h₂ : Topology.IsConstructible (Set.range i₀))
    (h₃ : Disjoint (Set.range i₀) T) (h₄ : IsLocallyConstantFiniteSheaf ((etalePullback i₀).obj F)) : IsCutInPieces F (Set.range i₀ ∪ T) := by
  obtain ⟨n, Z, i, H₁, H₂, H₃, rfl, H₅⟩ := H
  have hd (j : Fin n) : Disjoint (Set.range i₀) (Set.range (i j)) := h₃.mono_right (Set.subset_iUnion (fun j ↦ Set.range (i j)) j)
  let Z' : Fin (n + 1) → Scheme.{u} := Fin.cons Z₀ Z
  let i' : ∀ j, Z' j ⟶ Y := Fin.cons i₀ i
  refine ⟨n + 1, Z', i', Fin.cases h₁ H₁, Fin.cases h₂ H₂, ?_, ?_, Fin.cases h₄ H₅⟩
  · intro j
    refine Fin.cases (fun k ↦ ?_) (fun j k ↦ ?_) j
    · refine Fin.cases (fun h ↦ (h rfl).elim) (fun k _ ↦ hd k) k
    · refine Fin.cases (fun _ ↦ (hd j).symm) (fun k h ↦ H₃ fun e ↦ h (congrArg Fin.succ e)) k
  · ext y
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨j, hj⟩
      revert hj
      refine Fin.cases (fun h ↦ Or.inl h) (fun j h ↦ Or.inr ⟨j, h⟩) j
    · rintro (h | ⟨j, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨j.succ, h⟩

/-- A sheaf of sets on a noetherian scheme is constructible if, on each integral closed subscheme, it is locally constant with finite values over a nonempty open subset. -/
theorem isConstructibleSheaf_of_generic (H : ∀ ⦃Z : Scheme.{u}⦄ (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z], ∃ W : Z.Opens, (W : Set Z).Nonempty ∧
    IsLocallyConstantFiniteSheaf ((etalePullback (W.ι ≫ i)).obj F)) : IsConstructibleSheaf F := by
  have key (T : Closeds Y) : IsCutInPieces F (T : Set Y) := by
    have hN : NoetherianSpace Y := inferInstance
    have hwf : WellFoundedLT (Closeds Y) := ((noetherianSpace_TFAE Y).out 1 2).1 hN
    induction T using hwf.wf.induction with
    | _ T ih =>
      by_cases hT : (T : Set Y) = ∅
      · rw [hT]
        exact ⟨0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, Set.iUnion_of_empty _, fun j ↦ j.elim0⟩
      -- an irreducible component of `T`, and an open part of it
      have hne : Nonempty (T : Set Y) := Set.nonempty_iff_ne_empty'.2 hT
      obtain ⟨t₀⟩ := hne
      let C : Set (T : Set Y) := irreducibleComponent t₀
      have hC : C ∈ irreducibleComponents (T : Set Y) := irreducibleComponent_mem_irreducibleComponents t₀
      obtain ⟨O, hO, hOne, hOC⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      have hCcl : IsClosed C := isClosed_irreducibleComponent
      let C' : Closeds Y := ⟨Subtype.val '' C, T.isClosed.isClosedMap_subtype_val _ hCcl⟩
      have hC'i : IsIrreducible (C' : Set Y) := isIrreducible_irreducibleComponent.image _ continuous_subtype_val.continuousOn
      let Z : Scheme.{u} := (Scheme.IdealSheafData.vanishingIdeal C').subscheme
      let i : Z ⟶ Y := (Scheme.IdealSheafData.vanishingIdeal C').subschemeι
      have hZ : IsIntegral Z := Scheme.IdealSheafData.isIntegral_vanishingIdeal_subscheme C' hC'i
      have hi : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.subschemeι _))
      have hir : Set.range i = (C' : Set Y) := Scheme.IdealSheafData.range_vanishingIdeal_subschemeι C'
      obtain ⟨W, hW, hWF⟩ := H i
      -- it is open in `T`
      obtain ⟨t₁, ht₁⟩ : (Subtype.val ⁻¹' O' : Set (T : Set Y)).Nonempty := hOne
      obtain ⟨z₁, hz₁⟩ : t₁.1 ∈ Set.range i := by
        rw [hir]
        exact ⟨t₁, hOC ht₁, rfl⟩
      let V : Z.Opens := W ⊓ i ⁻¹ᵁ ⟨O', hO'⟩
      have hV : (V : Set Z).Nonempty := by
        have h₁ : ((i ⁻¹ᵁ ⟨O', hO'⟩ : Z.Opens) : Set Z).Nonempty := ⟨z₁, by
          change i z₁ ∈ O'
          rw [hz₁]
          exact ht₁⟩
        have h₂ := nonempty_preirreducible_inter W.isOpen (i ⁻¹ᵁ ⟨O', hO'⟩ : Z.Opens).isOpen hW h₁
        exact h₂
      obtain ⟨G, hG, hGV⟩ := i.isEmbedding.isOpen_iff.1 V.isOpen
      let j : (V : Scheme.{u}) ⟶ Y := V.ι ≫ i
      have hjr : Set.range j = (T : Set Y) ∩ (G ∩ O') := by
        have h₁ : Set.range j = i '' (V : Set Z) := by
          ext y
          constructor
          · rintro ⟨v, rfl⟩
            exact ⟨V.ι v, v.2, (Scheme.Hom.comp_apply V.ι i v).symm⟩
          · rintro ⟨v, hv, rfl⟩
            exact ⟨⟨v, hv⟩, Scheme.Hom.comp_apply V.ι i _⟩
        rw [h₁]
        ext y
        constructor
        · rintro ⟨v, hv, rfl⟩
          have h₂ : i v ∈ (C' : Set Y) := by rw [← hir]; exact ⟨v, rfl⟩
          obtain ⟨c, -, hc⟩ := h₂
          refine ⟨hc ▸ c.2, ?_, hv.2⟩
          have h₃ : v ∈ i ⁻¹' G := by rw [hGV]; exact hv
          exact h₃
        · rintro ⟨hyT, hyG, hyO⟩
          have h₂ : y ∈ Set.range i := by
            rw [hir]
            exact ⟨⟨y, hyT⟩, hOC hyO, rfl⟩
          obtain ⟨v, rfl⟩ := h₂
          refine ⟨v, ?_, rfl⟩
          have h₃ : v ∈ i ⁻¹' G := hyG
          rwa [hGV] at h₃
      let T' : Closeds Y := ⟨(T : Set Y) ∩ (G ∩ O')ᶜ, T.isClosed.inter (hG.inter hO').isClosed_compl⟩
      have hlt : T' < T := by
        refine lt_of_le_of_ne (fun y hy ↦ hy.1) fun h ↦ ?_
        obtain ⟨v, hv⟩ := hV
        have h₂ : j ⟨v, hv⟩ ∈ (T : Set Y) ∩ (G ∩ O') := by
          rw [← hjr]
          exact ⟨_, rfl⟩
        have h₃ : j ⟨v, hv⟩ ∈ (T' : Set Y) := by
          rw [h]
          exact h₂.1
        exact h₃.2 h₂.2
      have hT' := ih T' hlt
      have hcons := hT'.cons j inferInstance (by
          rw [hjr]
          have hopen (O₁ : Set Y) (hO₁ : IsOpen O₁) : Topology.IsConstructible O₁ :=
            IsRetrocompact.isConstructible hO₁ fun O₂ _ _ ↦ NoetherianSpace.isCompact _
          have hclosed : Topology.IsConstructible (T : Set Y) := by
            have h₁ := (hopen _ T.isClosed.isOpen_compl).compl
            rwa [compl_compl] at h₁
          exact hclosed.inter (hopen _ (hG.inter hO')))
        (by
          rw [hjr, Set.disjoint_left]
          exact fun y hy hy' ↦ hy'.2 hy.2) (by
          have h₁ : IsLocallyConstantFiniteSheaf ((etalePullback (Z.homOfLE (inf_le_left : V ≤ W))).obj ((etalePullback (W.ι ≫ i)).obj F)) := hWF.etalePullback _
          have e : Z.homOfLE (inf_le_left : V ≤ W) ≫ W.ι ≫ i = j := by rw [Scheme.homOfLE_ι_assoc]
          exact h₁.of_iso ((Scheme.etalePullbackComp _ _).app F ≪≫ eqToIso (by rw [e])))
      have hun : Set.range j ∪ (T' : Set Y) = (T : Set Y) := by
        rw [hjr]
        ext y
        constructor
        · rintro (h | h)
          · exact h.1
          · exact h.1
        · intro h
          by_cases hy : y ∈ G ∩ O'
          · exact Or.inl ⟨h, hy⟩
          · exact Or.inr ⟨h, hy⟩
      rwa [hun] at hcons
  exact key ⊤

end Criterion

end SGA.SGA1.ExposeXIII
