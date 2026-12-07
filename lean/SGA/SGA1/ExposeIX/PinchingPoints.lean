/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Topology.DiscreteSubset
import SGA.SGA1.ExposeIII.LiftingCriterion
import SGA.SGA1.ExposeIX.ComponentPoints

/-!
# SGA 1, IX.5.4: the geometric points of `S'' = S' ×_S S'` and `S'''` for a pinching

Let `h : Z ⟶ S` be finite and `p : Spec K ⟶ S` a geometric point with centre `s`, `K` algebraically
closed. Every point of `Z` over `s` underlies a point `Spec K ⟶ Z` over `p`
(`exists_geometricPoint`), and exactly one if `κ(s)` is separably closed
(`eq_of_centre_eq`).

If `T ⊆ S` is closed and discrete, every subset of `h⁻¹(T)` is closed
(`isClosed_of_subset_preimage`). Hence, if `δ : S' ⟶ Z` is a closed immersion of a connected scheme
whose range contains all points of `Z` outside `h⁻¹(T)`, the connected components of `Z` are the
range of `δ` and the points outside it (`mk_eq_mk_iff`, `discreteTopology_connectedComponents`).
This is applied to the diagonals of `S''` and `S'''`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

section GeometricPoints

variable {Z S : Scheme.{u}} (h : Z ⟶ S) {K : Type u} [Field K]

/-- Let `h` be finite and `p` a geometric point of `S` with values in an algebraically closed field
`K`. Every point of `Z` over the centre of `p` underlies a `K`-point over `p`. -/
theorem exists_geometricPoint [IsFinite h] [IsAlgClosed K] (p : Spec (.of K) ⟶ S) (z : Z)
    (hz : h z = centre p) : ∃ u : Spec (.of K) ⟶ Z, u ≫ h = p ∧ centre u = z := by
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := h) (g := p) z
    (IsLocalRing.closedPoint K) hz
  have : IsLocallyArtinian (pullback h p) :=
    IsLocallyArtinian.of_locallyQuasiFinite (pullback.snd h p)
  have hcl : IsClosed ({w} : Set ↥(pullback h p)) := isClosed_discrete _
  refine ⟨pointOfClosedPoint (pullback.snd h p) w hcl ≫ pullback.fst h p, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, pointOfClosedPoint_comp_assoc]
  · rw [centre_comp]
    exact (congrArg _ (pointOfClosedPoint_apply _ _ _ _)).trans hw

/-- The residue extensions of a finite morphism are finite. -/
lemma finite_residueFieldMap [IsFinite h] (z : Z) : (h.residueFieldMap z).hom.Finite := by
  refine ExposeIII.finite_residueFieldMap_of_isClosed_fiber h _ fun x' hx' hx'' ↦ ?_
  have hd := h.isDiscrete_preimage_singleton (h z)
  by_contra hne
  obtain ⟨U, hU, hUe⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd x' hx''
  have h1 : x' ∈ U := (hUe.symm ▸ Set.mem_singleton x' : x' ∈ U ∩ _).1
  have h2 : z ∈ U ∩ h ⁻¹' {h z} := ⟨hx'.mem_open hU h1, rfl⟩
  rw [hUe] at h2
  exact hne h2.symm

/-- The residue field of a point of a finite `S`-scheme is separably closed if that of its image
is. -/
lemma isSepClosed_residueField [IsFinite h] (z : Z) (hs : IsSepClosed (S.residueField (h z))) :
    IsSepClosed (Z.residueField z) := by
  have hfin := finite_residueFieldMap h z
  algebraize [(h.residueFieldMap z).hom]
  have : Module.Finite (S.residueField (h z)) (Z.residueField z) := hfin
  exact Algebra.IsAlgebraic.isSepClosed (F := S.residueField (h z)) (E := Z.residueField z)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Let `h` be finite and `p` a geometric point of `S` whose centre has a separably closed residue
field. Two points over `p` with the same centre are equal. -/
theorem eq_of_centre_eq [IsFinite h] {u₁ u₂ : Spec (.of K) ⟶ Z} (hu : u₁ ≫ h = u₂ ≫ h)
    (hc : centre u₁ = centre u₂) (hs : IsSepClosed (S.residueField (h (centre u₁)))) :
    u₁ = u₂ := by
  change u₁ (IsLocalRing.closedPoint K) = u₂ (IsLocalRing.closedPoint K) at hc
  change IsSepClosed (S.residueField (h (u₁ (IsLocalRing.closedPoint K)))) at hs
  obtain ⟨e, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp congr((S.SpecToEquivOfField K) $(hu))
  apply (Z.SpecToEquivOfField K).injective
  dsimp at e he
  simp only [Scheme.descResidueField_stalkClosedPointTo_comp] at e he
  rw [← h.residueFieldMap_congr'_assoc hc, CommRingCat.hom_ext_iff] at he
  rw [Scheme.SpecToEquivOfField_eq_iff]
  have hfin := finite_residueFieldMap h (u₁ (IsLocalRing.closedPoint K))
  algebraize [(h.residueFieldMap (u₁ (IsLocalRing.closedPoint K))).hom]
  have : Module.Finite (S.residueField (h (u₁ (IsLocalRing.closedPoint K))))
    (Z.residueField (u₁ (IsLocalRing.closedPoint K))) := hfin
  have : IsPurelyInseparable (S.residueField (h (u₁ (IsLocalRing.closedPoint K))))
      (Z.residueField (u₁ (IsLocalRing.closedPoint K))) :=
    inferInstance
  refine ⟨hc, CommRingCat.hom_ext ?_⟩
  exact IsPurelyInseparable.injective_comp_algebraMap
    (S.residueField (h (u₁ (IsLocalRing.closedPoint K))))
    (Z.residueField (u₁ (IsLocalRing.closedPoint K))) _ he

end GeometricPoints

section Components

variable {Z S S' : Scheme.{u}} (h : Z ⟶ S) [IsFinite h] {T : Set S} (hT : IsClosed T)
  (hTd : _root_.IsDiscrete T) (δ : S' ⟶ Z) [IsClosedImmersion δ]
  (hδ : ∀ z ∉ Set.range δ, h z ∈ T)

include hT hTd in
/-- If `T` is closed and discrete and `h` is finite, every subset of `h⁻¹(T)` is closed. -/
lemma isClosed_of_subset_preimage {A : Set Z} (hA : A ⊆ h ⁻¹' T) : IsClosed A :=
  isClosed_of_subset_discrete_closed hA (h.isDiscrete_preimage hTd) (hT.preimage h.continuous)

include hT hTd hδ in
omit [IsClosedImmersion δ] in
lemma isClosed_diff_range (A : Set Z) : IsClosed ((Set.range δ)ᶜ \ A) :=
  isClosed_of_subset_preimage h hT hTd fun z hz ↦ hδ z hz.1

include hT hTd hδ in
lemma isClopen_range : IsClopen (Set.range δ) :=
  ⟨δ.isClosedEmbedding.isClosed_range, by
    have := isClosed_diff_range h hT hTd δ hδ ∅
    rwa [Set.sdiff_empty, isClosed_compl_iff] at this⟩

include hT hTd hδ in
/-- The points outside the range of `δ` are isolated. -/
lemma isClopen_singleton {z : Z} (hz : z ∉ Set.range δ) : IsClopen ({z} : Set Z) := by
  refine ⟨isClosed_of_subset_preimage h hT hTd ?_, ?_⟩
  · rintro _ rfl
    exact hδ _ hz
  · have h1 : IsOpen (Set.range δ ∪ ((Set.range δ)ᶜ \ {z}))ᶜ :=
      ((isClopen_range h hT hTd δ hδ).1.union
        (isClosed_diff_range h hT hTd δ hδ {z})).isOpen_compl
    convert h1 using 1
    ext w
    simp only [Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or,
      not_and, not_not]
    exact ⟨fun h ↦ by subst h; exact ⟨hz, fun _ ↦ rfl⟩, fun h ↦ h.2 h.1⟩

variable [ConnectedSpace S']

include hT hTd hδ in
lemma connectedComponent_of_mem_range {z : Z} (hz : z ∈ Set.range δ) :
    connectedComponent z = Set.range δ :=
  ((isClopen_range h hT hTd δ hδ).connectedComponent_subset hz).antisymm
    ((isPreconnected_range δ.continuous).subset_connectedComponent hz)

include hT hTd hδ in
omit [ConnectedSpace S'] in
lemma connectedComponent_of_notMem_range {z : Z} (hz : z ∉ Set.range δ) :
    connectedComponent z = {z} :=
  ((isClopen_singleton h hT hTd δ hδ hz).connectedComponent_subset rfl).antisymm
    (Set.singleton_subset_iff.mpr mem_connectedComponent)

include hT hTd hδ in
/-- The connected components are open. -/
theorem discreteTopology_connectedComponents : DiscreteTopology (ConnectedComponents Z) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro c
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
    connectedComponents_preimage_singleton]
  by_cases hz : z ∈ Set.range δ
  · rw [connectedComponent_of_mem_range h hT hTd δ hδ hz]
    exact (isClopen_range h hT hTd δ hδ).2
  · rw [connectedComponent_of_notMem_range h hT hTd δ hδ hz]
    exact (isClopen_singleton h hT hTd δ hδ hz).2

include hT hTd hδ in
/-- The components: the range of `δ`, and the points outside it. -/
theorem mk_eq_mk_iff (z w : Z) :
    (ConnectedComponents.mk z : ConnectedComponents Z) = ConnectedComponents.mk w ↔
      (z ∈ Set.range δ ∧ w ∈ Set.range δ) ∨ z = w := by
  rw [ConnectedComponents.coe_eq_coe']
  by_cases hw : w ∈ Set.range δ
  · rw [connectedComponent_of_mem_range h hT hTd δ hδ hw]
    exact ⟨fun h ↦ Or.inl ⟨h, hw⟩, fun h ↦ h.elim And.left fun h ↦ h ▸ hw⟩
  · rw [connectedComponent_of_notMem_range h hT hTd δ hδ hw, Set.mem_singleton_iff]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h ↦ absurd h.2 hw) id⟩

section ComponentPoints

variable {Ω : Type u} [Field Ω] (a : Spec (.of Ω) ⟶ S') {J : Type u} (K : J → Type u)
  [∀ j, Field (K j)] (pt : ∀ j, Spec (.of (K j)) ⟶ Z)

/-- The field of the geometric point of a component. -/
abbrev fieldOfRange (Ω : Type u) (K : J → Type u) (i : Option J) : Type u := i.casesOn Ω K

instance fieldOfRange.field : ∀ i, Field (fieldOfRange Ω K i)
  | none => inferInstanceAs (Field Ω)
  | some j => inferInstanceAs (Field (K j))

instance fieldOfRange.isSepClosed [IsSepClosed Ω] [∀ j, IsSepClosed (K j)] :
    ∀ i, IsSepClosed (fieldOfRange Ω K i)
  | none => inferInstanceAs (IsSepClosed Ω)
  | some j => inferInstanceAs (IsSepClosed (K j))

/-- The geometric point of a component. -/
noncomputable def ptOfRange : ∀ i : Option J, Spec (.of (fieldOfRange Ω K i)) ⟶ Z
  | none => a ≫ δ
  | some j => pt j

/-- A geometric point of every component of `Z`: a point `a` of `S'`, and for every point of `Z`
outside the range of `δ` a geometric point centred at it. -/
noncomputable def componentPointsOfRange [IsSepClosed Ω] [∀ j, IsSepClosed (K j)]
    (hpt : Function.Injective fun j ↦ centre (pt j))
    (hr : Set.range (fun j ↦ centre (pt j)) = (Set.range δ)ᶜ) :
    ComponentPoints Z (Option J) where
  Ω := fieldOfRange Ω K
  pt := ptOfRange δ a K pt
  bijective := by
    have hout (j : J) : centre (pt j) ∉ Set.range δ := by
      have : centre (pt j) ∈ (Set.range δ)ᶜ := hr ▸ ⟨j, rfl⟩
      exact this
    have hin : centre (a ≫ δ) ∈ Set.range δ := by
      rw [centre_comp]
      exact ⟨_, rfl⟩
    have hdisj : ∀ i j : Option J, (ConnectedComponents.mk (centre (ptOfRange δ a K pt i)) :
        ConnectedComponents Z) = ConnectedComponents.mk (centre (ptOfRange δ a K pt j)) →
          i = j := by
      rintro (- | i) (- | j) hij
      · rfl
      · exact (((mk_eq_mk_iff h hT hTd δ hδ _ _).mp hij).elim (fun h ↦ hout j h.2)
          fun h ↦ hout j (h ▸ hin)).elim
      · exact (((mk_eq_mk_iff h hT hTd δ hδ _ _).mp hij).elim (fun h ↦ hout i h.1)
          fun h ↦ hout i (h ▸ hin)).elim
      · exact congrArg some (((mk_eq_mk_iff h hT hTd δ hδ _ _).mp hij).elim
          (fun h ↦ (hout i h.1).elim) fun h ↦ hpt h)
    refine ⟨fun i j hij ↦ hdisj i j hij, fun c ↦ ?_⟩
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    by_cases hz : z ∈ Set.range δ
    · exact ⟨none, (mk_eq_mk_iff h hT hTd δ hδ _ _).mpr (Or.inl ⟨hin, hz⟩)⟩
    · obtain ⟨j, hj⟩ : z ∈ Set.range fun j ↦ centre (pt j) := hr ▸ hz
      exact ⟨some j, congrArg _ hj⟩

end ComponentPoints

end Components

end SGA.SGA1.ExposeIX
