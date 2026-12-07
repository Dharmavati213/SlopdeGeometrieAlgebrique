/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicityBaseChange
import SGA.Foundations.Etale.LocalAcyclicityFlatReduced
import SGA.Foundations.Etale.LocalAcyclicityMilnorOfBaseChange
import SGA.SGA1.ExposeI.DominantUnramified
import SGA.SGA1.ExposeXIII.HomotopySequenceExact
import SGA.SGA1.ExposeXIII.NormalCrossingsBaseChange
import SGA.SGA1.ExposeXIII.TameFundamentalGroup

/-!
# SGA 1, Exposé XIII, 4.4, third part: the complement of a divisor with normal crossings is connected

Let `p : Z ⟶ S`, `Y` the support of a divisor of `Z` with normal crossings relative to `S`, and `X = Z - Y`.

* `connectedSpace_of_isNormalCrossingsSupport`: if `Z` is connected and locally noetherian, then `X` is connected.
* `geometricallyConnected_of_isNormalCrossingsSupport`: if `p` has geometrically connected fibres, so has `X ⟶ S`.
* `isZeroAcyclic_of_isNormalCrossingsSupport`: if moreover `p` is flat, then `X ⟶ S` is `0`-acyclic.
* `isLocallyZeroAcyclic_of_flat`: a flat morphism with geometrically reduced fibres is locally `0`-acyclic.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {Z S : Scheme.{u}} {p : Z ⟶ S} {Y : Set Z} {X : Z.Opens}

/-- Near a point of `Y`, the complement of `Y` is connected: there is a connected scheme `N` with a map to `X`, whose image meets every open set whose
trace on `X` has the point in its closure. -/
lemma exists_connected_nbhd [IsLocallyNoetherian Z] (hY : IsNormalCrossingsSupport p Y) (hX : (X : Set Z) = Yᶜ) (y : Z) (hy : y ∈ Y) :
    ∃ (N : Scheme.{u}) (_ : ConnectedSpace N) (g : N ⟶ Z), (∀ n, g n ∈ X ∧ g n ⤳ y) ∧
      ∀ O : Set Z, IsOpen O → O ⊆ X → y ∈ closure O → ∃ n, g n ∈ O := by
  obtain ⟨α, W, e, he, hcov, hloc⟩ := hY
  obtain ⟨a, w, rfl⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ y)
  have := he a
  obtain ⟨ι, _, f, hf, hYa⟩ := hloc a
  have : IsLocallyNoetherian (W a) := LocallyOfFiniteType.isLocallyNoetherian (e a)
  let ξ := (W a).fromSpecAlgClosure w
  have hξw : ξ.fromSpecStrictLocalization (IsLocalRing.closedPoint ξ.strictLocalization) = w := by
    rw [Scheme.Hom.fromSpecStrictLocalization_closedPoint]
    obtain ⟨z, hz⟩ : ∃ z, ξ z = w := ⟨_, Scheme.fromSpecAlgClosure_apply _ _⟩
    exact (Scheme.Hom.apply_eq_imagePoint ξ z).symm.trans hz
  have hξ : ξ.imagePoint ∈ ⋃ i, (W a).zeroLocus {f i} := by
    rw [← Scheme.Hom.fromSpecStrictLocalization_closedPoint, hξw, ← hYa]
    exact hy
  have hmem (n : Spec ξ.strictLocalization) : n ∈ complementOpens ξ f ↔ e a (ξ.fromSpecStrictLocalization n) ∈ X := by
    have h₁ := congrArg (n ∈ ·) (coe_complementOpens_compl ξ (f := f))
    have h₂ : n ∉ complementOpens ξ f ↔ ξ.fromSpecStrictLocalization n ∈ (e a) ⁻¹' Y := by
      rw [hYa]
      exact iff_of_eq h₁
    have h₃ : e a (ξ.fromSpecStrictLocalization n) ∈ X ↔ e a (ξ.fromSpecStrictLocalization n) ∉ Y := by
      rw [← SetLike.mem_coe, hX]
      rfl
    rw [h₃, ← not_iff_not, not_not]
    exact h₂
  refine ⟨_, connectedSpace_complementOpens ξ hf hξ, (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization ≫ e a, fun n ↦ ?_, fun O hO hOX hOy ↦ ?_⟩
  · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    refine ⟨(hmem _).1 n.2, ?_⟩
    have h₁ : (complementOpens ξ f).ι n ⤳ IsLocalRing.closedPoint ξ.strictLocalization := IsLocalRing.specializes_closedPoint _
    have h₂ := (h₁.map ξ.fromSpecStrictLocalization.continuous).map (e a).continuous
    rw [hξw] at h₂
    exact h₂
  · have hw : w ∈ closure ((e a) ⁻¹' O) := by
      rw [← (e a).isOpenMap.preimage_closure_eq_closure_preimage (e a).continuous]
      exact hOy
    obtain ⟨v, hv, hvw⟩ := ExposeI.exists_mem_specializes_of_mem_closure (hO.preimage (e a).continuous) hw
    obtain ⟨n, -, hn⟩ := Flat.generalizingMap ξ.fromSpecStrictLocalization (hξw ▸ hvw)
    have hn' : e a (ξ.fromSpecStrictLocalization n) ∈ O := by
      rw [hn]
      exact hv
    refine ⟨⟨n, (hmem n).2 (hOX hn')⟩, ?_⟩
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact hn'

/-- The complement of `Y` is dense. -/
lemma dense_of_isNormalCrossingsSupport [IsLocallyNoetherian Z] (hY : IsNormalCrossingsSupport p Y) (hX : (X : Set Z) = Yᶜ) : Dense (X : Set Z) := by
  intro y
  by_cases hy : y ∈ Y
  · obtain ⟨N, _, g, hg, -⟩ := exists_connected_nbhd hY hX y hy
    obtain ⟨n⟩ : Nonempty N := inferInstance
    exact closure_mono (Set.singleton_subset_iff.2 (hg n).1) (specializes_iff_mem_closure.1 (hg n).2)
  · exact subset_closure (by rw [hX]; exact hy)

/-- The complement of a divisor with normal crossings relative to `S` is connected. -/
theorem connectedSpace_of_isNormalCrossingsSupport [IsLocallyNoetherian Z] [ConnectedSpace Z] (hY : IsNormalCrossingsSupport p Y)
    (hX : (X : Set Z) = Yᶜ) : ConnectedSpace X := by
  have hd := dense_of_isNormalCrossingsSupport hY hX
  have hne : Nonempty X := by
    obtain ⟨z⟩ : Nonempty Z := inferInstance
    obtain ⟨x, hx⟩ := hd.nonempty_iff.2 ⟨z⟩
    exact ⟨⟨x, hx⟩⟩
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun s hs ↦ ?_, toNonempty := hne }
  by_contra h
  push Not at h
  obtain ⟨h₁, h₂⟩ := h
  let O₁ : Set Z := Subtype.val '' s
  let O₂ : Set Z := Subtype.val '' sᶜ
  have hO₁ : IsOpen O₁ := X.isOpen.isOpenMap_subtype_val _ hs.isOpen
  have hO₂ : IsOpen O₂ := X.isOpen.isOpenMap_subtype_val _ hs.compl.isOpen
  have hX₁ : O₁ ⊆ X := Subtype.coe_image_subset _ _
  have hX₂ : O₂ ⊆ X := Subtype.coe_image_subset _ _
  have hcov : (Set.univ : Set Z) ⊆ closure O₁ ∪ closure O₂ := by
    rw [← closure_union, ← Set.image_union, Set.union_compl_self, Subtype.coe_image_univ]
    exact fun z _ ↦ hd z
  -- a point in both closures
  obtain ⟨y, -, hy₁, hy₂⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ isClosed_closure isClosed_closure hcov
    (by
      obtain ⟨x, hx⟩ := h₁
      exact ⟨x.1, trivial, subset_closure ⟨x, hx, rfl⟩⟩)
    (by
      obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem s).1 h₂
      exact ⟨x.1, trivial, subset_closure ⟨x, hx, rfl⟩⟩)
  have hcl {t : Set X} (ht : IsClosed t) (hy : y ∈ closure (Subtype.val '' t : Set Z)) (hyX : y ∈ X) : (⟨y, hyX⟩ : X) ∈ t := by
    rw [← ht.closure_eq]
    exact (Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image t ▸ hy : (⟨y, hyX⟩ : X) ∈ closure t)
  by_cases hy : y ∈ Y
  · obtain ⟨N, _, g, hg, hN⟩ := exists_connected_nbhd hY hX y hy
    let g' : N → X := fun n ↦ ⟨g n, (hg n).1⟩
    have hg' : Continuous g' := g.continuous.subtype_mk _
    have h₃ := isClopen_iff.1 (hs.preimage hg')
    obtain ⟨n₁, ⟨x₁, hx₁, hn₁⟩⟩ := hN O₁ hO₁ hX₁ hy₁
    obtain ⟨n₂, ⟨x₂, hx₂, hn₂⟩⟩ := hN O₂ hO₂ hX₂ hy₂
    have hn₁' : g' n₁ ∈ s := by
      have : x₁ = g' n₁ := Subtype.ext hn₁
      exact this ▸ hx₁
    have hn₂' : g' n₂ ∉ s := by
      have : x₂ = g' n₂ := Subtype.ext hn₂
      exact this ▸ hx₂
    rcases h₃ with h₃ | h₃
    · exact (h₃ ▸ (show n₁ ∈ g' ⁻¹' s from hn₁') : n₁ ∈ (∅ : Set N))
    · exact hn₂' (show n₂ ∈ g' ⁻¹' s from h₃ ▸ Set.mem_univ n₂)
  · have hyX : y ∈ X := by
      rw [← SetLike.mem_coe, hX]
      exact hy
    exact hcl hs.compl.isClosed hy₂ hyX (hcl hs.isClosed hy₁ hyX)

/-- If `p` has geometrically connected fibres and is locally of finite type, then the complement of a divisor with normal crossings relative to `S` has
geometrically connected fibres. -/
theorem geometricallyConnected_of_isNormalCrossingsSupport [LocallyOfFiniteType p] [GeometricallyConnected p] (hY : IsNormalCrossingsSupport p Y)
    (hX : (X : Set Z) = Yᶜ) : GeometricallyConnected (X.ι ≫ p) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ t ↦ ?_⟩
  let q : pullback p t ⟶ Z := pullback.fst p t
  have hsq : IsPullback q (pullback.snd p t) p t := .of_hasPullback p t
  have : ConnectedSpace ↥(pullback p t) := GeometricallyConnected.geometrically_connectedSpace (f := p) t _ _ hsq
  have hY' := hY.of_isPullback hsq
  have hK : IsLocallyNoetherian (Spec (.of K)) := inferInstance
  have : IsLocallyNoetherian (pullback p t) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd p t)
  have hX' : ((q ⁻¹ᵁ X : (pullback p t).Opens) : Set ↥(pullback p t)) = (q ⁻¹' Y)ᶜ := by
    change q ⁻¹' (X : Set Z) = _
    rw [hX, Set.preimage_compl]
  have h₁ : ConnectedSpace ↥(q ⁻¹ᵁ X : Scheme.{u}) := connectedSpace_of_isNormalCrossingsSupport hY' hX'
  have h₂ : IsPullback (q ∣_ X) ((q ⁻¹ᵁ X).ι ≫ pullback.snd p t) (X.ι ≫ p) t :=
    (isPullback_morphismRestrict q X).paste_vert hsq
  exact (h₂.isoPullback.hom.homeomorph.connectedSpace_iff).1 h₁

/-- **XIII 4.4**, third part: let `p : Z ⟶ S` be flat, locally of finite type and quasi-compact on the complement `X` of a divisor with normal crossings
relative to `S`, with geometrically connected fibres. Then `X ⟶ S` is `0`-acyclic. -/
theorem isZeroAcyclic_of_isNormalCrossingsSupport [Flat p] [LocallyOfFiniteType p] [GeometricallyConnected p] [QuasiCompact (X.ι ≫ p)]
    (hY : IsNormalCrossingsSupport p Y) (hX : (X : Set Z) = Yᶜ) : IsZeroAcyclic (X.ι ≫ p) := fun F ↦ by
  have := geometricallyConnected_of_isNormalCrossingsSupport hY hX
  exact Scheme.isIso_etaleAdjunction_unit_app_of_geometricallyConnected (X.ι ≫ p) F

/-- SGA 4 XV 4.1: a flat morphism, locally of finite presentation, with geometrically reduced fibres is locally `0`-acyclic. -/
theorem isLocallyZeroAcyclic_of_flat {V T : Scheme.{u}} (f : V ⟶ T) [Flat f] [LocallyOfFinitePresentation f] [GeometricallyReduced f] :
    f.IsLocallyZeroAcyclic :=
  Scheme.Hom.isLocallyZeroAcyclic_of_forall_isIso_etaleBaseChangeMap fun _ _ s s' f' h₁ _ _ g _ _ h e hsq F ↦
    f.isUniversallyZeroAcyclicBaseChange_of_flat_of_geometricallyReduced s s' f' h₁ g h e hsq F

end SGA.SGA1.ExposeXIII
