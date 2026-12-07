/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.SpectralPartition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ClosedFibreGlobalSections
import StacksFrontier.RingTheory.Henselian.Pair.LocalRing

/-!
# SGA 4, Exposé XII, 5.7: connected components

Let `X` be proper over a henselian local ring and `X₀` its closed fibre. Then `X₀` and `X` have the same connected components
(`bijective_connectedComponentsMap_closedFibre`), and there are finitely many (`finite_connectedComponents`). There is no
noetherian hypothesis. The input is Stacks 0A0B: the closure of every point of `X` meets `X₀` in a connected set.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Topology

namespace SGA.SGA4.ExposeXII

variable (A : Type u) [CommRing A] [HenselianLocalRing A] {X X₀ : Scheme.{u}} {f : X ⟶ Spec (.of A)} {i : X₀ ⟶ X}
  {f₀ : X₀ ⟶ Spec (.of (ResidueField A))}
  (hsq : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom (algebraMap A (ResidueField A)))))

/-- A connected component is open if there are finitely many of them. -/
lemma isClopen_connectedComponent_of_finite {T : Type*} [TopologicalSpace T] [Finite (_root_.ConnectedComponents T)] (b : T) :
    IsClopen (connectedComponent b) := by
  refine ⟨isClosed_connectedComponent, ?_⟩
  rw [← isClosed_compl_iff]
  have h : (connectedComponent b)ᶜ = ⋃ c : {c : _root_.ConnectedComponents T // c ≠ b},
      ((↑) : T → _root_.ConnectedComponents T) ⁻¹' {c.1} := by
    ext x
    simp [← ConnectedComponents.coe_eq_coe']
  rw [h]
  refine isClosed_iUnion_of_finite fun ⟨c, _⟩ ↦ ?_
  obtain ⟨c, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent

/-- A noetherian space has finitely many connected components. -/
lemma finite_connectedComponents_of_noetherianSpace (T : Type*) [TopologicalSpace T] [TopologicalSpace.NoetherianSpace T] :
    Finite (_root_.ConnectedComponents T) := by
  have : Finite (irreducibleComponents T) := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  refine Finite.of_surjective (fun Z : irreducibleComponents T ↦
    (Z.2.1.nonempty.some : _root_.ConnectedComponents T)) fun x ↦ ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
  refine ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩, ConnectedComponents.coe_eq_coe'.2 ?_⟩
  exact (isIrreducible_irreducibleComponent (x := x)).isConnected.isPreconnected.subset_connectedComponent
    mem_irreducibleComponent (Set.Nonempty.some_mem _)

include hsq

/-- The closure of a point of `X` meets the closed fibre in a connected set. -/
lemma isConnected_range_inter_closure [IsProper f] (x : X) : _root_.IsConnected (Set.range i ∩ closure ({x} : Set X)) := by
  have h₁ := isConnected_closedFibre_inter_closure_of_henselianPair A (maximalIdeal A) (henselianPair_maximalIdeal A) f
    (fun g _ ↦ Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_isProper g) x
  have h₂ : Set.range i = f ⁻¹' PrimeSpectrum.zeroLocus (maximalIdeal A : Set A) := by
    have h₃ : Set.range i = f ⁻¹' Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (ResidueField A)))) := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨f₀ w, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hsq.w]⟩
      · rintro ⟨w, hw⟩
        obtain ⟨t, ht, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
          (g := Spec.map (CommRingCat.ofHom (algebraMap A (ResidueField A)))) z w hw.symm
        refine ⟨hsq.isoPullback.inv t, ?_⟩
        rw [← Scheme.Hom.comp_apply, hsq.isoPullback_inv_fst, ht]
    rw [h₃]
    congr 1
    have h₄ := range_comap_of_surjective (ResidueField A) (algebraMap A (ResidueField A)) residue_surjective
    rw [show RingHom.ker (algebraMap A (ResidueField A)) = maximalIdeal A from ker_residue] at h₄
    exact h₄
  rw [h₂]
  exact h₁

/-- Every open and closed set of the closed fibre comes from an open and closed set of `X`. -/
lemma exists_isClopen_preimage [IsProper f] (V : Set X₀) (hV : IsClopen V) : ∃ U : Set X, IsClopen U ∧ i ⁻¹' U = V := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (ResidueField A)))) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  have hi : IsClosedImmersion i := MorphismProperty.of_isPullback hsq.flip inferInstance
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).1 inferInstance
  have : QuasiSeparatedSpace X := (quasiSeparated_iff_quasiSeparatedSpace f).1 inferInstance
  have : SpectralSpace X := {}
  have hie : IsClosedEmbedding i := i.isClosedEmbedding
  have hcl (W : Set X₀) (hW : IsClosed W) : IsClosed (i '' W) := hie.isClosedMap W hW
  have hemp : i '' V ∪ i '' Vᶜ = Set.range i := by rw [← Set.image_union, Set.union_compl_self, Set.image_univ]
  obtain ⟨U₁, U₂, h₁, h₂, hU, hd, e₁, e₂⟩ := exists_isClosed_partition (X := X) (Z := Set.range i) (Z₁ := i '' V) (Z₂ := i '' Vᶜ)
    hie.isClosed_range (isConnected_range_inter_closure A hsq) ((hcl V hV.1).preimage continuous_subtype_val)
    ((hcl _ hV.2.isClosed_compl).preimage continuous_subtype_val) hemp
    ((Set.disjoint_image_iff hie.injective).2 disjoint_compl_right)
  have hc : U₁ = U₂ᶜ := by
    exact IsCompl.eq_compl ⟨hd, codisjoint_iff.2 hU⟩
  refine ⟨U₁, ⟨h₁, hc ▸ h₂.isOpen_compl⟩, ?_⟩
  ext v
  constructor
  · intro hv
    have h₃ : i v ∈ i '' V := e₁ ▸ ⟨⟨v, rfl⟩, hv⟩
    obtain ⟨v', hv', h₄⟩ := h₃
    rwa [← hie.injective h₄]
  · intro hv
    exact (e₁ ▸ (⟨v, hv, rfl⟩ : i v ∈ i '' V) : i v ∈ Set.range i ∩ U₁).2

/-- XII.5.7: if `X` is proper over a henselian local ring, the connected components of the closed fibre and of `X` are the same. -/
theorem bijective_connectedComponentsMap_closedFibre [IsProper f] :
    Function.Bijective (i.continuous.connectedComponentsMap) := by
  have hf₀ : IsProper f₀ := MorphismProperty.of_isPullback hsq inferInstance
  have : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have : CompactSpace X₀ := (quasiCompact_iff_compactSpace f₀).1 inferInstance
  have : IsNoetherian X₀ := {}
  have hfin := finite_connectedComponents_of_noetherianSpace X₀
  constructor
  · intro a b hab
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    have h₁ : i a ∈ connectedComponent (i b) := ConnectedComponents.coe_eq_coe'.1 hab
    by_contra hne
    have h₂ : a ∉ connectedComponent b := fun h ↦ hne (ConnectedComponents.coe_eq_coe'.2 h)
    have hop : IsClopen (connectedComponent b) := isClopen_connectedComponent_of_finite b
    obtain ⟨U, hU, hUb⟩ := exists_isClopen_preimage A hsq _ hop
    have h₃ : i b ∈ U := by
      have : b ∈ i ⁻¹' U := hUb ▸ mem_connectedComponent
      exact this
    have h₄ : i a ∈ U := hU.connectedComponent_subset h₃ h₁
    exact h₂ (hUb ▸ h₄)
  · intro x
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨z, ⟨w, rfl⟩, hz⟩ := (isConnected_range_inter_closure A hsq x).nonempty
    refine ⟨(w : _root_.ConnectedComponents X₀), ?_⟩
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    exact closure_minimal (Set.singleton_subset_iff.2 mem_connectedComponent) isClosed_connectedComponent hz

/-- XII.5.7, the remark after it: a proper scheme over a henselian local ring has finitely many connected components. -/
theorem finite_connectedComponents [IsProper f] : Finite (_root_.ConnectedComponents X) := by
  have hf₀ : IsProper f₀ := MorphismProperty.of_isPullback hsq inferInstance
  have : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have : CompactSpace X₀ := (quasiCompact_iff_compactSpace f₀).1 inferInstance
  have : IsNoetherian X₀ := {}
  have hfin := finite_connectedComponents_of_noetherianSpace X₀
  exact Finite.of_surjective _ (bijective_connectedComponentsMap_closedFibre A hsq).2

end SGA.SGA4.ExposeXII
