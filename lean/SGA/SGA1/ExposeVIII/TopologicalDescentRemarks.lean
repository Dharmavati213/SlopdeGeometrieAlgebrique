/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import SGA.SGA1.ExposeVIII.TopologicalDescent

/-!
# SGA 1, Exposé VIII, the remarks in 4.1 and after 4.6

* VIII.4.1 asks that `Z` is the image of a quasi-compact morphism to `Y`. SGA notes: this is true if
  `Y` is noetherian and `Z` is constructible (`exists_quasiCompact_range_eq`). So the formula of 4.1 holds
  for these sets (`preimage_closure_eq_of_isConstructible`).
* The N.B. after VIII.4.6: some properties descend along a faithfully flat morphism `f` which need not
  be quasi-compact, if the morphism `g` is quasi-compact. These are: "homeomorphism into"
  (`isEmbedding_of_isPullback` in `TopologicalDescent`), "homeomorphism onto"
  (`isHomeomorph_of_isPullback`), and "the topology of the image is the quotient topology"
  (`isQuotientMap_rangeFactorization_of_isPullback`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Topology

namespace SGA.SGA1.ExposeVIII

section Constructible

variable {Y : Scheme.{u}}

/-- VIII.4.1 (remark): a constructible subset of a noetherian scheme `Y` is the image of a quasi-compact
morphism to `Y`. -/
theorem exists_quasiCompact_range_eq [IsNoetherian Y] {Z : Set Y} (hZ : IsConstructible Z) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Y), QuasiCompact f ∧ Set.range f = Z := by
  let 𝒰 := Y.affineCover.finiteSubcover
  have : Finite 𝒰.I₀ := inferInstance
  have hZi (i : 𝒰.I₀) : ∃ (X : Scheme.{u}) (_ : CompactSpace X) (f : X ⟶ 𝒰.X i),
      Set.range f = 𝒰.f i ⁻¹' Z := by
    obtain ⟨S, _, φ, hφ⟩ := PrimeSpectrum.exists_range_eq_of_isConstructible
      (hZ.preimage_of_isOpenEmbedding (𝒰.f i).isOpenEmbedding)
    exact ⟨Spec (.of S), inferInstance, Spec.map (CommRingCat.ofHom φ), hφ⟩
  choose X hX f hf using hZi
  have : CompactSpace (∐ X : Scheme.{u}) := (sigmaMk X).compactSpace
  let F : (∐ X) ⟶ Y := Sigma.desc fun i ↦ f i ≫ 𝒰.f i
  refine ⟨∐ X, F, quasiCompact_of_compactSpace F, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨i, x, rfl⟩ : ∃ i x', Sigma.ι X i x' = x := (sigmaOpenCover X).exists_eq x
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc, Scheme.Hom.comp_apply]
    have : f i x ∈ 𝒰.f i ⁻¹' Z := by
      rw [← hf i]
      exact ⟨x, rfl⟩
    exact this
  · intro hy
    obtain ⟨i, z, rfl⟩ := 𝒰.exists_eq y
    have hz : z ∈ Set.range (f i) := by
      rw [hf i]
      exact hy
    obtain ⟨x, rfl⟩ := hz
    refine ⟨Sigma.ι X i x, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc, Scheme.Hom.comp_apply]

/-- VIII.4.1 for constructible sets: if `Y` is noetherian, `Z` is a constructible subset of `Y` and
`g : Y' ⟶ Y` is flat, then the inverse image of the closure of `Z` is the closure of the inverse
image of `Z`. -/
theorem preimage_closure_eq_of_isConstructible [IsNoetherian Y] {Z : Set Y}
    (hZ : IsConstructible Z) {Y' : Scheme.{u}} (g : Y' ⟶ Y) [Flat g] :
    g ⁻¹' closure Z = closure (g ⁻¹' Z) := by
  obtain ⟨X, f, _, rfl⟩ := exists_quasiCompact_range_eq hZ
  exact preimage_closure_range_eq_closure_preimage f g

end Constructible

section Maps

variable {A X Y Z : Scheme.{u}} {fst : A ⟶ X} {snd : A ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The N.B. after VIII.4.6, for "homeomorphism onto": if `f` is faithfully flat, `g` is
quasi-compact, and the base change of `g` along `f` is a homeomorphism, then `g` is a
homeomorphism. Here `f` need not be quasi-compact. -/
theorem isHomeomorph_of_isPullback (h : IsPullback fst snd f g) [Surjective f] [Flat f]
    [QuasiCompact g] (hfst : IsHomeomorph fst) : IsHomeomorph g :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨isEmbedding_of_isPullback h hfst.isEmbedding, (bijective_of_isPullback h hfst.bijective).2⟩

/-- For a continuous map `k`, the image of `k` has the quotient topology if every closed set `F` which is
a union of fibres is the inverse image of the closure of its image. -/
lemma isQuotientMap_rangeFactorization_iff {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    {k : B → C} (hk : Continuous k) :
    IsQuotientMap (Set.rangeFactorization k) ↔
      ∀ F : Set B, IsClosed F → k ⁻¹' (k '' F) = F → k ⁻¹' closure (k '' F) = F := by
  constructor
  · intro hq F hF hsat
    -- the image of `F` is closed in the image of `k`
    let s : Set (Set.range k) := Set.rangeFactorization k '' F
    have hs : Set.rangeFactorization k ⁻¹' s = F := by
      ext b
      constructor
      · rintro ⟨b', hb', e⟩
        rw [← hsat]
        exact ⟨b', hb', congrArg Subtype.val e⟩
      · exact fun hb ↦ ⟨b, hb, rfl⟩
    have hcl : IsClosed s := hq.isClosed_preimage.mp (by rwa [hs])
    obtain ⟨t, ht, hts⟩ := isClosed_induced_iff.mp hcl
    refine subset_antisymm (fun b hb ↦ ?_) (hsat.ge.trans (Set.preimage_mono subset_closure))
    have hle : closure (k '' F) ⊆ t := by
      refine closure_minimal ?_ ht
      rintro _ ⟨b', hb', rfl⟩
      have : Set.rangeFactorization k b' ∈ s := ⟨b', hb', rfl⟩
      rw [← hts] at this
      exact this
    rw [← hs, Set.mem_preimage, ← hts]
    exact hle hb
  · intro H
    rw [isQuotientMap_iff_isClosed]
    refine ⟨Set.rangeFactorization_surjective, fun s ↦ ⟨fun hs ↦ hs.preimage
      (hk.subtype_mk _), fun hs ↦ ?_⟩⟩
    set F := Set.rangeFactorization k ⁻¹' s
    have himg : k '' F = Subtype.val '' s := by
      ext c
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨_, hb, rfl⟩
      · rintro ⟨⟨_, b, rfl⟩, hb, rfl⟩
        exact ⟨b, hb, rfl⟩
    have hsat : k ⁻¹' (k '' F) = F := by
      rw [himg]
      ext b
      constructor
      · rintro ⟨x, hx, e⟩
        have : x = Set.rangeFactorization k b := Subtype.ext e
        rw [this] at hx
        exact hx
      · exact fun hb ↦ ⟨_, hb, rfl⟩
    refine isClosed_induced_iff.mpr ⟨closure (k '' F), isClosed_closure, ?_⟩
    ext ⟨_, b, rfl⟩
    have := Set.ext_iff.mp (H F hs hsat) b
    exact this

/-- The N.B. after VIII.4.6, last property: let `f` be faithfully flat and `g` quasi-compact. If the
image of the base change of `g` along `f` has the quotient topology, then the image of `g` has the
quotient topology. Here `f` need not be quasi-compact. SGA asks that the base change of `g` is
quasi-compact; this is weaker if `f` is not quasi-compact. -/
theorem isQuotientMap_rangeFactorization_of_isPullback (h : IsPullback fst snd f g)
    [Surjective f] [Flat f] [QuasiCompact g] (hfst : IsQuotientMap (Set.rangeFactorization fst)) :
    IsQuotientMap (Set.rangeFactorization g) := by
  have : Surjective snd := MorphismProperty.of_isPullback h ‹_›
  rw [isQuotientMap_rangeFactorization_iff fst.continuous] at hfst
  rw [isQuotientMap_rangeFactorization_iff g.continuous]
  intro F hF hsat
  apply (Set.preimage_injective.mpr snd.surjective)
  have e₁ : fst '' (snd ⁻¹' F) = f ⁻¹' (g '' F) := Scheme.image_preimage_eq_of_isPullback h.flip F
  have key (T : Set Z) : snd ⁻¹' (g ⁻¹' T) = fst ⁻¹' (f ⁻¹' T) := by
    rw [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, ← h.w,
      Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
  rw [key, preimage_closure_image_eq_closure_preimage g f hF, ← e₁]
  refine hfst _ (hF.preimage snd.continuous) ?_
  rw [e₁, ← key, hsat]

end Maps

end SGA.SGA1.ExposeVIII
