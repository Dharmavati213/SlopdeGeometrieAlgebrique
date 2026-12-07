/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.QuasiAffineDescent
import SGA.SGA3.ExposeX.InfinitesimalEquivalence
import SGA.SGA3.ExposeX.OverField

/-!
# SGA 3, Exposé X, 2.2, 2.4, 2.5

* 2.2: along a surjective closed immersion `S₀ ⟶ S`, a group of multiplicative type has one of the properties "quasi-isotrivial",
  "locally isotrivial", "isotrivial", "locally trivial", "trivial" iff its base change to `S₀` has it.
* 2.4: over a base which is a point (SGA: the spectrum of an artinian local ring), a group of multiplicative type and of finite type
  is isotrivial, and such groups are the same over the base and over the residue field.
* 2.5: along a faithfully flat, quasi-compact and radicial morphism the same statements hold as in 2.1 and 2.2.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme SGA.SGA1.ExposeIX

namespace SGA.SGA3.ExposeX

variable {S S₀ : Scheme.{u}} {H : Grp (Over S)}

section ClosedImmersion

variable (j : S₀ ⟶ S) [IsClosedImmersion j] [Surjective j]

/-- X.2.2, quasi-isotrivial groups. -/
theorem isQuasiIsotrivial_iff_baseChange (hH : IsMultiplicativeType H) :
    IsQuasiIsotrivial H ↔ IsQuasiIsotrivial ((GroupScheme.baseChange j).obj H) :=
  ⟨fun h ↦ h.baseChange j, isQuasiIsotrivial_of_universalHomeomorph (isUniversalHomeomorph_of_isClosedImmersion j)
    (liftsEtale_of_isClosedImmersion j) hH⟩

/-- X.2.2, isotrivial groups. -/
theorem isIsotrivial_iff_baseChange (hH : IsMultiplicativeType H) :
    IsIsotrivial H ↔ IsIsotrivial ((GroupScheme.baseChange j).obj H) :=
  ⟨fun h ↦ h.baseChange j, isIsotrivial_of_universalHomeomorph (isUniversalHomeomorph_of_isClosedImmersion j)
    (liftsFiniteEtale_of_isClosedImmersion j) hH⟩

omit [IsClosedImmersion j] [Surjective j] in
/-- Being locally isotrivial is stable under base change. -/
lemma isLocallyIsotrivial_baseChange (h : IsLocallyIsotrivial H) : IsLocallyIsotrivial ((GroupScheme.baseChange j).obj H) :=
  fun s ↦ by
    obtain ⟨U, hs, hU⟩ := h (j s)
    refine ⟨j ⁻¹ᵁ U, hs, ?_⟩
    obtain ⟨S', f, h1, h2, h3, h4⟩ := hU.baseChange (j ∣_ U)
    refine ⟨S', f, h1, h2, h3, ?_⟩
    have e : ((f ≫ j ∣_ U) ≫ U.ι) = (f ≫ (j ⁻¹ᵁ U).ι) ≫ j := by
      rw [Category.assoc, Category.assoc, morphismRestrict_ι]
    exact ((((h4.of_comp' rfl).of_comp' rfl).baseChange_of_eq e.symm)).baseChange_of_eq rfl

/-- X.2.2, locally isotrivial groups. -/
theorem isLocallyIsotrivial_iff_baseChange (hH : IsMultiplicativeType H) :
    IsLocallyIsotrivial H ↔ IsLocallyIsotrivial ((GroupScheme.baseChange j).obj H) :=
  ⟨isLocallyIsotrivial_baseChange j, isLocallyIsotrivial_of_universalHomeomorph (isUniversalHomeomorph_of_isClosedImmersion j)
    (fun U ↦ liftsFiniteEtale_of_isClosedImmersion (pullback.fst U.ι j)) hH⟩

omit [IsClosedImmersion j] [Surjective j] in
/-- Being locally diagonalizable is stable under base change. -/
lemma isLocallyDiagonalizable_baseChange (h : IsLocallyDiagonalizable H) :
    IsLocallyDiagonalizable ((GroupScheme.baseChange j).obj H) := fun s ↦ by
  obtain ⟨U, hs, hU⟩ := h (j s)
  exact ⟨j ⁻¹ᵁ U, hs, (hU.of_comp (j ∣_ U) (morphismRestrict_ι j U)).baseChange_of_eq rfl⟩

/-- X.2.2, locally trivial groups. -/
theorem isLocallyDiagonalizable_iff_baseChange (hH : IsMultiplicativeType H) :
    IsLocallyDiagonalizable H ↔ IsLocallyDiagonalizable ((GroupScheme.baseChange j).obj H) :=
  ⟨isLocallyDiagonalizable_baseChange j, isLocallyDiagonalizable_of_baseChange (isUniversalHomeomorph_of_isClosedImmersion j) hH⟩

/-- X.2.2, trivial groups. -/
theorem isDiagonalizable_iff_baseChange (hH : IsMultiplicativeType H) :
    IsDiagonalizable H ↔ IsDiagonalizable ((GroupScheme.baseChange j).obj H) :=
  ⟨fun h ↦ h.baseChange j, isDiagonalizable_of_baseChange (isUniversalHomeomorph_of_isClosedImmersion j) hH⟩

end ClosedImmersion

section Point

variable {k : Type u} [Field k] (j : Spec (.of k) ⟶ S) [IsClosedImmersion j] [Surjective j]

include j in
/-- X.2.4 (i), last assertion: let `S` be a scheme whose reduced scheme is the spectrum of a field (SGA: the spectrum of an artinian local
ring). Every group of multiplicative type and of finite type over `S` is isotrivial. -/
theorem isIsotrivial_of_point (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] : IsIsotrivial H := by
  have : LocallyOfFiniteType ((GroupScheme.baseChange j).obj H).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom j))
  exact (isIsotrivial_iff_baseChange j hH).mpr (isIsotrivial_of_field (hH.baseChange j))

variable (S) in
/-- The groups of multiplicative type and of finite type over `S`. -/
abbrev ftMultiplicativeGroups : ObjectProperty (Grp (Over S)) := fun H ↦ IsMultiplicativeType H ∧ LocallyOfFiniteType H.X.hom

/-- The functor `H ↦ H_T` on groups of multiplicative type and of finite type. -/
noncomputable def ftMultiplicativeBaseChange {T : Scheme.{u}} (f : T ⟶ S) :
    (ftMultiplicativeGroups S).FullSubcategory ⥤ (ftMultiplicativeGroups T).FullSubcategory :=
  (ftMultiplicativeGroups T).lift ((ftMultiplicativeGroups S).ι ⋙ GroupScheme.baseChange f) fun H ↦
    ⟨H.property.1.baseChange f, by
      have := H.property.2
      exact inferInstanceAs (LocallyOfFiniteType (pullback.snd H.obj.X.hom f))⟩

/-- For groups of multiplicative type, "of finite type" can be checked after a surjective base change. -/
lemma locallyOfFiniteType_of_baseChange {T : Scheme.{u}} (f : T ⟶ S) [Surjective f] (hH : IsMultiplicativeType H)
    (h : LocallyOfFiniteType ((GroupScheme.baseChange f).obj H).X.hom) : LocallyOfFiniteType H.X.hom := by
  refine hH.locallyOfFiniteType_iff.mpr fun s M _ hM ↦ ?_
  obtain ⟨t, rfl⟩ := f.surjective s
  exact (hH.baseChange f).locallyOfFiniteType_iff.mp h t M ((hasType_baseChange_iff f t).mpr hM)

set_option backward.isDefEq.respectTransparency.types false in
/-- X.2.4 (ii): let `S` be a scheme whose reduced scheme is the spectrum of a field `k` (SGA: the spectrum of an artinian local ring). The
functor `H ↦ H_k` is an equivalence between the categories of groups of multiplicative type and of finite type over `S` and over `k`. -/
theorem isEquivalence_ftMultiplicativeBaseChange : (ftMultiplicativeBaseChange j).IsEquivalence where
  faithful := ⟨fun {H G} u v h ↦ (ftMultiplicativeGroups S).hom_ext
    ((bijective_baseChange_map (isUniversalHomeomorph_of_isClosedImmersion j) H.property.1 G.property.1).1
      (congrArg (fun w : (ftMultiplicativeBaseChange j).obj H ⟶ (ftMultiplicativeBaseChange j).obj G ↦ w.hom) h))⟩
  full := ⟨fun {H G} w ↦ by
    obtain ⟨u, hu⟩ := (bijective_baseChange_map (isUniversalHomeomorph_of_isClosedImmersion j) H.property.1 G.property.1).2 w.hom
    exact ⟨(ftMultiplicativeGroups S).homMk u, (ftMultiplicativeGroups _).hom_ext hu⟩⟩
  essSurj := ⟨fun H₀ ↦ by
    have := H₀.property.2
    obtain ⟨H, hH, ⟨e⟩⟩ := exists_isQuasiIsotrivial_lift (isUniversalHomeomorph_of_isClosedImmersion j)
      (liftsEtale_of_isClosedImmersion j) (isIsotrivial_of_field H₀.property.1).isLocallyIsotrivial.isQuasiIsotrivial
    have hft : LocallyOfFiniteType ((GroupScheme.baseChange j).obj H).X.hom :=
      (hom_iff_of_iso (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) e).mpr H₀.property.2
    exact ⟨⟨H, hH.isMultiplicativeType, locallyOfFiniteType_of_baseChange j hH.isMultiplicativeType hft⟩,
      ⟨(ftMultiplicativeGroups _).isoMk e⟩⟩⟩

/-- The spectrum of an artinian local ring is a point: the hypothesis of X.2.4. -/
lemma surjective_residue {A : Type u} [CommRing A] [IsLocalRing A] [Ring.KrullDimLE 0 A] :
    Surjective (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) := ⟨fun _ ↦
  ⟨IsLocalRing.closedPoint (IsLocalRing.ResidueField A), Subsingleton.elim (α := PrimeSpectrum A) _ _⟩⟩

end Point

section Radicial

variable (f : S₀ ⟶ S) [Flat f] [Surjective f] [QuasiCompact f] [UniversallyInjective f]

set_option backward.isDefEq.respectTransparency.types false in
/-- A faithfully flat, quasi-compact and radicial morphism is a universal homeomorphism. -/
lemma isUniversalHomeomorph_of_flat : IsUniversalHomeomorph f := fun T t ↦ by
  have h1 : UniversallyInjective (pullback.fst t f) :=
    MorphismProperty.pullback_fst (P := (@UniversallyInjective : MorphismProperty Scheme.{u})) _ _ ‹_›
  exact isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨Flat.isQuotientMap_of_surjective (pullback.fst t f), (pullback.fst t f).injective⟩

/-- X.2.5 (i), first assertion. -/
theorem bijective_baseChange_map_of_flat {G : Grp (Over S)} (hH : IsMultiplicativeType H) (hG : IsMultiplicativeType G) :
    Function.Bijective fun u : H ⟶ G ↦ (GroupScheme.baseChange f).map u :=
  bijective_baseChange_map (isUniversalHomeomorph_of_flat f) hH hG

lemma liftsEtale_of_flat : LiftsEtale f :=
  have := essSurj_pullback_etale_of_flat_of_universallyInjective f
  liftsEtale_of_essSurj f

/-- X.2.5 (i), second assertion. (SGA does not ask that `S' ⟶ S` be quasi-compact, but the proof uses it.) -/
theorem isEquivalence_quasiIsotrivialBaseChange_of_flat : (quasiIsotrivialBaseChange f).IsEquivalence :=
  isEquivalence_quasiIsotrivialBaseChange (isUniversalHomeomorph_of_flat f) (liftsEtale_of_flat f)

/-- X.2.5 (ii), quasi-isotrivial groups. -/
theorem isQuasiIsotrivial_iff_baseChange_of_flat (hH : IsMultiplicativeType H) :
    IsQuasiIsotrivial H ↔ IsQuasiIsotrivial ((GroupScheme.baseChange f).obj H) :=
  ⟨fun h ↦ h.baseChange f, isQuasiIsotrivial_of_universalHomeomorph (isUniversalHomeomorph_of_flat f) (liftsEtale_of_flat f) hH⟩

omit [Flat f] [Surjective f] [QuasiCompact f] [UniversallyInjective f] in
/-- A universal homeomorphism is universally closed. -/
lemma IsUniversalHomeomorph.universallyClosed (hf : IsUniversalHomeomorph f) : UniversallyClosed f :=
  ⟨fun X' Y' i₁ i₂ f' sq ↦ by
    have h1 := hf.of_isPullback (f := i₂) (f₀ := i₁) (g := f') sq
    exact h1.isHomeomorph.isClosedMap⟩

set_option backward.isDefEq.respectTransparency false in
omit [QuasiCompact f] [Flat f] [UniversallyInjective f] in
/-- Finite étale schemes lift along a surjective universal homeomorphism along which étale schemes lift. -/
lemma liftsFiniteEtale_of_universalHomeomorph (hf : IsUniversalHomeomorph f)
    [(MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{u}) ⊤ f).EssSurj] : LiftsFiniteEtale f := fun _ q' _ _ ↦
  have := hf.universallyClosed
  exists_isPullback_of_essSurj_pullback_etale f q'

/-- X.2.5 (ii), isotrivial groups. -/
theorem isIsotrivial_iff_baseChange_of_flat (hH : IsMultiplicativeType H) :
    IsIsotrivial H ↔ IsIsotrivial ((GroupScheme.baseChange f).obj H) :=
  have := essSurj_pullback_etale_of_flat_of_universallyInjective f
  ⟨fun h ↦ h.baseChange f, isIsotrivial_of_universalHomeomorph (isUniversalHomeomorph_of_flat f)
    (liftsFiniteEtale_of_universalHomeomorph f (isUniversalHomeomorph_of_flat f)) hH⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- X.2.5 (ii), locally isotrivial groups. -/
theorem isLocallyIsotrivial_iff_baseChange_of_flat (hH : IsMultiplicativeType H) :
    IsLocallyIsotrivial H ↔ IsLocallyIsotrivial ((GroupScheme.baseChange f).obj H) :=
  ⟨isLocallyIsotrivial_baseChange f, isLocallyIsotrivial_of_universalHomeomorph (isUniversalHomeomorph_of_flat f) (fun U ↦
    have : UniversallyInjective (pullback.fst U.ι f) :=
      MorphismProperty.pullback_fst (P := (@UniversallyInjective : MorphismProperty Scheme.{u})) _ _ ‹_›
    have := essSurj_pullback_etale_of_flat_of_universallyInjective (pullback.fst U.ι f)
    liftsFiniteEtale_of_universalHomeomorph _ (isUniversalHomeomorph_of_flat (pullback.fst U.ι f))) hH⟩

/-- X.2.5 (ii), locally trivial groups. -/
theorem isLocallyDiagonalizable_iff_baseChange_of_flat (hH : IsMultiplicativeType H) :
    IsLocallyDiagonalizable H ↔ IsLocallyDiagonalizable ((GroupScheme.baseChange f).obj H) :=
  ⟨isLocallyDiagonalizable_baseChange f, isLocallyDiagonalizable_of_baseChange (isUniversalHomeomorph_of_flat f) hH⟩

/-- X.2.5 (ii), trivial groups. -/
theorem isDiagonalizable_iff_baseChange_of_flat (hH : IsMultiplicativeType H) :
    IsDiagonalizable H ↔ IsDiagonalizable ((GroupScheme.baseChange f).obj H) :=
  ⟨fun h ↦ h.baseChange f, isDiagonalizable_of_baseChange (isUniversalHomeomorph_of_flat f) hH⟩

end Radicial

end SGA.SGA3.ExposeX
