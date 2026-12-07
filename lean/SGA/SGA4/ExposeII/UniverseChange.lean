/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Equivalence
import SGA.SGA4.ExposeII.UniverseSites

/-!
# SGA 4, Exposé II, 3.6: the associated sheaf in a larger universe

Let `𝒰` be a universe, contained in a universe `𝒱`. On a `𝒰`-site, a presheaf of `𝒰`-sets has two
associated sheaves: one of `𝒰`-sets and one of `𝒱`-sets. They agree
(`IsUSite.nonempty_sheafify_uliftFunctor_iso`).

The proof: a map of presheaves gives an isomorphism of associated sheaves if and only if it is
locally injective and locally surjective. This does not depend on the universe.
-/

universe w w' u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeII

/-- A map which is locally injective stays so in a larger universe. -/
theorem isLocallyInjective_uliftFunctor {C : Type u} [Category.{w} C] (J : GrothendieckTopology C)
    {F G : Cᵒᵖ ⥤ Type w} (f : F ⟶ G) [Presheaf.IsLocallyInjective J f] :
    Presheaf.IsLocallyInjective J (Functor.whiskerRight f uliftFunctor.{w', w}) where
  equalizerSieve_mem {X} x y h := by
    have h' : f.app X x.down = f.app X y.down := congrArg ULift.down h
    refine J.superset_covering ?_ (Presheaf.equalizerSieve_mem J f x.down y.down h')
    intro Y g hg
    exact congrArg ULift.up hg

/-- A map which is locally surjective stays so in a larger universe. -/
theorem isLocallySurjective_uliftFunctor {C : Type u} [Category.{w} C] (J : GrothendieckTopology C)
    {F G : Cᵒᵖ ⥤ Type w} (f : F ⟶ G) [Presheaf.IsLocallySurjective J f] :
    Presheaf.IsLocallySurjective J (Functor.whiskerRight f uliftFunctor.{w', w}) where
  imageSieve_mem {X} s := by
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J f s.down)
    rintro Y g ⟨t, ht⟩
    exact ⟨ULift.up t, congrArg ULift.up ht⟩

section Small

variable {D : Type w} [SmallCategory D] (K : GrothendieckTopology D)

/-- On a small site there is an associated sheaf functor in every larger universe. -/
theorem hasSheafify_of_larger_universe : HasSheafify K (Type (max w w')) := by
  have : EssentiallySmall.{max w w'} D := inferInstance
  have : HasSheafify ((equivSmallModel.{max w w'} D).inverse.inducedTopology K)
      (Type (max w w')) :=
    inferInstanceAs (HasSheafify _ (Type (max (max w w') (max w w'))))
  exact (equivSmallModel.{max w w'} D).hasSheafify K
    ((equivSmallModel.{max w w'} D).inverse.inducedTopology K) (Type (max w w'))

/-- On a small site, in every larger universe: a map of presheaves gives an isomorphism of
associated sheaves if and only if it is locally injective and locally surjective. -/
theorem wEqualsLocallyBijective_of_larger_universe :
    K.WEqualsLocallyBijective (Type (max w w')) := by
  have : EssentiallySmall.{max w w'} D := inferInstance
  have : ((equivSmallModel.{max w w'} D).inverse.inducedTopology K).WEqualsLocallyBijective
      (Type (max w w')) :=
    inferInstanceAs (GrothendieckTopology.WEqualsLocallyBijective _
      (Type (max (max w w') (max w w'))))
  have (X : Dᵒᵖ) : HasLimitsOfShape
      (StructuredArrow X (equivSmallModel.{max w w'} D).inverse.op) (Type (max w w')) :=
    hasLimitsOfShape_of_essentiallySmall.{max w w'} _ _
  exact GrothendieckTopology.WEqualsLocallyBijective.transport K
    ((equivSmallModel.{max w w'} D).inverse.inducedTopology K)
    (equivSmallModel.{max w w'} D).inverse (Functor.IsDenseSubsite.coverPreserving _ _ _)

/-- II.3.6 on a small site, in terms of maps that give isomorphisms of associated sheaves. -/
theorem preservesSheafification_uliftFunctor_of_small :
    K.PreservesSheafification (uliftFunctor.{w', w}) where
  le F G f hf := by
    have h₁ : K.WEqualsLocallyBijective (Type w) :=
      inferInstanceAs (K.WEqualsLocallyBijective (Type (max w w)))
    have h₂ := wEqualsLocallyBijective_of_larger_universe.{w, w'} K
    obtain ⟨_, _⟩ := (K.W_iff_isLocallyBijective f).1 hf
    exact (K.W_iff_isLocallyBijective (Functor.whiskerRight f uliftFunctor.{w', w})).2
      ⟨isLocallyInjective_uliftFunctor K f, isLocallySurjective_uliftFunctor K f⟩

end Small

section Large

variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}

/-- II.3.6, in terms of maps of presheaves: on a `𝒰`-site, if a map of presheaves of sets gives an
isomorphism of associated sheaves, then it does so in a larger universe. -/
theorem IsUSite.preservesSheafification_uliftFunctor (h : IsUSite J) :
    J.PreservesSheafification (uliftFunctor.{w', w}) := by
  obtain ⟨D, _, G, K, _, _, _⟩ := h.exists_small_dense
  have := preservesSheafification_uliftFunctor_of_small.{w, w'} K
  have := Functor.IsDenseSubsite.isCoverDense K J G
  have (X : Cᵒᵖ) : HasLimitsOfShape (StructuredArrow X G.op) (Type w) :=
    hasLimitsOfShape_of_essentiallySmall.{w} _ _
  have (X : Cᵒᵖ) : HasLimitsOfShape (StructuredArrow X G.op) (Type (max w w')) :=
    have : EssentiallySmall.{max w w'} (StructuredArrow X G.op) := inferInstance
    hasLimitsOfShape_of_essentiallySmall.{max w w'} _ _
  exact GrothendieckTopology.PreservesSheafification.transport (A := Type w) J K G
    (Type (max w w')) (uliftFunctor.{w', w})

/-- II.3.4 in a larger universe. -/
theorem IsUSite.hasSheafify_of_larger_universe (h : IsUSite J) :
    HasSheafify J (Type (max w w')) := by
  obtain ⟨D, _, G, K, _, _, _⟩ := h.exists_small_dense
  have := ExposeII.hasSheafify_of_larger_universe.{w, w'} K
  have (X : Cᵒᵖ) : HasLimitsOfShape (StructuredArrow X G.op) (Type (max w w')) :=
    have : EssentiallySmall.{max w w'} (StructuredArrow X G.op) := inferInstance
    hasLimitsOfShape_of_essentiallySmall.{max w w'} _ _
  exact Functor.IsDenseSubsite.hasSheafify_of_isEquivalence K J G

/-- II.3.6: on a `𝒰`-site, the associated sheaf of a presheaf of `𝒰`-sets does not depend on the
universe. -/
theorem IsUSite.nonempty_sheafify_uliftFunctor_iso (h : IsUSite J) (F : Cᵒᵖ ⥤ Type w) :
    letI := h.hasSheafify
    letI := h.hasSheafify_of_larger_universe.{w, w'}
    Nonempty (((presheafToSheaf J (Type w)).obj F).obj ⋙ uliftFunctor.{w', w} ≅
      ((presheafToSheaf J (Type (max w w'))).obj (F ⋙ uliftFunctor.{w', w})).obj) := by
  let := h.hasSheafify
  let := h.hasSheafify_of_larger_universe.{w, w'}
  have := h.preservesSheafification_uliftFunctor.{w, w'}
  let f : F ⟶ sheafify J F := toSheafify J F
  have hf : J.W (Functor.whiskerRight f uliftFunctor.{w', w}) :=
    J.W_of_preservesSheafification _ f (J.W_toSheafify F)
  have hi : IsIso ((presheafToSheaf J (Type (max w w'))).map
      (Functor.whiskerRight f uliftFunctor.{w', w})) := (J.W_iff _).1 hf
  let S : Sheaf J (Type (max w w')) := ⟨sheafify J F ⋙ uliftFunctor.{w', w},
    (isSheaf_iff_isSheaf_of_type _ _).2 ((isSheaf_comp_uliftFunctor_iff J _).2
      ((isSheaf_iff_isSheaf_of_type _ _).1 ((presheafToSheaf J (Type w)).obj F).property))⟩
  let e₁ : (presheafToSheaf J (Type (max w w'))).obj (F ⋙ uliftFunctor.{w', w}) ≅
      (presheafToSheaf J (Type (max w w'))).obj S.obj := asIso ((presheafToSheaf J _).map
        (Functor.whiskerRight f uliftFunctor.{w', w}))
  let e₂ : (presheafToSheaf J (Type (max w w'))).obj S.obj ≅ S :=
    asIso ((sheafificationAdjunction J (Type (max w w'))).counit.app S)
  exact ⟨(sheafToPresheaf J _).mapIso (e₁ ≪≫ e₂).symm⟩

end Large

end SGA.SGA4.ExposeII
