/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeII.CoveringMorphisms
import SGA.SGA4.ExposeII.UniverseSites

/-!
# SGA 4 II 5.1 on large sites

`coveringMorphism_tfae_of_isUSite`: II 5.1 for every `𝒰`-site. It gives three descriptions of the covering morphisms of presheaves. An older file,
`CoveringMorphisms`, has the case of small sites.
-/

universe w u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeII

variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}

/-- On a `𝒰`-site, a map of presheaves becomes an isomorphism of sheaves iff it is locally injective and locally surjective. -/
theorem IsUSite.wEqualsLocallyBijective (hJ : IsUSite J) : J.WEqualsLocallyBijective (Type w) := by
  obtain ⟨D, _, G, K, _, _, _⟩ := hJ.exists_small_dense
  have (X : Cᵒᵖ) : HasLimitsOfShape (StructuredArrow X G.op) (Type w) := hasLimitsOfShape_of_essentiallySmall.{w} _ _
  have : G.IsCoverDense J := Functor.IsDenseSubsite.isCoverDense K J G
  have : (G.sheafPushforwardContinuous (Type w) K J).IsEquivalence := inferInstance
  have : K.WEqualsLocallyBijective (Type w) := inferInstanceAs (K.WEqualsLocallyBijective (Type (max w w)))
  exact GrothendieckTopology.WEqualsLocallyBijective.transport (K := K) (G := G) J (Functor.IsDenseSubsite.coverPreserving K J G)

/-- II.5.1: three descriptions of a covering morphism `f : H → K` of presheaves of sets on a `𝒰`-site.
(i) For every section `x` of `K` over `X`, the arrows `Y → X` along which `x` comes from `H` form a covering sieve.
(ii) `f` becomes an epimorphism of sheaves.
(ii bis) For every sheaf `F`, the map `Hom(K, F) → Hom(H, F)` is injective. -/
theorem coveringMorphism_tfae_of_isUSite (hJ : IsUSite J) {H K : Cᵒᵖ ⥤ Type w} (f : H ⟶ K) :
    letI := hJ.hasSheafify
    List.TFAE [
      ∀ (X : C) (x : K.obj (op X)), Presheaf.imageSieve f x ∈ J X,
      Epi ((presheafToSheaf J (Type w)).map f),
      ∀ (F : Sheaf J (Type w)) (a b : K ⟶ F.obj), f ≫ a = f ≫ b → a = b] := by
  have := hJ.hasSheafify
  have := hJ.wEqualsLocallyBijective
  tfae_have 1 ↔ 2 := by
    rw [← Sheaf.isLocallySurjective_iff_epi, Presheaf.isLocallySurjective_presheafToSheaf_map_iff]
    exact ⟨fun h => ⟨fun x => h _ x⟩, fun h X x => Presheaf.imageSieve_mem J f x⟩
  tfae_have 2 ↔ 3 := by
    let adj := sheafificationAdjunction J (Type w)
    constructor
    · intro h F a b hab
      refine (adj.homEquiv K F).symm.injective ?_
      rw [← cancel_epi ((presheafToSheaf J (Type w)).map f), ← adj.homEquiv_naturality_left_symm,
        ← adj.homEquiv_naturality_left_symm, hab]
    · intro h
      refine ⟨fun {F} a b hab => (adj.homEquiv K F).injective (h F _ _ ?_)⟩
      rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, hab]
  tfae_finish

end SGA.SGA4.ExposeII
