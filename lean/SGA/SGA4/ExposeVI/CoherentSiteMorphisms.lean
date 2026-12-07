/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIII.InducedTopologies
import SGA.SGA4.ExposeVI.CoherentMorphisms

/-!
# SGA 4, Exposé VI, 3.3: morphisms of sites with finite coverings
-/

universe w

open CategoryTheory Limits

namespace SGA.SGA4.ExposeVI.Topos

open ExposeIV

/-- VI.3.3: let `C` and `C'` be small sites with fibre products, in which every covering sieve
contains a finite covering family. The morphism of topoi that comes from a morphism of sites is
coherent. (SGA allows large sites.) -/
theorem isCoherentMorphism_of_isMorphismOfSites {C C' : Type w} [SmallCategory C] [SmallCategory C']
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'} [HasPullbacks C] [HasPullbacks C']
    (hJ : ∀ ⦃X : C⦄ (S : Sieve X), S ∈ J X → ∃ (ι : Type) (_ : Finite ι)
      (Y : ι → C) (g : ∀ k, Y k ⟶ X), Sieve.ofArrows Y g ≤ S ∧ Sieve.ofArrows Y g ∈ J X)
    (hJ' : ∀ ⦃X : C'⦄ (S : Sieve X), S ∈ J' X → ∃ (ι : Type) (_ : Finite ι)
      (Y : ι → C') (g : ∀ k, Y k ⟶ X), Sieve.ofArrows Y g ≤ S ∧ Sieve.ofArrows Y g ∈ J' X)
    {u : C ⥤ C'} (h : u.IsMorphismOfSites J J') : IsCoherentMorphism h.morphismOfTopoi := by
  have := h.isContinuous
  refine keepsCoherent_of_sites hJ hJ' (isInverseImage_of_morphism h.morphismOfTopoi) u.obj
    fun X => ?_
  exact ExposeIII.nonempty_sheafPullback_epsilon_iso J J' u _ h.morphismOfTopoi.adj X

end SGA.SGA4.ExposeVI.Topos
