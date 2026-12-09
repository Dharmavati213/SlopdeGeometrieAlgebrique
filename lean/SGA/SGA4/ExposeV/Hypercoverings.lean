/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Hypercovering.CoskeletalAcyclicity
import StacksFrontier.CategoryTheory.Sites.Hypercovering.CoveringFamilies
import StacksFrontier.CategoryTheory.Sites.Hypercovering.HomotopyCategory
import StacksFrontier.CategoryTheory.Sites.Hypercovering.Refinement.FactoringThroughCovering
import StacksFrontier.CategoryTheory.Sites.Hypercovering.ObjectAcyclicity
import StacksFrontier.CategoryTheory.Sites.Hypercovering.GlobalCohomologySpectralSequence
import StacksFrontier.CategoryTheory.Sites.Hypercovering.CohomologyAsColimit
import StacksFrontier.CategoryTheory.Sites.Hypercovering.SpectralSequenceSecondPage

/-!
# SGA 4 V §7: hypercoverings and Verdier's theorem

Hypercoverings of an object `X` of a site with fibre products, for a pretopology stable under
composition, are the Stacks Project's `IsHypercovering` (simplicial objects in formal coproducts
of objects over `X`, Stacks 01G5), with their homotopy category `HC(C, X)`.

* V 7.2: the acyclicity lemma for coskeletal morphisms.
* V 7.3.2 (1)–(3): `HC(C, X)` is cofiltered; a hypercovering can be refined through any covering
  of one of its terms; `ℤ[K]` is a resolution of `ℤ` (its higher homology sheaves vanish).
* V 7.4.0 (Stacks 09VY): the hypercovering spectral sequence `Ȟ^p(K, ℋ^q F) ⇒ H^{p+q}(F)`.
* V 7.4.1 (2) (Verdier, Stacks 01H0): `H^q(X, F) = colim_K Ȟ^q(K, F)`, the colimit over the
  hypercoverings of `X` (Stacks indexes it by hypercoverings, not by `HC(C, X)`).

Missing: hypercoverings of type `p` (`HR_p`, V 7.3.3–7.3.6) and the bound of V 7.4.1 (1); the
compatibility of V 7.4.1 with the δ-functor structure.
-/

namespace SGA.SGA4.ExposeV

/-- V.7.2 (acyclicity lemma): a morphism of simplicial objects that is coskeletal above some
degree and locally surjective in the relevant degrees induces isomorphisms on the homology sheaves
in low degrees. -/
alias isIso_sheafHomology_map_of_coskeletal :=
  CategoryTheory.SimplicialObject.isIso_sheafHomologyFunctor_map_of_coskeletal

/-- V.7.3.1 (Stacks 01G5): a hypercovering of `X` for a pretopology. -/
alias IsHypercovering := Stacks.CategoryTheory.Hypercovering.CoveringFamilies.IsHypercovering

/-- V.7.3.2 (1): the homotopy category `HC(C, X)` of hypercoverings of `X` is cofiltered. -/
alias isCofiltered_hypercoveringsHomotopy :=
  Stacks.CategoryTheory.Hypercovering.isCofiltered_hypercoveringsHomotopy

/-- V.7.3.2 (2): given a hypercovering `K` of `X` and a covering of the term `K_k`, there is a
hypercovering mapping to `K` whose degree-`k` term factors through the covering. -/
alias exists_hypercovering_map_factoring_through_covering :=
  Stacks.CategoryTheory.Hypercovering.exists_hypercovering_map_factoring_through_covering

/-- V.7.3.2 (3): for a hypercovering `K`, the complex `ℤ[K]` of free abelian sheaves is a
resolution of `ℤ`: its homology sheaves vanish in positive degrees. -/
alias isZero_sheafHomology_of_isHypercovering :=
  Stacks.CategoryTheory.Hypercovering.isZero_sheafHomology_of_isHypercovering

/-- V.7.4.0 (Stacks 09VY): the spectral sequence `E₂^{p,q} = Ȟ^p(K, ℋ^q(F)) ⇒ H^{p+q}(F)` of a
hypercovering `K` of the final object. -/
alias hypercoveringSpectralSequence :=
  Stacks.CategoryTheory.Hypercovering.hypercoveringGlobalSpectralSequence

/-- V.7.4.0 (7.4.0.3), and Vbis.2.5.6 for a hypercovering of an object `X` of a site: the term
`E₂^{p,q}` of the spectral sequence of a hypercovering `K` is `Ȟ^p(K, ℋ^q(F))`, naturally in `K` and
in the abelian sheaf `F` (Stacks 01GY, the `E₂` page). -/
alias hypercoveringPageTwoIso := Stacks.CategoryTheory.Hypercovering.Functorial.hypercoveringPageTwoIso

/-- V.7.4.1 (2) (Verdier, Stacks 01H0): `H^n(X, F)` is the colimit, over the hypercoverings `K` of
`X`, of the Čech cohomology groups `Ȟ^n(K, F)`. -/
alias isColimit_cechCohomology_hypercoverings :=
  Stacks.CategoryTheory.Hypercovering.Functorial.isColimit_cechCoconeAtSheaf

end SGA.SGA4.ExposeV
