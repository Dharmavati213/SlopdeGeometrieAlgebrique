/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Simplicial.Situation
import StacksFrontier.CategoryTheory.Sites.Simplicial.TotalSite
import StacksFrontier.CategoryTheory.Sites.Simplicial.HypercoveringObjectDerivedPushforwardUnconditional
import StacksFrontier.CategoryTheory.Sites.Simplicial.HypercoveringBoundedBelowEquivalenceUnconditional
import StacksFrontier.AlgebraicGeometry.Simplicial.ComponentRingedTopos.HypercoveringModuleBoundedBelowEquivalenceUnconditional
import StacksFrontier.CategoryTheory.Sites.Simplicial.AugmentationDescentSpectralSequence
import StacksFrontier.Topology.Simplicial.ProperHypercovering.DerivedEquivalence
import StacksFrontier.Topology.Simplicial.ProperHypercovering.DerivedDescent
import StacksFrontier.AlgebraicGeometry.Spaces.SimplicialSpaces.ProperHypercoveringDerivedDescent

/-!
# SGA 4 Vbis: cohomological descent (basic cases)

SGA 4 Vbis develops cohomological descent for augmented `D`-topoi. The Stacks Project in Lean has
the case `D = Δ` of simplicial sites (`CategoryTheory.SimplicialSiteSituation`, Stacks 09WE, with
its total site, Vbis 1.2) and proves cohomological descent for hypercoverings of a site and for
proper hypercoverings of spaces and of algebraic spaces (torsion étale coefficients). These are
recorded here as special cases of Vbis 2.2.7, 3.3.3, 4.1.6 and 4.3.2.

Missing: general `D`-topoi (Vbis 1.2–1.3 for arbitrary `D`), the notion "augmentation of
cohomological descent" as a property and the descent criteria of §3 (3.1–3.2, Theorem 3.3.3 for
the topology of cohomological descent), the relative-to-`G` formalism (2.4), fpqc descent for
quasi-coherent cohomology (4.2.1), §5.
-/

open CategoryTheory CategoryTheory.SimplicialSemiRepresentable

namespace SGA.SGA4.ExposeVbis

/-- Vbis.1.2 (case `D = Δ`, Stacks 09WE): a simplicial site, i.e. a simplicial object in sites with
continuous transition functors, whose topos of sections `Γ(E)` is the topos of sheaves on the total
site. -/
alias SimplicialSite := CategoryTheory.SimplicialSiteSituation

/-- Vbis.3.3.3, special case (Stacks 0D8N): for a hypercovering augmentation `a : U → X` of a
simplicial object of a site with fibre products, `E → Ra_* a^* E` is an isomorphism for every
complex `E` of abelian sheaves on `C/X` (unbounded derived category): hypercoverings are of
cohomological descent. -/
alias isIso_derivedAugmentationUnit_of_isHypercoveringAugmentation :=
  SimplicialSemiRepresentable.isIso_derivedAugmentationUnitAugmented_app_unconditional

/-- Vbis.3.3.3, special case (Stacks 0D8L): the same for a hypercovering `K` of `X` by formal
coproducts of objects over `X`. -/
alias isIso_derivedAugmentationUnit_of_isHypercovering :=
  isIso_derivedAugmentationUnitOver_app_of_isHypercovering_unconditional

/-- Vbis.2.2.7, special case (Stacks 0D8I, abelian sheaves): for a hypercovering of a site, the
inverse image `θ^*` identifies `D⁺(C)` with the complexes on the total site with cartesian
cohomology sheaves. -/
alias derivedTotalInverseImageEquivalenceOfHypercovering :=
  Stacks.CategoryTheory.Hypercovering.derivedTotalInverseImageEquivalenceOfHypercovering'

/-- Vbis.2.2.7, special case (Stacks 0DA2, modules): the same for modules over a sheaf of
commutative rings, with `θ^*` and `Rθ_*` quasi-inverse. -/
alias exists_derivedPullbackEquivalence_hypercovering :=
  Stacks.CategoryTheory.Hypercovering.exists_derivedPullbackEquivalence_hypercoveringOfTerminal

/-- Vbis.2.5: the descent spectral sequence `E₁^{p,q} = H^q(U_p, θ_p^* F) ⇒ H^{p+q}` of an
augmented simplicial site (for `h = Γ`; its abutment takes the descent isomorphism as input,
which is the hypothesis of Vbis 2.5). -/
alias descentSpectralSequence :=
  CategoryTheory.SimplicialSiteSituation.Augmentation.descentSpectralSequence

/-- Vbis.4.1.6 (Stacks 0DAH): a proper hypercovering of a locally quasi-compact Hausdorff space is
of cohomological descent: `a^*` identifies `D⁺(X)` with the cartesian complexes on the simplicial
space. -/
alias derivedInverseImage_equivalence_of_properHypercovering :=
  Stacks.Topology.Simplicial.ProperHypercovering.derivedInverseImage_equivalence

/-- Vbis.4.1.6, cohomology (Stacks 09XC): for a proper hypercovering of a space,
`RΓ(X, F) ≅ RΓ(U_•, a^*F)`. -/
alias derivedGlobalSectionsIso_of_properHypercovering :=
  Stacks.Topology.Simplicial.ProperHypercovering.derivedGlobalSectionsIsoOfIsHypercovering

/-- Vbis.4.3.2 (Stacks 0DHL, more general): a proper hypercovering of algebraic spaces is of
cohomological descent for torsion étale complexes in `D⁺`. -/
alias isIso_etaleAugmentation_unit_of_properHypercovering :=
  AlgebraicGeometry.Space.isIso_etaleAugmentation_derivedPlusUnit_of_isProperHypercovering

end SGA.SGA4.ExposeVbis
