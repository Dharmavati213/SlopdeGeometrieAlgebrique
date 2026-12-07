/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.EtaleMorphismDescent
import SGA.SGA1.ExposeIX.CompleteLocal
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperHenselianLimit

/-!
# IX.1.10 for every proper scheme

SGA 1 IX.1.10: let `A` be a complete noetherian local ring, `X` proper over `S = Spec A` and `X₀`
the closed fibre. Then `X' ↦ X' ×_X X₀` is an equivalence from the étale coverings of `X` to those
of `X₀`. SGA deduces it from Grothendieck's existence theorem (EGA III 5.1.4).

`SGA.SGA1.ExposeIX.EtaleCoveringsClosedFibre` proves it for `X` projective over `S` and proves the
full faithfulness for every proper `X`. Here the whole statement is proved for every proper `X`,
and more generally over any henselian local ring `A` (Stacks Project, Tag 0A48), from the Stacks
Project in Lean (`AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianLocalRing`),
which goes through Grothendieck's existence theorem for finite algebras (Tag 088C).

The two libraries use the same category: SGA's étale coverings `etaleCovering` and the Stacks
Project's `finiteEtale` are both `@IsFinite ⊓ @Etale`, and both base-change functors are
`MorphismProperty.Over.pullback`; the closed fibre along `IsLocalRing.residue A` is the closed
fibre along `Ideal.Quotient.mk (maximalIdeal A)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

/-- IX.1.10, over a henselian local ring (more general than SGA, which asks `A` to be complete and
noetherian; Stacks Project, Tag 0A48): for `X` proper over `Spec A`, base change to the closed
fibre is an equivalence between the étale coverings of `X` and those of the closed fibre. -/
theorem isEquivalence_pullback_closedFibre_of_henselianLocalRing (A : Type u) [CommRing A]
    [HenselianLocalRing A] (X : Scheme.{u}) (f : X ⟶ Spec (.of A)) [IsProper f] :
    (MorphismProperty.Over.pullback etaleCovering ⊤
      (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))))).IsEquivalence :=
  isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianLocalRing A f

/-- IX.1.10: for `X` proper over the spectrum of a complete noetherian local ring, restriction
to the closed fibre is an equivalence between the étale coverings of `X` and those of the closed
fibre. -/
theorem etaleCoveringsOfClosedFibreStatement : EtaleCoveringsOfClosedFibreStatement.{u} :=
  fun A _ _ _ _ X f _ ↦
    have := henselianLocalRing_of_isAdicComplete A
    isEquivalence_pullback_closedFibre_of_henselianLocalRing A X f

end SGA.SGA1.ExposeIX
