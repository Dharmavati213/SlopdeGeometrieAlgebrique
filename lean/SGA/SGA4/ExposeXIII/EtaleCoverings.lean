/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperHenselianLimit

/-!
# SGA 4 XIII 1.1 and 2.1: étale coverings of a proper scheme over a henselian local ring

SGA 4 XIII ends the proof of the proper base change theorem. Its two goals are XIII 1.1 (`X`
projective and flat over a noetherian henselian local ring) and XIII 2.1 (`X` projective of relative
dimension `≤ 1` over a noetherian strictly local ring): restriction to the closed fibre is an
equivalence between étale coverings of `X` and of the closed fibre. Stacks 0A48 proves this for
every proper `X` over every henselian local ring
(`isEquivalence_finiteEtaleBaseChange_closedFibre`), by another route, so the lemmas 1.2–1.5, 2.2,
2.3 and 3.1 of the exposé are not needed and not formalized.

The same theorem is used for SGA 1 in `SGA.SGA1.ExposeXIII.ProperBaseChangeFiniteEtale`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXIII

/-- XIII.1.1 and XIII.2.1 (Stacks 0A48): let `A` be a henselian local ring and `X` proper over `A`.
Restriction to the closed fibre is an equivalence from the étale coverings (finite étale schemes) of
`X` to those of the closed fibre. More general than SGA, where `A` is noetherian and `X` is
projective, and moreover `X` is flat (1.1), or `A` is strictly local and `X` of relative dimension
`≤ 1` (2.1). -/
theorem isEquivalence_finiteEtaleBaseChange_closedFibre (A : Type u) [CommRing A]
    [HenselianLocalRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] :
    (finiteEtaleBaseChange (pullback.fst f (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)))))).IsEquivalence :=
  isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianLocalRing A f

end SGA.SGA4.ExposeXIII
