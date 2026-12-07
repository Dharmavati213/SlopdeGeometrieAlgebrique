/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.EtaleCoveringsClosedFibreProper
import SGA.SGA1.ExposeXIII.ProperBaseChange

/-!
# Étale coverings of a proper scheme over a henselian local ring

`HenselianEtaleCoveringsOfClosedFibreStatement` (SGA 4 XII 5.5 for torsors under finite groups,
the form of XIII 1.4 used in XIII §§2–4): for `X` proper over a henselian local ring, restriction
to the closed fibre is an equivalence between étale coverings. It is Stacks Project Tag 0A48,
proved in `SGA.SGA1.ExposeIX.EtaleCoveringsClosedFibreProper`
(`ExposeIX.isEquivalence_pullback_closedFibre_of_henselianLocalRing`).
-/

universe u

namespace SGA.SGA1.ExposeXIII

/-- SGA 4 XII 5.5 for finite étale coverings (Stacks Project, Tag 0A48): for `X` proper over a
henselian local ring `A`, restriction to the closed fibre is an equivalence between the étale
coverings of `X` and those of the closed fibre. -/
theorem henselianEtaleCoveringsOfClosedFibreStatement :
    HenselianEtaleCoveringsOfClosedFibreStatement.{u} :=
  fun A _ _ X f _ ↦ ExposeIX.isEquivalence_pullback_closedFibre_of_henselianLocalRing A X f

end SGA.SGA1.ExposeXIII
