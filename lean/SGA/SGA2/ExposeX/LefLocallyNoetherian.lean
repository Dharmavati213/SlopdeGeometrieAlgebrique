/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeX.LefschetzCondition

/-!
# SGA 2, Exposé X, 2.3 (i) for `L_U`, on a locally noetherian scheme

`Lef.fullyFaithful_completion` proves X.2.3 (i) for the functor `L_U` when `X` is noetherian. SGA asks only that `X` be locally
noetherian. The step used, (3) ⇒ (4) of [Stacks, Tag 0EKP], holds on any locally noetherian scheme
(`Stacks.Algebraization.completionFullyFaithful_of_sectionsCompleteFiniteLocallyFree`), so the theorem holds in SGA's
generality.

The other parts of X.2.3–X.2.6 still assume `X` noetherian: they use [Stacks, Tag 0EL8] and [Stacks, Tag 0EK1], which are stated
for noetherian schemes, and the lemmas inside their proofs are private.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA2.ExposeX

open Stacks.FundamentalGroup (Neighborhood)

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {Y : X.IdealSheafData}

/-- **X.2.3 (i) for `L_U`**, for `X` locally noetherian: if `Lef(X, Y)`, then for every open `U ⊇ Y` the completion functor
`E ↦ Ê` is fully faithful on the locally free coherent `𝒪_U`-modules.

Compared with SGA: none (`Lef.fullyFaithful_completion` is the case of a noetherian `X`). -/
theorem Lef.fullyFaithful_completion_of_isLocallyNoetherian (h : Lef X Y) (U : Neighborhood X Y) :
    Stacks.Algebraization.CompletionFullyFaithfulOnFiniteLocallyFree
      (Neighborhood.open X Y U).toScheme (Neighborhood.toSchemeHom X Y U).ker :=
  Stacks.Algebraization.completionFullyFaithful_of_sectionsCompleteFiniteLocallyFree _ (h U)

end SGA.SGA2.ExposeX
