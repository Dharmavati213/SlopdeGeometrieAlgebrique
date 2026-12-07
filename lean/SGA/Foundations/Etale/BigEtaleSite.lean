/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.Representable

/-!
# The small étale site inside the big one

The inclusion of the étale `X`-schemes into all `X`-schemes is cocontinuous: an étale covering of an
étale `X`-scheme consists of étale `X`-schemes. (That it is continuous is in
`SGA.Foundations.Etale.Representable`.)
-/

universe u

open CategoryTheory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

instance isCocontinuous_etaleForget :
    (Etale.forget X).IsCocontinuous X.smallEtaleTopology (etaleTopology.over X) := by
  have : (Etale.forget X).LocallyCoverDense (etaleTopology.over X) :=
    locallyCoverDense_of_le X (P := @Etale) le_rfl
  change (Etale.forget X).IsCocontinuous
    ((Etale.forget X).restrictedTopology (etaleTopology.over X)) _
  infer_instance

end AlgebraicGeometry.Scheme
