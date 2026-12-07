/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.LocallyClosedComposition
import SGA.SGA2.ExposeI.LocallyClosedSupportedSheaves

/-!
# SGA 2, Exposé I, (5) and (14)

Let `Z` be a locally closed subset of a topological space `X`, let `i : Z → X` be the inclusion, and let
`Z'` be a locally closed subset of `Z`. For an abelian sheaf `F` on `X`:

* `upperShriekSectionsIso`: (5), `Γ(i^!(F)) ≅ Γ_Z(F)`;
* `nestedSupportedSectionsIso`: (14), `Γ_{Z'}(F) ≅ Γ_{Z'}(i^!(F))`.

Both isomorphisms are functorial in `F`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat Topology
open CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeI

variable {X : TopCat.{u}}

/-- The global sections of abelian sheaves. -/
abbrev globalSectionsFunctor (Y : TopCat.{u}) : Sheaf AddCommGrpCat.{u} Y ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} ⋙
    (evaluation (Opens Y)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤)

/-- I, (5), for a closed subset `Z`: `Γ(i^!(F)) ≅ Γ_Z(F)`. -/
def closedUpperShriekSectionsIso (Z : Closeds X) :
    iUpperShriek_closed Z ⋙ globalSectionsFunctor (TopCat.of (Z : Set X)) ≅
      gammaZSectionsFunctor Z ⊤ :=
  isoWhiskerRight (closedSupportPushforwardIso Z) (globalSectionsFunctor X) ≪≫
    isoWhiskerRight (underlineGammaZPresheafFunctorIso Z)
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤))

/-- I, (5), for a locally closed subset `Z`: `Γ(i^!(F)) ≅ Γ_Z(F)`. -/
def upperShriekSectionsIso (W : LocallyClosedIn X) :
    iUpperShriek_locallyClosed W ⋙ globalSectionsFunctor (TopCat.of (W.ZV : Set W.V)) ≅
      gammaLocallyClosedFunctor W :=
  isoWhiskerLeft (iShriek_open W.V)
    (closedUpperShriekSectionsIso (X := (Opens.toTopCat X).obj W.V) W.ZV)

/-- I, (14): `Γ_{Z'}(F) ≅ Γ_{Z'}(i^!(F))`, for a locally closed subset `Z'` of the locally closed
subset `Z`. As in SGA, it comes from `(ij)^! ≅ j^! i^!`, where `j : Z' → Z` is the inclusion. -/
def nestedSupportedSectionsIso (W : LocallyClosedIn X)
    (V : LocallyClosedIn (TopCat.of (W.ZV : Set W.V))) :
    gammaLocallyClosedFunctor (locallyClosedCompositionWitness W V) ≅
      iUpperShriek_locallyClosed W ⋙ gammaLocallyClosedFunctor V :=
  (upperShriekSectionsIso (locallyClosedCompositionWitness W V)).symm ≪≫
    isoWhiskerRight (locallyClosedUpperShriekCompIso W V)
      (globalSectionsFunctor (TopCat.of (V.ZV : Set V.V))) ≪≫
    isoWhiskerLeft (iUpperShriek_locallyClosed W) (upperShriekSectionsIso V)

end SGA.SGA2.ExposeI
