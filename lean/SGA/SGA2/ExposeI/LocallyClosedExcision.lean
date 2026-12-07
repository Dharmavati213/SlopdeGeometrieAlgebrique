/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.LocallyClosedSupportedSheaves

/-!
# SGA 2, Exposé I, 2.2 and 2.4 for locally closed supports

Let `Z` be a locally closed subset of a topological space `X`, and let `F` be an abelian sheaf on `X`.

* `LocallyClosedIn.trace W U`: the locally closed subset `Z ∩ U` of the open set `U`;
* `gammaTraceIso`: `Γ_{Z ∩ U}(U, F|U)` is the group of the sections of `Γ̲_Z(F)` over `U`;
* `locallyClosedExcisionIso`: 2.2. If `V` is an open set that contains `Z`, then
  `H^n_Z(X, F) ≅ H^n_Z(V, F|V)`, functorially in `F`. Here `Z` need not be closed in `V`;
* `cohomologyPresheafTraceIso`: in 2.4, the presheaf has the value `H^n_{Z ∩ U}(U, F|U)` on `U`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat Topology
open CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeI

variable {X : TopCat.{u}}

/-- The locally closed subset `Z ∩ U` of the open set `U`, if `Z` is locally closed in `X`. -/
def LocallyClosedIn.trace (W : LocallyClosedIn X) (U : Opens X) :
    LocallyClosedIn ((Opens.toTopCat X).obj U) where
  V := (Opens.map U.inclusion').obj W.V
  ZV := closedSupportOnOpen (closedSupportOnOpen W.closedHull U) ((Opens.map U.inclusion').obj W.V)

/-- `LocallyClosedIn.trace W U` is the subset `Z ∩ U` of `U`. -/
theorem LocallyClosedIn.asSet_trace (W : LocallyClosedIn X) (U : Opens X) :
    (W.trace U).asSet = (Subtype.val : U → X) ⁻¹' W.asSet := by
  rw [← W.inter_closedHull]
  ext x
  constructor
  · rintro ⟨⟨y, hy⟩, hyZ, rfl⟩
    exact ⟨hy, hyZ⟩
  · rintro ⟨hx, hxZ⟩
    exact ⟨⟨x, hx⟩, hxZ, rfl⟩

/-- The sections of `F|U` with support in `Z ∩ U` are the sections of `F` over `U ∩ V` with support
in the closure of `Z`; here `V` is an open set in which `Z` is closed. -/
def gammaTraceAmbientIso (W : LocallyClosedIn X) (U : Opens X) :
    iShriek_open U ⋙ gammaLocallyClosedFunctor (W.trace U) ≅
      gammaZSectionsFunctor W.closedHull (U ⊓ W.V) :=
  isoWhiskerLeft (iShriek_open U)
      (gammaLocallyClosedAmbientIso (W.trace U) (closedSupportOnOpen W.closedHull U) rfl) ≪≫
    NatIso.ofComponents
      (fun F => (restrictToOpenGammaZSectionsEquiv W.closedHull U W.V F).toAddCommGrpIso)
      (fun f => by ext s; exact restrictToOpenGammaZSectionsEquiv_naturality W.closedHull U W.V f s)

/-- The sections over `U` with support in `Z`, written on `X` and on `U`. -/
def gammaTraceIso (W : LocallyClosedIn X) (U : Opens X) :
    gammaLocallyClosedSectionsPresheafFunctor W ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U) ≅
      iShriek_open U ⋙ gammaLocallyClosedFunctor (W.trace U) :=
  isoWhiskerRight
      (locallyClosedAmbientPresheafIso W W.closedHull W.closedSupportOnOpen_closedHull)
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)) ≪≫
    eqToIso (by
      change gammaZSectionsFunctor W.closedHull (W.V ⊓ U) =
        gammaZSectionsFunctor W.closedHull (U ⊓ W.V)
      rw [inf_comm]) ≪≫
    (gammaTraceAmbientIso W U).symm

/-- I.2.4, for a locally closed `Z`: the value on `U` of the presheaf whose associated sheaf is
`ℋ^n_Z(F)` (`locallyClosedCohomologySheafificationIso`) is the group `H^n_{Z ∩ U}(U, F|U)`. -/
def cohomologyPresheafTraceIso (W : LocallyClosedIn X) (U : Opens X) (n : ℕ) :
    locallyClosedCohomologyPresheafFunctor W n ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U) ≅
      iShriek_open U ⋙ derivedGammaLocallyClosed (W.trace U) n := by
  letI := (openExtensionByZeroAdjunction U).isRightAdjoint
  letI : (iShriek_open U).PreservesHomology := inferInstance
  exact (rightDerivedPostcomposeIso (gammaLocallyClosedSectionsPresheafFunctor W)
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)) n).symm ≪≫
    rightDerivedFunctorIso (gammaTraceIso W U) n ≪≫
    rightDerivedPrecomposeIso (iShriek_open U) (gammaLocallyClosedFunctor (W.trace U)) n

/-- The functor `Γ_Z` on `X` and the functor `Γ_Z` on an open set `V` that contains `Z` agree. -/
def gammaExcisionIso (W : LocallyClosedIn X) (V : Opens X) (hV : W.asSet ⊆ V) :
    gammaLocallyClosedFunctor W ≅ iShriek_open V ⋙ gammaLocallyClosedFunctor (W.trace V) :=
  gammaLocallyClosedAmbientIso W W.closedHull W.closedSupportOnOpen_closedHull ≪≫
    gammaZSectionsRestrictionIsoOfCover (inf_le_right : V ⊓ W.V ≤ W.V) (fun x hx => by
      by_cases hz : x ∈ W.closedHull
      · exact Or.inl ⟨hV (by rw [← W.inter_closedHull]; exact ⟨hx, hz⟩), hx⟩
      · exact Or.inr ⟨hx, hz⟩) ≪≫
    (gammaTraceAmbientIso W V).symm

/-- I.2.2: if `V` is an open set that contains the locally closed set `Z`, then
`H^n_Z(X, F) ≅ H^n_Z(V, F|V)`. The isomorphism is functorial in `F`. It is not shown here that it
commutes with the connecting maps. -/
def locallyClosedExcisionIso (W : LocallyClosedIn X) (V : Opens X) (hV : W.asSet ⊆ V) (n : ℕ) :
    derivedGammaLocallyClosed W n ≅
      iShriek_open V ⋙ derivedGammaLocallyClosed (W.trace V) n := by
  letI := (openExtensionByZeroAdjunction V).isRightAdjoint
  letI : (iShriek_open V).PreservesHomology := inferInstance
  exact rightDerivedFunctorIso (gammaExcisionIso W V hV) n ≪≫
    rightDerivedPrecomposeIso (iShriek_open V) (gammaLocallyClosedFunctor (W.trace V)) n

end SGA.SGA2.ExposeI
