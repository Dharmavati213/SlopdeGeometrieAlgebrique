/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CohomologicalPropernessGroups
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperPushforwardBaseChangeUnconditional
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperHenselianLimit

/-!
# SGA 4, Exposé XII, 5.1, 5.2 and 5.9: proper base change for sheaves of sets and of groups

Let `f : X → S` be proper.

* 5.1 (ii), injectivity: `injective_baseChange_of_isProper`. SGA says that the base change map on
  `R¹ f_*` is injective for every sheaf of groups. Here this is said for torsors, at the points of
  the base, as in SGA 1 XIII.1.3.
* 5.2 (i): for a geometric point `ξ` of `S`, the map `(f_* F)_ξ → H⁰(X_ξ, F)` is bijective for every
  sheaf of sets `F`: `isIso_stalk_directImage_of_isProper`.
* 5.9: over a henselian local ring, the finite étale coverings of `X` and of its closed fibre are
  the same: `isEquivalence_finiteEtale_closedFibre`. SGA says this with fundamental groups.

Missing: 5.1 (ii), bijectivity for sheaves of ind-finite groups.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXII

/-- XII.5.1 (ii), injectivity, for every sheaf of groups `G` on `X` and `f : X → S` proper, in the
form of SGA 1 XIII.1.3: after any base change and étale locally, if two torsors become isomorphic
near a point of the new base, then they are isomorphic near its image. (SGA: the map from the
inverse image of `R¹ f_* G` to `R¹ f'_*` of the inverse image is injective.) -/
theorem injective_baseChange_of_isProper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) :
    SGA.SGA1.ExposeXIII.IsCohomologicallyProperLEZeroGroup (𝟙 S) f G hG :=
  SGA.SGA1.ExposeXIII.isCohomologicallyProperLEZeroGroup_of_isProper (𝟙 S) f hG

/-- XII.5.2 (i) (Stacks 0A3T): for `f : X → S` proper and a geometric point `ξ` of `S`, the map from
the stalk of `f_* F` at `ξ` to the sections of `F` on the fibre `X_ξ` is bijective, for every étale
sheaf of sets `F` on `X`. (The sheaves have values in the next universe. The field of `ξ` is
separably closed.) -/
theorem isIso_stalk_directImage_of_isProper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ S) :
    IsIso (properGeometricFibreComparison.{u, 0} f ξ) :=
  isIso_properGeometricFibreComparison_of_isProper f ξ

/-- XII.5.9 (Stacks 0A48): if `A` is a henselian local ring and `f : X → Spec A` is proper, then
restriction from finite étale coverings of `X` to finite étale coverings of the closed fibre is
an equivalence. (SGA: `X` is connected, and the fundamental groups agree.) -/
theorem isEquivalence_finiteEtale_closedFibre (A : Type u) [CommRing A] [HenselianLocalRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] :
    (finiteEtaleBaseChange (pullback.fst f (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)))))).IsEquivalence :=
  isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianLocalRing A f

end SGA.SGA4.ExposeXII
