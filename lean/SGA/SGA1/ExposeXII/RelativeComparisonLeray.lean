/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.DerivedBaseChangeEdge
import SGA.SGA1.ExposeXII.RelativeComparisonGeneral

/-!
# SGA 1, XII.4.1: the maps `θ_p` and the edge maps of Leray spectral sequences

Let `f : X ⟶ Y` be a morphism of schemes locally of finite type over `ℂ`, and `φ : X^an ⟶ X`, `ψ : Y^an ⟶ Y` the canonical
maps. SGA defines `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` as the map that corresponds by adjunction to the composite

`Rᵖ f_* F ⟶ Rᵖ f_* (φ_* F^an) ⟶ Rᵖ (f φ)_* F^an ⟶ ψ_* (Rᵖ f^an_* F^an)`

where the first map comes from `F ⟶ φ_* F^an`, and the two others are edge maps of Leray spectral sequences.
`relativeComparison` was defined in another way, with injective resolutions. Here we prove that it is SGA's map
(`relativeComparison_eq_edge`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

open LocallyRingedSpace.Modules Stacks.Cohomology

local notation "pf" => LocallyRingedSpace.Modules.pushforward
local notation "pb" => LocallyRingedSpace.Modules.pullback

universe u

section Square

variable {X Y X' Y' : LocallyRingedSpace.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y}
  (wf : f' ≫ b = a ≫ f)

instance preservesInjectiveObjects_pushforward (a : X' ⟶ X) [PreservesFiniteLimits (pb a)] :
    (pf a).PreservesInjectiveObjects := by
  have h : (pb a).PreservesMonomorphisms := inferInstance
  constructor
  intro J hJ
  exact Adjunction.map_injective (LocallyRingedSpace.Modules.pullbackPushforwardAdjunction a) J hJ

/-- The map of a commutative square on derived functors, in terms of edge maps of Leray spectral sequences. -/
theorem homEquiv_derivedSquareMap [PreservesFiniteLimits (pb a)] [PreservesFiniteLimits (pb b)] (F : X.Modules)
    (p : ℕ) :
    (pullbackPushforwardAdjunction b).homEquiv _ _ (derivedSquareMap wf F p) =
      ((pf f).rightDerived p).map ((pullbackPushforwardAdjunction a).unit.app F) ≫
        (RightDerivedEdge.edge (pf a) (pf f) p).app ((pb a).obj F) ≫
        (NatTrans.rightDerived (pushforwardSquareIso wf).hom p).app ((pb a).obj F) ≫
        (RightDerivedCoEdge.secondEdge (pf f') (pf b) p).app ((pb a).obj F) :=
  homEquiv_derivedBaseChange (pullbackPushforwardAdjunction a) (pullbackPushforwardAdjunction b)
    (pushforwardSquareIso wf).hom (baseChangeNatTrans wf)
    (fun M ↦ (homEquiv_baseChangeMap wf M).trans (baseChangeAdjointNatTrans_app wf M).symm) F p

end Square

namespace AnalyticOf

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

/-- XII.4.1: the first map `i : Rᵖ f_* F ⟶ Rᵖ f_* (φ_* F^an)`, deduced from `F ⟶ φ_* F^an`. -/
def comparisonUnit (F : X.toLocallyRingedSpace.Modules) (p : ℕ) :
    ((pf f.toLRSHom).rightDerived p).obj F ⟶
      ((pf f.toLRSHom).rightDerived p).obj ((pf (toScheme X)).obj ((pb (toScheme X)).obj F)) :=
  ((pf f.toLRSHom).rightDerived p).map ((pullbackPushforwardAdjunction (toScheme X)).unit.app F)

/-- XII.4.1: the second map `j : Rᵖ f_* (φ_* G) ⟶ Rᵖ (f φ)_* G`, the edge map of the Leray spectral sequence of `φ` and
`f`. -/
def lerayEdge (G : (space X).Modules) (p : ℕ) :
    ((pf f.toLRSHom).rightDerived p).obj ((pf (toScheme X)).obj G) ⟶
      ((pf (toScheme X) ⋙ pf f.toLRSHom).rightDerived p).obj G :=
  (RightDerivedEdge.edge (pf (toScheme X)) (pf f.toLRSHom) p).app G

/-- XII.4.1: the third map `k : Rᵖ (f φ)_* G = Rᵖ (ψ f^an)_* G ⟶ ψ_* (Rᵖ f^an_* G)`, the edge map of the Leray spectral
sequence of `f^an` and `ψ`. -/
def lerayCoEdge (G : (space X).Modules) (p : ℕ) :
    ((pf (toScheme X) ⋙ pf f.toLRSHom).rightDerived p).obj G ⟶
      (pf (toScheme Y)).obj (((pf (map f)).rightDerived p).obj G) :=
  (NatTrans.rightDerived (pushforwardSquareIso (map_toScheme f)).hom p).app G ≫
    (RightDerivedCoEdge.secondEdge (pf (map f)) (pf (toScheme Y)) p).app G

/-- XII.4.1: the map `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` is the one that SGA defines: it corresponds by adjunction to
the composite `k ∘ j ∘ i`, where `i` comes from `F ⟶ φ_* F^an` and `j`, `k` are edge maps of Leray spectral sequences.
Here `X` and `Y` are any schemes locally of finite type over `ℂ`, and `F` is any `𝒪_X`-module, as in SGA. -/
theorem relativeComparison_eq_edge (F : X.toLocallyRingedSpace.Modules) (p : ℕ) :
    relativeComparison f F p = ((pullbackPushforwardAdjunction (toScheme Y)).homEquiv _ _).symm
      (comparisonUnit f F p ≫ lerayEdge f ((pb (toScheme X)).obj F) p ≫
        lerayCoEdge f ((pb (toScheme X)).obj F) p) := by
  rw [Equiv.eq_symm_apply]
  exact homEquiv_derivedSquareMap (map_toScheme f) F p

end AnalyticOf

end SGA.SGA1.ExposeXII
