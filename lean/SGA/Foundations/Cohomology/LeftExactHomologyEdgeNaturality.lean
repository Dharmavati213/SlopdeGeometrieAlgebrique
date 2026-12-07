/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.LeftExactHomologyEdge

/-!
# The edge map of a composed functor is natural in the second functor

Let `F : 𝒜 ⥤ ℬ` be additive, `G`, `G' : ℬ ⥤ 𝒞` left exact, and `τ : G ⟶ G'`.

* `ShortComplex.mapHomologyEdge_natTrans`: the maps `H(G(S)) ⟶ G(H(S))` are compatible with `τ`.
* `Functor.rightDerivedEdge_natTrans`: the maps `Rⁿ(F ⋙ G)(X) ⟶ G(RⁿF(X))` are compatible with `τ`.
-/

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace CategoryTheory

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} [Category.{v₁} A] [Category.{v₂} B]
  [Category.{v₃} C] [Abelian A] [Abelian B] [Abelian C]

namespace ShortComplex

variable (S : ShortComplex B) {G G' : B ⥤ C} [G.Additive] [PreservesFiniteLimits G] [G'.Additive]
  [PreservesFiniteLimits G'] (τ : G ⟶ G')

@[reassoc]
theorem mapCyclesEdge_natTrans :
    cyclesMap (S.mapNatTrans τ) ≫ (S.mapCyclesEdge G').hom = (S.mapCyclesEdge G).hom ≫ τ.app S.cycles := by
  rw [← cancel_mono (G'.map S.iCycles), Category.assoc, Category.assoc, mapCyclesEdge_hom_map_iCycles, cyclesMap_i,
    ← τ.naturality, mapCyclesEdge_hom_map_iCycles_assoc]
  rfl

@[reassoc]
theorem mapHomologyEdge_natTrans :
    homologyMap (S.mapNatTrans τ) ≫ S.mapHomologyEdge G' = S.mapHomologyEdge G ≫ τ.app S.homology := by
  rw [← cancel_epi (S.map G).homologyπ, homologyπ_naturality_assoc, homologyπ_mapHomologyEdge,
    mapCyclesEdge_natTrans_assoc, homologyπ_mapHomologyEdge_assoc, τ.naturality]

end ShortComplex

namespace Functor

variable [HasInjectiveResolutions A] (F : A ⥤ B) {G G' : B ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits G] [G'.Additive] [PreservesFiniteLimits G'] (τ : G ⟶ G')

/-- The edge maps are natural in the second functor. -/
theorem rightDerivedEdge_natTrans (X : A) (n : ℕ) :
    (NatTrans.rightDerived (Functor.whiskerLeft F τ) n).app X ≫ (F.rightDerivedEdge G' n).app X =
      (F.rightDerivedEdge G n).app X ≫ τ.app ((F.rightDerived n).obj X) := by
  let I := injectiveResolution X
  rw [F.rightDerivedEdge_app_eq G I, F.rightDerivedEdge_app_eq G' I, rightDerivedEdgeOf, rightDerivedEdgeOf,
    I.rightDerived_app_eq]
  have h := ShortComplex.mapHomologyEdge_natTrans (((F.mapHomologicalComplex _).obj I.cocomplex).sc n) τ
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine congrArg ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G'.map (I.isoRightDerivedObj F n).inv) h).trans
    ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (ShortComplex.mapHomologyEdge _ G ≫ ·) (τ.naturality _).symm).trans (Category.assoc _ _ _).symm

end Functor

end CategoryTheory
