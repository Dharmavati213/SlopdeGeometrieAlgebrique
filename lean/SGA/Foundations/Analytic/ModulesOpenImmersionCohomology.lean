/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.AnalyticModuleChart
import SGA.Foundations.Analytic.ModulesRetractCohomology
import SGA.Foundations.Formal.FormalScheme

/-!
# Vanishing of cohomology along an open immersion of locally ringed spaces

For an open immersion `g : Z ⟶ Y` of locally ringed spaces, an `𝒪_Y`-module `M` and an open
`V ⊆ g(Z)` of `Y`: if `H^q(g⁻¹ V, g^* M) = 0`, then `H^q(V, M) = 0`
(`AlgebraicGeometry.LocallyRingedSpace.Modules.subsingleton_H'_of_isOpenImmersion`). Indeed `g` is
an isomorphism onto the open subspace `g(Z)`, and `H^q(V, M)` is the cohomology of the restriction
of `M` to `g(Z)`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory TopologicalSpace Opposite Topology

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {Y Z : LocallyRingedSpace.{u}}

/-- The inverse image along the inverse of an isomorphism is the direct image. -/
def pullbackInvIsoPushforwardHom {X : LocallyRingedSpace.{u}} (e : X ≅ Y) :
    pullback e.inv ≅ pushforward e.hom :=
  ((pushforwardEquivalenceOfIso e).toAdjunction.leftAdjointUniq
    (pullbackPushforwardAdjunction e.inv)).symm

/-- If the cohomology of `g^* M` vanishes over `g⁻¹(V)`, for an open immersion `g` whose image
contains `V`, the cohomology of `M` vanishes over `V`. -/
theorem subsingleton_H'_of_isOpenImmersion (g : Z ⟶ Y) [LocallyRingedSpace.IsOpenImmersion g]
    (M : Y.Modules) (q : ℕ) (V : Opens Y) (hV : (V : Set Y) ⊆ Set.range g.base)
    (h : Subsingleton (((pullback g).obj M).toAbSheaf.H' q ((Opens.map g.base).obj V))) :
    Subsingleton (M.toAbSheaf.H' q V) := by
  have ho : IsOpenEmbedding g.base :=
    (inferInstance : LocallyRingedSpace.IsOpenImmersion g).base_open
  let U : Opens Y := ⟨Set.range g.base, ho.isOpen_range⟩
  have hr : Set.range g.base = Set.range (Y.ofRestrict U.isOpenEmbedding).base := by
    change _ = Set.range (Subtype.val : U → Y)
    rw [Subtype.range_coe]
    rfl
  let e : Z ≅ Y.restrict U.isOpenEmbedding :=
    LocallyRingedSpace.isoOfRangeEq g
      (Y.ofRestrict U.isOpenEmbedding) hr
  have he : e.hom ≫ Y.ofRestrict U.isOpenEmbedding = g :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac (Y.ofRestrict U.isOpenEmbedding) g hr.le
  have he' : Y.ofRestrict U.isOpenEmbedding = e.inv ≫ g := by
    rw [← he, e.inv_hom_id_assoc]
  let i : (restrictOpenFunctor U).obj M ≅ (pushforward e.hom).obj ((pullback g).obj M) :=
    (restrictOpenIsoPullback U).app M ≪≫ (eqToIso (congrArg pullback he')).app M ≪≫
      ((pullbackComp e.inv g).symm.app M) ≪≫
        (pullbackInvIsoPushforwardHom e).app ((pullback g).obj M)
  have hce : IsClosedEmbedding e.hom.base :=
    (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso e)).isClosedEmbedding
  have h₁ : Subsingleton (((pushforward e.hom).obj ((pullback g).obj M)).toAbSheaf.H' q
      (TopCat.Sheaf.openPreimage U V)) := by
    have h₂ : (Opens.map g.base).obj V =
        (Opens.map e.hom.base).obj (TopCat.Sheaf.openPreimage U V) := by
      conv_lhs => rw [← he]
      rfl
    rw [h₂] at h
    exact (TopCat.Sheaf.closedEmbeddingH'AddEquiv hce ((pullback g).obj M).toAbSheaf q
      (TopCat.Sheaf.openPreimage U V)).toEquiv.subsingleton
  have h₃ : Subsingleton (((restrictOpenFunctor U).obj M).toAbSheaf.H' q
      (TopCat.Sheaf.openPreimage U V)) :=
    TopCat.Sheaf.subsingleton_H'_of_retract ((SheafOfModules.toSheaf _).map i.hom)
      ((SheafOfModules.toSheaf _).map i.inv)
      (by rw [← Functor.map_comp, i.hom_inv_id, CategoryTheory.Functor.map_id]) h₁
  rw [toAbSheaf_restrictOpenFunctor] at h₃
  exact (TopCat.Sheaf.subsingleton_H'_iff_restrict (U := U) _ q (show V ≤ U from hV)).mpr h₃

end AlgebraicGeometry.LocallyRingedSpace.Modules
