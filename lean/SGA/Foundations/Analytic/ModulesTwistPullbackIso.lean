/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesTwistPullback
import SGA.Foundations.Analytic.ModulesTwistSectionStalk
import SGA.Foundations.QuasiCoherent.Local
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import SGA.Foundations.Cohomology.TwistProjection

/-!
# Inverse images of twists

Let `f : Y ⟶ X` be a morphism of locally ringed spaces, `𝓛` a line cocycle on `X` and `G` an
`𝒪_X`-module. The morphism `f^*(G ⊗ 𝓛^{⊗n}) ⟶ f^* G ⊗ (f^* 𝓛)^{⊗n}` adjoint to
`toPushforwardTwist` (`SGA.Foundations.Analytic.ModulesTwistPullback`) is an isomorphism
(`LineCocycle.pullbackTwistIso`; EGA 0_I 5.4): on the stalk at `y ∈ f⁻¹(Uₖ)` it is
`𝒪_{Y,y} ⊗ (G ⊗ 𝓛^{⊗n})_{f y} ≅ 𝒪_{Y,y} ⊗ G_{f y}` under the stalk formula for inverse images
(`Modules.pullbackStalkModuleIso`) and the `k`-th trivializations
(`stalkFunctor_map_pullbackTwistHom_comp`).

For a line bundle `L` on a scheme `X` and a morphism of locally ringed spaces `f : Y ⟶ X` (e.g.
the analytification morphism `X^an ⟶ X`), this gives
`twistPullbackIso f L G n : f^*(G ⊗ L^{⊗n}) ≅ f^* G ⊗ (f^* L)^{⊗n}` with
`f^* L = ofLineBundle f L`, and, with `f^* 𝒪_X ≅ 𝒪_Y` (`Modules.pullbackObjUnitIso`),
`twistPullbackUnitIso f L n : f^*(L^{⊗n}) ≅ 𝒪_Y ⊗ (f^* L)^{⊗n}`. Under these isomorphisms the
inverse image of multiplication by a section `s` of `L^{⊗m}` is multiplication by its inverse
image `sectionsPullback f L s` (`pullback_map_mulSection_comp_twistPullbackIso`).
-/

set_option backward.isDefEq.respectTransparency false

attribute [-simp] PresheafOfModules.presheaf_obj_coe

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace.LineCocycle

open TwistAux
open scoped ChangeOfRings

section PullbackIso

variable {X Y : LocallyRingedSpace.{u}} (𝓛 : X.LineCocycle) (f : Y ⟶ X) (G : X.Modules) (n : ℤ)

/-- On the germ of the image of a section `t` under the unit, the stalk of the comparison
morphism is the germ of `toPushforwardTwist t`. -/
lemma stalkFunctor_map_pullbackTwistHom_germ_unitSections {y : Y} (V : Opens X.carrier)
    (hy : f.base y ∈ V) (t : (𝓛.twist G n).presheaf.obj (op V)) :
    (Modules.stalkFunctor y).map (𝓛.pullbackTwistHom f G n)
        (((Modules.pullback f).obj (𝓛.twist G n)).presheaf.germ ((Opens.map f.base).obj V) y hy
          (Modules.unitSections f _ V t)) =
      ((𝓛.pullback f).twist ((Modules.pullback f).obj G) n).presheaf.germ
        ((Opens.map f.base).obj V) y hy ((𝓛.toPushforwardTwist f G n).val.app (op V) t) := by
  change Modules.stalkMap _ y _ = _
  rw [Modules.stalkMap_germ]
  exact congrArg _ (𝓛.pullbackTwistHom_unitSections f G n V t)

/-- The stalk of the comparison morphism at `y ∈ f⁻¹(Uₖ)`, under the identifications
`f^*(M)_y ≅ 𝒪_{Y,y} ⊗ M_{f y}` and the `k`-th trivializations: it is `𝒪_{Y,y} ⊗` the
identification `(G ⊗ 𝓛^{⊗n})_{f y} ≃ G_{f y}`. -/
lemma stalkFunctor_map_pullbackTwistHom_comp {y : Y} (k : 𝓛.ι) (hk : f.base y ∈ 𝓛.U k) :
    (Modules.pullbackStalkModuleIso y f (𝓛.twist G n)).inv ≫
        (Modules.stalkFunctor y).map (𝓛.pullbackTwistHom f G n) ≫
          ((𝓛.pullback f).twistStalkLinearEquiv k hk ((Modules.pullback f).obj G)
            n).toModuleIso.hom ≫ (Modules.pullbackStalkModuleIso y f G).hom =
      (ModuleCat.extendScalars (f.stalkMap y).hom).map
        (𝓛.twistStalkLinearEquiv k hk G n).toModuleIso.hom := by
  apply ((ModuleCat.extendRestrictScalarsAdj (f.stalkMap y).hom).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext m
  obtain ⟨V, hxV, t, rfl⟩ := (𝓛.twist G n).presheaf.exists_germ_eq m
  have h1 : (Modules.pullbackStalkModuleIso y f (𝓛.twist G n)).inv
      ((ModuleCat.extendRestrictScalarsAdj (f.stalkMap y).hom).unit.app _
        ((𝓛.twist G n).presheaf.germ V (f.base y) hxV t)) =
      ((Modules.pullback f).obj (𝓛.twist G n)).presheaf.germ ((Opens.map f.base).obj V) y hxV
        (Modules.unitSections f _ V t) := by
    rw [← Modules.pullbackStalkModuleIso_hom_germ_unitSections]
    exact Iso.hom_inv_id_apply _ _
  change (Modules.pullbackStalkModuleIso y f G).hom
      ((𝓛.pullback f).twistStalkLinearEquiv k hk ((Modules.pullback f).obj G) n
        ((Modules.stalkFunctor y).map (𝓛.pullbackTwistHom f G n)
          ((Modules.pullbackStalkModuleIso y f (𝓛.twist G n)).inv
            ((ModuleCat.extendRestrictScalarsAdj (f.stalkMap y).hom).unit.app _
              ((𝓛.twist G n).presheaf.germ V (f.base y) hxV t))))) =
    (ModuleCat.extendRestrictScalarsAdj (f.stalkMap y).hom).unit.app _
      (𝓛.twistStalkLinearEquiv k hk G n ((𝓛.twist G n).presheaf.germ V (f.base y) hxV t))
  rw [h1, stalkFunctor_map_pullbackTwistHom_germ_unitSections, twistStalkLinearEquiv_germ,
    twistStalkLinearEquiv_germ]
  exact Modules.pullbackStalkModuleIso_hom_germ_unitSections f G y (V ⊓ 𝓛.U k) _ _

/-- The comparison morphism `f^*(G ⊗ 𝓛^{⊗n}) ⟶ f^* G ⊗ (f^* 𝓛)^{⊗n}` is an isomorphism on all
stalks. -/
instance isIso_stalkFunctor_map_pullbackTwistHom (y : Y) :
    IsIso ((Modules.stalkFunctor y).map (𝓛.pullbackTwistHom f G n)) := by
  obtain ⟨k, hk⟩ := 𝓛.exists_mem_cover (f.base y)
  have h := 𝓛.stalkFunctor_map_pullbackTwistHom_comp f G n k hk
  rw [Iso.inv_comp_eq] at h
  have : IsIso ((Modules.stalkFunctor y).map (𝓛.pullbackTwistHom f G n) ≫
      ((𝓛.pullback f).twistStalkLinearEquiv k hk ((Modules.pullback f).obj G) n).toModuleIso.hom ≫
        (Modules.pullbackStalkModuleIso y f G).hom) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (((𝓛.pullback f).twistStalkLinearEquiv k hk ((Modules.pullback f).obj G) n).toModuleIso.hom ≫
        (Modules.pullbackStalkModuleIso y f G).hom)

instance isIso_pullbackTwistHom : IsIso (𝓛.pullbackTwistHom f G n) :=
  Modules.isIso_of_forall_isIso_stalkFunctor_map _ fun _ ↦ inferInstance

/-- **Inverse image of a twist** (EGA 0_I 5.4): for a morphism `f : Y ⟶ X` of locally ringed
spaces, a line cocycle `𝓛` on `X` and an `𝒪_X`-module `G`,
`f^*(G ⊗ 𝓛^{⊗n}) ≅ f^* G ⊗ (f^* 𝓛)^{⊗n}`. -/
noncomputable def pullbackTwistIso :
    (Modules.pullback f).obj (𝓛.twist G n) ≅ (𝓛.pullback f).twist ((Modules.pullback f).obj G) n :=
  asIso (𝓛.pullbackTwistHom f G n)

end PullbackIso

end AlgebraicGeometry.LocallyRingedSpace.LineCocycle

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

open SheafOfModules

variable {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)

instance isRightAdjoint_sheafOfModulesPushforward :
    (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (pullbackPushforwardAdjunction f).isRightAdjoint

instance isIso_pullbackObjUnitToUnit : IsIso (pullbackObjUnitToUnit.{u} f.toRingCatSheafHom) :=
  have : (Opens.map f.base).Final := inferInstance
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _

/-- The inverse image of `𝒪_Y` along a morphism `f : X ⟶ Y` of locally ringed spaces is `𝒪_X`. -/
noncomputable def pullbackObjUnitIso :
    (pullback f).obj (unit Y.ringCatSheaf) ≅ unit X.ringCatSheaf :=
  @asIso _ _ _ _ (pullbackObjUnitToUnit.{u} f.toRingCatSheafHom) (isIso_pullbackObjUnitToUnit f)

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace AlgebraicGeometry.LocallyRingedSpace.LineCocycle

variable {X : Scheme.{u}} {Y : LocallyRingedSpace.{u}} (f : Y ⟶ X.toLocallyRingedSpace)
  (L : X.LineBundle)

/-- **Inverse image of a twist by a line bundle** (EGA 0_I 5.4): for a line bundle `L` on a
scheme `X`, a morphism of locally ringed spaces `f : Y ⟶ X` (e.g. the analytification
`X^an ⟶ X`) and an `𝒪_X`-module `G`, `f^*(G ⊗ L^{⊗n}) ≅ f^* G ⊗ (f^* L)^{⊗n}`, where
`f^* L = ofLineBundle f L`. -/
noncomputable def twistPullbackIso (G : X.Modules) (n : ℤ) :
    (Modules.pullback f).obj (L.twist G n) ≅
      (ofLineBundle f L).twist ((Modules.pullback f).obj G) n :=
  (Modules.pullback f).mapIso (L.twistLineCocycleIso G n) ≪≫
    L.toLineCocycle.pullbackTwistIso f G n

/-- The inverse image of `L^{⊗n}` is `(f^* L)^{⊗n}`: `f^*(𝒪_X ⊗ L^{⊗n}) ≅ 𝒪_Y ⊗ (f^* L)^{⊗n}`. -/
noncomputable def twistPullbackUnitIso (n : ℤ) :
    (Modules.pullback f).obj (L.twist (SheafOfModules.unit X.ringCatSheaf) n) ≅
      (ofLineBundle f L).twist (SheafOfModules.unit Y.ringCatSheaf) n :=
  twistPullbackIso f L _ n ≪≫
    ((ofLineBundle f L).twistFunctor n).mapIso (Modules.pullbackObjUnitIso f)

end AlgebraicGeometry.LocallyRingedSpace.LineCocycle

namespace AlgebraicGeometry.LocallyRingedSpace.LineCocycle

open TwistAux

section MulSection

variable {X Y : LocallyRingedSpace.{u}} (𝓛 : X.LineCocycle) (f : Y ⟶ X) {m : ℕ}
  (s : 𝓛.sections m) (G : X.Modules)

/-- The inverse image of multiplication by a section `s` of `𝓛^{⊗m}` is multiplication by the
inverse image of `s`, under the comparison morphism. -/
lemma pullback_map_mulSection_comp_pullbackTwistHom :
    (Modules.pullback f).map (𝓛.mulSection s G) ≫ 𝓛.pullbackTwistHom f G m =
      (𝓛.pullback f).mulSection (𝓛.pullbackSections f s) ((Modules.pullback f).obj G) := by
  apply ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  refine ((Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left _ _).trans ?_
  rw [pullbackTwistHom, Equiv.apply_symm_apply]
  refine ((Modules.pullbackPushforwardAdjunction f).homEquiv_unit _ _ _).symm ▸ ?_
  refine TwistAux.hom_ext fun V t ↦ Subtype.ext (funext fun i ↦ ?_)
  change Modules.unitSections f G (V ⊓ 𝓛.U i)
      (X.presheaf.map (homOfLE (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i)).op (s.1 i) •
        G.presheaf.map (homOfLE (inf_le_left : V ⊓ 𝓛.U i ≤ V)).op t) =
    Y.presheaf.map (homOfLE ((Opens.map f.base).monotone
        (inf_le_right : V ⊓ 𝓛.U i ≤ 𝓛.U i))).op (f.c.app (op (𝓛.U i)) (s.1 i)) •
      ((Modules.pullback f).obj G).presheaf.map (homOfLE ((Opens.map f.base).monotone
        (inf_le_left : V ⊓ 𝓛.U i ≤ V))).op (Modules.unitSections f G V t)
  rw [Modules.unitSections_smul, Modules.sectionsRingHom_map, Modules.unitSections_map]
  rfl

end MulSection

end AlgebraicGeometry.LocallyRingedSpace.LineCocycle

namespace AlgebraicGeometry.Scheme.LineBundle

variable {X : Scheme.{u}} (L : X.LineBundle) {m : ℕ} (s : L.sections m) (G : X.Modules)

/-- Multiplication by a section of `L^{⊗m}` is multiplication by the corresponding section of the
line cocycle of `L`. -/
lemma mulSection_comp_twistLineCocycleIso_hom :
    (L.mulSection G s : (G : X.toLocallyRingedSpace.Modules) ⟶ L.twist G m) ≫
        (L.twistLineCocycleIso G m).hom =
      L.toLineCocycle.mulSection (L.sectionsEquivLineCocycle m s) G :=
  rfl

end AlgebraicGeometry.Scheme.LineBundle

namespace AlgebraicGeometry.LocallyRingedSpace.LineCocycle

variable {X : Scheme.{u}} {Y : LocallyRingedSpace.{u}} (f : Y ⟶ X.toLocallyRingedSpace)
  (L : X.LineBundle)

/-- The inverse image of multiplication by a section `s` of `L^{⊗m}` is multiplication by the
inverse image of `s`: `f^*(G ⊗ L^{⊗m}) ≅ f^* G ⊗ (f^* L)^{⊗m}` identifies `f^*(s ·)` with
`f^*(s) ·`. -/
lemma pullback_map_mulSection_comp_twistPullbackIso {m : ℕ} (s : L.sections m) (G : X.Modules) :
    (Modules.pullback f).map (L.mulSection G s) ≫ (twistPullbackIso f L G m).hom =
      (ofLineBundle f L).mulSection (sectionsPullback f L s) ((Modules.pullback f).obj G) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ L.toLineCocycle.pullbackTwistHom f G m)
    ((Modules.pullback f).map_comp _ _).symm).trans ?_
  rw [L.mulSection_comp_twistLineCocycleIso_hom s G]
  exact L.toLineCocycle.pullback_map_mulSection_comp_pullbackTwistHom f _ G

end AlgebraicGeometry.LocallyRingedSpace.LineCocycle
