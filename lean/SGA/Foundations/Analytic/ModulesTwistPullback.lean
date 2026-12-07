/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesTwistSection
import SGA.Foundations.Analytic.ModulesGenerator
import SGA.Foundations.Cohomology.Twist

/-!
# Inverse images of line cocycles

For a morphism `f : Y ⟶ X` of locally ringed spaces and a line cocycle `𝓛` on `X`
(`SGA.Foundations.Analytic.ModulesTwist`), the inverse image `𝓛.pullback f` is the line cocycle on
`Y` with trivializing opens `f⁻¹(Uᵢ)` and transition units `f^♯(gᵢⱼ)` (EGA 0_I 5.4). Sections pull
back (`pullbackSections`), and the germ of the pullback of a section `s` at `y` is a unit iff
the germ of `s` at `f y` is (`isUnit_germ_pullbackSections_iff`; `f` is local on stalks).

A line bundle `L` on a scheme `X` (`Scheme.LineBundle`, `SGA.Foundations.Ample`) is a line cocycle
on the underlying locally ringed space (`Scheme.LineBundle.toLineCocycle`), with the same sections
and the same twists (`Scheme.LineBundle.twistLineCocycleIso`).
For `f : Y ⟶ X` from a locally ringed space (e.g. the analytification morphism `X^an ⟶ X`),
`LineCocycle.ofLineBundle f L` is its inverse image, and the section `s` of `L^{⊗m}` pulls back to
a section whose germ at `y` is a unit iff `f y` lies in the non-vanishing locus `X_s`
(`isUnit_germ_sectionsPullback_iff_mem_nonvanishingLocus`).

Finally we construct the morphism `𝓛.twist G n ⟶ f_*((𝓛.pullback f).twist (f^* G) n)` sending a
family `(sᵢ)` to the family of images of `sᵢ` under the unit `G → f_* f^* G`
(`toPushforwardTwist`), whose adjoint is the comparison `f^*(G ⊗ 𝓛^{⊗n}) → f^* G ⊗ (f^*𝓛)^{⊗n}`
(EGA 0_I 5.4), shown to be an isomorphism in `SGA.Foundations.Analytic.ModulesTwistPullbackIso`.
-/

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace.LineCocycle

open TwistAux

variable {X Y : LocallyRingedSpace.{u}} (𝓛 : X.LineCocycle) (f : Y ⟶ X)

/-- The inverse image of a line cocycle under a morphism of locally ringed spaces: the opens
`f⁻¹(Uᵢ)` and the transition units `f^♯(gᵢⱼ)`. -/
noncomputable def pullback : Y.LineCocycle where
  ι := 𝓛.ι
  U i := (Opens.map f.base).obj (𝓛.U i)
  iSup_eq_top := by
    refine (Opens.map_iSup f.base 𝓛.U).symm.trans ?_
    rw [𝓛.iSup_eq_top]
    rfl
  g i j := Units.map (f.c.app (op (𝓛.U i ⊓ 𝓛.U j))).hom.toMonoidHom (𝓛.g i j)
  cocycle i j k := by
    have h := congrArg (f.c.app (op (𝓛.U i ⊓ 𝓛.U j ⊓ 𝓛.U k))).hom (𝓛.cocycle i j k)
    simp only [map_mul] at h
    erw [Modules.sectionsRingHom_map, Modules.sectionsRingHom_map,
      Modules.sectionsRingHom_map] at h
    exact h

@[simp]
lemma pullback_U (i : 𝓛.ι) : (𝓛.pullback f).U i = (Opens.map f.base).obj (𝓛.U i) :=
  rfl

lemma pullback_g (i j : 𝓛.ι) :
    ((𝓛.pullback f).g i j : Y.presheaf.obj (op ((𝓛.pullback f).U i ⊓ (𝓛.pullback f).U j))) =
      f.c.app (op (𝓛.U i ⊓ 𝓛.U j)) (𝓛.g i j) :=
  rfl

/-- The transition functions of the inverse image are the images of the transition functions. -/
lemma trans_pullback (n : ℤ) (i j : 𝓛.ι) :
    (𝓛.pullback f).trans n i j = f.c.app (op (𝓛.U i ⊓ 𝓛.U j)) (𝓛.trans n i j) := by
  have h : (𝓛.pullback f).g i j ^ n =
      Units.map (f.c.app (op (𝓛.U i ⊓ 𝓛.U j))).hom.toMonoidHom (𝓛.g i j ^ n) := by
    rw [map_zpow]
    rfl
  exact congrArg Units.val h

variable {m : ℕ}

/-- The inverse image of a section of `𝓛^{⊗m}`: the family `f^♯(sᵢ)`. -/
noncomputable def pullbackSections (s : 𝓛.sections m) : (𝓛.pullback f).sections m :=
  ⟨fun i ↦ f.c.app (op (𝓛.U i)) (s.1 i), fun i j ↦ by
    have h := congrArg (f.c.app (op (𝓛.U i ⊓ 𝓛.U j))).hom (s.2 i j)
    simp only [map_mul, map_pow] at h
    erw [Modules.sectionsRingHom_map, Modules.sectionsRingHom_map] at h
    exact h⟩

lemma pullbackSections_apply (s : 𝓛.sections m) (i : 𝓛.ι) :
    (𝓛.pullbackSections f s).1 i = f.c.app (op (𝓛.U i)) (s.1 i) :=
  rfl

/-- The germ of the inverse image of a section `s` at `y` is the image of the germ of `s` at
`f y` under the (local) homomorphism of stalks. -/
lemma germ_pullbackSections (s : 𝓛.sections m) (k : 𝓛.ι) (y : Y)
    (hy : y ∈ (𝓛.pullback f).U k) :
    Y.presheaf.germ ((𝓛.pullback f).U k) y hy ((𝓛.pullbackSections f s).1 k) =
      f.stalkMap y (X.presheaf.germ (𝓛.U k) (f.base y) hy (s.1 k)) :=
  (LocallyRingedSpace.stalkMap_germ_apply f (𝓛.U k) y hy (s.1 k)).symm

/-- The germ of the inverse image of a section `s` at `y` is a unit iff the germ of `s` at `f y`
is a unit. -/
lemma isUnit_germ_pullbackSections_iff (s : 𝓛.sections m) (k : 𝓛.ι) (y : Y)
    (hy : y ∈ (𝓛.pullback f).U k) :
    IsUnit (Y.presheaf.germ ((𝓛.pullback f).U k) y hy ((𝓛.pullbackSections f s).1 k)) ↔
      IsUnit (X.presheaf.germ (𝓛.U k) (f.base y) hy (s.1 k)) := by
  rw [germ_pullbackSections]
  exact isUnit_map_iff (f.stalkMap y).hom _

/-- At a point of `Uᵢ ∩ Uⱼ`, the germ of `sᵢ` is a unit iff the germ of `sⱼ` is: they differ by
the unit `gᵢⱼᵐ`. -/
lemma isUnit_germ_iff_of_mem (s : 𝓛.sections m) {x : X} {i j : 𝓛.ι} (hi : x ∈ 𝓛.U i)
    (hj : x ∈ 𝓛.U j) :
    IsUnit (X.presheaf.germ (𝓛.U i) x hi (s.1 i)) ↔
      IsUnit (X.presheaf.germ (𝓛.U j) x hj (s.1 j)) := by
  have h := congrArg (X.presheaf.germ (𝓛.U i ⊓ 𝓛.U j) x ⟨hi, hj⟩) (s.2 i j)
  rw [map_mul, map_pow, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at h
  rw [h, IsUnit.mul_iff]
  have hu : IsUnit (X.presheaf.germ (𝓛.U i ⊓ 𝓛.U j) x ⟨hi, hj⟩ (𝓛.g i j : _)) :=
    (𝓛.g i j).isUnit.map _
  simp [hu.pow m]

end AlgebraicGeometry.LocallyRingedSpace.LineCocycle

namespace AlgebraicGeometry.Scheme.LineBundle

variable {X : Scheme.{u}} (L : X.LineBundle)

/-- A line bundle on a scheme, as a line cocycle on its underlying locally ringed space. -/
noncomputable def toLineCocycle : X.toLocallyRingedSpace.LineCocycle where
  ι := L.ι
  U := L.U
  iSup_eq_top := L.iSup_eq_top
  g := L.g
  cocycle := L.cocycle

/-- The sections of the powers of a line bundle are those of its line cocycle. -/
def sectionsEquivLineCocycle (m : ℕ) : L.sections m ≃ L.toLineCocycle.sections m :=
  Equiv.refl _

/-- Sections of the twist of `G` by a line bundle `L` are sections of the twist by its line
cocycle. -/
noncomputable def twistLineCocycleLinearEquiv (G : X.Modules) (n : ℤ) (V : X.Opensᵒᵖ) :
    (L.twist G n).val.obj V ≃ₗ[X.ringCatSheaf.obj.obj V]
      (L.toLineCocycle.twist G n).val.obj V where
  toFun s := ⟨(s : L.twistAddSubgroup G n V.unop).1, (s : L.twistAddSubgroup G n V.unop).2⟩
  invFun s := ⟨(s : L.toLineCocycle.twistAddSubgroup n G V.unop).1,
    (s : L.toLineCocycle.twistAddSubgroup n G V.unop).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The twist `G ⊗ L^{⊗n}` of `Scheme.LineBundle.twist` is the twist of `G` by the line cocycle
of `L` (the two constructions have the same sections). -/
noncomputable def twistLineCocycleIso (G : X.Modules) (n : ℤ) :
    (L.twist G n : X.toLocallyRingedSpace.Modules) ≅ L.toLineCocycle.twist G n :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    _root_.PresheafOfModules.isoMk
      (fun V ↦ (L.twistLineCocycleLinearEquiv G n V).toModuleIso)
      (fun _ _ _ ↦ rfl)

lemma twistLineCocycleIso_hom_app (G : X.Modules) (n : ℤ) (V : X.Opens)
    (s : L.twistAddSubgroup G n V) (i : L.ι) :
    ((L.twistLineCocycleIso G n).hom.val.app (op V) s :
      L.toLineCocycle.twistAddSubgroup n G V).1 i = s.1 i :=
  rfl

end AlgebraicGeometry.Scheme.LineBundle

namespace AlgebraicGeometry.LocallyRingedSpace.LineCocycle

variable {X : Scheme.{u}} {Y : LocallyRingedSpace.{u}} (f : Y ⟶ X.toLocallyRingedSpace)
  (L : X.LineBundle)

/-- The inverse image of a line bundle on a scheme `X` under a morphism of locally ringed spaces
`f : Y ⟶ X`: the line cocycle on `Y` with opens `f⁻¹(Uᵢ)` and transition units `f^♯(gᵢⱼ)`. -/
noncomputable def ofLineBundle : Y.LineCocycle :=
  L.toLineCocycle.pullback f

lemma ofLineBundle_U (i : L.ι) :
    (ofLineBundle f L).U i = (Opens.map f.base).obj (L.U i) :=
  rfl

/-- The inverse image of a section of `L^{⊗m}` under `f`. -/
noncomputable def sectionsPullback {m : ℕ} (s : L.sections m) : (ofLineBundle f L).sections m :=
  L.toLineCocycle.pullbackSections f (L.sectionsEquivLineCocycle m s)

lemma sectionsPullback_apply {m : ℕ} (s : L.sections m) (i : L.ι) :
    (sectionsPullback f L s).1 i = f.c.app (op (L.U i)) (s.1 i) :=
  rfl

/-- The germ of the inverse image of a section `s` of `L^{⊗m}` at `y ∈ f⁻¹(Uₖ)` is a unit iff
`sₖ` does not vanish at `f y`. -/
lemma isUnit_germ_sectionsPullback_iff {m : ℕ} (s : L.sections m) (k : L.ι) (y : Y)
    (hy : y ∈ (ofLineBundle f L).U k) :
    IsUnit (Y.presheaf.germ ((ofLineBundle f L).U k) y hy ((sectionsPullback f L s).1 k)) ↔
      f.base y ∈ X.basicOpen (s.1 k) := by
  rw [Scheme.mem_basicOpen _ _ _ hy]
  exact L.toLineCocycle.isUnit_germ_pullbackSections_iff f _ k y hy

/-- The germ of the inverse image of a section `s` of `L^{⊗m}` at `y ∈ f⁻¹(Uₖ)` is a unit iff
`f y` lies in the non-vanishing locus `X_s`. -/
lemma isUnit_germ_sectionsPullback_iff_mem_nonvanishingLocus {m : ℕ} (s : L.sections m)
    (k : L.ι) (y : Y) (hy : y ∈ (ofLineBundle f L).U k) :
    IsUnit (Y.presheaf.germ ((ofLineBundle f L).U k) y hy ((sectionsPullback f L s).1 k)) ↔
      f.base y ∈ L.nonvanishingLocus s := by
  rw [isUnit_germ_sectionsPullback_iff]
  refine ⟨fun h ↦ (L.mem_nonvanishingLocus s).mpr ⟨k, h⟩, fun h ↦ ?_⟩
  obtain ⟨j, hj⟩ := (L.mem_nonvanishingLocus s).mp h
  have hxj : f.base y ∈ L.U j := X.basicOpen_le _ hj
  rw [Scheme.mem_basicOpen _ _ _ hxj] at hj
  rw [Scheme.mem_basicOpen _ _ _ hy]
  exact (L.toLineCocycle.isUnit_germ_iff_of_mem (L.sectionsEquivLineCocycle m s) hy hxj).mpr hj

end AlgebraicGeometry.LocallyRingedSpace.LineCocycle

namespace AlgebraicGeometry.LocallyRingedSpace.LineCocycle

open TwistAux

section Comparison

variable {X Y : LocallyRingedSpace.{u}} (𝓛 : X.LineCocycle) (f : Y ⟶ X) (G : X.Modules) (n : ℤ)

/-- The unit `G → f_* f^* G` sends sections of `G ⊗ 𝓛^{⊗n}` over `V` to sections of
`f^* G ⊗ (f^* 𝓛)^{⊗n}` over `f⁻¹ V`. -/
lemma isTwistSection_unitSections (V : Opens X.carrier) (s : 𝓛.twistAddSubgroup n G V) :
    (𝓛.pullback f).IsTwistSection n ((Modules.pullback f).obj G) ((Opens.map f.base).obj V)
      (fun i ↦ Modules.unitSections f G (V ⊓ 𝓛.U i) (s.1 i)) := by
  intro i j
  have h := congrArg (Modules.unitSections f G (V ⊓ (𝓛.U i ⊓ 𝓛.U j))) (s.2 i j)
  rw [Modules.unitSections_smul] at h
  erw [Modules.unitSections_map, Modules.unitSections_map, Modules.sectionsRingHom_map] at h
  rw [trans_pullback]
  exact h

/-- The unit `G → f_* f^* G` on sections of the twists. -/
noncomputable def toPushforwardTwistAddHom (V : Opens X.carrier) :
    𝓛.twistAddSubgroup n G V →+
      (𝓛.pullback f).twistAddSubgroup n ((Modules.pullback f).obj G)
        ((Opens.map f.base).obj V) where
  toFun s := ⟨fun i ↦ Modules.unitSections f G (V ⊓ 𝓛.U i) (s.1 i),
    𝓛.isTwistSection_unitSections f G n V s⟩
  map_zero' := by ext i; exact map_zero _
  map_add' s t := by ext i; exact map_add _ _ _

lemma toPushforwardTwistAddHom_apply (V : Opens X.carrier) (s : 𝓛.twistAddSubgroup n G V)
    (i : 𝓛.ι) :
    (𝓛.toPushforwardTwistAddHom f G n V s).1 i = Modules.unitSections f G (V ⊓ 𝓛.U i) (s.1 i) :=
  rfl

lemma toPushforwardTwistAddHom_smul (V : Opens X.carrier) (r : X.presheaf.obj (op V))
    (s : 𝓛.twistAddSubgroup n G V) :
    𝓛.toPushforwardTwistAddHom f G n V (r • s) =
      Modules.sectionsRingHom f V r • 𝓛.toPushforwardTwistAddHom f G n V s := by
  ext i
  change Modules.unitSections f G (V ⊓ 𝓛.U i) (X.presheaf.map _ r • s.1 i) =
    Y.presheaf.map (homOfLE ((Opens.map f.base).monotone (inf_le_left : V ⊓ 𝓛.U i ≤ V))).op
        (Modules.sectionsRingHom f V r) •
      Modules.unitSections f G (V ⊓ 𝓛.U i) (s.1 i)
  rw [Modules.unitSections_smul, Modules.sectionsRingHom_map]

lemma toPushforwardTwistAddHom_res {V V' : Opens X.carrier} (h : V' ≤ V)
    (s : 𝓛.twistAddSubgroup n G V) :
    𝓛.toPushforwardTwistAddHom f G n V' (𝓛.twistResHom n G h s) =
      (𝓛.pullback f).twistResHom n _ ((Opens.map f.base).monotone h)
        (𝓛.toPushforwardTwistAddHom f G n V s) := by
  ext i
  exact Modules.unitSections_map f G _ (s.1 i)

/-- The morphism `G ⊗ 𝓛^{⊗n} ⟶ f_*(f^* G ⊗ (f^* 𝓛)^{⊗n})` given on sections by the unit
`G → f_* f^* G`. -/
noncomputable def toPushforwardTwist :
    𝓛.twist G n ⟶
      (Modules.pushforward f).obj ((𝓛.pullback f).twist ((Modules.pullback f).obj G) n) :=
  ⟨_root_.PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (𝓛.toPushforwardTwistAddHom f G n V.unop)
      naturality V V' g := by
        ext s
        exact 𝓛.toPushforwardTwistAddHom_res f G n g.unop.le s }
    fun V r s ↦ 𝓛.toPushforwardTwistAddHom_smul f G n V.unop r s⟩

lemma toPushforwardTwist_app (V : Opens X.carrier) (s : 𝓛.twistAddSubgroup n G V) :
    (𝓛.toPushforwardTwist f G n).val.app (op V) s = 𝓛.toPushforwardTwistAddHom f G n V s :=
  rfl

/-- The comparison morphism `f^*(G ⊗ 𝓛^{⊗n}) ⟶ f^* G ⊗ (f^* 𝓛)^{⊗n}`, adjoint to
`toPushforwardTwist`. -/
noncomputable def pullbackTwistHom :
    (Modules.pullback f).obj (𝓛.twist G n) ⟶
      (𝓛.pullback f).twist ((Modules.pullback f).obj G) n :=
  ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (𝓛.toPushforwardTwist f G n)

/-- On the image of a section `t` of `G ⊗ 𝓛^{⊗n}` under the unit, the comparison morphism is
`toPushforwardTwist`. -/
lemma pullbackTwistHom_unitSections (V : Opens X.carrier)
    (t : (𝓛.twist G n).presheaf.obj (op V)) :
    (𝓛.pullbackTwistHom f G n).val.app (op ((Opens.map f.base).obj V))
        (Modules.unitSections f (𝓛.twist G n) V t) =
      (𝓛.toPushforwardTwist f G n).val.app (op V) t := by
  have h : (Modules.pullbackPushforwardAdjunction f).unit.app (𝓛.twist G n) ≫
      (Modules.pushforward f).map (𝓛.pullbackTwistHom f G n) = 𝓛.toPushforwardTwist f G n :=
    ((Modules.pullbackPushforwardAdjunction f).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  exact congrArg (fun φ ↦ φ.val.app (op V) t) h

end Comparison

end AlgebraicGeometry.LocallyRingedSpace.LineCocycle
