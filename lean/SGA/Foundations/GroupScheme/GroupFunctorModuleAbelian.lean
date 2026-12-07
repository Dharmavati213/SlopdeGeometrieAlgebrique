/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.CategoryTheory.Abelian.Transfer
import SGA.Foundations.GroupScheme.GroupFunctorModule

/-!
# `G`-`O`-modules are modules over the presheaf of group rings

* `groupRing O G`: the presheaf of group rings `U ↦ O(U)[G(U)]`.
* `GModule.toGroupRingModule`: a `G`-`O`-module is a module over `groupRing O G`; this functor is an
  equivalence of categories (SGA 3 I 3.2.1).
* `GModule` is an abelian category.

## References

* SGA 3, Exposé I, 3.2.1.
-/

universe t w v u

open CategoryTheory Opposite Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{w}) (G : Cᵒᵖ ⥤ GrpCat.{w})

lemma groupRing_comp_single {R R' : Type w} [Ring R] [Ring R'] {Γ Γ' : Type w} [Group Γ]
    [Group Γ'] (φ : R →+* R') (ψ : Γ →* Γ') (g : Γ) (r : R) :
    ((MonoidAlgebra.mapDomainRingHom R' ψ).comp (MonoidAlgebra.mapRingHom Γ φ))
      (MonoidAlgebra.single g r) = MonoidAlgebra.single (ψ g) (φ r) := by
  simp

/-- The presheaf of group rings `U ↦ O(U)[G(U)]`. -/
noncomputable abbrev groupRing : Cᵒᵖ ⥤ RingCat.{w} where
  obj U := RingCat.of (MonoidAlgebra (O.obj U) (G.obj U))
  map {U V} f := RingCat.ofHom
    ((MonoidAlgebra.mapDomainRingHom (O.obj V) (G.map f).hom).comp
      (MonoidAlgebra.mapRingHom (G.obj U) (O.map f).hom))
  map_id U := by
    refine RingCat.hom_ext (MonoidAlgebra.ringHom_ext (fun r ↦ ?_) fun m ↦ ?_) <;> simp
  map_comp f g := by
    refine RingCat.hom_ext (MonoidAlgebra.ringHom_ext (fun r ↦ ?_) fun m ↦ ?_) <;> simp

variable {O G}

lemma groupRing_map_single {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (r : O.obj U) :
    ((groupRing O G).map f).hom (MonoidAlgebra.single g r) =
      MonoidAlgebra.single ((G.map f).hom g) ((O.map f).hom r) :=
  groupRing_comp_single (O.map f).hom (G.map f).hom g r

variable (O G) in
/-- The inclusion of `O` in the presheaf of group rings `O[G]`. -/
noncomputable def toGroupRing : O ⟶ groupRing O G where
  app U := RingCat.ofHom MonoidAlgebra.singleOneRingHom
  naturality U V f := RingCat.hom_ext (RingHom.ext fun r ↦ by
    refine (Eq.symm ?_ : (MonoidAlgebra.single 1 ((O.map f).hom r) :
      MonoidAlgebra (O.obj V) (G.obj V)) = ((groupRing O G).map f).hom (MonoidAlgebra.single 1 r))
    rw [groupRing_map_single, map_one])

namespace GModule

section ToGroupRing

variable (M : GModule.{t} O G)

/-- The action of the group ring `O(U)[G(U)]` on `M(U)`. -/
noncomputable def groupRingHom (U : Cᵒᵖ) :
    MonoidAlgebra (O.obj U) (G.obj U) →+* AddMonoid.End (M.module.obj U) :=
  MonoidAlgebra.liftNCRingHom (Module.toAddMonoidEnd (O.obj U) (M.module.obj U))
    (DistribMulAction.toAddMonoidEnd (G.obj U) (M.module.obj U))
    fun r g ↦ AddMonoidHom.ext fun x ↦ (M.smul_smul_comm g r x).symm

lemma groupRingHom_single (U : Cᵒᵖ) (g : G.obj U) (r : O.obj U) (x : M.module.obj U) :
    M.groupRingHom U (MonoidAlgebra.single g r) x = r • g • x :=
  DFunLike.congr_fun (MonoidAlgebra.liftNCRingHom_single
    (Module.toAddMonoidEnd (O.obj U) (M.module.obj U))
    (DistribMulAction.toAddMonoidEnd (G.obj U) (M.module.obj U))
    (fun r g ↦ AddMonoidHom.ext fun x ↦ (M.smul_smul_comm g r x).symm) g r) x

lemma groupRingHom_add (U : Cᵒᵖ) (a b : MonoidAlgebra (O.obj U) (G.obj U))
    (x : M.module.obj U) :
    M.groupRingHom U (a + b) x = M.groupRingHom U a x + M.groupRingHom U b x :=
  DFunLike.congr_fun (map_add (M.groupRingHom U) a b) x

lemma groupRingHom_zero (U : Cᵒᵖ) (x : M.module.obj U) : M.groupRingHom U 0 x = 0 :=
  DFunLike.congr_fun (map_zero (M.groupRingHom U)) x

lemma restrict_groupRingHom {U V : Cᵒᵖ} (f : U ⟶ V) (a : MonoidAlgebra (O.obj U) (G.obj U))
    (x : M.module.obj U) : M.module.restrictₛₗ f (M.groupRingHom U a x) =
      M.groupRingHom V (((groupRing O G).map f).hom a) (M.module.restrictₛₗ f x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero ((groupRing O G).map f).hom, groupRingHom_zero, groupRingHom_zero, map_zero]
  | add a b ha hb =>
    rw [map_add ((groupRing O G).map f).hom, groupRingHom_add, groupRingHom_add, ← ha, ← hb,
      map_add]
  | single g r =>
    rw [groupRingHom_single, groupRing_map_single, groupRingHom_single, LinearMap.map_smulₛₗ,
      restrict_smul]

/-- The `O(U)[G(U)]`-module `M(U)`. -/
noncomputable def groupRingModule (U : Cᵒᵖ) :
    ModuleCat.{t} ((groupRing O G).obj U) :=
  letI := Module.compHom (M.module.obj U) (M.groupRingHom U)
  ModuleCat.of _ (M.module.obj U)

/-- A `G`-`O`-module as a module over the presheaf of group rings. -/
noncomputable def toGroupRingModuleObj : PresheafOfModules.{t} (groupRing O G) where
  obj U := M.groupRingModule U
  map {U V} f := ModuleCat.ofHom (X := M.groupRingModule U)
    (Y := (ModuleCat.restrictScalars ((groupRing O G).map f).hom).obj (M.groupRingModule V))
    { toFun := M.module.restrictₛₗ f
      map_add' := map_add (M.module.restrictₛₗ f)
      map_smul' a x := M.restrict_groupRingHom f a x }
  map_id U := by
    ext x
    exact congr(($(M.module.map_id U)).hom x)
  map_comp f g := by
    ext x
    exact M.module.map_comp_apply f g x

lemma smul_toGroupRingModuleObj {U : Cᵒᵖ} (a : MonoidAlgebra (O.obj U) (G.obj U))
    (x : M.module.obj U) :
    (a • (show M.groupRingModule U from x) : M.groupRingModule U) =
      (show M.groupRingModule U from M.groupRingHom U a x) := rfl

end ToGroupRing

variable {M N : GModule.{t} O G}

lemma app_groupRingHom (f : M ⟶ N) {U : Cᵒᵖ} (a : MonoidAlgebra (O.obj U) (G.obj U))
    (x : M.module.obj U) :
    (f.hom.app U).hom (M.groupRingHom U a x) = N.groupRingHom U a ((f.hom.app U).hom x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [groupRingHom_zero, groupRingHom_zero, map_zero]
  | add a b ha hb => rw [groupRingHom_add, groupRingHom_add, ← ha, ← hb, map_add]
  | single g r => rw [groupRingHom_single, groupRingHom_single, map_smul, app_smul]

variable (O G) in
/-- A `G`-`O`-module is a module over the presheaf of group rings (SGA 3 I 3.2.1). -/
noncomputable def toGroupRingModule :
    GModule.{t} O G ⥤ PresheafOfModules.{t} (groupRing O G) where
  obj M := M.toGroupRingModuleObj
  map {M N} f :=
    { app U := ModuleCat.ofHom (X := M.groupRingModule U) (Y := N.groupRingModule U)
        { toFun := (f.hom.app U).hom
          map_add' := map_add (f.hom.app U).hom
          map_smul' a x := app_groupRingHom f a x }
      naturality g := by
        ext x
        exact PresheafOfModules.naturality_apply f.hom g x }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (toGroupRingModule.{t} O G).Faithful where
  map_injective {M N f g} h := by
    refine hom_ext ?_
    ext U x
    exact congr(($(h).app U).hom x)

instance : (toGroupRingModule.{t} O G).Additive where

instance : (toGroupRingModule.{t} O G).Full where
  map_surjective {M N} φ := by
    let u (U : Cᵒᵖ) : M.module.obj U →+ N.module.obj U := (φ.app U).hom.toAddMonoidHom
    have hu (U : Cᵒᵖ) (a : MonoidAlgebra (O.obj U) (G.obj U)) (x : M.module.obj U) :
        u U (M.groupRingHom U a x) = N.groupRingHom U a (u U x) :=
      (φ.app U).hom.map_smul a x
    have hsmul (U : Cᵒᵖ) (r : O.obj U) (x : M.module.obj U) : u U (r • x) = r • u U x := by
      have h := hu U (MonoidAlgebra.single 1 r) x
      rwa [groupRingHom_single, groupRingHom_single, one_smul, one_smul] at h
    have hact (U : Cᵒᵖ) (g : G.obj U) (x : M.module.obj U) : u U (g • x) = g • u U x := by
      have h := hu U (MonoidAlgebra.single g 1) x
      rwa [groupRingHom_single, groupRingHom_single, one_smul, one_smul] at h
    refine ⟨⟨{ app U := ModuleCat.ofHom (X := M.module.obj U) (Y := N.module.obj U)
                { u U with map_smul' := hsmul U }
               naturality g := ?_ }, hact⟩, rfl⟩
    ext x
    exact PresheafOfModules.naturality_apply φ g x

section EssSurj

variable (Q : PresheafOfModules.{t} (groupRing O G))

lemma single_smul_smul {U : Cᵒᵖ} (a b : MonoidAlgebra (O.obj U) (G.obj U)) (x : Q.obj U) :
    a • b • x = (a * b) • x := (mul_smul (α := MonoidAlgebra (O.obj U) (G.obj U)) a b x).symm

/-- The `G`-`O`-module defined by a module over the presheaf of group rings. -/
noncomputable def ofGroupRingModule : GModule.{t} O G where
  module := (PresheafOfModules.restrictScalars (toGroupRing O G)).obj Q
  act U :=
    { toFun g :=
        { toFun x := (show Q.obj U from
            (MonoidAlgebra.single g 1 : MonoidAlgebra (O.obj U) (G.obj U)) •
              (show Q.obj U from x))
          map_add' x y := smul_add (M := MonoidAlgebra (O.obj U) (G.obj U)) (A := Q.obj U) _ x y
          map_smul' r x := by
            change (MonoidAlgebra.single g 1 : MonoidAlgebra (O.obj U) (G.obj U)) •
                (MonoidAlgebra.single 1 r : MonoidAlgebra (O.obj U) (G.obj U)) •
                  (show Q.obj U from x) =
              (MonoidAlgebra.single 1 r : MonoidAlgebra (O.obj U) (G.obj U)) •
                (MonoidAlgebra.single g 1 : MonoidAlgebra (O.obj U) (G.obj U)) •
                  (show Q.obj U from x)
            rw [single_smul_smul, single_smul_smul, MonoidAlgebra.single_mul_single,
              MonoidAlgebra.single_mul_single]
            simp }
      map_one' := LinearMap.ext fun x ↦
        one_smul (M := MonoidAlgebra (O.obj U) (G.obj U)) (show Q.obj U from x)
      map_mul' g h := LinearMap.ext fun x ↦ by
        change (MonoidAlgebra.single (g * h) 1 : MonoidAlgebra (O.obj U) (G.obj U)) •
            (show Q.obj U from x) =
          (MonoidAlgebra.single g 1 : MonoidAlgebra (O.obj U) (G.obj U)) •
            (MonoidAlgebra.single h 1 : MonoidAlgebra (O.obj U) (G.obj U)) •
              (show Q.obj U from x)
        rw [single_smul_smul, MonoidAlgebra.single_mul_single, mul_one] }
  restrict_act {U V} f g x := by
    refine (Q.map_smul f (MonoidAlgebra.single g 1 : MonoidAlgebra (O.obj U) (G.obj U)) x).trans ?_
    refine congrArg (· • (show Q.obj V from Q.map f x)) ?_
    refine (groupRing_map_single f g 1).trans ?_
    rw [map_one]

lemma ofGroupRingModule_groupRingHom {U : Cᵒᵖ} (a : MonoidAlgebra (O.obj U) (G.obj U))
    (x : Q.obj U) :
    (show Q.obj U from (ofGroupRingModule Q).groupRingHom U a x) = a • x := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    exact ((ofGroupRingModule Q).groupRingHom_zero U x).trans
      (zero_smul (MonoidAlgebra (O.obj U) (G.obj U)) (show Q.obj U from x)).symm
  | add a b ha hb =>
    refine ((ofGroupRingModule Q).groupRingHom_add U a b x).trans ?_
    exact (congrArg₂ (fun y z : Q.obj U ↦ y + z) ha hb).trans (add_smul a b x).symm
  | single g r =>
    refine ((ofGroupRingModule Q).groupRingHom_single U g r x).trans ?_
    change (MonoidAlgebra.single 1 r : MonoidAlgebra (O.obj U) (G.obj U)) •
          (MonoidAlgebra.single g 1 : MonoidAlgebra (O.obj U) (G.obj U)) • x = _
    rw [single_smul_smul, MonoidAlgebra.single_mul_single]
    simp

/-- A module over the presheaf of group rings comes from a `G`-`O`-module. -/
noncomputable def toGroupRingModuleOfIso :
    (toGroupRingModule O G).obj (ofGroupRingModule Q) ≅ Q where
  hom :=
    { app U := ModuleCat.ofHom (X := (ofGroupRingModule Q).groupRingModule U) (Y := Q.obj U)
        { toFun x := x
          map_add' _ _ := rfl
          map_smul' a x := ofGroupRingModule_groupRingHom Q a x }
      naturality _ := rfl }
  inv :=
    { app U := ModuleCat.ofHom (X := Q.obj U) (Y := (ofGroupRingModule Q).groupRingModule U)
        { toFun x := x
          map_add' _ _ := rfl
          map_smul' a x := (ofGroupRingModule_groupRingHom Q a x).symm }
      naturality _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

end EssSurj

instance : (toGroupRingModule.{t} O G).EssSurj where
  mem_essImage Q := ⟨ofGroupRingModule Q, ⟨toGroupRingModuleOfIso Q⟩⟩

instance : (toGroupRingModule.{t} O G).IsEquivalence where

/-- The category of `G`-`O`-modules is equivalent to the category of modules over the presheaf of
group rings `O[G]` (SGA 3 I 3.2.1). -/
noncomputable def equivGroupRingModule :
    GModule.{t} O G ≌ PresheafOfModules.{t} (groupRing O G) :=
  (toGroupRingModule O G).asEquivalence

instance : HasFiniteProducts (GModule.{t} O G) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (toGroupRingModule O G)⟩

/-- The category of `G`-`O`-modules is abelian (SGA 3 I 3.2.1). -/
noncomputable instance : Abelian (GModule.{t} O G) := abelianOfEquivalence (toGroupRingModule O G)

/-- The sections over `U`, as a functor to abelian groups. -/
noncomputable def sectionsFunctor (U : Cᵒᵖ) : GModule.{t} O G ⥤ Ab.{t} :=
  forget O G ⋙ PresheafOfModules.toPresheaf O ⋙ (evaluation _ _).obj U

/-- The sections over `U` only depend on the underlying module over the group rings. -/
noncomputable def sectionsFunctorIso (U : Cᵒᵖ) : sectionsFunctor.{t} (O := O) (G := G) U ≅
    toGroupRingModule O G ⋙ PresheafOfModules.toPresheaf _ ⋙ (evaluation _ _).obj U :=
  Iso.refl _

end GModule

end CategoryTheory
