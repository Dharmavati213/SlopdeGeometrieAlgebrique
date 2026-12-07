/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctorModule

/-!
# Commutative group functors with an action of a group functor

SGA 3 defines the cohomology `Hⁿ(G, F)` for a commutative group functor `F` on which a group functor `G` acts. Such an `F` is a
`G`-`O`-module for the constant ring functor `O = ℤ`.

* `intFunctor C`: the constant ring functor `ℤ`.
* `GModuleData`: the groups `F(U)`, their restriction maps, and the actions.
* `GModuleData.toGModule`: the `G`-`ℤ`-module.

## References

* SGA 3, Exposé I, 5.1.
-/

universe w v u

open CategoryTheory Opposite

namespace CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- The constant ring functor `ℤ`. -/
abbrev intFunctor : Cᵒᵖ ⥤ RingCat.{w} := (Functor.const _).obj (RingCat.of (ULift.{w} ℤ))

variable {C}

/-- A commutative group functor with an action of a group functor `G`, written out. -/
structure GModuleData (G : Cᵒᵖ ⥤ GrpCat.{w}) where
  /-- The groups of sections. -/
  obj (U : Cᵒᵖ) : Type w
  [addCommGroup (U : Cᵒᵖ) : AddCommGroup (obj U)]
  /-- The restriction maps. -/
  res {U V : Cᵒᵖ} (f : U ⟶ V) : obj U →+ obj V
  res_id (U : Cᵒᵖ) (x : obj U) : res (𝟙 U) x = x
  res_comp {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (x : obj U) : res (f ≫ g) x = res g (res f x)
  /-- The action. -/
  act (U : Cᵒᵖ) (g : G.obj U) : obj U →+ obj U
  act_one (U : Cᵒᵖ) (x : obj U) : act U 1 x = x
  act_mul (U : Cᵒᵖ) (g h : G.obj U) (x : obj U) : act U (g * h) x = act U g (act U h x)
  res_act {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (x : obj U) : res f (act U g x) = act V ((G.map f).hom g) (res f x)

namespace GModuleData

attribute [instance] GModuleData.addCommGroup

variable {G : Cᵒᵖ ⥤ GrpCat.{w}} (P : GModuleData G)

/-- The underlying presheaf of modules over `ℤ`. -/
noncomputable def toPresheafOfModules : PresheafOfModules.{w} (intFunctor.{w} C) where
  obj U := ModuleCat.of (ULift.{w} ℤ) (P.obj U)
  map {U V} f := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (RingHom.id (ULift.{w} ℤ))).obj
      (ModuleCat.of (ULift.{w} ℤ) (P.obj V)))
    { P.res f with map_smul' n x := map_zsmul (P.res f) n.down x }
  map_id U := by
    ext x
    exact P.res_id U x
  map_comp f g := by
    ext x
    exact P.res_comp f g x

/-- A commutative group functor with an action of `G`, as a `G`-`ℤ`-module. -/
noncomputable def toGModule : GModule.{w} (intFunctor.{w} C) G where
  module := P.toPresheafOfModules
  act U :=
    { toFun g := ({ P.act U g with map_smul' n x := map_zsmul (P.act U g) n.down x } :
        P.obj U →ₗ[ULift.{w} ℤ] P.obj U)
      map_one' := LinearMap.ext (P.act_one U)
      map_mul' g h := LinearMap.ext (P.act_mul U g h) }
  restrict_act f g x := P.res_act f g x

lemma toGModule_smul {U : Cᵒᵖ} (g : G.obj U) (x : P.obj U) :
    (show P.obj U from g • (show P.toGModule.module.obj U from x)) = P.act U g x := rfl

lemma toGModule_res {U V : Cᵒᵖ} (f : U ⟶ V) (x : P.obj U) :
    (show P.obj V from P.toGModule.module.restrictₛₗ f (show P.toGModule.module.obj U from x)) = P.res f x := rfl

/-- A morphism of `G`-`ℤ`-modules, written out. -/
noncomputable def homMk {P Q : GModuleData G} (f : ∀ U : Cᵒᵖ, P.obj U →+ Q.obj U)
    (hres : ∀ ⦃U V : Cᵒᵖ⦄ (φ : U ⟶ V) (x : P.obj U), f V (P.res φ x) = Q.res φ (f U x))
    (hact : ∀ (U : Cᵒᵖ) (g : G.obj U) (x : P.obj U), f U (P.act U g x) = Q.act U g (f U x)) : P.toGModule ⟶ Q.toGModule where
  hom :=
    { app U := ModuleCat.ofHom (X := P.obj U) (Y := Q.obj U) { f U with map_smul' n x := map_zsmul (f U) n.down x }
      naturality {U V} φ := by
        ext x
        exact hres φ x }
  app_smul U g x := hact U g x

/-- Two morphisms written out are equal if they are equal on sections. -/
lemma homMk_ext {P Q : GModuleData G} {α β : P.toGModule ⟶ Q.toGModule}
    (h : ∀ (U : Cᵒᵖ) (x : P.toGModule.module.obj U), (α.hom.app U).hom x = (β.hom.app U).hom x) : α = β :=
  GModule.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext (LinearMap.ext (h U)))

end GModuleData

end CategoryTheory
