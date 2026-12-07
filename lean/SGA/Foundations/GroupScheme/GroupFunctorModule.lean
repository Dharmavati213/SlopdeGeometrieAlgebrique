/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Modules over a ring functor with an action of a group functor

Let `O` be a presheaf of rings and `G` a presheaf of groups on a category `C`. An `O`-module is a
presheaf of modules over `O`. A `G`-`O`-module (SGA 3 I 3.2) is an `O`-module `F` with actions of
the groups `G(U)` on `F(U)`, by `O(U)`-linear maps, compatible with restriction.

* `GModule O G`: the category of `G`-`O`-modules. Its morphisms are the equivariant morphisms of
  `O`-modules.
* `GModule.forget`: the underlying `O`-module.

The comparison with modules over the presheaf of group rings `O[G]` (SGA 3 I 3.2.1), and the fact
that `GModule O G` is abelian, are in `SGA.Foundations.GroupScheme.GroupFunctorModuleAbelian`.

## References

* SGA 3, Exposé I, §3.
-/

universe t w v u

open CategoryTheory Opposite Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{w}) (G : Cᵒᵖ ⥤ GrpCat.{w})

/-- A `G`-`O`-module, for a presheaf of rings `O` and a presheaf of groups `G` (SGA 3 I 3.2): an
`O`-module `F` with an action of `G(U)` on `F(U)` by `O(U)`-linear maps for every `U`, compatible
with the restriction maps. -/
structure GModule where
  /-- The underlying `O`-module. -/
  module : PresheafOfModules.{t} O
  /-- The action of `G(U)` on the sections over `U`. -/
  act (U : Cᵒᵖ) : G.obj U →* Module.End (O.obj U) (module.obj U)
  restrict_act {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (x : module.obj U) :
    module.restrictₛₗ f (act U g x) = act V ((G.map f).hom g) (module.restrictₛₗ f x)

namespace GModule

variable {O G}

variable (M N P : GModule.{t} O G)

/-- The group `G(U)` acts on `M(U)`. -/
instance (U : Cᵒᵖ) : DistribMulAction (G.obj U) (M.module.obj U) where
  smul g x := M.act U g x
  one_smul x := congr($(map_one (M.act U)) x)
  mul_smul g h x := congr($(map_mul (M.act U) g h) x)
  smul_zero g := map_zero (M.act U g)
  smul_add g := map_add (M.act U g)

lemma smul_def {U : Cᵒᵖ} (g : G.obj U) (x : M.module.obj U) : g • x = M.act U g x := rfl

lemma restrict_smul {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (x : M.module.obj U) :
    M.module.restrictₛₗ f (g • x) = (G.map f).hom g • M.module.restrictₛₗ f x :=
  M.restrict_act f g x

lemma smul_smul_comm {U : Cᵒᵖ} (g : G.obj U) (r : O.obj U) (x : M.module.obj U) :
    g • r • x = r • g • x := (M.act U g).map_smul r x

/-- A morphism of `G`-`O`-modules: an equivariant morphism of `O`-modules. -/
@[ext]
structure Hom where
  /-- The underlying morphism of `O`-modules. -/
  hom : M.module ⟶ N.module
  app_smul (U : Cᵒᵖ) (g : G.obj U) (x : M.module.obj U) :
    (hom.app U).hom (g • x) = g • (hom.app U).hom x

@[simps]
instance : Category (GModule.{t} O G) where
  Hom := Hom
  id M := { hom := 𝟙 _, app_smul _ _ _ := rfl }
  comp f g :=
    { hom := f.hom ≫ g.hom
      app_smul U a x := by
        rw [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
          LinearMap.comp_apply, f.app_smul, g.app_smul] }

variable {M N P}

@[ext]
lemma hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

lemma app_smul (f : M ⟶ N) {U : Cᵒᵖ} (g : G.obj U) (x : M.module.obj U) :
    (f.hom.app U).hom (g • x) = g • (f.hom.app U).hom x := f.app_smul U g x

variable (O G) in
/-- The underlying `O`-module of a `G`-`O`-module. -/
@[simps]
def forget : GModule.{t} O G ⥤ PresheafOfModules.{t} O where
  obj M := M.module
  map f := f.hom

instance : (forget.{t} O G).Faithful where
  map_injective h := hom_ext h

/-- An equivariant isomorphism of `O`-modules is an isomorphism of `G`-`O`-modules. -/
@[simps]
def isoMk (e : M.module ≅ N.module) (h : ∀ (U : Cᵒᵖ) (g : G.obj U) (x : M.module.obj U),
    (e.hom.app U).hom (g • x) = g • (e.hom.app U).hom x) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun U g x ↦ by
    have h₁ (y : N.module.obj U) : (e.hom.app U).hom ((e.inv.app U).hom y) = y :=
      congr(($(e.inv_hom_id).app U).hom y)
    have h₂ (y : M.module.obj U) : (e.inv.app U).hom ((e.hom.app U).hom y) = y :=
      congr(($(e.hom_inv_id).app U).hom y)
    rw [← h₂ (g • (e.inv.app U).hom x), h, h₁]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

instance : (forget.{t} O G).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    have hf : IsIso f.hom := hf
    exact (isoMk (asIso f.hom) f.app_smul).isIso_hom

section Preadditive

instance : Zero (M ⟶ N) := ⟨⟨0, fun _ g _ ↦ (smul_zero g).symm⟩⟩

instance : Add (M ⟶ N) := ⟨fun f f' ↦ ⟨f.hom + f'.hom, fun U g x ↦ by
  simp only [PresheafOfModules.add_app, ModuleCat.hom_add, LinearMap.add_apply, app_smul,
    smul_add]⟩⟩

instance : Neg (M ⟶ N) := ⟨fun f ↦ ⟨-f.hom, fun U g x ↦ by
  simp only [PresheafOfModules.neg_app, ModuleCat.hom_neg, LinearMap.neg_apply, app_smul,
    smul_neg]⟩⟩

instance : Sub (M ⟶ N) := ⟨fun f f' ↦ ⟨f.hom - f'.hom, fun U g x ↦ by
  simp only [PresheafOfModules.sub_app, ModuleCat.hom_sub, LinearMap.sub_apply, app_smul,
    smul_sub]⟩⟩

instance : SMul ℕ (M ⟶ N) := ⟨nsmulRec⟩

instance : SMul ℤ (M ⟶ N) := ⟨zsmulRec⟩

@[simp] lemma zero_hom : (0 : M ⟶ N).hom = 0 := rfl

@[simp] lemma add_hom (f f' : M ⟶ N) : (f + f').hom = f.hom + f'.hom := rfl

@[simp] lemma neg_hom (f : M ⟶ N) : (-f).hom = -f.hom := rfl

@[simp] lemma sub_hom (f f' : M ⟶ N) : (f - f').hom = f.hom - f'.hom := rfl

lemma nsmul_hom (f : M ⟶ N) (n : ℕ) : (n • f).hom = n • f.hom := by
  induction n with
  | zero => exact (zero_smul ℕ f.hom).symm
  | succ n ih => exact (congrArg (· + f.hom) ih).trans (succ_nsmul f.hom n).symm

lemma zsmul_hom (f : M ⟶ N) (n : ℤ) : (n • f).hom = n • f.hom := by
  cases n with
  | ofNat n => exact (nsmul_hom f n).trans (natCast_zsmul f.hom n).symm
  | negSucc n =>
    exact (congrArg Neg.neg (nsmul_hom f (n + 1))).trans (negSucc_zsmul f.hom n).symm

instance : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup (fun f : M ⟶ N ↦ f.hom) (fun _ _ h ↦ hom_ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun f n ↦ nsmul_hom f n)
    fun f n ↦ zsmul_hom f n

instance : Preadditive (GModule.{t} O G) where
  add_comp _ _ _ f f' g := hom_ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

instance : (forget.{t} O G).Additive where

end Preadditive

end GModule

end CategoryTheory
