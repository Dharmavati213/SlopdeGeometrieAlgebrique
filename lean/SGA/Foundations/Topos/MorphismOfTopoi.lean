/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import StacksFrontier.CategoryTheory.Sites.Topos.TwoMorphismOfTopoi
import StacksFrontier.CategoryTheory.Sites.CoverLifting

/-!
# The category of morphisms of topoi

The Stacks Project in Lean defines morphisms of topoi `MorphismOfTopoi E F` (an adjoint pair
`f⁻¹ ⊣ f_*` with `f⁻¹` left exact) and 2-morphisms `TwoMorphismOfTopoi f g`, transformations
`f_* ⟶ g_*`, with their compositions and identities (Stacks 04IA, 04I9), but deliberately no
category structure. This file assembles them into a category `MorphismOfTopoi E F`, the category
`Homtop(E, F)` of SGA 4 IV 3.2, with arrows oriented by the direct images, and records the two
functors `f ↦ f_*` (fully faithful) and `f ↦ f⁻¹` (contravariant, fully faithful).

## Main definitions

* `MorphismOfTopoi.instCategoryTwoMorphism`: the category of morphisms of topoi `E → F`.
* `MorphismOfTopoi.pushforwardFunctor`: `f ↦ f_*`, and
  `MorphismOfTopoi.fullyFaithfulPushforwardFunctor`.
* `MorphismOfTopoi.inverseImageFunctor`: `f ↦ f⁻¹` on the opposite category, and
  `MorphismOfTopoi.fullyFaithfulInverseImageFunctor`.
* `MorphismOfTopoi.ofGlobalSections`: the morphism `Sh(C) → Set` to the punctual topos, with
  direct image the global sections and inverse image the constant sheaf (SGA 4 IV 4.3).
* `MorphismOfTopoi.ofIsCocontinuous`: the morphism of topoi `Sh(C) → Sh(D)` defined by a
  cocontinuous functor `u : C ⥤ D`, with `f_* = u_*` and `f⁻¹ = a ∘ u^*` (Stacks 00XL/00XO, SGA 4
  III 2.3, IV 4.7).
-/

open CategoryTheory

universe v u v' u'

namespace MorphismOfTopoi

variable {E : Type u} [Category.{v} E] {F : Type u'} [Category.{v'} F]

/-- The category of morphisms of topoi `E → F` (SGA 4 IV 3.2): a morphism `f ⟶ g` is a
2-morphism `TwoMorphismOfTopoi f g`, i.e. a transformation `f_* ⟶ g_*` of direct images. -/
instance instCategoryTwoMorphism : Category (MorphismOfTopoi E F) where
  Hom f g := TwoMorphismOfTopoi f g
  id f := TwoMorphismOfTopoi.id f
  comp t t' := t.vcomp t'
  id_comp := TwoMorphismOfTopoi.id_vcomp
  comp_id := TwoMorphismOfTopoi.vcomp_id
  assoc := TwoMorphismOfTopoi.vcomp_assoc

/-- A morphism in the category of morphisms of topoi is a 2-morphism. -/
def homEquivTwoMorphism {f g : MorphismOfTopoi E F} : (f ⟶ g) ≃ TwoMorphismOfTopoi f g :=
  Equiv.refl _

/-- A morphism `f ⟶ g` of morphisms of topoi is a transformation of the direct images. -/
def homEquiv {f g : MorphismOfTopoi E F} : (f ⟶ g) ≃ (f.pushforward ⟶ g.pushforward) :=
  Equiv.refl _

@[simp]
lemma homEquiv_id (f : MorphismOfTopoi E F) : homEquiv (𝟙 f) = 𝟙 f.pushforward :=
  rfl

@[simp]
lemma homEquiv_comp {f g h : MorphismOfTopoi E F} (t : f ⟶ g) (t' : g ⟶ h) :
    homEquiv (t ≫ t') = homEquiv t ≫ homEquiv t' :=
  rfl

@[ext]
lemma hom_ext {f g : MorphismOfTopoi E F} {t t' : f ⟶ g} (h : homEquiv t = homEquiv t') :
    t = t' :=
  h

variable (E F) in
/-- The direct image functor `f ↦ f_*` from morphisms of topoi to functors (SGA 4 IV 3.2). -/
@[simps]
def pushforwardFunctor : MorphismOfTopoi E F ⥤ (E ⥤ F) where
  obj f := f.pushforward
  map t := homEquiv t

variable (E F) in
/-- The direct image functor `f ↦ f_*` is fully faithful (SGA 4 IV 3.2: "fully faithful by
definition of the arrows"). -/
def fullyFaithfulPushforwardFunctor : (pushforwardFunctor E F).FullyFaithful where
  preimage t := homEquiv.symm t

instance : (pushforwardFunctor E F).Full := (fullyFaithfulPushforwardFunctor E F).full

instance : (pushforwardFunctor E F).Faithful := (fullyFaithfulPushforwardFunctor E F).faithful

variable (E F) in
/-- The inverse image functor `f ↦ f⁻¹`, contravariant on morphisms of topoi (SGA 4 IV 3.2.1):
a transformation `f_* ⟶ g_*` corresponds to its conjugate `g⁻¹ ⟶ f⁻¹`. -/
@[simps]
def inverseImageFunctor : (MorphismOfTopoi E F)ᵒᵖ ⥤ (F ⥤ E) where
  obj f := f.unop.inverseImage
  map t := TwoMorphismOfTopoi.inverseImage t.unop
  map_id f := TwoMorphismOfTopoi.inverseImage_id f.unop
  map_comp t t' := TwoMorphismOfTopoi.inverseImage_vcomp t'.unop t.unop

variable (E F) in
/-- The inverse image functor is fully faithful (SGA 4 IV 3.2.1:
`Hom(u_*, v_*) ≅ Hom(v^*, u^*)`). -/
noncomputable def fullyFaithfulInverseImageFunctor : (inverseImageFunctor E F).FullyFaithful where
  preimage {f g} s := Quiver.Hom.op (homEquiv.symm (conjugateEquiv g.unop.adj f.unop.adj s))
  map_preimage {f g} s := (conjugateEquiv g.unop.adj f.unop.adj).symm_apply_apply s
  preimage_map {f g} t :=
    Quiver.Hom.unop_inj ((conjugateEquiv g.unop.adj f.unop.adj).apply_symm_apply (homEquiv t.unop))

section Examples

universe w w' v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The morphism of topoi `Sh(C) → Set` to the punctual topos: the direct image is the global
sections functor `Γ`, the inverse image the constant sheaf functor (SGA 4 IV 4.3, Stacks 00Y3).
-/
@[simps]
noncomputable def ofGlobalSections (J : GrothendieckTopology C) [HasSheafify J (Type w)]
    [HasGlobalSectionsFunctor J (Type w)] : MorphismOfTopoi (Sheaf J (Type w)) (Type w) where
  pushforward := Sheaf.Γ J (Type w)
  inverseImage := constantSheaf J (Type w)
  adj := constantSheafΓAdj J (Type w)
  preservesFiniteLimits := by
    unfold constantSheaf
    exact Limits.comp_preservesFiniteLimits _ _

/-- The morphism of topoi `Sh(C) → Sh(D)` defined by a cocontinuous functor `u : C ⥤ D`: the
direct image is `u_* = u.sheafPushforwardCocontinuous` and the inverse image is
`u^* = a ∘ û^*` (Stacks 00XL/00XO; SGA 4 III 2.3 and IV 4.7). -/
@[simps]
noncomputable def ofIsCocontinuous (A : Type w) [Category.{w'} A] [Limits.HasFiniteLimits A]
    (u : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsCocontinuous J K]
    [HasSheafify J A] [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F] :
    MorphismOfTopoi (Sheaf J A) (Sheaf K A) where
  pushforward := u.sheafPushforwardCocontinuous A J K
  inverseImage := u.sheafPullbackCocontinuous A J K
  adj := u.sheafAdjunctionPullbackCocontinuous A J K
  preservesFiniteLimits := inferInstance

end Examples

end MorphismOfTopoi
