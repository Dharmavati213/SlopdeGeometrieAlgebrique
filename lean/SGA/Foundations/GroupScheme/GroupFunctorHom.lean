/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The functor of homomorphisms of group functors

Let `F` and `G` be presheaves of groups on a category `C`.

* `groupHomFunctor F G`: the presheaf `Hom_gr(F, G)`. Its sections over `S` are the homomorphisms
  `F_S ⟶ G_S` of presheaves of groups over `S` (`groupHomSectionsEquiv`).

## References

* SGA 3, Exposé I, 1.7 and 2.3; Exposé VIII, 1.5.
-/

universe w₁ w₂ v u

open CategoryTheory Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ GrpCat.{w₁}) (G : Cᵒᵖ ⥤ GrpCat.{w₂})

/-- The homomorphisms `F_S ⟶ G_S` of presheaves of groups over `S`: the families of homomorphisms
`F(T) → G(T)`, for all `T` over `S`, compatible with restriction. -/
def GroupHomSections (S : Cᵒᵖ) : Type (max u v w₁ w₂) :=
  {φ : ∀ (T : Cᵒᵖ) (_ : S ⟶ T), F.obj T →* G.obj T //
    ∀ ⦃T T' : Cᵒᵖ⦄ (f : S ⟶ T) (h : T ⟶ T') (x : F.obj T),
      (G.map h).hom (φ T f x) = φ T' (f ≫ h) ((F.map h).hom x)}

variable {F G}

namespace GroupHomSections

variable {S : Cᵒᵖ}

@[ext]
lemma ext {φ ψ : GroupHomSections F G S} (h : ∀ T (f : S ⟶ T) x, φ.1 T f x = ψ.1 T f x) : φ = ψ :=
  Subtype.ext (funext fun T ↦ funext fun f ↦ MonoidHom.ext fun x ↦ h T f x)

/-- Restriction along a map. -/
def restrict {S' : Cᵒᵖ} (g : S ⟶ S') (φ : GroupHomSections F G S) : GroupHomSections F G S' :=
  ⟨fun T f ↦ φ.1 T (g ≫ f), fun T T' f h x ↦ by
    refine (φ.2 (g ≫ f) h x).trans ?_
    rw [Category.assoc]⟩

end GroupHomSections

variable (F G)

/-- The presheaf `Hom_gr(F, G)` of homomorphisms of presheaves of groups. -/
def groupHomFunctor : Cᵒᵖ ⥤ Type (max u v w₁ w₂) where
  obj S := GroupHomSections F G S
  map g := TypeCat.ofHom (GroupHomSections.restrict g)
  map_id S := ConcreteCategory.hom_ext _ _ fun φ ↦ GroupHomSections.ext fun T f x ↦ by
    change φ.1 T (𝟙 S ≫ f) x = φ.1 T f x
    rw [Category.id_comp]
  map_comp g g' := ConcreteCategory.hom_ext _ _ fun φ ↦ GroupHomSections.ext fun T f x ↦ by
    change φ.1 T ((g ≫ g') ≫ f) x = φ.1 T (g ≫ g' ≫ f) x
    rw [Category.assoc]

/-- The sections of `Hom_gr(F, G)` over `S` are the morphisms of presheaves of groups from the
restriction of `F` to the category of objects over `S` to the restriction of `G`. -/
def groupHomSectionsEquiv {F G : Cᵒᵖ ⥤ GrpCat.{w₁}} (S : C) : GroupHomSections F G (op S) ≃
    ((Over.forget S).op ⋙ F ⟶ (Over.forget S).op ⋙ G) where
  toFun φ :=
    { app T := GrpCat.ofHom (φ.1 (op T.unop.left) T.unop.hom.op)
      naturality T T' g := by
        ext x
        refine Eq.trans ?_ (φ.2 T.unop.hom.op g.unop.left.op x).symm
        have h : T.unop.hom.op ≫ g.unop.left.op = T'.unop.hom.op :=
          Quiver.Hom.unop_inj (Over.w g.unop)
        rw [h]
        rfl }
  invFun α :=
    ⟨fun T f ↦ (α.app (op (Over.mk f.unop))).hom, fun T T' f h x ↦ by
      let g : Over.mk (f ≫ h).unop ⟶ Over.mk f.unop := Over.homMk h.unop rfl
      exact (congr(($(α.naturality g.op)).hom x)).symm⟩
  left_inv φ := rfl
  right_inv α := rfl

end CategoryTheory
