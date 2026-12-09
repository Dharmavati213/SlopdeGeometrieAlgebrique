/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topos.MorphismOfTopoi

/-!
# SGA 4 IV 3.3: topoi form a 2-category

* IV 3.3.1: composition of morphisms of topoi is associative, with the identity morphisms as
  units (`MorphismOfTopoi.comp_assoc`, `id_comp`, `comp_id`), as equalities.
* IV 3.3.2: composition is the effect on objects of a *composition functor*
  `Homtop(E, E') × Homtop(E', E'') ⥤ Homtop(E, E'')` (`compFunctor`), which on arrows is the
  horizontal composition of transformations of direct images, and these functors are strictly
  associative (`hcomp_assoc`) and unital (`hcomp_id_left`, `hcomp_id_right`).

The data are those of a strict 2-category; it is not packaged as a `Bicategory` instance, because
topoi of all sizes do not form a type (Stacks 00XB). The category `Homtop(E, F)` is
`SGA.Foundations.Topos.MorphismOfTopoi` (arrows oriented by direct images).
-/

open CategoryTheory

universe v u v' u' v'' u'' v''' u'''

namespace SGA.SGA4.ExposeIV

variable {E : Type u} [Category.{v} E] {F : Type u'} [Category.{v'} F]
  {G : Type u''} [Category.{v''} G] {H : Type u'''} [Category.{v'''} H]

/-- IV.3.3.1: composition of morphisms of topoi is associative. -/
theorem MorphismOfTopoi.comp_assoc (h : MorphismOfTopoi G H) (g : MorphismOfTopoi F G)
    (f : MorphismOfTopoi E F) : h.comp (g.comp f) = (h.comp g).comp f := by
  obtain ⟨f₁, f₂, fa, _⟩ := f
  obtain ⟨g₁, g₂, ga, _⟩ := g
  obtain ⟨h₁, h₂, ha, _⟩ := h
  simp only [MorphismOfTopoi.comp]
  congr 1
  ext X
  simp [Adjunction.comp_unit_app]

/-- IV.3.3.1: the identity morphism is a left unit for composition. -/
theorem MorphismOfTopoi.id_comp (f : MorphismOfTopoi E F) : (MorphismOfTopoi.id F).comp f = f := by
  obtain ⟨f₁, f₂, fa, _⟩ := f
  simp only [MorphismOfTopoi.comp, MorphismOfTopoi.id]
  congr 1
  ext X
  simp [Adjunction.comp_unit_app]

/-- IV.3.3.1: the identity morphism is a right unit for composition. -/
theorem MorphismOfTopoi.comp_id (f : MorphismOfTopoi E F) : f.comp (MorphismOfTopoi.id E) = f := by
  obtain ⟨f₁, f₂, fa, _⟩ := f
  simp only [MorphismOfTopoi.comp, MorphismOfTopoi.id]
  congr 1
  ext X
  simp [Adjunction.comp_unit_app]

variable (E F G) in
/-- IV.3.3.2: the composition functor `Homtop(E, F) × Homtop(F, G) ⥤ Homtop(E, G)`, `(u, v) ↦ vu`,
which on arrows is the horizontal composition of transformations of direct images. -/
def compFunctor : MorphismOfTopoi E F × MorphismOfTopoi F G ⥤ MorphismOfTopoi E G where
  obj p := p.2.comp p.1
  map {p q} t := TwoMorphismOfTopoi.hcomp (f' := p.2) (g' := q.2) t.2 t.1
  map_id p := TwoMorphismOfTopoi.hcomp_id_id p.1 p.2
  map_comp t t' := TwoMorphismOfTopoi.hcomp_vcomp t.2 t'.2 t.1 t'.1

@[simp]
theorem compFunctor_obj (p : MorphismOfTopoi E F × MorphismOfTopoi F G) :
    (compFunctor E F G).obj p = p.2.comp p.1 :=
  rfl

/-- IV.3.3.2: horizontal composition of 2-morphisms of topoi is strictly associative. -/
theorem hcomp_assoc {f g : MorphismOfTopoi E F} {f' g' : MorphismOfTopoi F G}
    {f'' g'' : MorphismOfTopoi G H} (r : TwoMorphismOfTopoi f'' g'')
    (s : TwoMorphismOfTopoi f' g') (t : TwoMorphismOfTopoi f g) :
    r.hcomp (s.hcomp t) = (r.hcomp s).hcomp t := by
  apply TwoMorphismOfTopoi.ext
  intro ℱ
  simp only [TwoMorphismOfTopoi.hcomp_app]
  change r.app _ ≫ g''.pushforward.map (s.app _ ≫ g'.pushforward.map (t.app ℱ)) =
    (r.app _ ≫ g''.pushforward.map (s.app _)) ≫ g''.pushforward.map (g'.pushforward.map (t.app ℱ))
  simp [Category.assoc]

/-- IV.3.3.2: the identity 2-morphism of the identity morphism is a left unit for horizontal
composition. -/
theorem hcomp_id_left {f g : MorphismOfTopoi E F} (t : TwoMorphismOfTopoi f g) :
    (TwoMorphismOfTopoi.id (MorphismOfTopoi.id F)).hcomp t = t := by
  apply TwoMorphismOfTopoi.ext
  intro ℱ
  simp only [TwoMorphismOfTopoi.hcomp_app, TwoMorphismOfTopoi.id_app]
  change 𝟙 _ ≫ t.app ℱ = t.app ℱ
  simp

/-- IV.3.3.2: the identity 2-morphism of the identity morphism is a right unit for horizontal
composition. -/
theorem hcomp_id_right {f g : MorphismOfTopoi E F} (t : TwoMorphismOfTopoi f g) :
    t.hcomp (TwoMorphismOfTopoi.id (MorphismOfTopoi.id E)) = t := by
  apply TwoMorphismOfTopoi.ext
  intro ℱ
  simp only [TwoMorphismOfTopoi.hcomp_app, TwoMorphismOfTopoi.id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end SGA.SGA4.ExposeIV
