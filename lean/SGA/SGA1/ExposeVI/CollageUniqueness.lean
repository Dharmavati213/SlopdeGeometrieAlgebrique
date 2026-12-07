/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVI.Collage

/-!
# SGA 1, Exposé VI, VI.11 f): uniqueness of the isomorphism with the collage

SGA: a category over `E` (two objects `T`, `S` and one arrow `f : T ⟶ S`) is determined, up to unique
`E`-isomorphism, by its fibers and the bifunctor `Hom_f`. `Collage.lean` has the isomorphism. Here it
is shown to be unique: a functor from a collage is determined by what it does on the two fibers and
on the arrows over `f`.
-/

universe v u v₁ u₁

namespace SGA.SGA1.ExposeVI

open CategoryTheory CategoryTheory.Functor Opposite

namespace Collage

variable {A B : Type u} [Category.{v} A] [Category.{v} B] {H : Bᵒᵖ ⥤ A ⥤ Type v}
  {C : Type u₁} [Category.{v₁} C]

/-- The arrow of the collage over `f : T ⟶ S` defined by an element of `H(b, a)`. -/
def homOfElement {b : B} {a : A} (h : (H.obj (op b)).obj a) :
    (ofSource b : Collage H) ⟶ ofTarget a := h

/-- VI.11 f): a functor from a collage is determined by its restrictions to the two fibers and by its
values on the arrows over `f : T ⟶ S`. -/
theorem functor_ext {F G : Collage H ⥤ C} (hB : inclSource H ⋙ F = inclSource H ⋙ G)
    (hA : inclTarget H ⋙ F = inclTarget H ⋙ G)
    (hH : ∀ {b : B} {a : A} (h : (H.obj (op b)).obj a),
      HEq (F.map (homOfElement h)) (G.map (homOfElement h))) : F = G := by
  have hobj : ∀ x, F.obj x = G.obj x := by
    rintro (b | a)
    · exact Functor.congr_obj hB b
    · exact Functor.congr_obj hA a
  refine CategoryTheory.Functor.ext hobj fun x y φ ↦ ?_
  suffices h : HEq (F.map φ) (G.map φ) by
    exact (CategoryTheory.conj_eqToHom_iff_heq _ _ (hobj x) (hobj y)).mpr h
  rcases x with b | a <;> rcases y with b' | a'
  · exact Functor.hcongr_hom hB (φ : b ⟶ b')
  · exact hH (φ : (H.obj (op b)).obj a')
  · exact PEmpty.elim φ
  · exact Functor.hcongr_hom hA (φ : a ⟶ a')

end Collage

variable {C : Type u} [Category.{v} C] (p : C ⥤ Fin 2)

/-- VI.11 f): the isomorphism `collageIso` from the collage of `(𝒳_S, 𝒳_T, Hom_f)` to `𝒳` is the only
functor which is the inclusion on the fibers `𝒳_S`, `𝒳_T` and the identity on the sets `Hom_f(η, ξ)`.
(So a category over `E` is determined up to unique `E`-isomorphism by these data.) -/
theorem eq_collageToSelf (F : Collage (homOverBifunctor p) ⥤ C)
    (hT : Collage.inclSource (homOverBifunctor p) ⋙ F = Fiber.fiberInclusion)
    (hS : Collage.inclTarget (homOverBifunctor p) ⋙ F = Fiber.fiberInclusion)
    (hF : ∀ {η : Fiber p 0} {ξ : Fiber p 1} (φ : HomOver p walkingArrow η.val ξ.val),
      HEq (F.map (Collage.homOfElement (H := homOverBifunctor p) (b := η) (a := ξ) φ)) φ.val) :
    F = collageToSelf p :=
  Collage.functor_ext hT hS fun φ ↦ hF φ

end SGA.SGA1.ExposeVI
