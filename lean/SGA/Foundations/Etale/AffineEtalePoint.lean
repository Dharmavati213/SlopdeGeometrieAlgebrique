/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Points of the small affine étale site

A morphism `s : Spec Ω ⟶ S`, with `Ω` a separably closed field, gives a point `pointSmallEtale s` of the small étale
site of `S` (mathlib). Here it also gives a point `pointAffineEtale s` of the small affine étale site
`AffineEtale.topology S`: its fibre at an affine étale `U` is the set of lifts of `s` to `U`, the same as for
`pointSmallEtale s`.

The affine étale neighbourhoods of `s` are cofinal among all étale neighbourhoods
(`exists_precomp_affineEtaleSpec_hom`). So the stalk of a presheaf `P` on the étale site at `s` is the stalk of its
restriction to affine objects at `pointAffineEtale s` (`presheafFiberPointAffineEtaleIso`).
-/

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

/-- The functor from affine étale neighbourhoods of `s` to all étale neighbourhoods of `s` is faithful. -/
instance : (Functor.Elements.precomp (AffineEtale.Spec S) (pointSmallEtale s).fiber).Faithful where
  map_injective {x y} f g h := by
    ext
    exact (AffineEtale.Spec S).map_injective (congrArg Subtype.val h)

/-- The functor from affine étale neighbourhoods of `s` to all étale neighbourhoods of `s` is full. -/
instance : (Functor.Elements.precomp (AffineEtale.Spec S) (pointSmallEtale s).fiber).Full where
  map_surjective {x y} g := by
    let g' : (AffineEtale.Spec S).obj x.1 ⟶ (AffineEtale.Spec S).obj y.1 := g.1
    have hg : (AffineEtale.Spec S).map ((AffineEtale.Spec S).preimage g') = g' := Functor.map_preimage _ _
    refine ⟨⟨(AffineEtale.Spec S).preimage g', ?_⟩, Subtype.ext hg⟩
    change (pointSmallEtale s).fiber.map ((AffineEtale.Spec S).map _) x.2 = y.2
    rw [hg]
    exact g.2

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Every étale neighbourhood of `s` receives a map from an affine étale neighbourhood of `s`: take an affine open
set containing the image of `s`. -/
lemma exists_precomp_affineEtaleSpec_hom (x : (pointSmallEtale s).fiber.Elements) :
    ∃ c, Nonempty ((Functor.Elements.precomp (AffineEtale.Spec S) (pointSmallEtale s).fiber).obj c ⟶ x) := by
  rcases x with ⟨X, x⟩
  cases X with | _ Y f
  obtain ⟨y, hy, rfl⟩ := Over.homMk_surjective x
  dsimp at y hy
  obtain ⟨R, j, _, y', rfl⟩ : ∃ (R : CommRingCat) (j : Spec (.of R) ⟶ Y)
      (_ : IsOpenImmersion j) (y' : _ ⟶ _), y' ≫ j = y := by
    obtain ⟨R, j, _, hj, _⟩ := exists_affine_mem_range_and_range_subset
      (x := y.base default) (U := ⊤) (by simp)
    refine ⟨R, j, inferInstance, _, IsOpenImmersion.lift_fac j y ?_⟩
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  exact ⟨Functor.elementsMk _ (AffineEtale.mk (j ≫ f)) (Over.homMk y'),
    ⟨⟨MorphismProperty.Over.homMk j rfl (by simp), by cat_disch⟩⟩⟩

instance : IsCofiltered (AffineEtale.Spec S ⋙ (pointSmallEtale s).fiber).Elements :=
  IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful _ (exists_precomp_affineEtaleSpec_hom s)

/-- The affine étale neighbourhoods of `s` are cofinal among its étale neighbourhoods. -/
instance : (Functor.Elements.precomp (AffineEtale.Spec S) (pointSmallEtale s).fiber).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _ (exists_precomp_affineEtaleSpec_hom s)

instance : InitiallySmall.{u} (AffineEtale.Spec S ⋙ (pointSmallEtale s).fiber).Elements :=
  initiallySmall_of_essentiallySmall _

/-- The point of the small affine étale site of `S` given by `s : Spec Ω ⟶ S`, `Ω` separably closed. Its fibre at
an affine étale `U` is the set of lifts of `s` to `U`. -/
@[simps]
noncomputable def pointAffineEtale : (AffineEtale.topology S).Point where
  fiber := AffineEtale.Spec S ⋙ (pointSmallEtale s).fiber
  jointly_surjective {U} R hR x := by
    obtain ⟨Y, f, ⟨W, g, h, hg, rfl⟩, y, rfl⟩ :=
      (pointSmallEtale s).jointly_surjective (Sieve.functorPushforward (AffineEtale.Spec S) R)
        ((Functor.IsDenseSubsite.coverPreserving (AffineEtale.topology S) S.smallEtaleTopology
          (AffineEtale.Spec S)).cover_preserve hR) x
    exact ⟨W, g, hg, (pointSmallEtale s).fiber.map h y, by simp⟩

variable {A : Type*} [Category A] [HasColimitsOfSize.{u, u} A]

/-- The stalk at `s` of a presheaf `P` on the small étale site is its stalk at the point `pointAffineEtale s` of the
affine étale site, restricted to affine objects: the affine étale neighbourhoods are cofinal. -/
noncomputable def presheafFiberPointAffineEtaleIso (P : S.Etaleᵒᵖ ⥤ A) :
    (pointAffineEtale s).presheafFiber.obj ((AffineEtale.Spec S).op ⋙ P) ≅
      (pointSmallEtale s).presheafFiber.obj P :=
  Functor.Final.colimitIso (Functor.Elements.precomp (AffineEtale.Spec S) (pointSmallEtale s).fiber).op
    ((CategoryOfElements.π (pointSmallEtale s).fiber).op ⋙ P)

end AlgebraicGeometry.Scheme
