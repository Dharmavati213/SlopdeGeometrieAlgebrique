/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHomPullback

/-!
# Vanishing of cohomology of inverse images of local retracts

Let `f : X ⟶ Y` be a morphism of locally ringed spaces, `h : Z ⟶ Y` an open immersion with image
`V`, and `M`, `P` two `𝒪_Y`-modules such that `h^* M` is a retract of `h^* P` (for instance `M`
locally on `V` a direct summand of `P`). Then the cohomology of `f^* M` over `f⁻¹(V)` is a retract
of that of `f^* P`; in particular it vanishes in every degree in which that of `f^* P` vanishes
(`LocallyRingedSpace.Modules.subsingleton_H'_pullback_of_retract`).

The proof restricts to the open subspace `f⁻¹(V)` (`TopCat.Sheaf.subsingleton_H'_iff_restrict`,
the cohomology over `f⁻¹(V)` is that of the restriction), and uses that the restriction of `f^* N`
to `f⁻¹(V)` is the inverse image of `h^* N` along the lift `f⁻¹(V) ⟶ Z` of `f`
(`LocallyRingedSpace.Modules.restrictPullbackIsoOfOpenImmersion`), as in
`LocallyRingedSpace.Modules.pullbackRestrictOpenIso`.

We also record that vanishing of cohomology over an open passes to retracts and to summands of
finite sums of abelian sheaves (`TopCat.Sheaf.subsingleton_H'_of_retract`,
`TopCat.Sheaf.subsingleton_H'_of_sum_comp_eq_id`).

This is the step "a direct summand of an acyclic sheaf is acyclic" of the proof of Theorem B for
the analytifications of coherent sheaves on regular affine charts (SGA 1 XII.4.3; Serre, GAGA,
no. 12), where `P = 𝒪(-m)ᵏ` and `f : X^an ⟶ X`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y Z : LocallyRingedSpace.{u}}

/-- The lift `f⁻¹(V) ⟶ Z` of `f : X ⟶ Y` through an open immersion `h : Z ⟶ Y` with image `V`. -/
def liftRestrictOfOpenImmersion (f : X ⟶ Y) (h : Z ⟶ Y) [LocallyRingedSpace.IsOpenImmersion h]
    {V : Opens Y} (hV : Set.range h.base = (V : Set Y.toTopCat)) :
    X.restrict ((Opens.map f.base).obj V).isOpenEmbedding ⟶ Z :=
  LocallyRingedSpace.IsOpenImmersion.lift h
    (X.ofRestrict ((Opens.map f.base).obj V).isOpenEmbedding ≫ f) (by
      rintro _ ⟨x, rfl⟩
      rw [hV]
      exact x.2)

@[reassoc]
lemma liftRestrictOfOpenImmersion_comp (f : X ⟶ Y) (h : Z ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion h] {V : Opens Y}
    (hV : Set.range h.base = (V : Set Y.toTopCat)) :
    liftRestrictOfOpenImmersion f h hV ≫ h =
      X.ofRestrict ((Opens.map f.base).obj V).isOpenEmbedding ≫ f :=
  LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _

/-- The restriction of `f^* N` to `f⁻¹(V)` is the inverse image of `h^* N` along the lift
`f⁻¹(V) ⟶ Z` of `f`, for an open immersion `h : Z ⟶ Y` with image `V`. -/
def restrictPullbackIsoOfOpenImmersion (f : X ⟶ Y) (h : Z ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion h] {V : Opens Y}
    (hV : Set.range h.base = (V : Set Y.toTopCat)) :
    pullback f ⋙ restrictOpenFunctor ((Opens.map f.base).obj V) ≅
      pullback h ⋙ pullback (liftRestrictOfOpenImmersion f h hV) :=
  Functor.isoWhiskerLeft (pullback f) (restrictOpenIsoPullback ((Opens.map f.base).obj V)) ≪≫
    pullbackComp _ f ≪≫
      eqToIso (congrArg pullback (liftRestrictOfOpenImmersion_comp f h hV).symm) ≪≫
        (pullbackComp _ _).symm

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace TopCat.Sheaf

variable {T : TopCat.{u}}

/-- A retract of an abelian sheaf whose cohomology over `U` vanishes in degree `n` has vanishing
cohomology over `U` in degree `n`. -/
lemma subsingleton_H'_of_retract {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{u}} (i : F ⟶ G) (r : G ⟶ F) (hir : i ≫ r = 𝟙 F) {n : ℕ} {U : Opens T}
    (hG : Subsingleton (G.H' n U)) : Subsingleton (F.H' n U) := by
  refine ⟨fun x y ↦ ?_⟩
  rw [← CategoryTheory.Sheaf.H'.map_id_apply x, ← CategoryTheory.Sheaf.H'.map_id_apply y, ← hir,
    CategoryTheory.Sheaf.H'.map_comp_apply, CategoryTheory.Sheaf.H'.map_comp_apply,
    Subsingleton.elim (CategoryTheory.Sheaf.H'.map i n U x)]

/-- If `𝟙 F = ∑ⱼ pⱼ ≫ iⱼ` for morphisms `pⱼ : F ⟶ Gⱼ`, `iⱼ : Gⱼ ⟶ F` (e.g. `F` a finite biproduct
of the `Gⱼ`) and the cohomology of every `Gⱼ` over `U` vanishes in degree `n`, so does that
of `F`. -/
lemma subsingleton_H'_of_sum_comp_eq_id {F : CategoryTheory.Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{u}} {J : Type*} [Fintype J]
    {G : J → CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    (p : ∀ j, F ⟶ G j) (i : ∀ j, G j ⟶ F) (h : ∑ j, p j ≫ i j = 𝟙 F) {n : ℕ} {U : Opens T}
    (hG : ∀ j, Subsingleton ((G j).H' n U)) : Subsingleton (F.H' n U) := by
  have hx (x : F.H' n U) : x = ∑ j, CategoryTheory.Sheaf.H'.map (i j) n U
      (CategoryTheory.Sheaf.H'.map (p j) n U x) := by
    simp only [CategoryTheory.Sheaf.H'.map_apply, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀]
    rw [← Ext.comp_sum, ← Ext.mk₀_sum, h, Ext.comp_mk₀_id]
  refine ⟨fun x y ↦ ?_⟩
  rw [hx x, hx y]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (Subsingleton.elim _ _)

end TopCat.Sheaf

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y Z : LocallyRingedSpace.{u}}

/-- Conjugating a retraction by isomorphisms gives a retraction. -/
private lemma retract_conj {C : Type*} [Category C] {A B A' B' : C} (eA : A ≅ A') (eB : B ≅ B')
    {i : A' ⟶ B'} {r : B' ⟶ A'} (h : i ≫ r = 𝟙 _) :
    (eA.hom ≫ i ≫ eB.inv) ≫ (eB.hom ≫ r ≫ eA.inv) = 𝟙 A := by
  simp [reassoc_of% h]

/-- **Local retracts and cohomology of inverse images.** Let `f : X ⟶ Y` be a morphism of locally
ringed spaces and `h : Z ⟶ Y` an open immersion with image `V`. If `h^* M` is a retract of
`h^* P` and `Hⁿ(f⁻¹(V), f^* P) = 0`, then `Hⁿ(f⁻¹(V), f^* M) = 0`. -/
theorem subsingleton_H'_pullback_of_retract (f : X ⟶ Y) (h : Z ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion h] {V : Opens Y}
    (hV : Set.range h.base = (V : Set Y.toTopCat))
    {M P : Y.Modules} (i : (pullback h).obj M ⟶ (pullback h).obj P)
    (r : (pullback h).obj P ⟶ (pullback h).obj M) (hir : i ≫ r = 𝟙 _) (n : ℕ)
    (hP : Subsingleton (((pullback f).obj P).toAbSheaf.H' n ((Opens.map f.base).obj V))) :
    Subsingleton (((pullback f).obj M).toAbSheaf.H' n ((Opens.map f.base).obj V)) := by
  set U := (Opens.map f.base).obj V
  let e := restrictPullbackIsoOfOpenImmersion f h hV
  let g := liftRestrictOfOpenImmersion f h hV
  let i' : (restrictOpenFunctor U).obj ((pullback f).obj M) ⟶
      (restrictOpenFunctor U).obj ((pullback f).obj P) :=
    (e.app M).hom ≫ (pullback g).map i ≫ (e.app P).inv
  let r' : (restrictOpenFunctor U).obj ((pullback f).obj P) ⟶
      (restrictOpenFunctor U).obj ((pullback f).obj M) :=
    (e.app P).hom ≫ (pullback g).map r ≫ (e.app M).inv
  have hir' : i' ≫ r' = 𝟙 _ := by
    have h₀ : (pullback g).map i ≫ (pullback g).map r = 𝟙 _ := by
      rw [← Functor.map_comp, hir, CategoryTheory.Functor.map_id]
    exact retract_conj (e.app M) (e.app P) h₀
  have hP' : Subsingleton (((restrictOpenFunctor U).obj ((pullback f).obj P)).toAbSheaf.H' n
      (TopCat.Sheaf.openPreimage U U)) := by
    rw [toAbSheaf_restrictOpenFunctor]
    exact (TopCat.Sheaf.subsingleton_H'_iff_restrict (U := U) _ n (le_refl U)).mp hP
  have key : Subsingleton (((restrictOpenFunctor U).obj ((pullback f).obj M)).toAbSheaf.H' n
      (TopCat.Sheaf.openPreimage U U)) :=
    TopCat.Sheaf.subsingleton_H'_of_retract ((SheafOfModules.toSheaf _).map i')
      ((SheafOfModules.toSheaf _).map r')
      (by rw [← Functor.map_comp, hir', CategoryTheory.Functor.map_id]) hP'
  rw [toAbSheaf_restrictOpenFunctor] at key
  exact (TopCat.Sheaf.subsingleton_H'_iff_restrict (U := U) _ n (le_refl U)).mpr key

end AlgebraicGeometry.LocallyRingedSpace.Modules
