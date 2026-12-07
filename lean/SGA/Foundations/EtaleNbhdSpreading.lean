/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import SGA.Foundations.EtaleStalkProperLimit

/-!
# Spreading out from the strict henselization to an étale neighbourhood

Let `ξ` be a geometric point of `S` and `A` the strict henselization of `S` at `ξ`. Let `Y` and `X` be schemes over `S`, with `Y` quasi-compact
and quasi-separated over `S`.

* `exists_etaleNbhd_map`: if `X` is locally of finite presentation over `S`, a map `Spec A × Y ⟶ X` over `S` comes from a map `V × Y ⟶ X`
  for some affine étale neighbourhood `V` of `ξ`.
* `exists_etaleNbhd_eq`: if `X` is locally of finite type over `S`, two maps `V × Y ⟶ X` which agree on `Spec A × Y` agree on `V' × Y` for a
  smaller neighbourhood `V'`.

This is EGA IV 8.8.2 for the limit of `SGA.Foundations.StrictLocalizationLimit`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

/-- In a cofiltered diagram, two maps which agree after restriction along two different transition maps agree after restriction along one. -/
lemma CategoryTheory.exists_map_comp_eq_of_isCofiltered {I C : Type*} [Category* I] [Category* C] [IsCofiltered I] (D : I ⥤ C) {k k' : I}
    (f f' : k' ⟶ k) {X : C} {g g' : D.obj k ⟶ X} (h : D.map f ≫ g = D.map f' ≫ g') :
    ∃ (k'' : I) (f'' : k'' ⟶ k), D.map f'' ≫ g = D.map f'' ≫ g' := by
  refine ⟨IsCofiltered.eq f f', IsCofiltered.eqHom f f' ≫ f, ?_⟩
  conv_rhs => rw [IsCofiltered.eq_condition f f']
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h]

namespace AlgebraicGeometry.Scheme.Hom

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ S)

/-- The strict localization, as a scheme over `S`. -/
noncomputable abbrev strictOver : Over S := Over.mk ξ.fromSpecStrictLocalization

/-- An affine étale neighbourhood, as a scheme over `S`. -/
noncomputable abbrev nbhdOver (k : ξ.AffineEtaleNbhd) : Over S := Over.mk k.nbhd.hom

/-- The map from the strict localization to an étale neighbourhood. -/
noncomputable def toNbhd (k : ξ.AffineEtaleNbhd) : ξ.strictOver ⟶ ξ.nbhdOver k :=
  Over.homMk (ξ.etaleNbhdHom k.nbhd k.point) (etaleNbhdHom_comp_hom ξ _ _)

/-- The map between two étale neighbourhoods. -/
noncomputable def nbhdMap {k k' : ξ.AffineEtaleNbhd} (g : k ⟶ k') : ξ.nbhdOver k ⟶ ξ.nbhdOver k' :=
  Over.homMk (ξ.affineEtaleNbhdDiagram.map g) (Over.w ((ξ.affineEtaleNbhdFunctor.map g).1.hom))

lemma toNbhd_nbhdMap {k k' : ξ.AffineEtaleNbhd} (g : k ⟶ k') : ξ.toNbhd k ≫ ξ.nbhdMap g = ξ.toNbhd k' :=
  Over.OverMorphism.ext (ξ.affineEtaleNbhdCone.w g)

variable {ξ} {Y X : Over S} [QuasiCompact Y.hom] [QuasiSeparated Y.hom]

/-- The projections of the diagram `k ↦ V_k × Y` to `S`. -/
noncomputable def nbhdDiagramTo (ξ : Spec (.of Ω) ⟶ S) (Y : Over S) :
    ξ.affineEtaleNbhdPullbackDiagram Y.hom ⟶ (Functor.const _).obj S where
  app k := pullback.snd k.nbhd.hom Y.hom ≫ Y.hom
  naturality k k' g := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact (pullback.lift_snd_assoc _ _ _ _).trans (congrArg (· ≫ Y.hom) (Category.comp_id _))

/-- A map over the strict localization comes from an étale neighbourhood. -/
theorem exists_etaleNbhd_map [LocallyOfFinitePresentation X.hom] (a : ξ.strictOver ⊗ Y ⟶ X) :
    ∃ (k : ξ.AffineEtaleNbhd) (g : ξ.nbhdOver k ⊗ Y ⟶ X), (ξ.toNbhd k ▷ Y) ≫ g = a := by
  have ha : a.left ≫ X.hom = pullback.snd ξ.fromSpecStrictLocalization Y.hom ≫ Y.hom :=
    (Over.w a).trans (pullback.condition (f := ξ.fromSpecStrictLocalization) (g := Y.hom))
  obtain ⟨k, g, hg, hg'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation (ξ.affineEtaleNbhdPullbackDiagram Y.hom)
    (nbhdDiagramTo ξ Y) X.hom (ξ.affineEtaleNbhdPullbackCone Y.hom) (ξ.isLimitAffineEtaleNbhdPullbackCone Y.hom) a.left (by
      ext k
      refine Eq.trans ?_ ha.symm
      exact (pullback.lift_snd_assoc _ _ _ _).trans (congrArg (· ≫ Y.hom) (Category.comp_id _)))
  refine ⟨k, Over.homMk g (hg'.trans (pullback.condition (f := k.nbhd.hom) (g := Y.hom)).symm), Over.OverMorphism.ext ?_⟩
  refine Eq.trans ?_ hg
  refine congrArg (· ≫ g) ?_
  refine pullback.hom_ext ?_ ?_
  · exact (congr(($(whiskerRight_fst (ξ.toNbhd k) Y)).left)).trans (pullback.lift_fst _ _ _).symm
  · refine (congr(($(whiskerRight_snd (ξ.toNbhd k) Y)).left)).trans ?_
    exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm

omit [QuasiSeparated Y.hom] in
/-- Two maps over an étale neighbourhood which agree over the strict localization agree over a smaller neighbourhood. -/
theorem exists_etaleNbhd_eq [LocallyOfFiniteType X.hom] {k : ξ.AffineEtaleNbhd} (g g' : ξ.nbhdOver k ⊗ Y ⟶ X)
    (h : (ξ.toNbhd k ▷ Y) ≫ g = (ξ.toNbhd k ▷ Y) ≫ g') :
    ∃ (k' : ξ.AffineEtaleNbhd) (f : k' ⟶ k), (ξ.nbhdMap f ▷ Y) ≫ g = (ξ.nbhdMap f ▷ Y) ≫ g' := by
  have hst (g : ξ.nbhdOver k ⊗ Y ⟶ X) : (nbhdDiagramTo ξ Y).app k = g.left ≫ X.hom :=
    (pullback.condition (f := k.nbhd.hom) (g := Y.hom)).symm.trans (Over.w g).symm
  have hπ (k : ξ.AffineEtaleNbhd) : (ξ.affineEtaleNbhdPullbackCone Y.hom).π.app k = (ξ.toNbhd k ▷ Y).left := by
    refine pullback.hom_ext ?_ ?_
    · exact (pullback.lift_fst _ _ _).trans (congr(($(whiskerRight_fst (ξ.toNbhd k) Y)).left)).symm
    · refine Eq.trans ?_ (congr(($(whiskerRight_snd (ξ.toNbhd k) Y)).left)).symm
      exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hmap {k' : ξ.AffineEtaleNbhd} (f : k' ⟶ k) : (ξ.affineEtaleNbhdPullbackDiagram Y.hom).map f = (ξ.nbhdMap f ▷ Y).left := by
    refine pullback.hom_ext ?_ ?_
    · exact (pullback.lift_fst _ _ _).trans (congr(($(whiskerRight_fst (ξ.nbhdMap f) Y)).left)).symm
    · refine Eq.trans ?_ (congr(($(whiskerRight_snd (ξ.nbhdMap f) Y)).left)).symm
      exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  obtain ⟨k', f, f', hff'⟩ := Scheme.exists_hom_hom_comp_eq_comp_of_locallyOfFiniteType (ξ.affineEtaleNbhdPullbackDiagram Y.hom)
    (nbhdDiagramTo ξ Y) X.hom (ξ.affineEtaleNbhdPullbackCone Y.hom) (ξ.isLimitAffineEtaleNbhdPullbackCone Y.hom) g.left (hst g) g'.left
    (hst g') (by rw [hπ]; exact congr(($h).left))
  -- the two maps `f, f'` to `V_k` become equal over a smaller neighbourhood
  obtain ⟨k'', f'', h''⟩ := exists_map_comp_eq_of_isCofiltered _ f f' hff'
  refine ⟨k'', f'', Over.OverMorphism.ext ?_⟩
  change (ξ.nbhdMap f'' ▷ Y).left ≫ g.left = (ξ.nbhdMap f'' ▷ Y).left ≫ g'.left
  rw [← hmap]
  exact h''

end AlgebraicGeometry.Scheme.Hom
