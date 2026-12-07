/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXI.AffinePoints

/-!
# SGA 4, Exposé XI, 4.5, for smooth schemes

`exists_kill_ext`: let `Y` be smooth over `ℂ`, `U` étale over `Y` and `M` a finite abelian group. A class of positive
degree on `U(ℂ)` with coefficients in `M` (as an element of `Ext^q(ℤ[Φ U], M)`) vanishes on an étale neighbourhood of
any given point of `U(ℂ)`.
-/

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.ComplexPoints
open SGA.SGA1.ExposeXII
open TopCat.SheafCohomology TopCat.SheafH
open Stacks.Cohomology.AbelianColimit (sheafPullback)

namespace SGA.SGA4.ExposeXI

/-- Equal structure maps have the same complex points. -/
def congrPoints {X : Scheme.{0}} {x x' : X ⟶ Spec (.of ℂ)} (h : x = x') : ComplexPoints x ≃ₜ ComplexPoints x' := by
  subst h
  exact Homeomorph.refl _

theorem congrPoints_hom {X : Scheme.{0}} {x x' : X ⟶ Spec (.of ℂ)} (h : x = x') (p : ComplexPoints x) :
    (congrPoints h p).hom = p.hom := by
  subst h
  rfl

universe u in
/-- Inverse image along an isomorphism of spaces is injective on cohomology. -/
theorem cohomologyPullback_eq_zero_of_isoSpace {X Y : TopCat.{u}} (e : X ≅ Y) (F : AbSh Y) (q : ℕ)
    (x : CategoryTheory.Sheaf.H.{u} F q) (h : cohomologyPullback e.hom F q x = 0) : x = 0 := by
  have h1 : cohomologyPullback (e.inv ≫ e.hom) F q x = 0 :=
    (cohomologyPullback_comp_eq_zero_iff e.hom e.inv F q x).2 (by rw [h, map_zero])
  have h2 : ∀ (f : Y ⟶ Y), f = 𝟙 Y → cohomologyPullback f F q x = 0 → x = 0 := by
    rintro _ rfl h3
    rw [cohomologyPullback_id] at h3
    exact (map_eq_zero_iff _ (sheafH_map_bijective ((pullbackIdIso Y).inv.app F) q).1).1 h3
  exact h2 _ e.inv_hom_id h1

variable {Y : Scheme.{0}} (y : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType y]

/-- The map `U(ℂ) → Y(ℂ)` for `U` étale over `Y`. -/
noncomputable def etMap (U : Y.Etale) : analyticSpace (U.hom ≫ y) ⟶ analyticSpace y :=
  analyticMap y (U.hom ≫ y) U.hom rfl

omit [LocallyOfFiniteType y] in
theorem etMap_apply (U : Y.Etale) (e : analyticSpace (U.hom ≫ y)) :
    etMap y U e = (⟨etaleMap y U e.down⟩ : analyticSpace y) := rfl

/-- The map `V(ℂ) → U(ℂ)` given by a map of étale `Y`-schemes. -/
noncomputable def etHomMap {U V : Y.Etale} (f : V ⟶ U) :
    analyticSpace (V.hom ≫ y) ⟶ analyticSpace (U.hom ≫ y) :=
  TopCat.ofHom ⟨fun e => ⟨etaleHomMap y f e.down⟩,
    continuous_uliftUp.comp ((continuous_etaleHomMap y f).comp continuous_uliftDown)⟩

omit [LocallyOfFiniteType y] in
theorem etHomMap_etMap {U V : Y.Etale} (f : V ⟶ U) (e : analyticSpace (V.hom ≫ y)) :
    (etHomMap y f ≫ etMap y U) e = (⟨etaleMap y V e.down⟩ : analyticSpace y) :=
  congrArg ULift.up (etaleMap_etaleHomMap y f e.down)

/-- An étale `Y`-scheme given by a ring. -/
noncomputable def etaleOfRing (U : Y.Etale) {C : Type} [CommRing C] (g : Spec (.of C) ⟶ U.left) [Etale g] : Y.Etale :=
  have : Etale U.hom := U.prop
  MorphismProperty.Over.mk ⊤ (g ≫ U.hom) (inferInstanceAs (Etale (g ≫ U.hom)))

/-- The map from it to `U`. -/
noncomputable def etaleOfRingHom (U : Y.Etale) {C : Type} [CommRing C] (g : Spec (.of C) ⟶ U.left) [Etale g] :
    etaleOfRing U g ⟶ U :=
  MorphismProperty.Over.homMk g rfl trivial

/-- Its complex points. -/
noncomputable def anIso (U : Y.Etale) {C : Type} [CommRing C] [Algebra ℂ C] (g : Spec (.of C) ⟶ U.left) [Etale g]
    (hg : g ≫ U.hom ≫ y = specStr C) : An C ≅ analyticSpace ((etaleOfRing U g).hom ≫ y) :=
  TopCat.isoOfHomeo (Homeomorph.ulift.trans ((specPointsHomeomorph (C := C)).trans
    ((congrPoints (X := Spec (.of C)) (x' := (etaleOfRing U g).hom ≫ y)
      (hg.symm.trans (Category.assoc _ _ _).symm)).trans Homeomorph.ulift.symm)))

omit [LocallyOfFiniteType y] in
theorem anIso_etHomMap (U : Y.Etale) {C : Type} [CommRing C] [Algebra ℂ C] (g : Spec (.of C) ⟶ U.left) [Etale g]
    (hg : g ≫ U.hom ≫ y = specStr C) (c : Points ℂ C) :
    (etHomMap y (etaleOfRingHom U g) ((anIso y U g hg).hom ⟨c⟩)).down.hom = (specPoint c).hom ≫ g := by
  exact congrArg (· ≫ g) (congrPoints_hom (X := Spec (.of C)) _ (specPoint c))

/-- The map from the points of a ring to `U(ℂ)`. -/
noncomputable def anToEt (U : Y.Etale) {C : Type} [CommRing C] [Algebra ℂ C] (g : Spec (.of C) ⟶ U.left)
    (hg : g ≫ U.hom ≫ y = specStr C) : An C ⟶ analyticSpace (U.hom ≫ y) :=
  TopCat.ofHom ⟨fun e => ⟨ComplexPoints.map g hg (specPointsHomeomorph e.down)⟩,
    continuous_uliftUp.comp ((continuous_map g hg).comp
      ((specPointsHomeomorph (C := C)).continuous.comp continuous_uliftDown))⟩

omit [LocallyOfFiniteType y] in
theorem anToEt_hom (U : Y.Etale) {C : Type} [CommRing C] [Algebra ℂ C] (g : Spec (.of C) ⟶ U.left)
    (hg : g ≫ U.hom ≫ y = specStr C) (c : Points ℂ C) :
    (anToEt y U g hg ⟨c⟩).down.hom = (specPoint c).hom ≫ g := rfl

/-- The inverse image of a constant sheaf on the points of a ring is constant. -/
noncomputable def constIsoAn (U : Y.Etale) (M : AddCommGrpCat.{1}) {C : Type} [CommRing C] [Algebra ℂ C]
    (w : An C ⟶ analyticSpace (U.hom ≫ y)) :
    (sheafPullback w).obj ((sheafPullback (etMap y U)).obj ((cst.{1} (analyticSpace y)).obj M)) ≅
      (cst.{1} (An C)).obj M :=
  (sheafPullback w).mapIso ((constantSheafIsoPullback (etMap y U)).app M).symm ≪≫
    ((constantSheafIsoPullback w).app M).symm

/-- If the class on `Spec C` given by `ξ` dies on an étale `C`-algebra, then `ξ` dies on an étale neighbourhood. -/
theorem exists_kill_ext_of (U : Y.Etale) (M : AddCommGrpCat.{1}) (q : ℕ)
    (ξ : Ext.{1} (freeAb.{1} (secSheaf y U)) ((cst.{1} (analyticSpace y)).obj M) q)
    {C : Type} [CommRing C] [Algebra ℂ C] (g : Spec (.of C) ⟶ U.left) [Etale g]
    (hg : g ≫ U.hom ≫ y = specStr C) (B : EtaleAlg C) (b : Points ℂ B.B)
    (hkill : cohomologyPullback (anProj C B.B) ((cst.{1} (An C)).obj M) q
      (CategoryTheory.Sheaf.H.map (constIsoAn y U M (anToEt y U g hg)).hom q
        (cohomologyPullback (anToEt y U g hg) _ q
          (extToH (etMap y U) (freeAb.{1} (secSheaf y U)) (taut y U (etMap y U) (etMap_apply y U))
            ((cst.{1} (analyticSpace y)).obj M) q ξ))) = 0) :
    ∃ (V : Y.Etale) (f : V ⟶ U) (v : ComplexPoints (V.hom ≫ y)),
      (etaleHomMap y f v).hom = (specPoint (Points.proj C B.B b)).hom ≫ g ∧
      (Ext.mk₀ (freeMap y f)).comp ξ (zero_add q) = 0 := by
  let x := extToH (etMap y U) (freeAb.{1} (secSheaf y U)) (taut y U (etMap y U) (etMap_apply y U))
    ((cst.{1} (analyticSpace y)).obj M) q ξ
  let w : An C ⟶ analyticSpace (U.hom ≫ y) := anToEt y U g hg
  have hkill' := cohomologyPullback_eq_zero_of_iso _ (constIsoAn y U M w) q _ hkill
  -- the étale neighbourhood
  let i : Spec (.of B.B) ⟶ Spec (.of C) := Spec.map (CommRingCat.ofHom (algebraMap C B.B))
  have hi : Etale i := (HasRingHomProperty.Spec_iff (P := @Etale)).2 (by
    exact (RingHom.etale_algebraMap (R := C) (S := B.B)).2 inferInstance)
  have hig : (i ≫ g) ≫ U.hom ≫ y = specStr B.B := by
    rw [Category.assoc, hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq ℂ C B.B]
  let V := etaleOfRing U (i ≫ g)
  let f : V ⟶ U := etaleOfRingHom U (i ≫ g)
  have hcomp : (anIso y U (i ≫ g) hig).hom ≫ etHomMap y f = anProj C B.B ≫ w := by
    refine ConcreteCategory.hom_ext _ _ fun e => ULift.ext _ _ (ComplexPoints.ext ?_)
    refine (anIso_etHomMap y U (i ≫ g) hig e.down).trans ?_
    have h1 : (specPoint (Points.proj C B.B e.down)).hom = (specPoint e.down).hom ≫ i :=
      specPoint_map (IsScalarTower.toAlgHom ℂ C B.B) e.down
    have h2 : (w (anProj C B.B e)).down.hom = (specPoint (Points.proj C B.B e.down)).hom ≫ g := rfl
    refine Eq.trans ?_ h2.symm
    rw [h1, Category.assoc]
  refine ⟨V, f, ((anIso y U (i ≫ g) hig).hom ⟨b⟩).down, ?_, ?_⟩
  · refine (anIso_etHomMap y U (i ≫ g) hig b).trans ?_
    have h1 : (specPoint (Points.proj C B.B b)).hom = (specPoint b).hom ≫ i :=
      specPoint_map (IsScalarTower.toAlgHom ℂ C B.B) b
    rw [← Category.assoc, ← h1]
  · have h1 : cohomologyPullback (anProj C B.B ≫ w) _ q x = 0 :=
      (cohomologyPullback_comp_eq_zero_iff w (anProj C B.B) _ q x).2 hkill'
    rw [← hcomp] at h1
    have h2 : cohomologyPullback (etHomMap y f) _ q x = 0 :=
      cohomologyPullback_eq_zero_of_isoSpace (anIso y U (i ≫ g) hig) _ q _
        ((cohomologyPullback_comp_eq_zero_iff (etHomMap y f) (anIso y U (i ≫ g) hig).hom _ q x).1 h1)
    have h3 := extToAn_map y U (etMap y U) (etMap_apply y U) f (etHomMap y f) (fun _ => rfl)
      (etHomMap_etMap y f) ((cst.{1} (analyticSpace y)).obj M) q ξ
    have h4 : cohomologyPullback (etHomMap y f) _ q (extToH (etMap y U) (freeAb.{1} (secSheaf y U))
        (taut y U (etMap y U) (etMap_apply y U)) ((cst.{1} (analyticSpace y)).obj M) q ξ) = 0 := h2
    rw [h4, map_zero] at h3
    exact (map_eq_zero_iff _ (extToAn_bijective y V (etHomMap y f ≫ etMap y U) (etHomMap_etMap y f)
      ((cst.{1} (analyticSpace y)).obj M) q).1).1 h3

/-- XI 4.5 for `Y` smooth over `ℂ` and constant finite coefficients `M`: a class `ξ` of degree `q ≥ 1` on `U(ℂ)`, with
`U` étale over `Y`, vanishes on an étale neighbourhood of any point `u`. The class is an element of
`Ext^q(ℤ[Φ U], M)`, which is `H^q(U(ℂ), M)` by `extToAn_bijective`. SGA has a locally constant sheaf with finite
fibres instead of `M`. -/
theorem exists_kill_ext [Smooth y] (U : Y.Etale) (M : AddCommGrpCat.{1}) [hM : Finite M] (q : ℕ) (hq : 0 < q)
    (ξ : Ext.{1} (freeAb.{1} (secSheaf y U)) ((cst.{1} (analyticSpace y)).obj M) q)
    (u : ComplexPoints (U.hom ≫ y)) :
    ∃ (V : Y.Etale) (f : V ⟶ U) (v : ComplexPoints (V.hom ≫ y)), etaleHomMap y f v = u ∧
      (Ext.mk₀ (freeMap y f)).comp ξ (zero_add q) = 0 := by
  have hU : Etale U.hom := U.prop
  obtain ⟨n, C, g, hget, c, hg, hc⟩ := exists_etaleAlg_of_smooth (X := U.left) (U.hom ≫ y) u
  obtain ⟨B, b, hb, hkill⟩ := killsClasses n C M hM q hq
    (CategoryTheory.Sheaf.H.map (constIsoAn y U M (anToEt y U g hg)).hom q
      (cohomologyPullback (anToEt y U g hg) _ q
        (extToH (etMap y U) (freeAb.{1} (secSheaf y U)) (taut y U (etMap y U) (etMap_apply y U))
          ((cst.{1} (analyticSpace y)).obj M) q ξ))) c
  obtain ⟨V, f, v, hv, hf⟩ := exists_kill_ext_of y U M q ξ g hg B b hkill
  exact ⟨V, f, v, ComplexPoints.ext (by rw [hv, hb, hc]), hf⟩

end SGA.SGA4.ExposeXI
