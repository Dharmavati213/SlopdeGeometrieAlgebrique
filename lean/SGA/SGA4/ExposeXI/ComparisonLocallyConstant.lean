/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXI.ComparisonTheorem

/-!
# SGA 4, Exposé XI, 4.4 (ii), (iii) and 4.5 for locally constant sheaves

Let `Y` be smooth over `ℂ` and `F` a locally constant sheaf of abelian groups with finite stalks on `Y(ℂ)`.

* `exists_kill_ext_locConst`: XI 4.5. A class of positive degree on `U(ℂ)`, `U` étale over `Y`, with coefficients in
  `F` vanishes on an étale neighbourhood of any given point.
* `isEffaceable_locConst`: XI 4.4 (ii). `R^q ε_* F = 0` for `q > 0`.
* `comparison_bijective`: XI 4.4 (iii). `H^q(Y_ét, ε_* F) → H^q(Y(ℂ), F)` is bijective for all `q`.
-/

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.ComplexPoints
open SGA.SGA1.ExposeXII
open TopCat.SheafCohomology TopCat.SheafH
open Stacks.Cohomology.AbelianColimit (sheafPullback)

namespace SGA.SGA4.ExposeXI

variable {Y : Scheme.{0}} (y : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType y]

/-- If the class on `Spec C` given by `ξ` dies on an étale `C`-algebra, then `ξ` dies on an étale neighbourhood. -/
theorem exists_kill_ext_of_sheaf (U : Y.Etale) (G : AbSh.{1} (analyticSpace y)) (q : ℕ)
    (ξ : Ext.{1} (freeAb.{1} (secSheaf y U)) G q)
    {C : Type} [CommRing C] [Algebra ℂ C] (g : Spec (.of C) ⟶ U.left) [Etale g]
    (hg : g ≫ U.hom ≫ y = specStr C) (B : EtaleAlg C) (b : Points ℂ B.B)
    (hkill : cohomologyPullback (anProj C B.B) _ q
      (cohomologyPullback (anToEt y U g hg) _ q
        (extToH (etMap y U) (freeAb.{1} (secSheaf y U)) (taut y U (etMap y U) (etMap_apply y U))
          G q ξ)) = 0) :
    ∃ (V : Y.Etale) (f : V ⟶ U) (v : ComplexPoints (V.hom ≫ y)),
      (etaleHomMap y f v).hom = (specPoint (Points.proj C B.B b)).hom ≫ g ∧
      (Ext.mk₀ (freeMap y f)).comp ξ (zero_add q) = 0 := by
  let x := extToH (etMap y U) (freeAb.{1} (secSheaf y U)) (taut y U (etMap y U) (etMap_apply y U))
    G q ξ
  let w : An C ⟶ analyticSpace (U.hom ≫ y) := anToEt y U g hg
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
      (cohomologyPullback_comp_eq_zero_iff w (anProj C B.B) _ q x).2 hkill
    rw [← hcomp] at h1
    have h2 : cohomologyPullback (etHomMap y f) _ q x = 0 :=
      cohomologyPullback_eq_zero_of_isoSpace (anIso y U (i ≫ g) hig) _ q _
        ((cohomologyPullback_comp_eq_zero_iff (etHomMap y f) (anIso y U (i ≫ g) hig).hom _ q x).1 h1)
    have h3 := extToAn_map y U (etMap y U) (etMap_apply y U) f (etHomMap y f) (fun _ => rfl)
      (etHomMap_etMap y f) G q ξ
    have h4 : cohomologyPullback (etHomMap y f) _ q (extToH (etMap y U) (freeAb.{1} (secSheaf y U))
        (taut y U (etMap y U) (etMap_apply y U)) G q ξ) = 0 := h2
    rw [h4, map_zero] at h3
    exact (map_eq_zero_iff _ (extToAn_bijective y V (etHomMap y f ≫ etMap y U) (etHomMap_etMap y f)
      G q).1).1 h3

/-- XI 4.5: let `Y` be smooth over `ℂ`, `F` a locally constant sheaf of abelian groups with finite stalks on `Y(ℂ)`, `U`
étale over `Y` and `ξ` a class of degree `q ≥ 1` on `U(ℂ)` with coefficients in `F`. Then `ξ` vanishes on an étale
neighbourhood of any point `u`. Differences from SGA: the class is an element of `Ext^q(ℤ[Φ U], F)`, which is
`H^q(U(ℂ), F)` by `extToAn_bijective`; SGA states the case `U = X`. -/
theorem exists_kill_ext_locConst [Smooth y] (U : Y.Etale) (F : AbSh.{1} (analyticSpace y))
    (hF : IsFiniteLocConst F) (q : ℕ) (hq : 0 < q) (ξ : Ext.{1} (freeAb.{1} (secSheaf y U)) F q)
    (u : ComplexPoints (U.hom ≫ y)) :
    ∃ (V : Y.Etale) (f : V ⟶ U) (v : ComplexPoints (V.hom ≫ y)), etaleHomMap y f v = u ∧
      (Ext.mk₀ (freeMap y f)).comp ξ (zero_add q) = 0 := by
  have hU : Etale U.hom := U.prop
  obtain ⟨n, C, g, hget, c, hg, hc⟩ := exists_etaleAlg_of_smooth (X := U.left) (U.hom ≫ y) u
  obtain ⟨B, b, hb, hkill⟩ := exists_kill_locConst (killsClasses n) C _
    ((hF.pullback (etMap y U)).pullback (anToEt y U g hg)) q hq
    (cohomologyPullback (anToEt y U g hg) _ q
      (extToH (etMap y U) (freeAb.{1} (secSheaf y U)) (taut y U (etMap y U) (etMap_apply y U)) F q ξ)) c
  obtain ⟨V, f, v, hv, hf⟩ := exists_kill_ext_of_sheaf y U F q ξ g hg B b hkill
  exact ⟨V, f, v, ComplexPoints.ext (by rw [hv, hb, hc]), hf⟩

/-- XI 4.4 (ii): `R^q ε_* F = 0` for `q > 0`, for `Y` smooth over `ℂ` and `F` locally constant with finite stalks, in the
form that classes of degree `q` on étale schemes vanish étale locally. -/
theorem isEffaceable_locConst [Smooth y] (F : AnSheaf y) (hF : IsFiniteLocConst F) : IsEffaceable y F :=
  fun q hq U ξ u => exists_kill_ext_locConst y U F hF q hq ξ u

/-- XI 4.4 (iii): for `Y` smooth over `ℂ` and `F` a locally constant sheaf of abelian groups with finite stalks on
`Y(ℂ)`, the canonical map `H^q(Y_ét, ε_* F) → H^q(Y(ℂ), F)` is bijective for all `q`. The map applies the exact functor
`ε^*` and then the counit `ε^* ε_* F → F`. Differences from SGA: `Y` is in universe `0`; `Y(ℂ)` is the space of complex
points, not the site `X_cl`; abelian sheaves are in `Type 1`. -/
theorem comparison_bijective [Smooth y] (F : AnSheaf y) (hF : IsFiniteLocConst F) (q : ℕ) :
    Function.Bijective fun x : Sheaf.H.{1} ((analyticDirectImage y).obj F) q =>
      (Sheaf.H.map ((analyticAdjunction y).counit.app F) q (comparisonMap y ((analyticDirectImage y).obj F) q x) :
        Sheaf.H.{1} F q) := by
  let A : EtSheaf Y := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj
    (AddCommGrpCat.of (ULift.{1} ℤ))
  let τ := (constantSheafIso y).app (AddCommGrpCat.of (ULift.{1} ℤ))
  have h1 := (CategoryTheory.Functor.bijective_mk₀_hom_extComp (C := F) τ.symm q).comp
    (edgeMap_bijective y A q F (isEffaceable_locConst y F hF))
  have h2 : ((fun z => (Ext.mk₀ τ.symm.hom).comp z (zero_add q)) ∘ (edgeMap y A F q)) =
      fun x : Sheaf.H.{1} ((analyticDirectImage y).obj F) q =>
        (Sheaf.H.map ((analyticAdjunction y).counit.app F) q
          (comparisonMap y ((analyticDirectImage y).obj F) q x) : Sheaf.H.{1} F q) := by
    funext x
    rw [comparisonMap_apply, Sheaf.H.map_apply]
    exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
  rw [h2] at h1
  exact h1

end SGA.SGA4.ExposeXI
