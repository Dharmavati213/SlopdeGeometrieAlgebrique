/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperCohomologicalDimension.Devissage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedBelowDerivedDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionHigherDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSiteTorsionDirectImage
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorSingleRightDerived
import StacksFrontier.CategoryTheory.Triangulated.OperationsOnFullSubcategories

/-!
# SGA 4 X 2.2, step 3: the Leray spectral sequence when only two rows are nonzero

Let `j : Y ⟶ X` be a morphism of schemes and `F` an abelian sheaf on `Y_ét` with `R^q j_* F = 0` for `q ≥ 2`.
If `H^{n+2}(X, j_* F) = 0`, the edge map `H^{n+1}(Y, F) ⟶ H^n(X, R¹j_* F)` is onto. This file proves the
consequence needed for the lower bound of SGA 4 X 2.2: if `H^n(X, R¹j_* F) ≠ 0`, then `H^{n+1}(Y, F) ≠ 0`
(`nontrivial_sheafH_succ_of_nontrivial_rightDerived_one`).

The proof uses the derived category, not the spectral sequence. `M = Rj_*(F[0])` has cohomology `j_* F` in
degree `0`, `R¹j_* F` in degree `1`, and nothing else. In the truncation triangle
`τ_{<1} M ⟶ M ⟶ τ_{≥1} M ⟶ (τ_{<1} M)[1]`, the first object is `j_* F` in degree `0` and the third is
`R¹j_* F` in degree `1`. And `H^{n+1}(X, M) = H^{n+1}(Y, F)`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA4.ExposeX

variable {X Y : Scheme.{u}}

/-- `H^p` does not see isomorphisms of sheaves, up to subsingleton. -/
lemma subsingleton_sheafH_congr {A B : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (e : A ≅ B)
    (p : ℕ) : Subsingleton (Sheaf.H.{u + 1} A p) ↔ Subsingleton (Sheaf.H.{u + 1} B p) := by
  rw [subsingleton_sheafH_iff_etaleDerivedCohomology.{u, 0} X A p,
    subsingleton_sheafH_iff_etaleDerivedCohomology.{u, 0} X B p]
  exact (Iso.homCongr (Iso.refl _) ((DerivedCategory.singleFunctor _ 0).mapIso e)).subsingleton_congr

/-- `H^{p+1}(X, A[-1])` is `H^p(X, A)`, up to subsingleton. -/
lemma subsingleton_etaleDerivedCohomology_singleFunctor_one_iff
    (A : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (p : ℕ) :
    Subsingleton (etaleDerivedCohomology.{u, 0} X ((p : ℤ) + 1) ((DerivedCategory.singleFunctor _ 1).obj A)) ↔
      Subsingleton (Sheaf.H.{u + 1} A p) := by
  rw [subsingleton_sheafH_iff_etaleDerivedCohomology.{u, 0} X A p]
  let e : ((DerivedCategory.singleFunctor _ 1).obj A)⟦(1 : ℤ)⟧ ≅ (DerivedCategory.singleFunctor _ 0).obj A :=
    ((DerivedCategory.singleFunctors _).shiftIso 1 0 1 (by lia)).app A
  exact (etaleDerivedCohomologyShiftEquiv.{u, 0} X p _).toEquiv.subsingleton_congr.symm.trans
    (Iso.homCongr (Iso.refl _) e).subsingleton_congr

/-- **The two-row Leray spectral sequence.** Let `j : Y ⟶ X` and `F` be an abelian sheaf on `Y_ét` with
`R^q j_* F = 0` for `q ≥ 2` and `H^{n+2}(X, j_* F) = 0`. If `H^n(X, R¹j_* F) ≠ 0`, then `H^{n+1}(Y, F) ≠ 0`. -/
theorem nontrivial_sheafH_succ_of_nontrivial_rightDerived_one (j : Y ⟶ X)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ)
    (h₂ : ∀ q : ℕ, 2 ≤ q → IsZero (((smallEtaleDirectImageAb.{u + 1} j).rightDerived q).obj F))
    (h₀ : Subsingleton (Sheaf.H.{u + 1} ((smallEtaleDirectImageAb.{u + 1} j).obj F) (n + 2)))
    (h₁ : Nontrivial (Sheaf.H.{u + 1} (((smallEtaleDirectImageAb.{u + 1} j).rightDerived 1).obj F) n)) :
    Nontrivial (Sheaf.H.{u + 1} F (n + 1)) := by
  let C := Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}
  let t := DerivedCategory.TStructure.t (C := C)
  let H (i : ℤ) := DerivedCategory.homologyFunctor C i
  let M := (etaleAbelianDerivedDirectImage.{u, 0} j).obj ((DerivedCategory.singleFunctor _ 0).obj F)
  -- the cohomology sheaves of `M` are the higher direct images
  have eH (q : ℕ) : (H q).obj M ≅ ((smallEtaleDirectImageAb.{u + 1} j).rightDerived q).obj F :=
    (Stacks.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived _ _
      (etaleAbelianDerivedDirectImageUnit.{u, 0} j) Stacks.DerivedFunctor.exists_quasiIso_isKInjective q).app F
  have hM : M.IsGE 0 := isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} j _ 0 inferInstance
  have hT := t.triangleLTGE_distinguished 1 M
  -- `A = τ_{<1} M` is `j_* F` in degree `0`
  let A := (t.truncLT 1).obj M
  have hιA (i : ℤ) (hi : i < 1) : IsIso ((H i).map ((t.truncLTι 1).app M)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncLTι 1 i hi M
  have hA₀ : A.IsGE 0 := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    have := hιA i (by lia)
    exact ((DerivedCategory.isGE_iff M 0).1 hM i hi).of_iso (asIso ((H i).map ((t.truncLTι 1).app M)))
  have hA₁ : A.IsLE 0 := t.isLE_truncLT_obj M 1 0
  obtain ⟨Y₀, ⟨eA⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE A 0
  have fY₀ : Y₀ ≅ (smallEtaleDirectImageAb.{u + 1} j).obj F := by
    have := hιA 0 (by lia)
    exact ((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app Y₀).symm ≪≫ (H 0).mapIso eA.symm ≪≫
      asIso ((H 0).map ((t.truncLTι 1).app M)) ≪≫ eH 0 ≪≫
      (Functor.rightDerivedZeroIsoSelf (smallEtaleDirectImageAb.{u + 1} j)).app F
  -- `B = τ_{≥1} M` is `R¹j_* F` in degree `1`
  let B := (t.truncGE 1).obj M
  have hπB (i : ℤ) (hi : 1 ≤ i) : IsIso ((H i).map ((t.truncGEπ 1).app M)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ 1 i hi M
  have hB₁ : B.IsLE 1 := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    have := hπB i (by lia)
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = q := ⟨i.toNat, by lia⟩
    exact ((h₂ q (by lia)).of_iso (eH q)).of_iso (asIso ((H q).map ((t.truncGEπ 1).app M))).symm
  obtain ⟨Y₁, ⟨eB⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE B 1
  have fY₁ : Y₁ ≅ ((smallEtaleDirectImageAb.{u + 1} j).rightDerived 1).obj F := by
    have := hπB 1 le_rfl
    exact ((DerivedCategory.singleFunctorCompHomologyFunctorIso C 1).app Y₁).symm ≪≫ (H 1).mapIso eB.symm ≪≫
      (asIso ((H 1).map ((t.truncGEπ 1).app M))).symm ≪≫ eH 1
  -- if `H^{n+1}(Y, F) = 0`, then `H^{n+1}(X, M) = 0`, then `H^{n+1}(X, B) = 0`
  by_contra hF
  rw [not_nontrivial_iff_subsingleton, subsingleton_sheafH_iff_etaleDerivedCohomology.{u, 0} Y F (n + 1)] at hF
  have hM' : Subsingleton (etaleDerivedCohomology.{u, 0} X ((n : ℤ) + 1) M) :=
    (etaleDerivedCohomologyDirectImageEquiv.{u, 0} j ((n : ℤ) + 1) _).toEquiv.subsingleton_congr.2 hF
  have hA' : Subsingleton (etaleDerivedCohomology.{u, 0} X ((n : ℤ) + 1) (A⟦(1 : ℤ)⟧)) := by
    refine (etaleDerivedCohomologyShiftEquiv.{u, 0} X ((n : ℤ) + 1) A).toEquiv.subsingleton_congr.2 ?_
    refine (Iso.homCongr (Iso.refl _) eA).subsingleton_congr.2 ?_
    have h₀' := (subsingleton_sheafH_congr fY₀ (n + 2)).2 h₀
    exact (subsingleton_sheafH_iff_etaleDerivedCohomology.{u, 0} X Y₀ (n + 2)).1 h₀'
  have hB' : Subsingleton (etaleDerivedCohomology.{u, 0} X ((n : ℤ) + 1) B) := by
    refine ⟨fun y y' ↦ ?_⟩
    have hy (z : etaleDerivedCohomology.{u, 0} X ((n : ℤ) + 1) B) : z = 0 := by
      obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₃ _ hT z (@Subsingleton.elim _ hA' _ _)
      rw [hx, show x = 0 from @Subsingleton.elim _ hM' x 0]
      exact zero_comp
    rw [hy y, hy y']
  have hY₁ := (subsingleton_etaleDerivedCohomology_singleFunctor_one_iff Y₁ n).1
    ((Iso.homCongr (Iso.refl _) eB).subsingleton_congr.1 hB')
  exact not_subsingleton _ ((subsingleton_sheafH_congr fY₁ n).1 hY₁)

end SGA.SGA4.ExposeX
