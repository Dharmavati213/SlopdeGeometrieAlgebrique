/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.RelativeCohomologySequence

/-!
# SGA 2, I.2.9: the relative cohomology sequence is natural in the sheaf

The three maps of the sequence
`H_Z^n(X, F) → H^n(X, F) → H^n(X - Z, F) → H_Z^{n+1}(X, F)`
commute with the maps induced by a map of sheaves `F ⟶ G`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TopCat Abelian

namespace SGA.SGA2.ExposeI

variable {X : TopCat.{u}} (Z : Closeds X) {F G : Sheaf AddCommGrpCat.{u} X} (φ : F ⟶ G) (n : ℕ)

set_option backward.isDefEq.respectTransparency false

/-- The map on the cohomology of the complement of `Z` induced by a map of sheaves. -/
def complementCohomologyMap :
    H (restrictToOpen F Z.compl) n →+ H (restrictToOpen G Z.compl) n :=
  CategoryTheory.Sheaf.H.map.{u} ((iShriek_open Z.compl).map φ) n

/-- **I.2.9**, natural in `F`: the map `H_Z^n(X, F) → H^n(X, F)`. -/
theorem relativeSupportMap_naturality (x : H_Z Z F n) :
    relativeSupportMap Z G n (H_Z_map Z φ n x) =
      CategoryTheory.Sheaf.H.map.{u} φ n (relativeSupportMap Z F n x) :=
  (Ext.mk₀ (constantToClosedSupport Z)).comp_assoc_of_third_deg_zero x (Ext.mk₀ φ) (zero_add n) |>.symm

/-- **I.2.9**, natural in `F`: the map `H^n(X, F) → H^n(X - Z, F)`. -/
theorem relativeRestriction_naturality (x : H F n) :
    relativeRestriction Z G n (CategoryTheory.Sheaf.H.map.{u} φ n x) =
      complementCohomologyMap Z φ n (relativeRestriction Z F n x) := by
  refine Eq.trans ?_ (openSupportExtEquiv_naturality Z.compl φ n _)
  refine congrArg (openSupportExtEquiv Z.compl G n) ?_
  exact ((Ext.mk₀ (zZX_openToConstant Z.compl)).comp_assoc_of_third_deg_zero x (Ext.mk₀ φ)
    (zero_add n)).symm

/-- **I.2.9**, natural in `F`: the map `H^n(X - Z, F) → H_Z^{n+1}(X, F)`. -/
theorem relativeBoundary_naturality (x : H (restrictToOpen F Z.compl) n) :
    relativeBoundary Z G n (complementCohomologyMap Z φ n x) =
      H_Z_map Z φ (n + 1) (relativeBoundary Z F n x) := by
  obtain ⟨y, rfl⟩ := (openSupportExtEquiv Z.compl F n).surjective x
  have h : complementCohomologyMap Z φ n (openSupportExtEquiv Z.compl F n y) =
      openSupportExtEquiv Z.compl G n (y.comp (Ext.mk₀ φ) (add_zero n)) :=
    (openSupportExtEquiv_naturality Z.compl φ n y).symm
  have hF : ∀ (E : Sheaf AddCommGrpCat.{u} X) (z : Ext.{u} (zZX_open Z.compl) E n),
      relativeBoundary Z E n (openSupportExtEquiv Z.compl E n z) =
        (constantSupportSequence_shortExact Z).extClass.comp z (Nat.add_comm 1 n) := fun E z =>
    congrArg ((constantSupportSequence_shortExact Z).extClass.precomp E (Nat.add_comm 1 n))
      ((openSupportExtEquiv Z.compl E n).symm_apply_apply z)
  rw [h, hF, hF]
  exact ((constantSupportSequence_shortExact Z).extClass.comp_assoc_of_third_deg_zero y (Ext.mk₀ φ)
    (Nat.add_comm 1 n)).symm

end SGA.SGA2.ExposeI
