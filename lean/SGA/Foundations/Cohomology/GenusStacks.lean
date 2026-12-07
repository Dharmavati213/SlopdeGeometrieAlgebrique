/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.EulerCharacteristic
import SGA.Foundations.Cohomology.ModulesRightDerived
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.CohomologyComparison

/-!
# The two definitions of the genus agree

Let `X` be a scheme over a field `k`. Both this repository and the Stacks library define the genus
of `X` as the dimension of `H¹(X, 𝒪_X)`. They write the cohomology in different ways.

* `AlgebraicGeometry.Scheme.Hom.genus_eq_stacks`: the two numbers are equal.
-/

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Hom

/-- The genus of this repository (`Scheme.Hom.genus`) is the genus of the Stacks library
(`AlgebraicGeometry.genus`). -/
theorem genus_eq_stacks {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    f.genus = AlgebraicGeometry.genus f := by
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let e := Scheme.Modules.H.linearEquivRightDerived M 1
  let i := (structureSheafCohomologyIsoCohomologyOverField k f 1).toLinearEquiv
  rw [AlgebraicGeometry.genus, i.finrank_eq]
  let _ := M.moduleOver f 1 ⊤
  have hφ (r : k) : f.specStructureRingHom r =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom r :=
    DFunLike.congr_fun (comp_appTop_hom_eq_comp_appLE_hom' k f) r
  let j : M.H 1 ≃ₗ[k] cohomologyOverField k f M 1 :=
    { toAddEquiv := e.toAddEquiv
      map_smul' := fun r x ↦ by
        change e (f.specStructureRingHom r • x) =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom r • e x
        rw [map_smul, hφ] }
  exact j.finrank_eq

end AlgebraicGeometry.Scheme.Hom
