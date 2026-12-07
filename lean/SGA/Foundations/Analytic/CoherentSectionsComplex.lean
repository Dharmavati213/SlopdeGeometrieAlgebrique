/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CoherentCohomology
import SGA.Foundations.Analytic.ModulesStalk
import Mathlib.Analysis.Complex.Basic

/-!
# The complex vector spaces of sections and stalks of an `𝒪_X`-module

Let `X` be a locally ringed space with a `ℂ`-structure `s : X ⟶ Spec ℂ` (for instance a complex
analytic space) and `M` an `𝒪_X`-module. The ring map `ℂ → Γ(X, 𝒪_X)` of `s`
(`LocallyRingedSpace.structureRingHom`) makes the sections `M(W)` and the stalks `M_y` complex
vector spaces (`Modules.sectionsComplexModule`, `Modules.stalkComplexModule`, definitions to be
used as local instances). Restrictions and germs are `ℂ`-linear, and multiplication by the
constant `c` is the endomorphism `M.smulHom (structureRingHom s c)` used to define the
`ℂ`-structure of the cohomology `Hⁿ(X, M)` (`LocallyRingedSpace.Modules.cohomologyModule`).
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X : LocallyRingedSpace.{0}} (s : X ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of ℂ))

/-- The constants `ℂ → 𝒪_X(W)` of a `ℂ`-structure `s : X ⟶ Spec ℂ`. -/
def complexToSections (W : Opens X) : ℂ →+* X.presheaf.obj (op W) :=
  (X.presheaf.map (homOfLE le_top).op).hom.comp (structureRingHom s)

/-- The constants `ℂ → 𝒪_{X,y}` of a `ℂ`-structure `s : X ⟶ Spec ℂ`. -/
def complexToStalk (y : X) : ℂ →+* X.presheaf.stalk y :=
  (X.presheaf.germ ⊤ y trivial).hom.comp (structureRingHom s)

lemma complexToSections_map {W W' : Opens X} (h : W' ≤ W) (c : ℂ) :
    X.presheaf.map (homOfLE h).op (complexToSections s W c) = complexToSections s W' c := by
  simp only [complexToSections, RingHom.comp_apply]
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  rfl

lemma germ_complexToSections (W : Opens X) (y : X) (hy : y ∈ W) (c : ℂ) :
    X.presheaf.germ W y hy (complexToSections s W c) = complexToStalk s y c := by
  simp only [complexToSections, complexToStalk, RingHom.comp_apply]
  exact X.presheaf.germ_res_apply (homOfLE le_top) y hy _

variable (M : X.Modules)

/-- The complex vector space structure of the sections `M(W)` induced by `s`: `c` acts as the
restriction to `W` of the global section `structureRingHom s c` of `𝒪_X`. -/
abbrev sectionsComplexModule (W : Opens X) : Module ℂ (M.toAbSheaf.obj.obj (op W)) :=
  Module.compHom (M.val.obj (op W)) (complexToSections s W)

/-- The complex vector space structure of the stalk `M_y` induced by `s`. -/
abbrev stalkComplexModule (y : X) : Module ℂ (M.presheaf.stalk y) :=
  Module.compHom (M.presheaf.stalk y) (complexToStalk s y)

lemma complex_smul_def {W : Opens X} (c : ℂ) (x : M.toAbSheaf.obj.obj (op W)) :
    letI := sectionsComplexModule s M W
    c • x = (show M.val.obj (op W) from complexToSections s W c • (show M.val.obj (op W) from x)) :=
  rfl

/-- Restrictions of sections are `ℂ`-linear. -/
lemma map_complex_smul {W W' : Opens X} (h : W' ≤ W) (c : ℂ) (x : M.toAbSheaf.obj.obj (op W)) :
    letI := sectionsComplexModule s M W
    letI := sectionsComplexModule s M W'
    M.toAbSheaf.obj.map (homOfLE h).op (c • x) = c • M.toAbSheaf.obj.map (homOfLE h).op x := by
  have key := PresheafOfModules.map_smul M.val (homOfLE h).op (complexToSections s W c)
    (show M.val.obj (op W) from x)
  erw [complexToSections_map s h c] at key
  exact key

/-- Germs of sections are `ℂ`-linear. -/
lemma germ_complex_smul {W : Opens X} (y : X) (hy : y ∈ W) (c : ℂ)
    (x : M.toAbSheaf.obj.obj (op W)) :
    letI := sectionsComplexModule s M W
    letI := stalkComplexModule s M y
    M.presheaf.germ W y hy (c • x) = c • M.presheaf.germ W y hy x := by
  revert x
  change ∀ x : M.val.obj (op W), M.presheaf.germ W y hy (complexToSections s W c • x) =
    complexToStalk s y c • M.presheaf.germ W y hy x
  intro x
  rw [germ_smul, germ_complexToSections]

/-- Multiplication by the constant `c` is the scalar multiplication by `c`. -/
lemma smulHom_structureRingHom_app (c : ℂ) {W : Opens X} (x : M.toAbSheaf.obj.obj (op W)) :
    letI := sectionsComplexModule s M W
    (M.smulHom (structureRingHom s c)).hom.app (op W) x = c • x :=
  rfl

end AlgebraicGeometry.LocallyRingedSpace.Modules
