/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHomMap
import SGA.Foundations.Analytic.ModulesHomStalk
import SGA.Foundations.Analytic.ModulesCohomology
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Multiplying a module by a function on an open part of its support

Let `C` be a module on a locally ringed space and `O₁`, `O₂` two opens which cover the space, such
that
`C` is zero on `O₁ ∩ O₂`. A function `a` on `O₁` gives an endomorphism of `C`: multiplication by
`a` on
`O₁`, and zero on `O₂` (`exists_cutOff`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {Y : LocallyRingedSpace.{u}} (C : Y.Modules)

/-- A module whose stalks over `W` are zero has no non-zero section over `W`. -/
lemma eq_zero_of_subsingleton_stalk {W : Opens Y} (h : ∀ y ∈ W, Subsingleton (C.presheaf.stalk y))
    (s : C.presheaf.obj (op W)) : s = 0 := by
  refine TopCat.Presheaf.section_ext C.toAbSheaf W _ _ fun y hy ↦ ?_
  have := h y hy
  exact Subsingleton.elim (α := C.presheaf.stalk y) _ _

/-- Multiplication by a function on an open, as a local endomorphism. -/
def mulOn {O : Opens Y} (a : Y.presheaf.obj (op O)) : HomOn C C O :=
  a • ((homOnTopEquiv (M := C) (N := C)).symm (𝟙 C)).restrict le_top

/-- **Cutting off**: if `C` is zero on `O₁ ∩ O₂` and `O₁`, `O₂` cover the space, then there is an
endomorphism of `C` which is multiplication by `a` at the points of `O₁`. -/
theorem exists_cutOff (O₁ O₂ : Opens Y) (hO : ∀ y : Y, y ∈ O₁ ∨ y ∈ O₂)
    (hC : ∀ y ∈ O₁, y ∈ O₂ → Subsingleton (C.presheaf.stalk y)) (a : Y.presheaf.obj (op O₁)) :
    ∃ F : C ⟶ C, ∀ (y : Y) (hy : y ∈ O₁) (t : C.presheaf.stalk y),
      stalkMap F y t = Y.presheaf.germ O₁ y hy a • t := by
  let U : ULift.{u} Bool → Opens Y := fun b ↦ cond b.down O₁ O₂
  let sf : ∀ b, (sheafHom C C).presheaf.obj (op (U b)) := fun b ↦
    match b with
    | ⟨true⟩ => mulOn C a
    | ⟨false⟩ => (0 : HomOn C C O₂)
  have hzero : ∀ {W : Opens Y} (hW₁ : W ≤ O₁) (hW₂ : W ≤ O₂) (φ ψ : HomOn C C W), φ = ψ := by
    intro W hW₁ hW₂ φ ψ
    refine HomOn.ext (funext fun V ↦ funext fun hV ↦ LinearMap.ext fun m ↦ ?_)
    have h := eq_zero_of_subsingleton_stalk C (W := V) fun y hy ↦ hC y (hW₁ (hV hy)) (hW₂ (hV hy))
    rw [h (φ.app V hV m), h (ψ.app V hV m)]
  have hsf : TopCat.Presheaf.IsCompatible (sheafHom C C).presheaf U sf := by
    rintro ⟨b⟩ ⟨b'⟩
    cases b <;> cases b'
    · rfl
    · exact hzero (W := O₂ ⊓ O₁) inf_le_right inf_le_left _ _
    · exact hzero (W := O₁ ⊓ O₂) inf_le_left inf_le_right _ _
    · rfl
  obtain ⟨S, hS, -⟩ := TopCat.Sheaf.existsUnique_gluing' (sheafHom C C).toAbSheaf U ⊤
    (fun b ↦ homOfLE le_top) (fun y _ ↦ by
      rcases hO y with h | h
      · exact Opens.mem_iSup.mpr ⟨⟨true⟩, h⟩
      · exact Opens.mem_iSup.mpr ⟨⟨false⟩, h⟩) sf hsf
  let F : C ⟶ C := sheafHomTopEquiv (M := C) (N := C) S
  refine ⟨F, fun y hy t ↦ ?_⟩
  obtain ⟨W, hWO, hyW, m, rfl⟩ := C.presheaf.exists_le_germ_eq t hy
  refine (stalkMap_germ F y W hyW m).trans ?_
  have h₁ : F.val.app (op W) m =
      Y.presheaf.map (homOfLE hWO).op a • (show moduleSectionsObj C W from m) := by
    have h₂ : HomOn.restrict (M := C) (N := C) (S : HomOn C C ⊤) (le_top : O₁ ≤ ⊤) = mulOn C a :=
      hS ⟨true⟩
    exact congrArg (fun φ : HomOn C C O₁ ↦ φ.app W hWO m) h₂
  refine (congrArg (C.presheaf.germ W y hyW) h₁).trans ?_
  refine (germ_smul C y W hyW _ m).trans ?_
  rw [Y.presheaf.germ_res_apply]

end AlgebraicGeometry.LocallyRingedSpace.Modules
