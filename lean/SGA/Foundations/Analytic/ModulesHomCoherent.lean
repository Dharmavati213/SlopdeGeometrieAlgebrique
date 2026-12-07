/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHomExact
import SGA.Foundations.Analytic.ModulesHomMap
import SGA.Foundations.Analytic.StructureSheafCoherentStacksClosure
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomSlice

/-!
# The sheaf Hom of two coherent modules is coherent

On a locally ringed space `X` with coherent structure sheaf, `ℋom(M, N)` is of finite presentation
when `M` and `N` are (`LocallyRingedSpace.Modules.isFinitePresentation_sheafHom`, Stacks Tag 01CQ).
The proof compares the sheaf Hom of this repository with the one of the Stacks library
(`sheafHomStacksIso`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X : LocallyRingedSpace.{u}}

lemma isSheaf_structureRingPresheaf (X : LocallyRingedSpace.{u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf X.presheaf) :=
  X.ringCatSheaf.property

/-- The sheaf Hom of the Stacks library, as a module on `X`. -/
abbrev stacksSheafHom (M N : X.Modules) : X.Modules :=
  Stacks.SheafOfModules.sheafHom X.presheaf (isSheaf_structureRingPresheaf X) M N

/-- A section of the sheaf Hom of this repository is a section of the one of the Stacks library. -/
def homOnStacksEquiv (M N : X.Modules) (U : (Opens X)ᵒᵖ) :
    (sheafHom M N).val.obj U ≃ₗ[X.ringCatSheaf.obj.obj U] (stacksSheafHom M N).val.obj U :=
  LinearEquiv.mk
    { toFun := fun φ ↦ (homOnOverEquiv (M := M) (N := N) U.unop φ).val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun f ↦ (homOnOverEquiv (M := M) (N := N) U.unop).symm ⟨f⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The sheaf Hom of this repository is the one of the Stacks library. -/
def sheafHomStacksIso (M N : X.Modules) : sheafHom M N ≅ stacksSheafHom M N :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ (homOnStacksEquiv M N U).toModuleIso)
      (fun {_ _} i ↦ by ext φ; rfl))

/-- **Stacks 01CQ**: over a coherent structure sheaf, the sheaf Hom of two modules of finite
presentation is of finite presentation. -/
theorem isFinitePresentation_sheafHom
    [Stacks.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf)] (M N : X.Modules)
    [M.IsFinitePresentation] [N.IsFinitePresentation] :
    (sheafHom M N).IsFinitePresentation := by
  have : Stacks.SheafOfModules.IsCoherent N := isCoherent_of_isFinitePresentation N
  have h := Stacks.SheafOfModules.sheafHom_isCoherent X.presheaf
    (isSheaf_structureRingPresheaf X) M N
  have h' := (Stacks.SheafOfModules.isCoherent_iff_isFinitePresentation X.ringCatSheaf _).mp h
  exact @isFinitePresentation_of_iso X (stacksSheafHom M N) _ (sheafHomStacksIso M N).symm h'

end AlgebraicGeometry.LocallyRingedSpace.Modules
