/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Topology.Sheaves.Modules.SupportedSectionsAdjunction
import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZeroExact

/-!
# SGA 2, Exposé I, 1.7: 1.3 and 1.4 for modules on a ringed space

`X` is a ringed space and `Z` is a locally closed subset of `X`: `V` is an open subset of `X`, and `Z` is
closed in `V`. The sheaf of rings on `Z` is `i⁻¹𝒪_X`, where `i : Z → X` is the inclusion.

* `moduleLowerShriek`, `moduleUpperShriek`: the functors `i_!` and `i^!`;
* `moduleShriekAdjunction`: 1.3, the adjunction between `i_!` and `i^!`;
* `injective_moduleUpperShriek`: 1.4, the functor `i^!` preserves injective modules;
* `moduleShriekUnitHomEquiv`: the first formula of 1.6, `Γ_Z(F) = Hom(i_!𝒪_Z, F)`.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction Stacks.SheafOfModules.SupportedSections

noncomputable section

namespace SGA.SGA2.ExposeI

variable (X : RingedSpace.{u, u}) (V : Opens X.carrier)

/-- The ringed space `(V, 𝒪_X|_V)`, for an open subset `V` of `X`. -/
abbrev openRingedSpace : RingedSpace.{u, u} :=
  SheafedSpace.restrict X V.isOpenEmbedding

/-- The restriction of modules to `V`. -/
def moduleRestrictOpen : ModuleSheaves X ⥤ ModuleSheaves (openRingedSpace X V) :=
  ExtensionByZeroModules.jStar V (structureSheafRing X)

/-- The extension by zero of modules on `V`. -/
def moduleExtendOpen : ModuleSheaves (openRingedSpace X V) ⥤ ModuleSheaves X :=
  ExtensionByZeroModules.jShriek V (structureSheafRing X)

/-- The adjunction between the extension by zero and the restriction to `V`. -/
def moduleExtendOpenAdjunction : moduleExtendOpen X V ⊣ moduleRestrictOpen X V :=
  ExtensionByZeroModules.jShriekAdjunction V (structureSheafRing X)

variable (Z : Set (openRingedSpace X V).carrier) (hZ : IsClosed Z)

/-- The ringed space `(Z, i⁻¹𝒪_X)`, for a closed subset `Z` of the open subset `V`. -/
abbrev locallyClosedRingedSpace : RingedSpace.{u, u} :=
  RingedSpace.inverseImage (openRingedSpace X V) (ClosedImmersionSheaves.closedSubsetInclusion Z)

/-- The closed inclusion `Z → V`. -/
abbrev locallyClosedToOpen : locallyClosedRingedSpace X V Z ⟶ openRingedSpace X V :=
  RingedSpace.inverseImageProjection (openRingedSpace X V)
    (ClosedImmersionSheaves.closedSubsetInclusion Z)

/-- I.1.7, the functor `i_!` for modules: the direct image from `Z` to `V`, then the extension by zero from
`V` to `X`. -/
def moduleLowerShriek : ModuleSheaves (locallyClosedRingedSpace X V Z) ⥤ ModuleSheaves X :=
  modulePushforward (locallyClosedToOpen X V Z) ⋙ moduleExtendOpen X V

/-- I.1.7, the functor `i^!` for modules: the restriction to `V`, then the module on `Z` of the sections with
support in `Z`. -/
def moduleUpperShriek : ModuleSheaves X ⥤ ModuleSheaves (locallyClosedRingedSpace X V Z) :=
  moduleRestrictOpen X V ⋙ supportedSectionsOnClosedFunctor (openRingedSpace X V) Z hZ

/-- I.1.7, the analogue of 1.3 for modules: `Hom(i_!(G), F) = Hom(G, i^!(F))`, for a locally closed subset `Z`
of a ringed space `X`. -/
def moduleShriekAdjunction : moduleLowerShriek X V Z ⊣ moduleUpperShriek X V Z hZ :=
  (modulePushforward_supportedSectionsOnClosed_adjunction (openRingedSpace X V) Z hZ).comp
    (moduleExtendOpenAdjunction X V)

/-- I.1.7, the analogue of (1.5) for modules: the direct image to `V` of `i^!(F)` is the sheaf of the sections of
`F|_V` with support in `Z`. -/
def moduleUpperShriekPushforwardIso :
    moduleUpperShriek X V Z hZ ⋙ modulePushforward (locallyClosedToOpen X V Z) ≅
      moduleRestrictOpen X V ⋙ supportedSectionsFunctor (openRingedSpace X V) Z :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (moduleRestrictOpen X V)
    (supportedSectionsOnClosedFunctor_comp_modulePushforward_iso (openRingedSpace X V) Z hZ)

instance : (moduleExtendOpen X V).PreservesMonomorphisms :=
  inferInstanceAs (ExtensionByZeroModules.jShriek V (structureSheafRing X)).PreservesMonomorphisms

instance : (modulePushforward (locallyClosedToOpen X V Z)).PreservesMonomorphisms := by
  have : (modulePushforward (locallyClosedToOpen X V Z)).IsRightAdjoint :=
    pushforward_structureSheafHom_isRightAdjoint _
  infer_instance

/-- I.1.7: the functor `i_!` for modules preserves monomorphisms. -/
instance preservesMonomorphisms_moduleLowerShriek :
    (moduleLowerShriek X V Z).PreservesMonomorphisms := by
  unfold moduleLowerShriek
  infer_instance

/-- I.1.7, the analogue of 1.4 for modules: if `F` is an injective module, then `i^!(F)` is injective. -/
theorem injective_moduleUpperShriek (F : ModuleSheaves X) [Injective F] :
    Injective ((moduleUpperShriek X V Z hZ).obj F) :=
  Injective.injective_of_adjoint (moduleShriekAdjunction X V Z hZ) F

/-- The elements of the sheaf of sections with support in `Z`, over all of `V`. -/
def supportedSectionsTopEquiv (F : ModuleSheaves X) :
    ((modulePushforward (locallyClosedToOpen X V Z)).obj
        ((moduleUpperShriek X V Z hZ).obj F)).val.obj (op ⊤) ≃
      { s : ((moduleRestrictOpen X V).obj F).val.obj (op ⊤) //
        (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules
          ((moduleRestrictOpen X V).obj F)).suppSection ⊤ s ⊆ Z } :=
  (((SheafOfModules.evaluation (structureSheafRing (openRingedSpace X V)) (op ⊤)).mapIso
    ((moduleUpperShriekPushforwardIso X V Z hZ).app F)).toLinearEquiv.toEquiv).trans
    ((Equiv.ofInjective _ ((supportedSectionsSheaf Z ((moduleRestrictOpen X V).obj F)).2.2.1
      (op ⊤))).trans (Equiv.subtypeEquivRight fun s =>
        (mem_supportedSectionsSheafι_range_iff Z ((moduleRestrictOpen X V).obj F) (op ⊤) s).trans
          (by simp)))

/-- The sections of a module on a ringed space are its sections over the whole space. -/
def moduleSectionsTopEquiv {Y : RingedSpace.{u, u}} (M : ModuleSheaves Y) :
    M.sections ≃ M.val.obj (op ⊤) where
  toFun s := s.val (op ⊤)
  invFun m := PresheafOfModules.sectionsMk
    (fun W => M.val.map (homOfLE le_top : W.unop ⟶ ⊤).op m)
    (fun W W' g => by
      rw [← PresheafOfModules.map_comp_apply]
      rfl)
  left_inv s := Subtype.ext (funext fun W =>
    PresheafOfModules.sections_property s (homOfLE le_top : W.unop ⟶ ⊤).op)
  right_inv m := by
    refine (M.val.congr_map_apply (f := (homOfLE le_top : (⊤ : Opens Y.carrier) ⟶ ⊤).op)
      (g := 𝟙 (op (⊤ : Opens Y.carrier))) rfl m).trans ?_
    simp only [PresheafOfModules.map_id]
    rfl

/-- I.1.7, the analogue of the first formula of 1.6 for modules: `Γ_Z(F) = Hom(i_!(𝒪_Z), F)`, where
`𝒪_Z = i⁻¹𝒪_X` and `Γ_Z(F)` is the set of the sections of `F` over `V` with support in `Z`. -/
def moduleShriekUnitHomEquiv (F : ModuleSheaves X) :
    ((moduleLowerShriek X V Z).obj
        (SheafOfModules.unit (structureSheafRing (locallyClosedRingedSpace X V Z))) ⟶ F) ≃
      { s : ((moduleRestrictOpen X V).obj F).val.obj (op ⊤) //
        (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules
          ((moduleRestrictOpen X V).obj F)).suppSection ⊤ s ⊆ Z } :=
  ((moduleShriekAdjunction X V Z hZ).homEquiv _ F).trans
    (((moduleUpperShriek X V Z hZ).obj F).unitHomEquiv.trans
      ((moduleSectionsTopEquiv _).trans (supportedSectionsTopEquiv X V Z hZ F)))

end SGA.SGA2.ExposeI
