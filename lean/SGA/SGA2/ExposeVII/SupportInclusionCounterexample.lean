/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.LocalCohomologyColimit
import SGA.SGA2.ExposeVII.EmptySupportCounterexample

/-!
# SGA 2, VII.1.6: the remark in the proof is false as printed

The proof of VII.1.6 says: if a closed set `Z` contains `Y ∩ Supp(F)`, then `ℰxtⁱ_Z(F, G)` and `ℰxtⁱ_Y(F, G)` are isomorphic. This
is false: take `Y = ∅`, `Z = X`, `F = G = 𝒪_X` and `i = 0` (`exists_not_nonempty_iso_of_inter_subset`).

The remark is true if `Z ∩ Supp(F) = Y ∩ Supp(F)`. This is `schemeClosedExtCongrIso`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

variable (X : Scheme.{u})

/-- The structure sheaf, as a module. -/
abbrev structureModule : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- `ℋom(𝒪_X, G) ≅ G`. -/
def homStructureModuleIso : schemeHomFunctor (structureModule X) ≅ 𝟭 X.Modules :=
  schemeHomUnitIso (X := X)

/-- `ℰxt⁰_X(𝒪_X, G) ≅ G`. -/
def schemeClosedExtTopUnitZeroIso :
    schemeClosedExt (structureModule X) ⊤ 0 ≅ 𝟭 X.Modules :=
  schemeClosedExtTopIso (structureModule X) 0 ≪≫
    ExposeI.rightDerivedFunctorIso (homStructureModuleIso X) 0 ≪≫
      (𝟭 X.Modules).rightDerivedZeroIsoSelf

/-- The structure sheaf of a nonempty scheme is not zero. -/
theorem not_isZero_unit [Nonempty X] : ¬ IsZero (SheafOfModules.unit X.ringCatSheaf : X.Modules) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hid : 𝟙 (SheafOfModules.unit X.ringCatSheaf : X.Modules) = 0 := (IsZero.iff_id_eq_zero _).mp h
  have h1 : (1 : X.presheaf.obj (op ⊤)) = 0 := congrArg
    (fun a : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ SheafOfModules.unit X.ringCatSheaf =>
      (a.val.app (op ⊤)) (1 : X.presheaf.obj (op ⊤))) hid
  have h2 := congrArg (X.presheaf.germ ⊤ x trivial).hom h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- The remark in the proof of VII.1.6 is false as printed, on every nonempty scheme: there are coherent modules `F`, `G` and closed sets
`Y`, `Z` with `Y ∩ Supp(F) ⊆ Z`, such that `ℰxt⁰_Z(F, G)` and `ℰxt⁰_Y(F, G)` are not isomorphic. -/
theorem exists_not_nonempty_iso_of_inter_subset [Nonempty X] :
    ∃ (F G : X.Modules) (_ : F.IsFinitePresentation) (_ : G.IsFinitePresentation) (Y Z : Closeds X),
      (Y : Set X) ∩ schemeModuleSupport F ⊆ Z ∧
        ¬ Nonempty ((schemeClosedExt F Z 0).obj G ≅ (schemeClosedExt F Y 0).obj G) := by
  let O : X.Modules := structureModule X
  have hO : O.IsFinitePresentation := isFinitePresentation_unit_modules
  refine ⟨O, O, hO, hO, ⊥, ⊤, fun _ _ => trivial, ?_⟩
  rintro ⟨e⟩
  have hz : IsZero ((schemeClosedExt O ⊥ 0).obj O) := isZero_schemeClosedExt_bot O O 0
  exact not_isZero_unit X ((hz.of_iso e).of_iso ((schemeClosedExtTopUnitZeroIso X).app O).symm)

end SGA.SGA2.ExposeVII
