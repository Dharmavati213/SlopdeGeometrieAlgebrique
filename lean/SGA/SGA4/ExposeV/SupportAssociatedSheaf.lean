/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.AbelianHigherDirectImageSheafification
import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
import SGA.SGA4.ExposeV.SupportSheaves

/-!
# SGA 4 V 6.4 (2): the sheaves `ℋ^q_Z` as associated sheaves

`(C, J)` is a small site, and `Z` is the closed complement of an object `U` of its topos.
Coefficients are abelian sheaves. For an object `X` of `C`, the group `H^q_Z(X, F)` is
`Ext^q(i_* i^* ℤ[X], F)` (6.3.7).

* `supportCohomologyPresheaf`: the presheaf of 6.4 (2).
* `nonempty_supportCohomologyPresheaf_iso`: its value at `X` is `H^q_Z(X, F)`.
* `localCohomologySheafIso`: 6.4 (2), the sheaf of this presheaf is `ℋ^q_Z(F)`.
-/

universe w

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology

namespace SGA.SGA4.ExposeV

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} (U : Sheaf J (Type w))

/-- The sections with support in the closed part, as a functor to presheaves. -/
noncomputable abbrev supportSections : Sheaf J AddCommGrpCat.{w} ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{w}) :=
  supportFunctor U ⋙ sheafToPresheaf J AddCommGrpCat.{w}

instance : PreservesFiniteLimits (supportFunctor U) :=
  have : PreservesLimitsOfSize.{0, 0} (supportFunctor U) := (supportAdj
      U).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

instance : (supportSections U).Additive :=
  have : (sheafToPresheaf J AddCommGrpCat.{w}).Additive := inferInstance
  inferInstance

/-- V.6.4 (2): the presheaf `X ↦ H^q_Z(X, F)`, as a derived functor. -/
noncomputable abbrev supportCohomologyPresheaf (q : ℕ) :
    Sheaf J AddCommGrpCat.{w} ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{w}) :=
  (supportSections U).rightDerived q

/-- The value of the presheaf at `X` is `H^q_Z(X, F) = Ext^q(i_* i^* ℤ[X], F)`, naturally in `F`.
(Only that an isomorphism exists; nothing is said about maps in `X`.) -/
theorem nonempty_supportCohomologyPresheaf_iso [HasExt.{w} (Sheaf J AddCommGrpCat.{w})] (q : ℕ)
    (X : C) : Nonempty (supportCohomologyPresheaf U q ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X) ≅
        extFunctorObj.{w} ((closedRestriction U).obj
          ((Presheaf.freeAbelianSheaf J).obj (yoneda.obj X))) q) := by
  let G : Sheaf J AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} :=
    supportSections U ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X)
  have : PreservesFiniteLimits G := comp_preservesFiniteLimits _ _
  have : G.Additive :=
    have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryProducts _
    Functor.additive_of_preservesBinaryBiproducts _
  let α : G ≅ preadditiveCoyoneda.obj (op ((closedRestriction U).obj
      ((Presheaf.freeAbelianSheaf J).obj (yoneda.obj X)))) :=
    Functor.isoWhiskerLeft (supportFunctor U)
      (ModuleSheafCohomology.evaluationRepresentation J X) ≪≫
    homCompIso (supportAdj U) ((Presheaf.freeAbelianSheaf J).obj (yoneda.obj X))
  obtain ⟨e⟩ := ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived G _ α q
  have : ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X)).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  exact ⟨(Functor.rightDerivedCompIso (supportSections U)
    ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X)) q).symm ≪≫ e.symm⟩

/-- V.6.4 (2): `ℋ^q_Z(F)` is the sheaf associated with the presheaf `X ↦ H^q_Z(X, F)`. Abelian
sheaves on a small site. -/
noncomputable def localCohomologySheafIso (q : ℕ) :
    (supportFunctor U).rightDerived q ≅
      supportCohomologyPresheaf U q ⋙ presheafToSheaf J AddCommGrpCat.{w} :=
  have : (presheafToSheaf J AddCommGrpCat.{w}).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  let e : supportSections U ⋙ presheafToSheaf J AddCommGrpCat.{w} ≅ supportFunctor U :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (supportFunctor U) (sheafificationNatIso J AddCommGrpCat.{w}).symm ≪≫
      (supportFunctor U).rightUnitor
  (Functor.rightDerivedIsoOfNatIso e q).symm ≪≫
    Functor.rightDerivedCompIso (supportSections U) (presheafToSheaf J AddCommGrpCat.{w}) q

end SGA.SGA4.ExposeV
