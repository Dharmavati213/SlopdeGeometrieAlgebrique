/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SheafExtRestriction
import SGA.Foundations.Cohomology.LocalCohomologySheaf
import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.SupportedSectionsRestriction
import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.QuasicoherentSupportedDegreewise
import StacksFrontier.AlgebraicGeometry.Divisors.EmbeddedPoints.SupportedSectionsQuasicoherent

/-!
# SGA 2, II.2–II.3: the sheaves `ℋⁿ_Z(F)` are quasi-coherent

The functor `Γ_Z` on modules used in Exposé VI (sections whose restriction to the complement of `Z`
is zero) and the Stacks Project's functor of sections with support (sections whose germs outside `Z`
are zero) are isomorphic (`schemeGammaZStacksIso`). So `schemeLocalCohomology Z n` is
`AlgebraicGeometry.Scheme.Modules.localCohomology Z n`, the functor of SGA 2 VIII
(`schemeLocalCohomologyIsoLocalCohomology`), and Stacks 0G7G gives:

* `schemeLocalCohomology_isQuasicoherent` (II.2): `ℋⁿ_Z(F)` is quasi-coherent if `F` is and the
  open immersion `X - Z → X` is quasi-compact;
* `schemeLocalCohomology_isQuasicoherent_of_isLocallyNoetherian` (II.3, closed `Z`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.SheafOfModules.SupportedSections

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

/-- A section is zero on the complement of `Z` if and only if its germs outside `Z` are zero. -/
theorem mem_schemeGammaZ_iff (Z : Closeds X) (F : X.Modules) (U : X.Opens) (s : Γ(F, U)) :
    s ∈ ExposeI.gammaZSections ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) Z U ↔
      (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules F).suppSection U s ⊆
        (Z : Set X) ∩ (U : Set X) := by
  rw [Stacks.Perfect.SupportedSectionsRestriction.suppSection_subset_iff_germ_eq_zero]
  let i : U ⊓ Z.compl ⟶ U := homOfLE inf_le_left
  constructor
  · intro hs x hx hxZ
    have h := TopCat.Presheaf.germ_res_apply F.presheaf i x ⟨hx, hxZ⟩ s
    have hs' : F.presheaf.map i.op s = 0 := hs
    rw [hs', map_zero] at h
    exact h.symm
  · intro h
    change F.presheaf.map i.op s = 0
    refine TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf X.ringCatSheaf).obj F)
      (U ⊓ Z.compl) _ 0 fun x hx => ?_
    rw [map_zero]
    exact (TopCat.Presheaf.germ_res_apply F.presheaf i x hx s).trans (h x hx.1 hx.2)

/-- The functor `Γ_Z` of Exposé VI is the Stacks Project's functor of sections with support. -/
def schemeGammaZStacksIso (Z : Closeds X) :
    schemeGammaZFunctor Z ≅
      Stacks.Perfect.LocalCohomologyExcision.supportedSectionsOn X (Z : Set X) where
  hom :=
    { app F := ⟨PresheafOfModules.homMk
        { app U := AddCommGrpCat.ofHom
            { toFun s := ⟨s.val, (mem_schemeGammaZ_iff Z F U.unop s.val).mp s.property⟩
              map_zero' := rfl
              map_add' _ _ := rfl }
          naturality _ _ _ := rfl }
        (fun _ _ _ => rfl)⟩
      naturality _ _ _ := rfl }
  inv :=
    { app F := ⟨PresheafOfModules.homMk
        { app U := AddCommGrpCat.ofHom
            { toFun s := ⟨s.val, (mem_schemeGammaZ_iff Z F U.unop s.val).mpr s.property⟩
              map_zero' := rfl
              map_add' _ _ := rfl }
          naturality _ _ _ := rfl }
        (fun _ _ _ => rfl)⟩
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `ℋⁿ_Z` of Exposé VI on modules is `Scheme.Modules.localCohomology Z n`, the functor used in
SGA 2 VIII. -/
def schemeLocalCohomologyIsoLocalCohomology (Z : Closeds X) (n : ℕ) :
    schemeLocalCohomology Z n ≅ Scheme.Modules.localCohomology (Z : Set X) n :=
  ExposeI.rightDerivedFunctorIso (schemeGammaZStacksIso Z) n

/-- **II.2**: if `X - Z → X` is quasi-compact (the complement of `Z` is retrocompact) and `F` is
quasi-coherent, then the `ℋⁿ_Z(F)` are quasi-coherent (Stacks 0G7G). -/
theorem schemeLocalCohomology_isQuasicoherent (Z : Closeds X)
    (hZ : IsRetrocompact (Z : Set X)ᶜ) (F : X.Modules) [hF : F.IsQuasicoherent] (n : ℕ) :
    ((schemeLocalCohomology Z n).obj F).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((schemeLocalCohomologyIsoLocalCohomology Z n).app F).symm
    (Stacks.Perfect.SupportedQuasicoherent.isQuasicoherent_rightDerived_supportedSectionsFunctor_obj
      X Z Z.isClosed hZ F hF n)

/-- **II.3 for closed `Z`**: on a locally noetherian scheme the `ℋⁿ_Z(F)` of a quasi-coherent `F`
are quasi-coherent. -/
theorem schemeLocalCohomology_isQuasicoherent_of_isLocallyNoetherian [IsLocallyNoetherian X]
    (Z : Closeds X) (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    ((schemeLocalCohomology Z n).obj F).IsQuasicoherent :=
  schemeLocalCohomology_isQuasicoherent Z
    (Stacks.AlgebraicGeometry.EmbeddedPoints.isRetrocompact_of_isLocallyNoetherian _) F n

end SGA.SGA2.ExposeVI
