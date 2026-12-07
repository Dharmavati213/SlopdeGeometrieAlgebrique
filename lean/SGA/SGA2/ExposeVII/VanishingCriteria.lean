/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SupportedExtSupport
import SGA.SGA2.ExposeVI.LocalCohomologyQuasicoherent
import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme

/-!
# SGA 2, VII.1.2: vanishing of `ℋⁱ_Y(G)` and of `ℰxtⁱ_Z(F, G)`

On a locally noetherian scheme, for `G` quasi-coherent and `Z`, `S` closed with `Z ∩ S = Y`, the
vanishing of `ℋⁱ_Y(G)` for `i < n` is equivalent to that of `ℰxtⁱ_Z(F, G)` for `i < n` with one
coherent `F` of support `S`, or with every coherent `F` whose support lies in `S`, and to that of
`ℰxtⁱ_Y(F, G)` for `i < n` and every coherent `F` (`vanishing_tfae`). When it holds,
`ℰxtⁿ_{Z'}(F, G) ≅ ℰxtⁿ_Y(F, G) ≅ ℋom(F, ℋⁿ_Y(G))` whenever `Z'` and `Y` meet `Supp F` in the same
set (`schemeClosedExtCongrIso` and `closedExtIsoHomLocalCohomology`); this holds for every module
`F`, coherent or not.

SGA's integer `n` is a natural number here; for negative `n` all conditions are empty. The proof
does not use VII.1.1.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

set_option backward.isDefEq.respectTransparency false

/-- The derived functors of a functor with zero values are zero. -/
theorem isZero_rightDerived_of_isZero {C D : Type*} [Category C] [Category D] [Abelian C]
    [Abelian D] [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive] (h : ∀ A, IsZero (F.obj A))
    (n : ℕ) (A : C) : IsZero ((F.rightDerived n).obj A) := by
  let I := injectiveResolution A
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj F n)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ (h (I.cocomplex.X n))

variable {X : Scheme.{u}}

/-- `Γ_∅ = 0`. -/
theorem isZero_schemeGammaZ_of_isEmpty (Z : Closeds X) (hZ : (Z : Set X) = ∅) (F : X.Modules) :
    IsZero ((schemeGammaZFunctor Z).obj F) := by
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  ext U s
  apply Subtype.ext
  exact moduleGammaZSheaf_section_eq_zero X.ringCatSheaf Z F (U := U)
    (fun x _ hx => (hZ ▸ hx : x ∈ (∅ : Set X))) s

/-- The support of `ℋⁿ_Z(F)` lies in `Z` (compare I.2.7). -/
theorem schemeModuleSupport_schemeLocalCohomology_subset (Z : Closeds X) (F : X.Modules) (n : ℕ) :
    schemeModuleSupport ((schemeLocalCohomology Z n).obj F) ⊆ Z := by
  intro x hx
  by_contra hxZ
  let U : X.Opens := Z.compl
  have hU : IsZero ((Scheme.Modules.restrictFunctor U.ι).obj
      ((schemeLocalCohomology Z n).obj F)) := by
    refine IsZero.of_iso ?_ ((schemeLocalCohomologyRestrictIso U.ι Z n).app F)
    refine isZero_rightDerived_of_isZero _ (fun A => isZero_schemeGammaZ_of_isEmpty _ ?_ A) n _
    ext y
    exact ⟨fun hy => y.2 hy, fun hy => hy.elim⟩
  have hs : schemeModuleSupport (((schemeLocalCohomology Z n).obj F).restrict U.ι) =
      U.ι ⁻¹' schemeModuleSupport ((schemeLocalCohomology Z n).obj F) :=
    schemeModuleSupport_restrict U.ι _
  have hx' : (⟨x, hxZ⟩ : U) ∈ U.ι ⁻¹' schemeModuleSupport ((schemeLocalCohomology Z n).obj F) := hx
  rw [← hs] at hx'
  have hsub : Subsingleton ((((schemeLocalCohomology Z n).obj F).restrict U.ι).presheaf.stalk
      (⟨x, hxZ⟩ : U)) := by
    have h0 : IsZero ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf).obj
        (((schemeLocalCohomology Z n).obj F).restrict U.ι)) :=
      (SheafOfModules.toSheaf U.toScheme.ringCatSheaf).map_isZero hU
    exact AddCommGrpCat.isZero_iff_subsingleton.mp
      ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mp h0 _)
  exact not_nontrivial_iff_subsingleton.mpr hsub hx'

/-- On a locally noetherian scheme every closed subset is the support of a coherent module (the
structure sheaf of its reduced subscheme). -/
theorem exists_coherent_support_eq [IsLocallyNoetherian X] (S : Closeds X) :
    ∃ F : X.Modules, F.IsFinitePresentation ∧ schemeModuleSupport F = S := by
  let I := Scheme.IdealSheafData.vanishingIdeal S
  let F : X.Modules := (Scheme.Modules.pushforward I.subschemeι).obj (Stacks.Ample.unitModule _)
  have hc : F.IsCoherent :=
    Stacks.Chow.isCoherent_pushforwardStructureSheaf I.subschemeι
  refine ⟨F, (Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_iff_isFinitePresentation
    F).mp hc, ?_⟩
  have h1 : SheafOfModules.supp F = Set.range I.subschemeι :=
    Stacks.Chow.supp_pushforwardStructureSheaf I.subschemeι
  have h2 : schemeModuleSupport F = SheafOfModules.supp F :=
    Set.ext fun x => (SheafOfModules.mem_supp_iff_nontrivial_stalk F x).symm
  rw [h2, h1, Scheme.IdealSheafData.range_subschemeι]
  rfl

/-- `ℋom(F, H) = 0` as a module exactly when it is zero as a sheaf of groups. -/
theorem isZero_moduleSheafHomAb_of_isZero (F H : X.Modules)
    (h : IsZero ((schemeHomFunctor F).obj H)) :
    IsZero (moduleSheafHomAb (R := X.ringCatSheaf) (Opens.grothendieckTopology X) F H) :=
  (SheafOfModules.toSheaf X.ringCatSheaf).map_isZero h

section VanishingCriterion

variable [IsLocallyNoetherian X] (Y : Closeds X) (G : X.Modules) [G.IsQuasicoherent] (n : ℕ)

/-- The induction step (ii) ⇒ (i) of VII.1.2: if `ℋⁱ_Y(G) = 0` for `i < n`, if `F` is coherent with
`Z ∩ Supp F = Y` and `ℰxtⁿ_Z(F, G) = 0`, then `ℋⁿ_Y(G) = 0`. -/
theorem isZero_schemeLocalCohomology_of_isZero_closedExt
    (h : ∀ i < n, IsZero ((schemeLocalCohomology Y i).obj G)) (F : X.Modules)
    [F.IsFinitePresentation] (Z : Closeds X) (hZ : (Z : Set X) ∩ schemeModuleSupport F = Y)
    (hF : IsZero ((schemeClosedExt F Z n).obj G)) :
    IsZero ((schemeLocalCohomology Y n).obj G) := by
  have hYF : (Y : Set X) ∩ schemeModuleSupport F = Y := by
    rw [← hZ, Set.inter_assoc, Set.inter_self]
  have e := (schemeClosedExtCongrIso F (hZ.trans hYF.symm) n).app G
  have h0 : IsZero ((schemeHomFunctor F).obj ((schemeLocalCohomology Y n).obj G)) :=
    hF.of_iso (e ≪≫ schemeClosedExtIsoHom F G Y n h).symm
  have := schemeLocalCohomology_isQuasicoherent_of_isLocallyNoetherian Y G n
  refine VII_1_3_locallyNoetherian F _ (isZero_moduleSheafHomAb_of_isZero F _ h0) ?_
  refine (schemeModuleSupport_schemeLocalCohomology_subset Y G n).trans ?_
  intro x hx
  exact (hYF.symm ▸ hx : x ∈ (Y : Set X) ∩ schemeModuleSupport F).2

/-- **SGA 2 VII.1.2**: let `X` be locally noetherian, `G` quasi-coherent, `Z` and `S` closed with
`Z ∩ S = Y`, and `n` a natural number (SGA: an integer). The following are equivalent:

* (i) `ℋⁱ_Y(G) = 0` for `i < n`;
* (ii) some coherent `F` of support `S` has `ℰxtⁱ_Z(F, G) = 0` for `i < n`;
* (iii) every coherent `F` with support in `S` has `ℰxtⁱ_Z(F, G) = 0` for `i < n`;
* (iv) every coherent `F` has `ℰxtⁱ_Y(F, G) = 0` for `i < n`.

For the isomorphisms that SGA adds, see `closedExtIsoHomLocalCohomology`. -/
theorem vanishing_tfae (Z S : Closeds X) (hZS : (Z : Set X) ∩ S = Y) :
    List.TFAE [
      ∀ i < n, IsZero ((schemeLocalCohomology Y i).obj G),
      ∃ F : X.Modules, F.IsFinitePresentation ∧ schemeModuleSupport F = S ∧
        ∀ i < n, IsZero ((schemeClosedExt F Z i).obj G),
      ∀ F : X.Modules, F.IsFinitePresentation → schemeModuleSupport F ⊆ S →
        ∀ i < n, IsZero ((schemeClosedExt F Z i).obj G),
      ∀ F : X.Modules, F.IsFinitePresentation →
        ∀ i < n, IsZero ((schemeClosedExt F Y i).obj G)] := by
  tfae_have 1 → 4 := fun h F _ i hi => schemeClosedExt_isZero_of_lt F G Y n h i hi
  tfae_have 4 → 3 := fun h F hF hS i hi => by
    refine (h F hF i hi).of_iso ((schemeClosedExtCongrIso F ?_ i).app G)
    ext x
    refine ⟨fun hx => ⟨hZS ▸ ⟨hx.1, hS hx.2⟩, hx.2⟩, fun hx => ⟨?_, hx.2⟩⟩
    exact (hZS.symm ▸ hx.1 : x ∈ (Z : Set X) ∩ S).1
  tfae_have 3 → 2 := fun h => by
    obtain ⟨F, hF, hS⟩ := exists_coherent_support_eq S
    exact ⟨F, hF, hS, h F hF hS.subset⟩
  tfae_have 2 → 1 := by
    rintro ⟨F, hF, hS, h⟩
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      exact isZero_schemeLocalCohomology_of_isZero_closedExt Y G i
        (fun j hj => ih j hj (hj.trans hi)) F Z (hS.symm ▸ hZS) (h i hi)
  tfae_finish

/-- **SGA 2 VII.1.2, last part**: if `ℋⁱ_Y(G) = 0` for `i < n`, and the closed subsets `Z'` and `Y`
meet `Supp F` in the same set, then `ℰxtⁿ_{Z'}(F, G) ≅ ℋom(F, ℋⁿ_Y(G))`. SGA asks `F` to be coherent
and `X` locally noetherian, which is not needed. For `Z' = Y` this is the second isomorphism of SGA;
the first is `schemeClosedExtCongrIso`. -/
def closedExtIsoHomLocalCohomology {X : Scheme.{u}} (Y : Closeds X) (G : X.Modules) (n : ℕ)
    (h : ∀ i < n, IsZero ((schemeLocalCohomology Y i).obj G)) (F : X.Modules) (Z' : Closeds X)
    (hZ' : (Z' : Set X) ∩ schemeModuleSupport F = (Y : Set X) ∩ schemeModuleSupport F) :
    (schemeClosedExt F Z' n).obj G ≅
      (schemeHomFunctor F).obj ((schemeLocalCohomology Y n).obj G) :=
  (schemeClosedExtCongrIso F hZ' n).app G ≪≫ schemeClosedExtIsoHom F G Y n h

end VanishingCriterion

end SGA.SGA2.ExposeVII
