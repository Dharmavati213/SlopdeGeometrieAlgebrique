/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmoothBaseChange/SmoothLimitBaseChangeReduction.lean
-- They were changed for this repository.
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.BaseChangeAllDegrees
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SmoothLimitBaseChangeReduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.SeparableExtensionHigherBaseChange

/-!
# Base change along a limit of étale schemes

Let `S'` be the limit of an inverse system of schemes `S_i` which are étale over `S`, with affine
transition morphisms. Let `f : X ⟶ S` be quasi-compact and quasi-separated. Then direct images along
`f` commute with the base change `S' ⟶ S`, for all abelian étale sheaves
(`isIso_higherBaseChangeMapAb_of_etaleLimit`) and for all complexes of such sheaves which are bounded
below (`isIso_smallEtaleDerivedBaseChangeAb_of_etaleLimit`). No condition on torsion is needed.

The proof follows the one of the Stacks library for limits of smooth schemes (Stacks 0F09).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Etale

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedIndexing.commShiftRightDerivedFunctorPlus
attribute [local instance] Stacks.DerivedIndexing.isTriangulated_rightDerivedFunctorPlus

namespace Stacks.EtaleCohomology.EtaleLimitBaseChange

open LimitBaseChange LimitHigherDirectImage SmallEtaleLimitCohomology in
/-- Base change along a limit of étale schemes, for higher direct images of abelian sheaves. -/
theorem isIso_higherBaseChangeMapAb_of_etaleLimit
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] {S : Scheme.{u}}
    (D : Iᵒᵖ ⥤ Scheme.{u}) (p : D ⟶ (Functor.const Iᵒᵖ).obj S) (hp : ∀ i, Etale (p.app i))
    (haff : ∀ ⦃i j : Iᵒᵖ⦄ (a : i ⟶ j), IsAffineHom (D.map a)) (c : Cone D) (hc : IsLimit c)
    (g : c.pt ⟶ S) (hg : ∀ i, c.π.app i ≫ p.app i = g) {X X' : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (f' : X' ⟶ c.pt) (g' : X' ⟶ X)
    (sq : IsPullback f' g' g f) (q : ℕ) (G : Sheaf (smallEtaleTopology X) Ab.{u + 1}) :
    IsIso ((higherBaseChangeMapAb g f f' g' sq.w q).app G) := by
  have : IsConnected Iᵒᵖ := IsCofiltered.isConnected _
  have : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a) := fun a => haff a
  have : ∀ (Y : Scheme.{u}) {i j : Iᵒᵖ} (a : i ⟶ j),
      IsAffineHom (((Functor.const Iᵒᵖ).obj Y).map a) :=
    fun Y _ _ _ => inferInstanceAs (IsAffineHom (𝟙 Y))
  have : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom ((baseChangeDiagram D p f).map a) :=
    fun a => isAffineHom_baseChangeDiagram_map D p f a
  have : ∀ i : Iᵒᵖ, QuasiCompact (((Functor.const Iᵒᵖ).map f).app i) :=
    fun _ => inferInstanceAs (QuasiCompact f)
  have : ∀ i : Iᵒᵖ, QuasiSeparated (((Functor.const Iᵒᵖ).map f).app i) :=
    fun _ => inferInstanceAs (QuasiSeparated f)
  have hw : ∀ j, (f' ≫ c.π.app j) ≫ p.app j = g' ≫ f := fun j => by
    rw [Category.assoc, hg j, sq.w]
  have hcY : IsLimit (Cone.mk X' (baseChangeProjection D p f c.π f' g' hw)) :=
    isLimit_of_isPullback_stages (isPullback_baseChangeStage D p f) sq hg
      (baseChangeProjection_comp_structureMap D p f c.π f' g' hw)
      (baseChangeProjection_comp_horizontal D p f c.π f' g' hw) hc
  have hs : ∀ {i j : Iᵒᵖ} (a : i ⟶ j),
      (fun _ => 𝟙 X : ∀ i : Iᵒᵖ, ((Functor.const Iᵒᵖ).obj X).obj i ⟶ X) i =
        ((Functor.const Iᵒᵖ).obj X).map a ≫
          (fun _ => 𝟙 X : ∀ i : Iᵒᵖ, ((Functor.const Iᵒᵖ).obj X).obj i ⟶ X) j :=
    fun _ => (Category.id_comp _).symm
  have hsc : ∀ i : Iᵒᵖ, 𝟙 X = conePi (constCone Iᵒᵖ X) i ≫ 𝟙 X := fun _ =>
    (Category.id_comp _).symm
  obtain ⟨hcompat, hpres⟩ := (isColimitPresentation_iff _ _ _).mp
    (isColimitPresentation_pullbackSystem (c := constCone Iᵒᵖ X) G (fun _ => 𝟙 X) hs (𝟙 X) hsc)
  have key := isIso_higherBaseChangeMapAb_of_isLimit p ((Functor.const Iᵒᵖ).map f)
    (baseChangeHorizontal D p f) (baseChangeStructureMap D p f) g f f' g'
    (isPullback_baseChangeStage D p f) hc (isLimitConstCone Iᵒᵖ S) (isLimitConstCone Iᵒᵖ X)
    hcY (fun i => (Category.comp_id _).trans (hg i).symm)
    (fun i => (Category.comp_id _).trans (Category.id_comp _).symm) (fun i =>
      (baseChangeProjection_comp_horizontal D p f c.π f' g' hw i).symm)
    (fun i => (Category.comp_id _).trans
      (baseChangeProjection_comp_structureMap D p f c.π f' g' hw i).symm) q _
    (pullbackSystem G (fun _ => 𝟙 X) hs) _ (fun a => (isCompatibleFamily_iff _ _ _).mp hcompat a)
    hpres
    (fun i => by
      have : Etale (p.app i) := hp i
      exact SmoothBaseChange.isIso_higherBaseChangeMapAb_of_etale
        SmoothBaseChange.etaleLocalHigherBaseChange (p.app i) _ _ _
        (isPullback_baseChangeStage D p f i) _ q)
  exact (NatTrans.isIso_app_iff_of_iso (higherBaseChangeMapAb g f f' g' sq.w q)
    ((etaleAbelianInverseImageIdIso X).app G)).mp key

/-- Base change along a limit of étale schemes, for complexes of abelian sheaves which are bounded
below. -/
theorem isIso_smallEtaleDerivedBaseChangeAb_of_etaleLimit
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] {S : Scheme.{u}}
    (D : Iᵒᵖ ⥤ Scheme.{u}) (p : D ⟶ (Functor.const Iᵒᵖ).obj S) (hp : ∀ i, Etale (p.app i))
    (haff : ∀ ⦃i j : Iᵒᵖ⦄ (a : i ⟶ j), IsAffineHom (D.map a)) (c : Cone D) (hc : IsLimit c)
    (g : c.pt ⟶ S) (hg : ∀ i, c.π.app i ≫ p.app i = g) {X X' : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (f' : X' ⟶ c.pt) (g' : X' ⟶ X)
    (sq : IsPullback f' g' g f)
    (E : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    IsIso ((smallEtaleDerivedBaseChangeAb g f f' g' sq.w).app E) := by
  have := commShift_smallEtaleDerivedBaseChangeAb g f f' g' sq.w
  obtain ⟨a, ha⟩ := E.property
  have : E.IsGE a := (DerivedCategory.Plus.isGE_ι_obj_iff E a).mp ha
  refine DerivedCategory.Plus.isIso_app_of_isGE_of_isIso_app_single
    (smallEtaleDerivedBaseChangeAb g f f' g' sq.w) ?_ ?_ E a inferInstance fun n => ?_
  · intro L m hL
    have := hL
    have := (smallEtalePushforwardAb f).isGE_rightDerivedFunctorPlus_obj L m
    exact (smallEtalePullbackAb g).isGE_rightDerivedFunctorPlus_obj _ m
  · intro L m hL
    have := hL
    have := (smallEtalePullbackAb g').isGE_rightDerivedFunctorPlus_obj L m
    exact (smallEtalePushforwardAb f').isGE_rightDerivedFunctorPlus_obj _ m
  · exact (BaseChangeOverField.isIso_smallEtaleDerivedBaseChangeAb_app_single_iff g f f' g' sq.w
      _).2 fun q => isIso_higherBaseChangeMapAb_of_etaleLimit D p hp haff c hc g hg f f' g' sq q _

end Stacks.EtaleCohomology.EtaleLimitBaseChange
