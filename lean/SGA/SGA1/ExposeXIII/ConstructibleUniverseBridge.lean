/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/FiniteLocallyConstant/MainstreamRepresentability.lean
-- They were changed for this repository.
import SGA.SGA1.ExposeXIII.LocallyConstantSheaves
import SGA.Foundations.Etale.ConstructibleSets
import SGA.Foundations.Etale.UniverseLift
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.MainstreamRepresentability
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.DenseSubsite

/-!
# Constructible sheaves of sets in two universes

This repository writes étale sheaves of sets with values in `Type u` (`Scheme.IsConstructibleSheaf`,
`Scheme.IsLocallyConstantFiniteSheaf`). The Stacks library writes them with values in `Type (u + 1)`
(`Stacks.EtaleCohomology.IsConstructibleEtaleSetSheaf`, `Stacks.ConstantSheaf.IsFiniteLocallyConstant`).
This file shows that the notions agree, through the universe lift `Scheme.etaleSheafULift`.

* `isLocallyConstantFiniteSheaf_iff_isFiniteLocallyConstant`: for any scheme `X`.
* `isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf`: for `X` quasi-compact and quasi-separated.

Both sides of the first statement are the sheaves represented by finite étale `X`-schemes: this is
`exists_etaleYoneda_iso` here, and Stacks 03RV in the Stacks library. The second statement then
follows from the description of constructible sheaves by stratifications (Stacks 095E, 09YR).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme (etalePullback etaleSheafULift etaleYoneda IsConstructibleSheaf IsLocallyConstantFiniteSheaf
  isLocallyConstantFiniteSheaf_etaleYoneda etalePullbackULiftMate)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X : Scheme.{u}}

/-- The sheaf represented by a finite étale `X`-scheme, lifted to `Type (u + 1)`, is locally constant
with finite values in the sense of the Stacks library. -/
theorem isFiniteLocallyConstant_uliftYoneda (V : X.Etale) [IsFinite V.hom] :
    Stacks.ConstantSheaf.IsFiniteLocallyConstant X.smallEtaleTopology
      (X.smallEtaleTopology.uliftYoneda.{u + 1}.obj V) := by
  let B := BigEtaleSite.containing X
  have hXB : B.Contains X := BigEtaleSite.contains_containing X
  let G := SmallEtale.toEtaleSite B X hXB
  rw [SmallEtale.isFiniteLocallyConstant_iff_toEtaleSite B X hXB]
  -- `V` is the image of an object `U` of the bounded site
  have hVe : Etale V.hom := V.prop
  obtain ⟨U, hUfin, ⟨i⟩⟩ := Stacks.EtaleCohomology.exists_smallSiteObject_of_finiteEtale B (B.obj X hXB)
    (Over.mk V.hom) ‹IsFinite V.hom› hVe
  let iV : G.obj U ≅ V := MorphismProperty.Comma.isoMk ((Over.forget _).mapIso i) (Iso.refl _) (Over.w i.hom)
  -- the restriction of `uliftYoneda (G.obj U)` is `uliftYoneda U`
  let push := G.sheafPushforwardContinuous (Type (u + 1)) (SmallEtale.topology B X hXB) X.smallEtaleTopology
  let hG : G.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful G
  let e : push.obj (X.smallEtaleTopology.uliftYoneda.{u + 1}.obj (G.obj U)) ≅
      (SmallEtale.topology B X hXB).uliftYoneda.{u + 1}.obj U :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
      (fun W => (Equiv.ulift.trans (hG.homEquiv.symm.trans Equiv.ulift.symm)).toIso)
      (fun {W W'} g => by
        ext ⟨a⟩
        apply ULift.ext
        apply hG.map_injective
        show G.map (hG.preimage (G.map g.unop ≫ a)) = G.map (g.unop ≫ hG.preimage a)
        rw [hG.map_preimage, G.map_comp, hG.map_preimage]))
  exact Stacks.EtaleCohomology.isFiniteLocallyConstant_of_finiteEtaleRepresentable B (B.obj X hXB) _
    ⟨U, hUfin, ⟨push.mapIso (X.smallEtaleTopology.uliftYoneda.mapIso iV).symm ≪≫ e ≪≫
      (Stacks.EtaleCohomology.sheafifiedYonedaIsoUliftYoneda _ U).symm⟩⟩

/-- A sheaf of sets is locally constant with finite values (in `Type u`) if and only if its lift to
`Type (u + 1)` is locally constant with finite values in the sense of the Stacks library. -/
theorem isLocallyConstantFiniteSheaf_iff_isFiniteLocallyConstant (F : Sheaf X.smallEtaleTopology (Type u)) :
    IsLocallyConstantFiniteSheaf F ↔
      Stacks.ConstantSheaf.IsFiniteLocallyConstant X.smallEtaleTopology ((etaleSheafULift X).obj F) := by
  constructor
  · intro hF
    obtain ⟨V, hV, ⟨i⟩⟩ := exists_etaleYoneda_iso hF
    exact Stacks.ConstantSheaf.isFiniteLocallyConstant_congr _ ((etaleSheafULift X).mapIso i)
      (hF := isFiniteLocallyConstant_uliftYoneda V)
  · intro hF
    obtain ⟨V, hV, ⟨i⟩⟩ :=
      Stacks.EtaleCohomology.exists_isFinite_iso_uliftYoneda_of_isFiniteLocallyConstant ((etaleSheafULift X).obj F)
    let e : F ≅ (etaleYoneda X).obj V :=
      (fullyFaithfulSheafCompose X.smallEtaleTopology fullyFaithfulULiftFunctor.{u + 1, u}).preimageIso i
    exact (isLocallyConstantFiniteSheaf_etaleYoneda V).of_iso e.symm

/-- The same along a morphism `j : T ⟶ X`: the inverse image of `F` is locally constant with finite
values if and only if the inverse image of its lift is. -/
theorem isLocallyConstantFiniteSheaf_etalePullback_iff {T : Scheme.{u}} (j : T ⟶ X) (F : Sheaf X.smallEtaleTopology (Type u)) :
    IsLocallyConstantFiniteSheaf ((etalePullback j).obj F) ↔
      Stacks.ConstantSheaf.IsFiniteLocallyConstant T.smallEtaleTopology
        ((Stacks.EtaleCohomology.smallEtaleInverseImage.{u, 0} j).obj ((etaleSheafULift X).obj F)) := by
  rw [isLocallyConstantFiniteSheaf_iff_isFiniteLocallyConstant]
  let e := asIso ((etalePullbackULiftMate j (Stacks.EtaleCohomology.smallEtaleInverseImageAdjunction.{u, 0} j)).natTrans.app F)
  exact ⟨fun h ↦ Stacks.ConstantSheaf.isFiniteLocallyConstant_congr _ e.symm (hF := h),
    fun h ↦ Stacks.ConstantSheaf.isFiniteLocallyConstant_congr _ e (hF := h)⟩

/-- Let `X` be quasi-compact and quasi-separated. A sheaf of sets `F` on the small étale site of `X`
is constructible (in `Type u`) if and only if its lift to `Type (u + 1)` is constructible in the sense
of the Stacks library. -/
theorem isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf [CompactSpace X] [QuasiSeparatedSpace X]
    (F : Sheaf X.smallEtaleTopology (Type u)) :
    IsConstructibleSheaf F ↔ Stacks.EtaleCohomology.IsConstructibleEtaleSetSheaf ((etaleSheafULift X).obj F) := by
  rw [Stacks.EtaleCohomology.isConstructibleEtaleSetSheaf_iff_stratification]
  constructor
  · rintro ⟨n, Z, i, hi, hc, hd, hcov, hlc⟩
    exact ⟨n, Z, i, hi, hc, fun a b hab ↦ hd hab, hcov,
      fun a ↦ (isLocallyConstantFiniteSheaf_etalePullback_iff (i a) F).1 (hlc a)⟩
  · rintro ⟨n, T, j, hj, hc, hd, hcov, hlc⟩
    exact ⟨n, T, j, hj, hc, fun a b hab ↦ hd a b hab, hcov,
      fun a ↦ (isLocallyConstantFiniteSheaf_etalePullback_iff (j a) F).2 (hlc a)⟩

end SGA.SGA1.ExposeXIII
