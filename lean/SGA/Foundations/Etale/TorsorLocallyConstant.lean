/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocallyConstant
import SGA.Foundations.Etale.TorsorEtale

/-!
# Torsors under a locally constant sheaf of groups

Let `G` be a sheaf of groups on the small étale site of `X` and `P` a `G`-torsor.

* `nonempty_etaleRestrictTorsor_iso_trivial`: a section of `P` over an étale `V ⟶ X` makes `P` trivial on
  `V`.
* `Torsor.isLocallyConstantFiniteSheaf`: if `G` is locally constant with finite values, so is `P`.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

variable {X V : Scheme.{u}} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))

include hG in
lemma isSheaf_etaleRestrictGroup (v : V ⟶ X) [Etale v] :
    Presieve.IsSheaf V.smallEtaleTopology ((Etale.map v).op ⋙ G ⋙ CategoryTheory.forget GrpCat) :=
  (Etale.map v).op_comp_isSheaf_of_isSheaf_type _ hG

/-- `V`, as an étale `X`-scheme, is the image of the final object of its own étale site. -/
noncomputable def Etale.mapTopIso (v : V ⟶ X) [Etale v] : (Etale.map v).obj (Etale.top V) ≅ Etale.mk v :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 V ≫ v = 𝟙 V ≫ v
    rfl)

/-- A torsor is trivial on an étale `V ⟶ X` if and only if it has a section over `V`. -/
theorem nonempty_etaleRestrictTorsor_iso_trivial_iff (P : Torsor X.smallEtaleTopology G) (v : V ⟶ X)
    [Etale v] : Nonempty (etaleRestrictTorsor v P ≅
        Torsor.trivial V.smallEtaleTopology ((Etale.map v).op ⋙ G) (isSheaf_etaleRestrictGroup hG v)) ↔
      Nonempty (P.obj.obj (op (Etale.mk v))) := by
  rw [Torsor.nonempty_iso_trivial_iff_of_isTerminal (Etale.isTerminalTop V)]
  exact (P.obj.mapIso (Etale.mapTopIso v).op).symm.toEquiv.nonempty_congr

/-- On an étale `V ⟶ X` over which the torsor `P` has a section, `P` is isomorphic to the group `G` as a
sheaf of sets. -/
theorem nonempty_etalePullback_torsor_iso (P : Torsor X.smallEtaleTopology G) (v : V ⟶ X) [Etale v]
    (h : Nonempty (P.obj.obj (op (Etale.mk v)))) :
    Nonempty ((etalePullback v).obj P.toSheaf ≅
      (etalePullback v).obj ⟨G ⋙ CategoryTheory.forget GrpCat, (isSheaf_iff_isSheaf_of_type _ _).2 hG⟩) := by
  obtain ⟨e⟩ := (nonempty_etaleRestrictTorsor_iso_trivial_iff hG P v).2 h
  exact ⟨(etalePullbackIsoRestrict v).app _ ≪≫
    (ObjectProperty.isoMk _ ((sheafToPresheaf _ _).mapIso (Torsor.forget.mapIso e)) :
      (etaleRestrict v).obj P.toSheaf ≅ (etaleRestrict v).obj
        ⟨G ⋙ CategoryTheory.forget GrpCat, (isSheaf_iff_isSheaf_of_type _ _).2 hG⟩) ≪≫
    ((etalePullbackIsoRestrict v).app _).symm⟩

/-- A torsor under a locally constant sheaf of finite groups is locally constant with finite values. -/
theorem isLocallyConstantFiniteSheaf_torsor
    (hfin : IsLocallyConstantFiniteSheaf
      (⟨G ⋙ CategoryTheory.forget GrpCat, (isSheaf_iff_isSheaf_of_type _ _).2 hG⟩ :
        Sheaf X.smallEtaleTopology (Type u))) (P : Torsor X.smallEtaleTopology G) :
    IsLocallyConstantFiniteSheaf P.toSheaf := by
  intro x
  obtain ⟨U, hU, hP⟩ := exists_etale_trivialization P
  obtain ⟨W, e, _, w, hw, E, hE, ⟨i⟩⟩ := hfin x
  obtain ⟨y, z, hz⟩ : ∃ y, ∃ z : (U y).left, (U y).hom z = x := by
    obtain ⟨Z, f, z, ⟨y, ⟨g⟩⟩, hz⟩ := (mem_smallEtaleTopology_iff _ _).1 (hU (Etale.top X)) x
    refine ⟨y, g.left z, ?_⟩
    have h₁ : g.left ≫ (U y).hom = f.left := by
      have h₂ := MorphismProperty.Over.w g
      have h₃ := MorphismProperty.Over.w f
      exact h₂.trans (h₃.symm.trans (Category.comp_id _))
    exact ((Scheme.Hom.comp_apply g.left (U y).hom z).symm.trans congr($h₁ z)).trans hz
  have : Etale (U y).hom := (U y).prop
  obtain ⟨j⟩ := nonempty_etalePullback_torsor_iso hG P (U y).hom (hP y)
  obtain ⟨t, -, ht⟩ := Pullback.exists_preimage_pullback (f := e) (g := (U y).hom) w z (hw.trans hz.symm)
  refine ⟨pullback e (U y).hom, pullback.snd e (U y).hom ≫ (U y).hom, inferInstance, t, ?_, E, hE, ⟨?_⟩⟩
  · exact (Scheme.Hom.comp_apply _ _ t).trans ((congrArg _ ht).trans hz)
  · exact ((etalePullbackComp _ _).app _).symm ≪≫ (etalePullback _).mapIso j ≪≫
      etalePullbackPullbackIso (U y).hom e _ ≪≫ (etalePullback _).mapIso i ≪≫
      (etalePullbackConstantSheafIso (pullback.fst e (U y).hom)).app E

end AlgebraicGeometry.Scheme
