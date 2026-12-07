/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVI.RelativePurity

/-!
# SGA 4 XVI 3.4: torsors and relative purity

Let `f : X → S` be smooth, and `U ⊂ X` an open part whose complement has codimension at least two in each fibre. Let `G` be a locally constant sheaf of finite groups on `U`.
Then every torsor on `U` under `G` has sections locally on `X` (`exists_section_of_torsor_of_codim_two`).

Put étale schemes over `X` in place of `X`: this says that `R¹j_* G` has only one section, where `j` is the inclusion of `U`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA4.ExposeXVI

open SGA.SGA1 SGA.SGA1.ExposeV
open SGA.SGA1.ExposeXIII hiding FEt

variable {X S U : Scheme.{u}} (f : X ⟶ S) [Smooth f] [QuasiCompact f] (j : U ⟶ X) [IsOpenImmersion j] [IsNoetherian S] {T : Scheme.{u}} (n : T ⟶ S) [IsFinite n]
  [Surjective n] (hT : ∀ t : T, IsDomain (T.presheaf.stalk t) ∧ IsIntegrallyClosed (T.presheaf.stalk t)) (h : FibreCodimAtLeastTwo f j)

include n hT h in
/-- In the situation of XVI.3.3, an étale covering of `U` is trivial on the part over `U` of every strict localization of `X`: it has sections through all its points there. -/
theorem hasSections_of_codim_two (E : FEt U) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) :
    HasSections (pullback.snd E.hom (pullback.snd ξ.fromSpecStrictLocalization j)) := by
  have hXl : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hjq : QuasiCompact j := inferInstance
  have hTl : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian n
  have hTc : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace n
  let fT : pullback f n ⟶ T := pullback.snd f n
  have hXTl : IsLocallyNoetherian (pullback f n) := LocallyOfFiniteType.isLocallyNoetherian fT
  have hXTc : CompactSpace ↥(pullback f n) := QuasiCompact.compactSpace_of_compactSpace fT
  have hXT : IsNoetherian (pullback f n) := {}
  let jT : pullback j (pullback.fst f n) ⟶ pullback f n := pullback.snd j (pullback.fst f n)
  have hcod : FibreCodimAtLeastTwo fT jT := h.of_isPullback (IsPullback.of_hasPullback f n) (Scheme.Pullback.range_snd j (pullback.fst f n)).ge
  have hess : (FEt.pullback jT).EssSurj := essSurj_fEtPullback_of_normal hT hcod
  let ET := (FEt.pullback (pullback.fst j (pullback.fst f n))).obj E
  exact hasSections_of_finite_cover f j (fun s ↦ h.dense s) E n ((FEt.pullback jT).objPreimage ET) ((FEt.pullback jT).objObjPreimageIso ET) ξ

include n hT h in
/-- **XVI.3.4** for a locally constant sheaf of finite groups `G` on `U`, in terms of torsors: in the situation of XVI.3.3, every torsor on `U` under `G` has sections locally on `X`.
(Apply this to étale schemes over `X`: it says that `R¹j_* G` has only one section. SGA takes `G = g^* F`, for any sheaf `F` of ind-finite groups on `S`. The hypotheses on `S` are
those of `isEquivalence_fEtPullback_of_codim_two`.) -/
theorem exists_section_of_torsor_of_codim_two {G : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf U.smallEtaleTopology (G ⋙ forget GrpCat))
    (hfin : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hG)) (P : Torsor U.smallEtaleTopology G) (x : X) :
    ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ Nonempty (P.obj.obj (op ((Scheme.Etale.pullback j).obj W))) := by
  have hXl : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hjq : QuasiCompact j := inferInstance
  have hU := fun s ↦ h.dense s
  -- the torsor is represented by an étale covering
  obtain ⟨E, ⟨i⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf (Scheme.isLocallyConstantFiniteSheaf_torsor hG hfin P)
  have hE₁ : IsFinite E.hom := E.prop.1
  have hE₂ : Etale E.hom := E.prop.2
  let ξ := X.fromSpecAlgClosure x
  obtain ⟨l, hl⟩ := exists_hasSections_of_strictLocalization j E.hom ξ (hasSections_of_codim_two f j n hT h E ξ)
  obtain ⟨w, hw⟩ : ∃ w : l.nbhd.left, l.nbhd.hom w = x := by
    have h₁ : l.point.left ≫ l.nbhd.hom = ξ := Over.w l.point
    refine ⟨l.point.left (IsLocalRing.closedPoint _), ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($h₁ (IsLocalRing.closedPoint _))).trans (Scheme.fromSpecAlgClosure_apply _ _))
  refine ⟨l.nbhd, w, hw, ?_⟩
  obtain ⟨z⟩ := nonempty_pullback_of_dense_fibres (f := f) (j := j) hU l.nbhd w
  let z' : ↥(pullback l.nbhd.hom j : Scheme.{u}) := z
  -- a point of the covering over this point
  obtain ⟨R, hR, hne⟩ := P.locallyNonempty (Scheme.Etale.top U)
  obtain ⟨N, a, y, ha, hy⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR (pullback.snd l.nbhd.hom j z')
  obtain ⟨p⟩ := hne a ha
  let s : N ⟶ fEtToEtale E := i.inv.hom.app (op N) p
  have hs : s.left ≫ E.hom = N.hom := MorphismProperty.Over.w s
  have hq : E.hom (s.left y) = pullback.snd l.nbhd.hom j z' := by
    have h₂ : a.left ≫ (Scheme.Etale.top U).hom = N.hom := MorphismProperty.Over.w a
    refine (Scheme.Hom.comp_apply s.left E.hom y).symm.trans ((congr($hs y)).trans ((congr($h₂ y)).symm.trans ?_))
    exact (Scheme.Hom.comp_apply _ _ _).trans hy
  obtain ⟨v, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := E.hom) (g := nbhdSnd j l) (s.left y) z' hq
  obtain ⟨σ, hσ, -⟩ := hl v
  let t : (Scheme.Etale.pullback j).obj l.nbhd ⟶ fEtToEtale E := MorphismProperty.Over.homMk (σ ≫ pullback.fst E.hom (nbhdSnd j l)) (by
    refine (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) pullback.condition).trans ?_)
    rw [reassoc_of% hσ]
    rfl)
  exact ⟨i.hom.hom.app (op ((Scheme.Etale.pullback j).obj l.nbhd)) t⟩

end SGA.SGA4.ExposeXVI
