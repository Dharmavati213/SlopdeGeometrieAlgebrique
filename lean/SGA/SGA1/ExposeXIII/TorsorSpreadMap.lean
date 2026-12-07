/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMapTorsor
import SGA.SGA1.ExposeXIII.TorsorSpread

/-!
# Torsors on a limit and change of base

Let `h : U' ⟶ U`, let `K` be a limit of schemes `E_k` étale over `U`, let `K'` be a limit of schemes `E'_l` étale over `U'`, and let
`r : K' ⟶ K` be a map over `h`. Let `F` be a sheaf of groups on `U` and `P'` a torsor on `U'` under the inverse image `F'` of `F`.
Suppose that the inverse image of `P'` on `K'` is also the inverse image of a torsor on `K`. Then there are `E_k`, a torsor `P` on
`E_k` under `F`, and a map `E'_l ⟶ E_k` over `h`, such that `P'|E'_l` is the inverse image of `P`
(`exists_torsor_sectionMap_of_isLimit`).

This is the step of SGA 1 XIII 2.4.3 that goes from the stalks of `R¹` to torsors. There `K` and `K'` are the parts of `U` and `U'`
over strict localizations.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etalePullbackTorsor etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section

variable {T K X : Scheme.{u}} {p : K ⟶ X} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {F' : K.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {Φ : SectionMap p (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (hΦ : Φ.IsGroupMap) {m : K ⟶ T} {e : T ⟶ X} [Etale e]
  {he : m ≫ e = p} {P : Torsor T.smallEtaleTopology (restrictGroup F e)} {P' : Torsor K.smallEtaleTopology F'}

/-- The data of `TorsorLimitMap` as a map of sections. -/
noncomputable def TorsorLimitMap.sectionMap (Θ : TorsorLimitMap hΦ.hom m e he P P') : SectionMap m P.obj P'.obj :=
  SectionMap.ofFamily Θ.app Θ.naturality

lemma TorsorLimitMap.isEquivariant_sectionMap (Θ : TorsorLimitMap hΦ.hom m e he P P') :
    SectionMap.IsEquivariant (G := restrictGroup F e) (Φ.restrictSource e m he) (Θ.sectionMap hΦ) := fun W V k hk g x ↦ by
  refine (congrArg (P'.obj.map (Scheme.Etale.toPullback k hk).op) (Θ.map_smul W g x)).trans ?_
  refine (P'.map_smul' _ _ _).trans ?_
  refine congrArg (· • (Θ.sectionMap hΦ).app k hk x) ?_
  have h₁ : F'.map (Scheme.Etale.sourceProj he W).op (hΦ.hom ((Scheme.Etale.map e).obj W) g) =
      Φ.app (W := (Scheme.Etale.map e).obj W) (V := (Scheme.Etale.pullback m).obj W) (pullback.fst W.hom m)
        (by
          change pullback.fst W.hom m ≫ W.hom ≫ e = pullback.snd W.hom m ≫ p
          rw [pullback.condition_assoc, he]) g :=
    Φ.map_family (W := (Scheme.Etale.map e).obj W) (V := (Scheme.Etale.pullback m).obj W) (Scheme.Etale.sourceProj he W)
      (pullback.fst W.hom m) _ (Scheme.Etale.sourceProj_left_fst he W) g
  refine (congrArg (F'.map (Scheme.Etale.toPullback k hk).op) h₁).trans ?_
  exact Φ.map_app (W := (Scheme.Etale.map e).obj W) (V := (Scheme.Etale.pullback m).obj W) _ _ (Scheme.Etale.toPullback k hk) k _
    (Scheme.Etale.toPullback_left_fst k hk) g

end

section Limit

variable {U U' : Scheme.{u}} {h : U' ⟶ U} {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat)) {F' : U'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF' : Presieve.IsSheaf U'.smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (H : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  {I : Type u} [Category.{u} I] [IsCofiltered I] {E : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)]
  [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)] {c : Cone E} (hc : IsLimit c)
  (t : E ⟶ (Functor.const I).obj U) [∀ k, Etale (t.app k)] {q : c.pt ⟶ U} (hq : ∀ k, c.π.app k ≫ t.app k = q)
  [∀ k, WeaklyEtale (c.π.app k)]
  {I' : Type u} [Category.{u} I'] [IsCofiltered I'] {E' : I' ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (E'.map f)]
  [∀ i, CompactSpace (E'.obj i)] [∀ i, QuasiSeparatedSpace (E'.obj i)] {c' : Cone E'} (hc' : IsLimit c')
  (t' : E' ⟶ (Functor.const I').obj U') [∀ k, Etale (t'.app k)] {q' : c'.pt ⟶ U'} (hq' : ∀ k, c'.π.app k ≫ t'.app k = q')
  {r : c'.pt ⟶ c.pt} (hr : r ≫ q = q' ≫ h)
  (C : ∀ (k : I) (l : I'), (E'.obj l ⟶ E.obj k) → Prop)
  (hcof : ∀ k : I, ∃ (l : I') (m : E'.obj l ⟶ E.obj k), m ≫ t.app k = t'.app l ≫ h ∧ r ≫ c.π.app k = c'.π.app l ≫ m ∧ C k l m)
  (hC : ∀ ⦃k : I⦄ ⦃l l' : I'⦄ (f : l' ⟶ l) (m : E'.obj l ⟶ E.obj k), C k l m → C k l' (E'.map f ≫ m))
  {A : c.pt.Etaleᵒᵖ ⥤ GrpCat.{u}} (hA : Presieve.IsSheaf c.pt.smallEtaleTopology (A ⋙ forget GrpCat))
  {A' : c'.pt.Etaleᵒᵖ ⥤ GrpCat.{u}} (hA' : Presieve.IsSheaf c'.pt.smallEtaleTopology (A' ⋙ forget GrpCat))
  {Φq : SectionMap q (F ⋙ forget GrpCat) (A ⋙ forget GrpCat)} (Hq : Φq.IsInverseImage) (hΦq : Φq.IsGroupMap)
  {Φr : SectionMap r (A ⋙ forget GrpCat) (A' ⋙ forget GrpCat)} (hΦr : Φr.IsGroupMap)
  {Φq' : SectionMap q' (F' ⋙ forget GrpCat) (A' ⋙ forget GrpCat)} (Hq' : Φq'.IsInverseImage) (hΦq' : Φq'.IsGroupMap)
  (hcomp : ∀ ⦃W : U.Etale⦄ ⦃N : c'.pt.Etale⦄ (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ q' ≫ h) (g : F.obj (op W)),
    (Φ.comp Φq' (q' ≫ h) rfl).app j hj g = (Φq.comp Φr (q' ≫ h) hr).app j hj g)

include hc' hq' in
/-- Two torsors on `E'_l` whose inverse images on the limit are isomorphic are isomorphic on some `E'_{l'} ⟶ E'_l`. -/
theorem exists_iso_of_isLimit_over {l : I'} {B : (E'.obj l).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hB : Presieve.IsSheaf (E'.obj l).smallEtaleTopology (B ⋙ forget GrpCat)) (R₁ R₂ : Torsor (E'.obj l).smallEtaleTopology B)
    (i : etalePullbackTorsor (c'.π.app l) hB R₁ ≅ etalePullbackTorsor (c'.π.app l) hB R₂) :
    ∃ (l' : I') (f : l' ⟶ l) (_ : Etale (E'.map f)), Nonempty (etaleRestrictTorsor (E'.map f) R₁ ≅ etaleRestrictTorsor (E'.map f) R₂) := by
  have hc'' : IsLimit (c'.whisker (Over.forget l)) := (Functor.Initial.isLimitWhiskerEquiv (Over.forget l) c').symm hc'
  have haff {i j : Over l} (a : i ⟶ j) : IsAffineHom ((Over.forget l ⋙ E').map a) :=
    inferInstanceAs (IsAffineHom (E'.map a.left))
  have hcomp (i : Over l) : CompactSpace ((Over.forget l ⋙ E').obj i) := inferInstanceAs (CompactSpace (E'.obj i.left))
  have hqs (i : Over l) : QuasiSeparatedSpace ((Over.forget l ⋙ E').obj i) :=
    inferInstanceAs (QuasiSeparatedSpace (E'.obj i.left))
  have het := etale_overTransition t' l
  obtain ⟨l', hl'⟩ := exists_iso_of_isLimit (c := c'.whisker (Over.forget l)) hc'' (overTransition E' l) (p := c'.π.app l)
    (fun i ↦ c'.w i.hom) hB R₁ R₂ i
  exact ⟨l'.left, l'.hom, het l', hl'⟩

include hF hF' H hΦ hc t hq hc' hq' hr hcof hC hA hA' Hq hΦq hΦr Hq' hΦq' hcomp in
/-- Let `P'` be a torsor on `U'` under the inverse image of `F`. If its inverse image on `K'` is also the inverse image of a torsor
`Q` on `K`, then, on some `E'_l`, `P'` is the inverse image of a torsor `P` on some `E_k`. Moreover the inverse image of `P` on `K`
is `Q`. The property `C` records more information on the map `E'_l ⟶ E_k`. -/
theorem exists_torsor_sectionMap_of_isLimit (P' : Torsor U'.smallEtaleTopology F') {Q : Torsor c.pt.smallEtaleTopology A}
    {Q' : Torsor c'.pt.smallEtaleTopology A'} {Θ' : SectionMap q' P'.obj Q'.obj} (hΘ' : Φq'.IsEquivariant Θ')
    {Ψ : SectionMap r Q.obj Q'.obj} (hΨ : Φr.IsEquivariant Ψ) :
    ∃ (k : I) (P : Torsor (E.obj k).smallEtaleTopology (restrictGroup F (t.app k))) (l : I') (m : E'.obj l ⟶ E.obj k)
      (hm : m ≫ t.app k = t'.app l ≫ h)
      (Θ : SectionMap m P.obj (etaleRestrictTorsor (t'.app l) P').obj) (ΘP : SectionMap (c.π.app k) P.obj Q.obj),
      SectionMap.IsEquivariant (G := restrictGroup F (t.app k)) (G' := restrictGroup F' (t'.app l))
        (Φ.restrict (t.app k) (t'.app l) m hm) (P := P) (P' := etaleRestrictTorsor (t'.app l) P') Θ ∧
      r ≫ c.π.app k = c'.π.app l ≫ m ∧ C k l m ∧
      SectionMap.IsEquivariant (G := restrictGroup F (t.app k)) (Φq.restrictSource (t.app k) (c.π.app k) (hq k)) (P := P)
        (P' := Q) ΘP := by
  obtain ⟨k, P, ⟨ΘP⟩⟩ := exists_torsor_of_isLimit hc t hq hF hA (Hq.isInverseImageMap_hom hΦq) Q
  obtain ⟨l, m, hm, hrm, hCm⟩ := hcof k
  -- the inverse image of `P` on `E'_l`
  obtain ⟨R, Θ₀, hΘ₀⟩ := SectionMap.exists_torsor (G := restrictGroup F (t.app k)) (G' := restrictGroup F' (t'.app l))
    (isSheaf_restrictGroup hF _) (isSheaf_restrictGroup hF' _) (H.restrict (t.app k) (t'.app l) m hm)
    (hΦ.restrict (t.app k) (t'.app l) m hm) P
  -- its inverse image on `K'` is `Q'`
  have e₁ := (ΘP.isEquivariant_sectionMap hΦq).comp hΨ (r ≫ c.π.app k) rfl
  have e₂ : (SectionMap.comp (Φ.restrict (t.app k) (t'.app l) m hm) (Φq'.restrictSource (t'.app l) (c'.π.app l) (hq' l))
      (r ≫ c.π.app k) hrm.symm).IsEquivariant (G := restrictGroup F (t.app k)) (P := P) (P' := Q')
        ((ΘP.sectionMap hΦq).comp Ψ (r ≫ c.π.app k) rfl) := fun W N j hj g x ↦ by
    refine (e₁ j hj g x).trans (congrArg (· • _) ?_)
    have hj' : j ≫ ((Scheme.Etale.map (t.app k)).obj W).hom = N.hom ≫ q' ≫ h := by
      change j ≫ W.hom ≫ t.app k = _
      rw [reassoc_of% hj, hq k, hr]
    -- both sides are the image of `g` in `A'(N)` along `j`
    have s₁ : (SectionMap.comp (Φq.restrictSource (t.app k) (c.π.app k) (hq k)) Φr (r ≫ c.π.app k) rfl).app j hj g =
        (Φq.comp Φr (q' ≫ h) hr).app (W := (Scheme.Etale.map (t.app k)).obj W) j hj' g := by
      refine Eq.symm ?_
      refine (Φq.comp_app Φr (q' ≫ h) hr (W := (Scheme.Etale.map (t.app k)).obj W)
        (V := (Scheme.Etale.pullback (c.π.app k)).obj W) (N := N) (pullback.fst W.hom (c.π.app k)) ?_
        (pullback.lift j (N.hom ≫ r) (by rw [hj, Category.assoc])) (pullback.lift_snd _ _ _) j hj'
        (pullback.lift_fst _ _ _) g)
    have s₂ : (SectionMap.comp (Φ.restrict (t.app k) (t'.app l) m hm) (Φq'.restrictSource (t'.app l) (c'.π.app l) (hq' l))
        (r ≫ c.π.app k) hrm.symm).app j hj g =
        (Φ.comp Φq' (q' ≫ h) rfl).app (W := (Scheme.Etale.map (t.app k)).obj W) j hj' g := by
      refine Eq.symm ?_
      refine (Φ.comp_app Φq' (q' ≫ h) rfl (W := (Scheme.Etale.map (t.app k)).obj W)
        (V := (Scheme.Etale.map (t'.app l)).obj ((Scheme.Etale.pullback m).obj W)) (N := N) (pullback.fst W.hom m) ?_
        (pullback.lift j (N.hom ≫ c'.π.app l) (by rw [hj, Category.assoc, ← hrm])) ?_ j hj' (pullback.lift_fst _ _ _) g)
    exact s₁.trans ((hcomp j hj' g).symm.trans s₂.symm)
  obtain ⟨Θ₁, hΘ₁⟩ := SectionMap.exists_desc (G := restrictGroup F (t.app k)) (G' := restrictGroup F' (t'.app l))
    (isSheaf_restrictGroup hF' _) hA' (H.restrict (t.app k) (t'.app l) m hm) (hΦ.restrict (t.app k) (t'.app l) m hm)
    (Hq'.restrictSource (t'.app l) (c'.π.app l) (hq' l)) (hΦq'.restrictSource (t'.app l) (c'.π.app l) (hq' l))
    (r ≫ c.π.app k) hrm.symm hΘ₀ e₂
  -- and so is that of `P'`
  have hΘ₂ := hΘ'.restrictSource (t'.app l) (c'.π.app l) (hq' l)
  obtain ⟨i⟩ := SectionMap.nonempty_etalePullbackTorsor_iso (G := restrictGroup F' (t'.app l)) (isSheaf_restrictGroup hF' _) hA'
    (Hq'.restrictSource (t'.app l) (c'.π.app l) (hq' l)) (hΦq'.restrictSource (t'.app l) (c'.π.app l) (hq' l)) hΘ₁
    (R₂ := etaleRestrictTorsor (t'.app l) P') hΘ₂
  obtain ⟨l', f, hf, ⟨φ⟩⟩ := exists_iso_of_isLimit_over hc' t' hq' (isSheaf_restrictGroup hF' (t'.app l)) R
    (etaleRestrictTorsor (t'.app l) P') i
  have hfw : E'.map f ≫ t'.app l = t'.app l' := (t'.naturality f).trans (Category.comp_id _)
  have hm' : (E'.map f ≫ m) ≫ t.app k = t'.app l' ≫ h := by rw [Category.assoc, hm, reassoc_of% hfw]
  have hΘ₃ := (hΘ₀.restrictTarget (E'.map f) (E'.map f ≫ m) rfl).postcomp φ.hom
  refine ⟨k, P, l', E'.map f ≫ m, hm', SectionMap.postcomp (SectionMap.postcomp (Θ₀.restrictTarget (E'.map f) (E'.map f ≫ m) rfl)
    φ.hom.hom) (Scheme.restrictTwice (t'.app l) (E'.map f) (t'.app l') hfw P'.obj), ΘP.sectionMap hΦq, fun W V j hj g x ↦ ?_, ?_,
    hC f m hCm, ΘP.isEquivariant_sectionMap hΦq⟩
  · let i' := Scheme.Etale.mapCompHom (t'.app l) (E'.map f) (t'.app l') hfw V
    refine (congrArg (P'.obj.map i'.op) (hΘ₃ j hj g x)).trans ?_
    refine (P'.map_smul' i'.op _ _).trans (congrArg (· • _) ?_)
    refine Φ.map_app (W := (Scheme.Etale.map (t.app k)).obj W)
      (V := (Scheme.Etale.map (t'.app l)).obj ((Scheme.Etale.map (E'.map f)).obj V)) j _ i' j _ ?_ g
    exact Category.id_comp j
  · rw [hrm, ← Category.assoc, c'.w f]

end Limit

end SGA.SGA1.ExposeXIII
