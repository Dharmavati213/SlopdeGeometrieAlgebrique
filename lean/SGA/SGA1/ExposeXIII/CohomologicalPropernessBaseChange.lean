/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomSheafInverseImage

/-!
# SGA 1, Exposé XIII, 1.5 c): change of base for sheaves of groups in dimension `≤ 1`

Let `Y` be an `S`-scheme, `f : X ⟶ Y`, and `F` a sheaf of groups on `X`.

* `IsSurjectiveBaseChangeR1.exists_isR1Inverse`: if `a₁` is surjective, then, after a change of base `S' ⟶ S`, every torsor comes, locally on
  `Y'`, from a torsor on a scheme étale over `X`. Here the inverse image of `F` is any sheaf of groups that is an inverse image of `F`.
* `IsCohomologicallyProperLEOneGroup.baseChange`: 1.5 c), if `(F, f)` is cohomologically proper in dimension `≤ 1` relative to `S`, then its
  inverse image is so relative to `S'`.
* `IsCohomologicallyProperLEOneGroup.locConstGroup_baseChange`: the case of constant groups.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etalePullback etaleRestrictTorsor locConstGroup isSheaf_locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Converse

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))
  {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a] {m : T' ⟶ T}
  (w : m ≫ e = a ≫ e₁ ≫ h) {e₂ : T' ⟶ X'} [Etale e₂] (ha : a ≫ e₁ = e₂)

/-- If the restriction of `P'` to `T'` is the inverse image of `P`, then there are data `TorsorInverseImageMap`. -/
theorem nonempty_torsorInverseImageMap_of_isTorsorInverseImage {P : Torsor T.smallEtaleTopology (restrictGroup G e)}
    {P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₁)}
    {Q' : Torsor T'.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₂)} (hm : m ≫ e = e₂ ≫ h)
    (hQ : SectionMap.IsTorsorInverseImage (G := restrictGroup (Scheme.etalePullbackGroup h hG) e₁)
      (G' := restrictGroup (Scheme.etalePullbackGroup h hG) e₂)
      ((SectionMap.id (Scheme.etalePullbackGroup h hG ⋙ forget GrpCat)).restrict e₁ e₂ a (ha.trans (Category.comp_id _).symm)) P' Q')
    (hP : SectionMap.IsTorsorInverseImage (G := restrictGroup G e) (G' := restrictGroup (Scheme.etalePullbackGroup h hG) e₂)
      ((SectionMap.unitGroup h hG).restrict e e₂ m hm) P Q') : Nonempty (TorsorInverseImageMap hG w P P') := by
  subst ha
  let F' := Scheme.etalePullbackGroup h hG
  -- the restriction of `P'`, as a torsor under the same group as `Q'`
  let ι := (restrictGroupComp F' e₁ a).hom
  let R : Torsor T'.smallEtaleTopology (restrictGroup F' (a ≫ e₁)) := (etaleRestrictTorsor a P').ofGroupHom ι
  let Θ₀ : SectionMap a P'.obj R.obj := (SectionMap.id P'.obj).restrictTarget a a (Category.comp_id a)
  have hR : SectionMap.IsTorsorInverseImage (G := restrictGroup F' e₁) (G' := restrictGroup F' (a ≫ e₁))
      ((SectionMap.id (F' ⋙ forget GrpCat)).restrict e₁ (a ≫ e₁) a (Category.comp_id _).symm) P' R := by
    refine ⟨Θ₀, fun W V k hk g x ↦ ?_⟩
    let κ : (Scheme.Etale.map a).obj V ⟶ W := MorphismProperty.Over.homMk k hk
    refine (P'.map_smul' κ.op g x).trans (congrArg (fun r ↦ P'.smul (op ((Scheme.Etale.map a).obj V)) r (P'.obj.map κ.op x)) ?_)
    refine Eq.trans ?_ (Functor.map_comp_apply F' _ _ g)
    exact congrArg (fun r : (Scheme.Etale.map e₁).obj ((Scheme.Etale.map a).obj V) ⟶ (Scheme.Etale.map e₁).obj W ↦ F'.map r.op g)
      (MorphismProperty.Over.Hom.ext (Category.id_comp k).symm)
  have H₀ : ((SectionMap.id (F' ⋙ forget GrpCat)).restrict e₁ (a ≫ e₁) a (Category.comp_id _).symm).IsInverseImage :=
    SectionMap.isInverseImage_id.restrict _ _ _ _
  have h₀ : SectionMap.IsGroupMap (G := restrictGroup F' e₁) (G' := restrictGroup F' (a ≫ e₁))
      ((SectionMap.id (F' ⋙ forget GrpCat)).restrict e₁ (a ≫ e₁) a (Category.comp_id _).symm) := SectionMap.isGroupMap_id.restrict _ _ _ _
  obtain ⟨i⟩ := SectionMap.IsTorsorInverseImage.nonempty_iso H₀ h₀ hQ hR
  obtain ⟨Θ, hΘ⟩ := SectionMap.IsTorsorInverseImage.of_iso (Iso.refl _) i hP
  refine ⟨torsorInverseImageMapOfSectionMap hG w Θ fun W V k hk g x ↦ (hΘ k hk g x).trans ?_⟩
  refine congrArg (fun r ↦ P'.smul (op ((Scheme.Etale.map a).obj V)) r (Θ.app k hk x)) ?_
  let Υ := SectionMap.unitGroup h hG
  have hk₁ : k ≫ ((Scheme.Etale.map e).obj W).hom = ((Scheme.Etale.map (a ≫ e₁)).obj V).hom ≫ h := by
    change k ≫ W.hom ≫ e = (V.hom ≫ a ≫ e₁) ≫ h
    rw [reassoc_of% hk, hm]
    simp only [Category.assoc]
  have hk₂ : k ≫ ((Scheme.Etale.map e).obj W).hom = ((Scheme.Etale.map e₁).obj ((Scheme.Etale.map a).obj V)).hom ≫ h := by
    change k ≫ W.hom ≫ e = ((V.hom ≫ a) ≫ e₁) ≫ h
    rw [reassoc_of% hk, hm]
    simp only [Category.assoc]
  let j : (Scheme.Etale.map e₁).obj ((Scheme.Etale.map a).obj V) ⟶ (Scheme.Etale.map (a ≫ e₁)).obj V :=
    MorphismProperty.Over.homMk (𝟙 V.left) ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
  exact Υ.map_app (W := (Scheme.Etale.map e).obj W) (V := (Scheme.Etale.map (a ≫ e₁)).obj V)
    (V' := (Scheme.Etale.map e₁).obj ((Scheme.Etale.map a).obj V)) k hk₁ j k hk₂ (Category.id_comp k) g

end Converse

section Surjective

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}

/-- If `a₁` is surjective, then, after a change of base, every torsor comes locally from a torsor on a scheme étale over `X`. -/
theorem IsSurjectiveBaseChangeR1.exists_isR1Inverse_unit (H : IsSurjectiveBaseChangeR1 s f hF) {S' Y' X' : Scheme.{u}} {t : S' ⟶ S} {s' : Y' ⟶ S'}
    {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'} (hY : IsPullback g s' s t) (hX : IsPullback h f' f g) (V : Y'.Etale)
    (P' : R1Torsor f' (Scheme.etalePullbackGroup h hF) V) (v : V.left) :
    ∃ (V₁ : Y'.Etale) (a : V₁ ⟶ V) (U : Y.Etale) (k : V₁.left ⟶ U.left) (hk : k ≫ U.hom = V₁.hom ≫ g) (P : R1Torsor f F U)
      (Q' : R1Torsor f' (Scheme.etalePullbackGroup h hF) V₁),
      v ∈ Set.range a.left ∧ IsRestriction a P' Q' ∧ IsR1Inverse hX.w k hk (r1Unit hF h) P Q' := by
  have hF' := Scheme.isSheaf_etalePullbackGroup h hF
  have HΦ := SectionMap.isInverseImage_unitGroup (m := h) hF
  have hΦ := SectionMap.isGroupMap_unitGroup (m := h) hF
  have hV : Etale V.hom := V.prop
  obtain ⟨Y₁, X₁, e, he, e', he', f₁, hsq, P, Y'₂, X'₂, a, ha, b, hb, a', ha', f'₂, hsq', b', hb', w, hv, ⟨Θ⟩⟩ :=
    H t s' g h f' hY hX V.hom (overProj f' V) (overBase f' V) (isPullback_over f' V) P' v
  let W : Y.Etale := Scheme.Etale.mk e
  let V' : Y'.Etale := Scheme.Etale.mk (a ≫ V.hom)
  let α : V' ⟶ V := MorphismProperty.Over.homMk a rfl
  -- the torsor on the fibre product
  let r : overEtale f W ⟶ X₁ := hsq.lift (overProj f W) (overBase f W) pullback.condition.symm
  have hr₁ : r ≫ e' = overProj f W := hsq.lift_fst _ _ _
  have hr₂ : r ≫ f₁ = overBase f W := hsq.lift_snd _ _ _
  have hr₁' : r ≫ e' = overProj f W ≫ 𝟙 _ := hr₁.trans (Category.comp_id _).symm
  let Φr := (SectionMap.id (F ⋙ forget GrpCat)).restrict e' (overProj f W) r hr₁'
  have HΦr : Φr.IsInverseImage := SectionMap.isInverseImage_id.restrict _ _ _ _
  have hΦr : SectionMap.IsGroupMap (G := restrictGroup F e') (G' := restrictGroup F (overProj f W)) Φr :=
    SectionMap.isGroupMap_id.restrict _ _ _ _
  obtain ⟨P₀, Θ₀, hΘ₀⟩ := SectionMap.exists_torsor (isSheaf_restrictGroup hF e') (isSheaf_restrictGroup hF (overProj f W)) HΦr hΦr P
  -- the restriction of `P'`
  obtain ⟨R, hR⟩ := exists_isRestriction hF' α P'
  let σ : overEtale f' V' ⟶ X'₂ := hsq'.lift (overMap f' α) (overBase f' V') (overMap_base f' α)
  have hs₁ : σ ≫ a' = overMap f' α := hsq'.lift_fst _ _ _
  have hs₂ : σ ≫ f'₂ = overBase f' V' := hsq'.lift_snd _ _ _
  have hbw : b ≫ W.hom = V'.hom ≫ g := hb.trans (Category.assoc _ _ _).symm
  -- the two ways from `P` to `R`
  have hsb : overChange hX.w (U := W) (V := V') b hbw ≫ r = σ ≫ b' := by
    apply hsq.hom_ext
    · have e₁ := overChange_proj hX.w (U := W) (V := V') b hbw
      rw [Category.assoc, hr₁, e₁, Category.assoc, w, reassoc_of% hs₁, ← Category.assoc (overMap f' α), overMap_proj]
    · have e₁ := overChange_base hX.w (U := W) (V := V') b hbw
      rw [Category.assoc, hr₂, Category.assoc, hb', reassoc_of% hs₂]
      exact e₁
  have hsw : (σ ≫ b') ≫ e' = overProj f' V' ≫ h := by
    rw [← hsb, Category.assoc, hr₁, overChange_proj]
  have hPR := isTorsorInverseImage_of_torsorInverseImageMap hF w σ ((overMap_proj f' α).trans (Category.comp_id _).symm) hs₁ Θ (R := R) rfl hsw hR
  have hPR' : IsR1Inverse hX.w (U := W) (V := V') b hbw (r1Unit hF h) P₀ R := by
    obtain ⟨R', hR'⟩ := exists_isR1Inverse (w := hX.w) (U := W) (V := V') (k := b) (hk := hbw) hF hF' HΦ hΦ P₀
    let Ψ₀ := (SectionMap.unitGroup h hF).restrict e' (overProj f' V') (σ ≫ b') hsw
    have HΨ₀ : Ψ₀.IsInverseImage := (SectionMap.isInverseImage_unitGroup hF).restrict _ _ _ _
    have hΨ₀ : SectionMap.IsGroupMap (G := restrictGroup F e') (G' := restrictGroup (Scheme.etalePullbackGroup h hF) (overProj f' V')) Ψ₀ :=
      (SectionMap.isGroupMap_unitGroup hF).restrict _ _ _ _
    have e₁ : SectionMap.IsTorsorInverseImage (G := restrictGroup F e') (G' := restrictGroup (Scheme.etalePullbackGroup h hF) (overProj f' V'))
        Ψ₀ P R' := by
      refine SectionMap.IsTorsorInverseImage.comp (G := restrictGroup F e') (G' := restrictGroup F (overProj f W))
        (G'' := restrictGroup (Scheme.etalePullbackGroup h hF) (overProj f' V')) (Φ := Φr)
        (Φ' := r1ChangeMap hX.w (U := W) (V := V') b hbw (r1Unit hF h)) (ht := hsb) (fun C N j hj x ↦ ?_) ⟨Θ₀, hΘ₀⟩ hR'
      have hj' : j ≫ C.hom ≫ e' = (N.hom ≫ overProj f' V') ≫ h := by
        rw [reassoc_of% hj, ← Category.assoc σ, hsw, Category.assoc]
      refine (SectionMap.restrict_comp_app (SectionMap.id (F ⋙ forget GrpCat)) (SectionMap.unitGroup h hF) (Category.comp_id h)
        e' (overProj f W) (overProj f' V') r hr₁' (overChange hX.w (U := W) (V := V') b hbw) (overChange_proj hX.w (U := W) (V := V') b hbw)
        hsb j hj hj' x).trans ?_
      exact SectionMap.id_comp_app (SectionMap.unitGroup h hF) (W := (Scheme.Etale.map e').obj C)
        (N := (Scheme.Etale.map (overProj f' V')).obj N) j hj' x
    obtain ⟨i⟩ := SectionMap.IsTorsorInverseImage.nonempty_iso HΨ₀ hΨ₀ e₁ hPR
    exact hR'.of_iso (Iso.refl _) i
  exact ⟨V', α, W, b, hbw, P₀, R, hv, hR, hPR'⟩

/-- If `a₁` is surjective, then, after a change of base, every torsor under an inverse image `F'` of `F` comes locally from a torsor under `F`
on a scheme étale over `X`. -/
theorem IsSurjectiveBaseChangeR1.exists_isR1Inverse (H : IsSurjectiveBaseChangeR1 s f hF) {S' Y' X' : Scheme.{u}} {t : S' ⟶ S} {s' : Y' ⟶ S'}
    {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'} (hY : IsPullback g s' s t) (hX : IsPullback h f' f g) {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat)) {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)}
    (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap) (V : Y'.Etale) (P' : R1Torsor f' F' V) (v : V.left) :
    ∃ (V₁ : Y'.Etale) (a : V₁ ⟶ V) (U : Y.Etale) (k : V₁.left ⟶ U.left) (hk : k ≫ U.hom = V₁.hom ≫ g) (P : R1Torsor f F U)
      (Q' : R1Torsor f' F' V₁), v ∈ Set.range a.left ∧ IsRestriction a P' Q' ∧ IsR1Inverse hX.w k hk Φ P Q' := by
  have hF₁ := Scheme.isSheaf_etalePullbackGroup h hF
  obtain ⟨ι, hι, hιΦ⟩ := SectionMap.exists_groupIso hF hF₁ hF' (SectionMap.isInverseImage_unitGroup (m := h) hF)
    (SectionMap.isGroupMap_unitGroup (m := h) hF) HΦ hΦ
  obtain ⟨V₁, a, U, k, hk, P, R, hv, hR, hP⟩ := H.exists_isR1Inverse_unit hY hX V (transportR1 (asIso ι) P') v
  obtain ⟨Q', hQ'⟩ := exists_isRestriction hF' a P'
  obtain ⟨i⟩ := hR.nonempty_iso (hQ'.transport (asIso ι))
  obtain ⟨Θ, hΘ⟩ := hP.of_iso (Iso.refl _) i
  refine ⟨V₁, a, U, k, hk, P, Q', hv, hQ', Θ, fun W N j hj γ x ↦ (hΘ j hj γ x).trans ?_⟩
  refine congrArg (fun r ↦ Q'.smul _ r (Θ.app j hj x)) ?_
  exact hιΦ ((Scheme.Etale.map (overProj f U)).obj W) ((Scheme.Etale.map (overProj f' V₁)).obj N) _ _ _

/-- If, after every change of base, every torsor comes locally from a torsor on a scheme étale over `X`, then `a₁` is surjective. -/
theorem isSurjectiveBaseChangeR1_of_exists_isR1Inverse
    (H : ∀ ⦃S' Y' X' : Scheme.{u}⦄ (t : S' ⟶ S) (s' : Y' ⟶ S') (g : Y' ⟶ Y) (h : X' ⟶ X) (f' : X' ⟶ Y') (_ : IsPullback g s' s t)
      (hX : IsPullback h f' f g) (V : Y'.Etale) (P' : R1Torsor f' (Scheme.etalePullbackGroup h hF) V) (v : V.left),
      ∃ (V₁ : Y'.Etale) (a : V₁ ⟶ V) (U : Y.Etale) (k : V₁.left ⟶ U.left) (hk : k ≫ U.hom = V₁.hom ≫ g) (P : R1Torsor f F U)
        (Q' : R1Torsor f' (Scheme.etalePullbackGroup h hF) V₁),
        v ∈ Set.range a.left ∧ IsRestriction a P' Q' ∧ IsR1Inverse hX.w k hk (r1Unit hF h) P Q') : IsSurjectiveBaseChangeR1 s f hF := by
  intro S' Y' X' t s' g h f' hY hX Y'₁ X'₁ e₁ _ e'₁ _ f'₁ hsq P' y'
  have hF' := Scheme.isSheaf_etalePullbackGroup h hF
  let V : Y'.Etale := Scheme.Etale.mk e₁
  let r : overEtale f' V ⟶ X'₁ := hsq.lift (overProj f' V) (overBase f' V) pullback.condition.symm
  have hr₁ : r ≫ e'₁ = overProj f' V := hsq.lift_fst _ _ _
  have hr₂ : r ≫ f'₁ = overBase f' V := hsq.lift_snd _ _ _
  have hr : IsIso r := by
    have h₁ : IsPullback (overProj f' V) (overBase f' V) f' e₁ := isPullback_over f' V
    have h₂ : r = (h₁.isoIsPullback _ _ hsq).hom := by
      apply hsq.hom_ext
      · rw [hr₁, IsPullback.isoIsPullback_hom_fst]
      · exact hr₂.trans (h₁.isoIsPullback_hom_snd _ _ hsq).symm
    rw [h₂]
    infer_instance
  -- the torsor on the fibre product
  obtain ⟨P'₁, hP'₁⟩ : ∃ P'₁ : R1Torsor f' (Scheme.etalePullbackGroup h hF) V, SectionMap.IsTorsorInverseImage
      (G := restrictGroup (Scheme.etalePullbackGroup h hF) e'₁) (G' := restrictGroup (Scheme.etalePullbackGroup h hF) (overProj f' V))
      ((SectionMap.id (Scheme.etalePullbackGroup h hF ⋙ forget GrpCat)).restrict e'₁ (overProj f' V) r (hr₁.trans (Category.comp_id _).symm)) P' P'₁ :=
    SectionMap.exists_torsor (isSheaf_restrictGroup hF' e'₁) (isSheaf_restrictGroup hF' (overProj f' V)) (SectionMap.isInverseImage_id.restrict _ _ _ _)
      (SectionMap.isGroupMap_id.restrict _ _ _ _) P'
  obtain ⟨V₁, a, U, k, hk, P, Q', hv, hQ', hP⟩ := H t s' g h f' hY hX V P'₁ y'
  have hU : Etale U.hom := U.prop
  have hV₁ : Etale V₁.hom := V₁.prop
  have ha : Etale a.left := Scheme.etale_etaleHom_left a
  have ha' : a.left ≫ e₁ = V₁.hom := MorphismProperty.Over.w a
  have hm : Etale (overMap f' a) := by
    have h₁ : Etale (overMap f' a ≫ overProj f' V) := by
      rw [overMap_proj]
      infer_instance
    exact Etale.of_comp _ (overProj f' V)
  have hra : (overMap f' a ≫ r) ≫ e'₁ = overProj f' V₁ := by rw [Category.assoc, hr₁, overMap_proj]
  have hsq₂ : IsPullback (overMap f' a ≫ r) (overBase f' V₁) f'₁ a.left := by
    refine IsPullback.of_right (h₁₂ := e'₁) (h₂₂ := e₁) (v₁₃ := f') ?_ ?_ hsq
    · rw [hra, ha']
      exact isPullback_over f' V₁
    · rw [Category.assoc, hr₂, overMap_base]
  have hw : overChange hX.w k hk ≫ overProj f U = (overMap f' a ≫ r) ≫ e'₁ ≫ h := by
    rw [overChange_proj, ← hra, Category.assoc]
  refine ⟨U.left, overEtale f U, U.hom, hU, overProj f U, inferInstance, overBase f U, isPullback_over f U, P, V₁.left, overEtale f' V₁, a.left, ha, k,
    by rw [hk, ← ha', Category.assoc], overMap f' a ≫ r, inferInstance, overBase f' V₁, hsq₂, overChange hX.w k hk, overChange_base hX.w k hk, hw, hv, ?_⟩
  refine nonempty_torsorInverseImageMap_of_isTorsorInverseImage hF hw hra (overChange_proj hX.w k hk) ?_ hP
  -- the restrictions compose
  refine SectionMap.IsTorsorInverseImage.comp (G := restrictGroup (Scheme.etalePullbackGroup h hF) e'₁)
    (G' := restrictGroup (Scheme.etalePullbackGroup h hF) (overProj f' V)) (G'' := restrictGroup (Scheme.etalePullbackGroup h hF) (overProj f' V₁))
    (Φ := (SectionMap.id (Scheme.etalePullbackGroup h hF ⋙ forget GrpCat)).restrict e'₁ (overProj f' V) r (hr₁.trans (Category.comp_id _).symm))
    (Φ' := (SectionMap.id (Scheme.etalePullbackGroup h hF ⋙ forget GrpCat)).restrict (overProj f' V) (overProj f' V₁) (overMap f' a)
      ((overMap_proj f' a).trans (Category.comp_id _).symm)) (ht := rfl) (fun C N j hj x ↦ ?_) hP'₁ hQ'
  have hj' : j ≫ C.hom ≫ e'₁ = (N.hom ≫ overProj f' V₁) ≫ 𝟙 X' := by
    rw [reassoc_of% hj, Category.comp_id, hr₁, overMap_proj]
  refine (SectionMap.restrict_comp_app (SectionMap.id (Scheme.etalePullbackGroup h hF ⋙ forget GrpCat))
    (SectionMap.id (Scheme.etalePullbackGroup h hF ⋙ forget GrpCat)) (Category.comp_id (𝟙 X')) e'₁ (overProj f' V) (overProj f' V₁) r
    (hr₁.trans (Category.comp_id _).symm) (overMap f' a) ((overMap_proj f' a).trans (Category.comp_id _).symm) rfl j hj hj' x).trans ?_
  exact SectionMap.id_comp_app (SectionMap.id (Scheme.etalePullbackGroup h hF ⋙ forget GrpCat)) (W := (Scheme.Etale.map e'₁).obj C)
    (N := (Scheme.Etale.map (overProj f' V₁)).obj N) j hj' x

end Surjective

section BaseChange

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}
  {S' Y' X' : Scheme.{u}} {t : S' ⟶ S} {s' : Y' ⟶ S'} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- Inverse images of torsors compose, for two changes of base. -/
lemma IsR1Inverse.comp_unit {X'' Y'' : Scheme.{u}} {g₂ : Y'' ⟶ Y'} {h₂ : X'' ⟶ X'} {f'' : X'' ⟶ Y''} (w : h ≫ f = f' ≫ g) (w₂ : h₂ ≫ f' = f'' ≫ g₂)
    (w₃ : (h₂ ≫ h) ≫ f = f'' ≫ g₂ ≫ g) {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} {F'' : X''.Etaleᵒᵖ ⥤ GrpCat.{u}}
    {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} {Φ₂ : SectionMap h₂ (F' ⋙ forget GrpCat) (F'' ⋙ forget GrpCat)}
    {U : Y.Etale} {V : Y'.Etale} {V₂ : Y''.Etale} {k : V.left ⟶ U.left} {hk : k ≫ U.hom = V.hom ≫ g} {k₂ : V₂.left ⟶ V.left}
    {hk₂ : k₂ ≫ V.hom = V₂.hom ≫ g₂} {k₃ : V₂.left ⟶ U.left} {hk₃ : k₃ ≫ U.hom = V₂.hom ≫ g₂ ≫ g} (hkk : k₂ ≫ k = k₃)
    {P : R1Torsor f F U} {P' : R1Torsor f' F' V} {P'' : R1Torsor f'' F'' V₂} (h₁ : IsR1Inverse w k hk Φ P P') (h₂' : IsR1Inverse w₂ k₂ hk₂ Φ₂ P' P'') :
    IsR1Inverse w₃ k₃ hk₃ (Φ.comp Φ₂ (h₂ ≫ h) rfl) P P'' := by
  have ht : overChange w₂ k₂ hk₂ ≫ overChange w k hk = overChange w₃ k₃ hk₃ := by
    apply pullback.hom_ext
    · change (overChange w₂ k₂ hk₂ ≫ overChange w k hk) ≫ overBase f U = overChange w₃ k₃ hk₃ ≫ overBase f U
      rw [Category.assoc, overChange_base, overChange_base, ← Category.assoc, overChange_base, Category.assoc, hkk]
    · change (overChange w₂ k₂ hk₂ ≫ overChange w k hk) ≫ overProj f U = overChange w₃ k₃ hk₃ ≫ overProj f U
      rw [Category.assoc, overChange_proj, overChange_proj, ← Category.assoc, overChange_proj, Category.assoc]
  refine SectionMap.IsTorsorInverseImage.comp (G := restrictGroup F (overProj f U)) (G' := restrictGroup F' (overProj f' V))
    (G'' := restrictGroup F'' (overProj f'' V₂)) (Φ := r1ChangeMap w k hk Φ) (Φ' := r1ChangeMap w₂ k₂ hk₂ Φ₂) (ht := ht) (fun C N j hj x ↦ ?_) h₁ h₂'
  have hj' : j ≫ C.hom ≫ overProj f U = (N.hom ≫ overProj f'' V₂) ≫ h₂ ≫ h := by
    rw [reassoc_of% hj, overChange_proj]
    exact (Category.assoc _ _ _).symm
  exact SectionMap.restrict_comp_app Φ Φ₂ rfl (overProj f U) (overProj f' V) (overProj f'' V₂) (overChange w k hk) (overChange_proj w k hk)
    (overChange w₂ k₂ hk₂) (overChange_proj w₂ k₂ hk₂) ht j hj hj' x

/-- If `P'` is the inverse image of `P`, it is also the inverse image of a restriction of `P`. -/
lemma IsR1Inverse.desc_restriction (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (w : h ≫ f = f' ≫ g)
    {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat))
    {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap) {U U₁ : Y.Etale} {V : Y'.Etale}
    {b : U₁ ⟶ U} {k : V.left ⟶ U.left} {hk : k ≫ U.hom = V.hom ≫ g} {k₁ : V.left ⟶ U₁.left} (hk₁ : k₁ ≫ U₁.hom = V.hom ≫ g) (hkk : k₁ ≫ b.left = k)
    {P : R1Torsor f F U} {Q : R1Torsor f F U₁} {P' : R1Torsor f' F' V} (hQ : IsRestriction b P Q) (hP : IsR1Inverse w k hk Φ P P') :
    IsR1Inverse w k₁ hk₁ Φ Q P' := by
  obtain ⟨R, hR⟩ := exists_isR1Inverse hF hF' HΦ hΦ (w := w) (k := k₁) (hk := hk₁) Q
  obtain ⟨i⟩ := (hR.of_isRestriction hQ (k' := k) (hk' := hk) hkk).nonempty_iso HΦ hΦ hP
  exact hR.of_iso (Iso.refl _) i

/-- Cohomological properness in dimension `≤ 0` may be checked locally on `Y` for the étale topology. -/
theorem isCohomologicallyProperLEZero_of_forall_exists {A : Sheaf X.smallEtaleTopology (Type u)}
    (H : ∀ y : Y, ∃ (V XV : Scheme.{u}) (v : V ⟶ Y) (_ : Etale v) (q : XV ⟶ X) (fV : XV ⟶ V), y ∈ Set.range v ∧ IsPullback q fV f v ∧
      IsCohomologicallyProperLEZero (v ≫ s) fV ((etalePullback q).obj A)) : IsCohomologicallyProperLEZero s f A := by
  choose V XV v hv q fV hy hsq hA using H
  refine (isCohomologicallyProperLEZero_iff_of_etale_cover (s := s) (f := f) (F := A) v fun y ↦ ⟨y, hy y⟩).2 fun y ↦ ?_
  let i : pullback f (v y) ⟶ XV y := (hsq y).lift (pullback.fst _ _) (pullback.snd _ _) pullback.condition
  have hi₁ : i ≫ q y = pullback.fst _ _ := (hsq y).lift_fst _ _ _
  have hi₂ : i ≫ fV y = pullback.snd _ _ := (hsq y).lift_snd _ _ _
  have h₁ : IsPullback i (pullback.snd f (v y)) (fV y) (𝟙 (V y)) := by
    refine IsPullback.of_right (h₁₂ := q y) (h₂₂ := v y) (v₁₃ := f) ?_ (by rw [hi₂, Category.comp_id]) (hsq y)
    rw [hi₁, Category.id_comp]
    exact IsPullback.of_hasPullback f (v y)
  have hl : 𝟙 (V y) ≫ v y ≫ s = (v y ≫ s) ≫ 𝟙 S := by rw [Category.id_comp, Category.comp_id]
  have he : Etale (pullback.lift (𝟙 (V y)) (v y ≫ s) hl) := by
    have h₂ : IsIso (pullback.lift (𝟙 (V y)) (v y ≫ s) hl ≫ pullback.fst (v y ≫ s) (𝟙 S)) := by
      rw [pullback.lift_fst]
      infer_instance
    have h₃ : IsIso (pullback.lift (𝟙 (V y)) (v y ≫ s) hl) := IsIso.of_isIso_comp_right _ (pullback.fst (v y ≫ s) (𝟙 S))
    infer_instance
  refine (hA y).baseChange_etale (t := 𝟙 S) hl he h₁ |>.of_iso ?_
  exact (Scheme.etalePullbackComp i (q y)).app A ≪≫ (eqToIso (by rw [hi₁]))

end BaseChange

section Main

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}
  {S' Y' X' : Scheme.{u}} {t : S' ⟶ S} {s' : Y' ⟶ S'} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'} (hY : IsPullback g s' s t) (hX : IsPullback h f' f g)
  {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

include hY hX HΦ hΦ in
/-- The surjectivity of `a₁` after every change of base passes to a change of base. -/
theorem IsSurjectiveBaseChangeR1.baseChange (H : IsSurjectiveBaseChangeR1 s f hF) : IsSurjectiveBaseChangeR1 s' f' hF' := by
  refine isSurjectiveBaseChangeR1_of_exists_isR1Inverse ?_
  intro S'' Y'' X'' t₂ s'' g₂ h₂ f'' hY₂ hX₂ V P' v
  have hF'' := Scheme.isSheaf_etalePullbackGroup h₂ hF'
  have HΦ₂ := SectionMap.isInverseImage_unitGroup (m := h₂) hF'
  have hΦ₂ := SectionMap.isGroupMap_unitGroup (m := h₂) hF'
  obtain ⟨V₁, a, U, k, hk, P, Q', hv, hQ', hP⟩ := H.exists_isR1Inverse (hY₂.paste_horiz hY) (hX₂.paste_horiz hX) hF'' (HΦ.comp HΦ₂ (h₂ ≫ h) rfl)
    (hΦ.comp hΦ₂ (h₂ ≫ h) rfl) V P' v
  let U₀ : Y'.Etale := (Scheme.Etale.pullback g).obj U
  let k₀ : U₀.left ⟶ U.left := pullback.fst U.hom g
  have hk₀ : k₀ ≫ U.hom = U₀.hom ≫ g := pullback.condition
  have hl : k ≫ U.hom = (V₁.hom ≫ g₂) ≫ g := by rw [hk, Category.assoc]
  let k₁ : V₁.left ⟶ U₀.left := pullback.lift k (V₁.hom ≫ g₂) hl
  have hk₁ : k₁ ≫ U₀.hom = V₁.hom ≫ g₂ := pullback.lift_snd _ _ _
  have hkk : k₁ ≫ k₀ = k := pullback.lift_fst _ _ _
  obtain ⟨P₀, hP₀⟩ := SGA.SGA1.ExposeXIII.exists_isR1Inverse hF hF' HΦ hΦ (w := hX.w) (k := k₀) (hk := hk₀) P
  obtain ⟨R, hR⟩ := SGA.SGA1.ExposeXIII.exists_isR1Inverse hF' hF'' HΦ₂ hΦ₂ (w := hX₂.w) (k := k₁) (hk := hk₁) P₀
  have h₁ := hP₀.comp_unit hX.w hX₂.w (hX₂.paste_horiz hX).w (hk₃ := hk) hkk hR
  obtain ⟨i⟩ := h₁.nonempty_iso (HΦ.comp HΦ₂ (h₂ ≫ h) rfl) (hΦ.comp hΦ₂ (h₂ ≫ h) rfl) hP
  exact ⟨V₁, a, U₀, k₁, hk₁, P₀, Q', hv, hQ', hR.of_iso (Iso.refl _) i⟩

include hY hX HΦ hΦ in
/-- The part of 1.5 c) in dimension `≤ 0` for groups. -/
theorem IsCohomologicallyProperLEOneGroup.baseChange_leZero (H : IsCohomologicallyProperLEOneGroup s f hF) : IsCohomologicallyProperLEZeroGroup s' f' F' hF' := by
  rw [isCohomologicallyProperLEZeroGroup_iff_homSheaf]
  intro Y₁ X₁ e _ e' _ f₁ hsq P Q
  refine isCohomologicallyProperLEZero_of_forall_exists fun y ↦ ?_
  let V : Y'.Etale := Scheme.Etale.mk e
  let r : overEtale f' V ⟶ X₁ := hsq.lift (overProj f' V) (overBase f' V) pullback.condition.symm
  have hr₁ : r ≫ e' = overProj f' V := hsq.lift_fst _ _ _
  have hr₂ : r ≫ f₁ = overBase f' V := hsq.lift_snd _ _ _
  have hr₃ : r ≫ e' = overProj f' V ≫ 𝟙 X' := hr₁.trans (Category.comp_id _).symm
  let Φr := (SectionMap.id (F' ⋙ forget GrpCat)).restrict e' (overProj f' V) r hr₃
  have HΦr : Φr.IsInverseImage := SectionMap.isInverseImage_id.restrict _ _ _ _
  have hΦr : SectionMap.IsGroupMap (G := restrictGroup F' e') (G' := restrictGroup F' (overProj f' V)) Φr := SectionMap.isGroupMap_id.restrict _ _ _ _
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : R1Torsor f' F' V, SectionMap.IsTorsorInverseImage (G := restrictGroup F' e') (G' := restrictGroup F' (overProj f' V)) Φr P P₁ :=
    SectionMap.exists_torsor (isSheaf_restrictGroup hF' e') (isSheaf_restrictGroup hF' (overProj f' V)) HΦr hΦr P
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : R1Torsor f' F' V, SectionMap.IsTorsorInverseImage (G := restrictGroup F' e') (G' := restrictGroup F' (overProj f' V)) Φr Q Q₁ :=
    SectionMap.exists_torsor (isSheaf_restrictGroup hF' e') (isSheaf_restrictGroup hF' (overProj f' V)) HΦr hΦr Q
  -- the torsors come from `X`, locally
  obtain ⟨V₁, a₁, U₁, k₁, hk₁, P₂, P₁', ⟨v₁, hv₁⟩, hP₁', hP₂⟩ := H.2.exists_isR1Inverse hY hX hF' HΦ hΦ V P₁ y
  obtain ⟨Q₁', hQ₁'⟩ := exists_isRestriction hF' a₁ Q₁
  obtain ⟨V₂, a₂, U₂, k₂, hk₂, Q₂, Q₂', ⟨v₂, hv₂⟩, hQ₂', hQ₂⟩ := H.2.exists_isR1Inverse hY hX hF' HΦ hΦ V₁ Q₁' v₁
  obtain ⟨P₂', hP₂'⟩ := exists_isRestriction hF' a₂ P₁'
  -- a common étale scheme
  let U := Scheme.Etale.fibreProd U₁ U₂
  have hk₁' : (a₂.left ≫ k₁) ≫ U₁.hom = V₂.hom ≫ g := Scheme.Etale.comp_hom_eq a₂ hk₁
  let k : V₂.left ⟶ U.left := Scheme.Etale.overProdLift (a₂.left ≫ k₁) hk₁' k₂ hk₂
  have hk : k ≫ U.hom = V₂.hom ≫ g := Scheme.Etale.overProdLift_hom (a₂.left ≫ k₁) hk₁' k₂ hk₂
  obtain ⟨P₃, hP₃⟩ := exists_isRestriction hF (Scheme.Etale.fibreFst U₁ U₂) P₂
  obtain ⟨Q₃, hQ₃⟩ := exists_isRestriction hF (Scheme.Etale.fibreSnd U₁ U₂) Q₂
  have hP := IsR1Inverse.desc_restriction hF hX.w hF' HΦ hΦ hk (Scheme.Etale.overProdLift_fst _ hk₁' _ hk₂) hP₃ (hP₂.restrict hP₂' (hk' := hk₁') rfl)
  have hQ := IsR1Inverse.desc_restriction hF hX.w hF' HΦ hΦ hk (Scheme.Etale.overProdLift_snd _ hk₁' _ hk₂) hQ₃ hQ₂
  -- the sheaf of homomorphisms on `X`
  have hU : Etale U.hom := U.prop
  have hV₂ : Etale V₂.hom := V₂.prop
  have h₁ := (isCohomologicallyProperLEZeroGroup_iff_homSheaf hF).1 H.1 U.hom (overProj f U) (overBase f U) (isPullback_over f U) P₃ Q₃
  have hl : k ≫ U.hom ≫ s = (V₂.hom ≫ s') ≫ t := by rw [reassoc_of% hk, hY.w, Category.assoc]
  have he : Etale (pullback.lift k (V₂.hom ≫ s') hl) := by
    -- `U ×_S S'` is étale over `Y ×_S S' = Y'`
    let eU : U.left ⟶ Y := U.hom
    let p : pullback (eU ≫ s) t ⟶ pullback s t := pullback.lift (pullback.fst _ _ ≫ eU) (pullback.snd _ _) (by
      rw [Category.assoc]
      exact pullback.condition)
    have hp₁ : p ≫ pullback.fst s t = pullback.fst _ _ ≫ eU := pullback.lift_fst _ _ _
    have hp₂ : p ≫ pullback.snd s t = pullback.snd _ _ := pullback.lift_snd _ _ _
    have hc : IsPullback p (pullback.fst (eU ≫ s) t) (pullback.fst s t) eU := by
      refine IsPullback.of_right (h₁₂ := pullback.snd s t) (h₂₂ := s) (v₁₃ := t) ?_ hp₁ (IsPullback.of_hasPullback s t).flip
      rw [hp₂]
      exact (IsPullback.of_hasPullback (eU ≫ s) t).flip
    have hpe : Etale p := MorphismProperty.of_isPullback hc.flip hU
    let l : V₂.left ⟶ pullback (eU ≫ s) t := pullback.lift k (V₂.hom ≫ s') hl
    have hl₁ : l ≫ p = V₂.hom ≫ hY.isoPullback.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, hp₁, Category.assoc, hY.isoPullback_hom_fst, ← Category.assoc, pullback.lift_fst]
        exact hk
      · rw [Category.assoc, hp₂, Category.assoc, hY.isoPullback_hom_snd, pullback.lift_snd]
    have hle : Etale (l ≫ p) := by
      rw [hl₁]
      infer_instance
    exact Etale.of_comp l p
  have h₂ := h₁.baseChange_etale hl he (isPullback_overChange hX k hk)
  obtain ⟨i⟩ := nonempty_etalePullback_homSheaf_iso_of_isTorsorInverseImage (isSheaf_restrictGroup hF' (overProj f' V₂))
    (isInverseImage_r1ChangeMap HΦ (w := hX.w) (k := k) (hk := hk)) (isGroupMap_r1ChangeMap hΦ) hP hQ
  -- the sheaf of homomorphisms on `X₁`
  let a := a₂ ≫ a₁
  let q : overEtale f' V₂ ⟶ X₁ := overMap f' a ≫ r
  have hq : q ≫ e' = overProj f' V₂ ≫ 𝟙 X' := by rw [Category.assoc, hr₁, overMap_proj, Category.comp_id]
  let Φq := (SectionMap.id (F' ⋙ forget GrpCat)).restrict e' (overProj f' V₂) q hq
  have HΦq : Φq.IsInverseImage := SectionMap.isInverseImage_id.restrict _ _ _ _
  have hΦq : SectionMap.IsGroupMap (G := restrictGroup F' e') (G' := restrictGroup F' (overProj f' V₂)) Φq := SectionMap.isGroupMap_id.restrict _ _ _ _
  have key {R : Torsor X₁.smallEtaleTopology (restrictGroup F' e')} {R₁ : R1Torsor f' F' V} {R₂ : R1Torsor f' F' V₂}
      (hR₁ : SectionMap.IsTorsorInverseImage (G := restrictGroup F' e') (G' := restrictGroup F' (overProj f' V)) Φr R R₁) (hR₂ : IsRestriction a R₁ R₂) :
      SectionMap.IsTorsorInverseImage (G := restrictGroup F' e') (G' := restrictGroup F' (overProj f' V₂)) Φq R R₂ := by
    refine SectionMap.IsTorsorInverseImage.comp (G := restrictGroup F' e') (G' := restrictGroup F' (overProj f' V)) (G'' := restrictGroup F' (overProj f' V₂))
      (Φ := Φr) (Φ' := (SectionMap.id (F' ⋙ forget GrpCat)).restrict (overProj f' V) (overProj f' V₂) (overMap f' a)
        ((overMap_proj f' a).trans (Category.comp_id _).symm)) (ht := rfl) (fun C N j hj x ↦ ?_) hR₁ hR₂
    have hj' : j ≫ C.hom ≫ e' = (N.hom ≫ overProj f' V₂) ≫ 𝟙 X' := by
      rw [reassoc_of% hj, Category.comp_id, hr₁, overMap_proj]
    refine (SectionMap.restrict_comp_app (SectionMap.id (F' ⋙ forget GrpCat)) (SectionMap.id (F' ⋙ forget GrpCat)) (Category.comp_id (𝟙 X')) e'
      (overProj f' V) (overProj f' V₂) r hr₃ (overMap f' a) ((overMap_proj f' a).trans (Category.comp_id _).symm) rfl j hj hj' x).trans ?_
    exact SectionMap.id_comp_app (SectionMap.id (F' ⋙ forget GrpCat)) (W := (Scheme.Etale.map e').obj C)
      (N := (Scheme.Etale.map (overProj f' V₂)).obj N) j hj' x
  obtain ⟨j⟩ := nonempty_etalePullback_homSheaf_iso_of_isTorsorInverseImage (isSheaf_restrictGroup hF' (overProj f' V₂)) HΦq hΦq
    (key hP₁ (hP₁'.comp hP₂')) (key hQ₁ (hQ₁'.comp hQ₂'))
  have ha : a.left ≫ e = V₂.hom := MorphismProperty.Over.w a
  refine ⟨V₂.left, overEtale f' V₂, a.left, Scheme.etale_etaleHom_left a, q, overBase f' V₂, ⟨v₂, ?_⟩, ?_, ?_⟩
  · refine (Scheme.Hom.comp_apply a₂.left a₁.left v₂).trans ?_
    rw [hv₂, hv₁]
  · refine IsPullback.of_right (h₁₂ := e') (h₂₂ := e) (v₁₃ := f') ?_ ?_ hsq
    · rw [hq, Category.comp_id, ha]
      exact isPullback_over f' V₂
    · rw [Category.assoc, hr₂, overMap_base]
  · rw [reassoc_of% ha]
    exact (h₂.of_iso i).of_iso j.symm

include hY hX HΦ hΦ in
/-- **XIII 1.5 c)**, second paragraph, for sheaves of groups: if `(F, f)` is cohomologically proper relative to `S` in dimension `≤ 1`, then the same
holds for the inverse image `(F', f')` relative to `S'`. The inverse image `F'` is any sheaf of groups with a map of sections from `F` that makes it an
inverse image. (SGA states this for stacks.) -/
theorem IsCohomologicallyProperLEOneGroup.baseChange (H : IsCohomologicallyProperLEOneGroup s f hF) : IsCohomologicallyProperLEOneGroup s' f' hF' :=
  ⟨H.baseChange_leZero hY hX hF' HΦ hΦ, H.2.baseChange hY hX hF' HΦ hΦ⟩

include hY hX in
/-- XIII 1.5 c) for constant groups. -/
theorem IsCohomologicallyProperLEOneGroup.locConstGroup_baseChange {C : Type u} [Group C]
    (H : IsCohomologicallyProperLEOneGroup s f (isSheaf_locConstGroup X C)) : IsCohomologicallyProperLEOneGroup s' f' (isSheaf_locConstGroup X' C) :=
  H.baseChange hY hX (isSheaf_locConstGroup X' C) (isInverseImage_lcMap C h) (isGroupMap_lcMap C h)

end Main

end SGA.SGA1.ExposeXIII
