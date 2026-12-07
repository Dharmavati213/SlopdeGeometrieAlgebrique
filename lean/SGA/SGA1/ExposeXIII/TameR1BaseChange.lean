/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameDirectImage
import SGA.SGA1.ExposeXIII.TorsorSpreadPoint

/-!
# SGA 1, Exposé XIII, 2.4 1): the map `Ψ` is an isomorphism of sheaves

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, and `F` a sheaf of groups on `U`.

* `isInverseImage_tameR1BaseChange`: if `Ψ` is bijective on stalks (`IsInjectiveTameBaseChangeR1` and `IsSurjectiveTameBaseChangeR1`), then
  the sheaf `R¹_tame i'_* F'` is the inverse image of `R¹_tame i_* F`.
* `isInverseImage_tameR1BaseChange_of_isLocallyConstantConstructible`: this is so in case b) of XIII 2.4, for every change of base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section InverseImageMap

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))
  {T T₁ T' T₂ : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a] {m : T' ⟶ T}
  (w : m ≫ e = a ≫ e₁ ≫ h) {e₂ : T₂ ⟶ X'} [Etale e₂] (s : T₂ ⟶ T') {α : T₂ ⟶ T₁} (hα : α ≫ e₁ = e₂ ≫ 𝟙 X') (hs : s ≫ a = α)

include hs in
/-- A `TorsorInverseImageMap` from `P` to `P'`, followed by the restriction of `P'` along `T₂ ⟶ T₁`. -/
theorem isTorsorInverseImage_of_torsorInverseImageMap {P : Torsor T.smallEtaleTopology (restrictGroup G e)}
    {P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₁)} (Θ : TorsorInverseImageMap hG w P P')
    {R : Torsor T₂.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₂)} {t : T₂ ⟶ T} (ht : s ≫ m = t)
    (hw : t ≫ e = e₂ ≫ h)
    (hR : SectionMap.IsTorsorInverseImage (G := restrictGroup (Scheme.etalePullbackGroup h hG) e₁)
      (G' := restrictGroup (Scheme.etalePullbackGroup h hG) e₂)
      ((SectionMap.id (Scheme.etalePullbackGroup h hG ⋙ forget GrpCat)).restrict e₁ e₂ α hα) P' R) :
    SectionMap.IsTorsorInverseImage (G := restrictGroup G e) (G' := restrictGroup (Scheme.etalePullbackGroup h hG) e₂)
      ((SectionMap.unitGroup h hG).restrict e e₂ t hw) P R := by
  obtain ⟨Θ', hΘ'⟩ := hR
  let o (W : T.Etale) : T₁.Etale := (Scheme.Etale.map a).obj ((Scheme.Etale.pullback m).obj W)
  have hl {W : T.Etale} {V : T₂.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ t) : k ≫ W.hom = (V.hom ≫ s) ≫ m := by
    rw [hk, Category.assoc, ht]
  let l {W : T.Etale} {V : T₂.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ t) : V.left ⟶ (o W).left :=
    pullback.lift k (V.hom ≫ s) (hl k hk)
  have hl' {W : T.Etale} {V : T₂.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ t) : l k hk ≫ (o W).hom = V.hom ≫ α := by
    change pullback.lift k (V.hom ≫ s) (hl k hk) ≫ pullback.snd W.hom m ≫ a = _
    rw [pullback.lift_snd_assoc, Category.assoc, hs]
  refine ⟨{ app := fun {W V} k hk x ↦ Θ'.app (l k hk) (hl' k hk) (Θ.app W x)
            map_app := fun {W V V'} k hk b k' hk' hb x ↦ Θ'.map_app _ _ b _ _ (pullback.hom_ext ?_ ?_) _
            app_map := fun {W W' V} k hk b k' hk' hb x ↦ ?_ }, fun W V k hk g x ↦ ?_⟩
  · rw [Category.assoc]
    exact (congrArg (b.left ≫ ·) (pullback.lift_fst _ _ _)).trans (hb.trans (pullback.lift_fst _ _ _).symm)
  · rw [Category.assoc]
    refine (congrArg (b.left ≫ ·) (pullback.lift_snd _ _ _)).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
    rw [← Category.assoc, MorphismProperty.Over.w b]
  · rw [← Θ.naturality b x]
    refine Θ'.app_map _ _ ((Scheme.Etale.map a).map ((Scheme.Etale.pullback m).map b)) _ _ (pullback.hom_ext ?_ ?_) _
    · rw [Category.assoc]
      refine (congrArg (l k hk ≫ ·) (Scheme.Etale.pullback_map_left_fst m b)).trans ?_
      rw [← Category.assoc]
      exact (congrArg (· ≫ b.left) (pullback.lift_fst _ _ _)).trans (hb.trans (pullback.lift_fst _ _ _).symm)
    · rw [Category.assoc]
      refine (congrArg (l k hk ≫ ·) (Scheme.Etale.pullback_map_left_snd m b)).trans ?_
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  · refine (congrArg (Θ'.app (l k hk) (hl' k hk)) (Θ.map_smul W g x)).trans ?_
    refine (hΘ' (l k hk) (hl' k hk) _ _).trans (congrArg (· • _) ?_)
    -- the two images of `g`
    let F' := Scheme.etalePullbackGroup h hG
    let x₀ := (Scheme.etaleUnitGroup h hG).app (op ((Scheme.Etale.map e).obj W)) g
    let b₁ : (Scheme.Etale.map e₂).obj V ⟶ (Scheme.Etale.map e₁).obj (o W) :=
      MorphismProperty.Over.homMk (l k hk) (by
        change l k hk ≫ (o W).hom ≫ e₁ = V.hom ≫ e₂
        rw [← Category.assoc, hl' k hk, Category.assoc, hα, Category.comp_id])
    have e₁ : F'.map b₁.op (F'.map (inverseImageProj w W).op x₀) = F'.map (b₁ ≫ inverseImageProj w W).op x₀ := by
      rw [op_comp, Functor.map_comp_apply]
    refine e₁.trans ?_
    refine congrArg (fun r : (Scheme.Etale.map e₂).obj V ⟶ (Scheme.Etale.pullback h).obj ((Scheme.Etale.map e).obj W) ↦ F'.map r.op x₀) ?_
    refine Scheme.Etale.toPullback_hom_ext ?_
    have hk' : k ≫ ((Scheme.Etale.map e).obj W).hom = ((Scheme.Etale.map e₂).obj V).hom ≫ h := by
      change k ≫ W.hom ≫ e = (V.hom ≫ e₂) ≫ h
      rw [reassoc_of% hk, hw, Category.assoc]
    refine Eq.trans ?_ (Scheme.Etale.toPullback_left_fst (W := (Scheme.Etale.map e).obj W) (V := (Scheme.Etale.map e₂).obj V) k hk').symm
    refine (Category.assoc _ _ _).trans ((congrArg (l k hk ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact pullback.lift_fst _ _ _

end InverseImageMap

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  (hY : IsNormalCrossingsSupport p Y)
  {S' X' U' : Scheme.{u}} {t : S' ⟶ S} {p' : X' ⟶ S'} {g : X' ⟶ X} {h : U' ⟶ U} {i' : U' ⟶ X'} [IsOpenImmersion i']
  (hX : IsPullback g p' p t) (hU' : IsPullback h i' U.ι g)

omit [IsOpenImmersion i'] in
include hX hU' in
lemma tameChange_of_isPullback : TameChange p Y U.ι p' (g ⁻¹' Y) i' g h t := ⟨hX, hU'.w, rfl⟩

/-- The map `Ψ` on classes of torsors, for a change of base. -/
abbrev tameH1BaseChange : SectionMap g (tameH1Presheaf hY hF (i := U.ι))
    (tameH1Presheaf (hY.of_isPullback hX) (Scheme.isSheaf_etalePullbackGroup h hF) (i := i')) :=
  tameH1Map (tameChange_of_isPullback hX hU') hY (hY.of_isPullback hX) hF (Scheme.isSheaf_etalePullbackGroup h hF)
    (SectionMap.isInverseImage_unitGroup hF) (SectionMap.isGroupMap_unitGroup hF)

/-- XIII 2.4: the map `Ψ : g^*(R¹_tame i_* F) ⟶ R¹_tame i'_* F'` for a change of base, as a map of sections along `g : X' ⟶ X`. -/
abbrev tameR1BaseChange : SectionMap g (tameR1 hY hF (i := U.ι))
    (tameR1 (hY.of_isPullback hX) (Scheme.isSheaf_etalePullbackGroup h hF) (i := i')) :=
  (tameH1BaseChange hF hY hX hU').sheafify

/-- If `Ψ` is bijective on stalks, the tame classes on `X'` come locally from tame classes on `X`, in an essentially unique way. -/
theorem isInverseImage_tameH1BaseChange (hinj : IsInjectiveTameBaseChangeR1 p Y hF) (hsurj : IsSurjectiveTameBaseChangeR1 p Y hF) :
    (tameH1BaseChange hF hY hX hU').IsInverseImage where
  exists_local V := by
    rintro ⟨-, P', rfl, hP'⟩ v
    have hV : Etale V.hom := V.prop
    let H := tameChange_of_isPullback (Y := Y) hX hU'
    obtain ⟨Y₁, V₁, e, he, e', he', j₁, hj₁, hsq, P, hP, Y'₂, V'₂, a, ha, b, hb, a', ha', j'₂, hsq', b', hb', w, hv, ⟨Θ⟩⟩ :=
      hsurj t p' g h i' hX hU' V.hom (openPart i' V).hom (pullback.fst V.hom i') (IsPullback.of_hasPullback V.hom i').flip P' hP' v
    let W : X.Etale := Scheme.Etale.mk e
    let V' : X'.Etale := Scheme.Etale.mk (a ≫ V.hom)
    let α : V' ⟶ V := MorphismProperty.Over.homMk a rfl
    -- the torsor on the fibre product
    let r : (openPart U.ι W).left ⟶ V₁ := hsq.lift (pullback.snd e U.ι) (pullback.fst e U.ι) pullback.condition.symm
    have hr₁ : r ≫ e' = (openPart U.ι W).hom := hsq.lift_fst _ _ _
    have hr₂ : r ≫ j₁ = pullback.fst e U.ι := hsq.lift_snd _ _ _
    have hr₁' : r ≫ e' = (openPart U.ι W).hom ≫ 𝟙 _ := hr₁.trans (Category.comp_id _).symm
    let Φr := (SectionMap.id (F ⋙ forget GrpCat)).restrict e' (openPart U.ι W).hom r hr₁'
    have HΦr : Φr.IsInverseImage := SectionMap.isInverseImage_id.restrict _ _ _ _
    have hΦr : SectionMap.IsGroupMap (G := restrictGroup F e') (G' := restrictGroup F (openPart U.ι W).hom) Φr :=
      SectionMap.isGroupMap_id.restrict _ _ _ _
    have hF₁ := isSheaf_restrictGroup hF e'
    have hF₂ := isSheaf_restrictGroup hF (openPart U.ι W).hom
    obtain ⟨P₀, Θ₀, hΘ₀, hP₀⟩ := SectionMap.exists_torsor_toSheaf hF₁ hF₂ HΦr hΦr P
    have hP₀t : IsTameOn (W.hom ≫ p) (W.hom ⁻¹' Y) (pullback.fst W.hom U.ι) P₀.toSheaf := by
      rw [hP₀]
      exact (TameChange.refl p Y U.ι).isTameOn hY e e (𝟙 Y₁) (by simp) r (by rw [hr₂, Category.comp_id]; rfl) hP
    -- the restriction of `P'`
    let F' := Scheme.etalePullbackGroup h hF
    have hF' := Scheme.isSheaf_etalePullbackGroup h hF
    let H₁ := TameChange.refl p' (g ⁻¹' Y) i'
    have hαw := etale_w_id α
    obtain ⟨R, hR⟩ := SectionMap.exists_torsor (isSheaf_restrictGroup hF' (openPart i' V).hom)
      (isSheaf_restrictGroup hF' (openPart i' V').hom)
      (H₁.isInverseImage_openGroupMap SectionMap.isInverseImage_id α.left hαw)
      (H₁.isGroupMap_openGroupMap SectionMap.isGroupMap_id α.left hαw) P'
    have hα₁ : H₁.openMap α.left hαw ≫ pullback.fst V.hom i' = pullback.fst V'.hom i' ≫ a := H₁.openMap_fst _ _
    let s : (openPart i' V').left ⟶ V'₂ := hsq'.lift (H₁.openMap α.left hαw) (pullback.fst V'.hom i') hα₁
    have hs₁ : s ≫ a' = H₁.openMap α.left hαw := hsq'.lift_fst _ _ _
    have hs₂ : s ≫ j'₂ = pullback.fst V'.hom i' := hsq'.lift_snd _ _ _
    have hbw : b ≫ W.hom = V'.hom ≫ g := hb.trans (Category.assoc _ _ _).symm
    -- the two ways from `P` to `R`
    have hsb : H.openMap (q := W) (q' := V') b hbw ≫ r = s ≫ b' := by
      apply hsq.hom_ext
      · have e₁ := H.openMap_hom (q := W) (q' := V') b hbw
        have e₂ := H₁.openMap_hom α.left hαw
        rw [Category.assoc, hr₁, e₁, Category.assoc, w, reassoc_of% hs₁, reassoc_of% e₂]
        exact congrArg _ (Category.id_comp h).symm
      · have e₁ := H.openMap_fst (q := W) (q' := V') b hbw
        rw [Category.assoc, hr₂, Category.assoc, hb', reassoc_of% hs₂]
        exact e₁
    have hsw : (s ≫ b') ≫ e' = (openPart i' V').hom ≫ h := by
      rw [← hsb, Category.assoc, hr₁, H.openMap_hom]
    have hPR := isTorsorInverseImage_of_torsorInverseImageMap hF w s (H₁.openMap_hom α.left hαw) hs₁ Θ (R := R) rfl hsw hR
    refine ⟨V', α, W, b, hbw, ⟨P₀.class, P₀, rfl, hP₀t⟩, hv, Subtype.ext ?_⟩
    let Ψ := (SectionMap.unitGroup h hF).restrict e' (openPart i' V').hom (s ≫ b') hsw
    have HΨ : Ψ.IsInverseImage := (SectionMap.isInverseImage_unitGroup hF).restrict _ _ _ _
    have hΨ : SectionMap.IsGroupMap (G := restrictGroup F e') (G' := restrictGroup F' (openPart i' V').hom) Ψ :=
      (SectionMap.isGroupMap_unitGroup hF).restrict _ _ _ _
    have e₁ := SectionMap.classMap_class (isSheaf_restrictGroup hF' (openPart i' V).hom)
      (isSheaf_restrictGroup hF' (openPart i' V').hom)
      (H₁.isInverseImage_openGroupMap SectionMap.isInverseImage_id α.left hαw)
      (H₁.isGroupMap_openGroupMap SectionMap.isGroupMap_id α.left hαw) hR
    have e₂ := SectionMap.classMap_class hF₁ (isSheaf_restrictGroup hF' (openPart i' V').hom) HΨ hΨ hPR
    have e₃ := SectionMap.classMap_class hF₁ hF₂ HΦr hΦr ⟨Θ₀, hΘ₀⟩
    have e₄ := SectionMap.classMap_comp (Φ := Φr) (Φ' := H.openGroupMap (q := W) (q' := V') (SectionMap.unitGroup h hF) b hbw) (Φ'' := Ψ) (ht := hsb)
      hF₁ hF₂ (isSheaf_restrictGroup hF' (openPart i' V').hom) HΦr hΦr
      (H.isInverseImage_openGroupMap (q := W) (q' := V') (SectionMap.isInverseImage_unitGroup hF) b hbw)
      (H.isGroupMap_openGroupMap (q := W) (q' := V') (SectionMap.isGroupMap_unitGroup hF) b hbw) HΨ hΨ (fun A N j hj x ↦ ?_) P.class
    · refine e₁.trans (e₂.symm.trans (e₄.symm.trans ?_))
      exact congrArg _ e₃
    · have hj' : j ≫ A.hom ≫ e' = (N.hom ≫ (openPart i' V').hom) ≫ h := by
        rw [reassoc_of% hj, ← Category.assoc s, hsw, Category.assoc]
      refine (SectionMap.restrict_comp_app (SectionMap.id (F ⋙ forget GrpCat)) (SectionMap.unitGroup h hF) (Category.comp_id h)
        e' (openPart U.ι W).hom (openPart i' V').hom r hr₁' _ (H.openMap_hom (q := W) (q' := V') b hbw) hsb j hj hj' x).trans ?_
      exact SectionMap.id_comp_app (SectionMap.unitGroup h hF) _ hj' x
  eq_local W := by
    rintro ⟨-, P, rfl, hP⟩ ⟨-, Q, rfl, hQ⟩ V k hk hkPQ v
    have hV : Etale V.hom := V.prop
    have hW : Etale W.hom := W.prop
    let H := tameChange_of_isPullback (Y := Y) hX hU'
    have hF₁ := isSheaf_restrictGroup hF (openPart U.ι W).hom
    have hF' := Scheme.isSheaf_etalePullbackGroup h hF
    let f₁ := pullback.fst W.hom U.ι
    let g₁ := pullback.fst W.hom g
    let eY := pullback.snd W.hom g
    let h₁ := pullback.fst f₁ g₁
    let f'₁ := pullback.snd f₁ g₁
    have hcond : h₁ ≫ f₁ = f'₁ ≫ g₁ := pullback.condition
    let v₀ : V.left ⟶ pullback W.hom g := pullback.lift k V.hom hk
    have hv₀₁ : v₀ ≫ g₁ = k := pullback.lift_fst _ _ _
    have hv₀₂ : v₀ ≫ eY = V.hom := pullback.lift_snd _ _ _
    have hv₀ : Etale v₀ := by
      have : Etale (v₀ ≫ eY) := by rw [hv₀₂]; infer_instance
      exact Etale.of_comp v₀ eY
    -- the inverse images of the two torsors are isomorphic near the point
    have hloc : IsLocallyIsoOverAt f'₁ (etalePullbackTorsor h₁ hF₁ P) (etalePullbackTorsor h₁ hF₁ Q) (v₀ v) := by
      refine ⟨V.left, v₀, hv₀, ⟨v, rfl⟩, ?_⟩
      let d := pullback.fst f'₁ v₀
      let d' := pullback.snd f'₁ v₀
      have hd : d ≫ f'₁ = d' ≫ v₀ := pullback.condition
      let c' : pullback f'₁ v₀ ⟶ U' := hU'.lift (d ≫ h₁ ≫ (openPart U.ι W).hom) (d' ≫ V.hom) (by
        have e₁ : (openPart U.ι W).hom ≫ U.ι = f₁ ≫ W.hom := pullback.condition.symm
        simp only [Category.assoc]
        rw [e₁, reassoc_of% hcond, reassoc_of% hd, ← hk, reassoc_of% hv₀₁])
      have hc'₁ : c' ≫ h = d ≫ h₁ ≫ (openPart U.ι W).hom := hU'.lift_fst _ _ _
      have hc'₂ : c' ≫ i' = d' ≫ V.hom := hU'.lift_snd _ _ _
      let c : pullback f'₁ v₀ ⟶ (openPart i' V).left := pullback.lift d' c' hc'₂.symm
      have hc₁ : c ≫ pullback.fst V.hom i' = d' := pullback.lift_fst _ _ _
      have hc₂ : c ≫ (openPart i' V).hom = c' := pullback.lift_snd _ _ _
      have hck : c ≫ H.openMap k hk = d ≫ h₁ := by
        apply pullback.hom_ext
        · have e₁ := H.openMap_fst k hk
          rw [Category.assoc, e₁, reassoc_of% hc₁, Category.assoc]
          change d' ≫ k = d ≫ h₁ ≫ f₁
          rw [hcond, reassoc_of% hd, hv₀₁]
        · have e₁ := H.openMap_hom k hk
          change (c ≫ H.openMap k hk) ≫ (openPart U.ι W).hom = (d ≫ h₁) ≫ (openPart U.ι W).hom
          rw [Category.assoc, e₁, reassoc_of% hc₂, hc'₁, Category.assoc]
      have hFd := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h₁ hF₁) d
      have HΦk := H.isInverseImage_openGroupMap (SectionMap.isInverseImage_unitGroup hF) k hk
      have hΦk := H.isGroupMap_openGroupMap (SectionMap.isGroupMap_unitGroup hF) k hk
      have hFV := isSheaf_restrictGroup hF' (openPart i' V).hom
      obtain ⟨Φ', HΦ', hΦ', hcomp⟩ := exists_sectionMap_comp_eq hF₁ hFV hFd HΦk hΦk (d ≫ h₁) hck
        (isInverseImage_unitGroupOn hF₁ d) (isGroupMap_unitGroupOn hF₁ d)
      have key (R : Torsor (openPart U.ι W).left.smallEtaleTopology (restrictGroup F (openPart U.ι W).hom)) :
          SectionMap.classMap hFV hFd HΦ' hΦ' (SectionMap.classMap hF₁ hFV HΦk hΦk R.class) =
            (etaleRestrictTorsor d (etalePullbackTorsor h₁ hF₁ R)).class :=
        (SectionMap.classMap_comp hF₁ hFV hFd HΦk hΦk HΦ' hΦ' (isInverseImage_unitGroupOn hF₁ d) (isGroupMap_unitGroupOn hF₁ d) hcomp
          R.class).trans (SectionMap.classMap_class hF₁ hFd (isInverseImage_unitGroupOn hF₁ d) (isGroupMap_unitGroupOn hF₁ d)
            ⟨_, (SectionMap.isEquivariant_unitTorsor (m := h₁) hF₁ R).restrictTarget d (d ≫ h₁) rfl⟩)
      have hPQ : SectionMap.classMap hF₁ hFV HΦk hΦk P.class = SectionMap.classMap hF₁ hFV HΦk hΦk Q.class :=
        congrArg Subtype.val hkPQ
      exact (Torsor.class_eq_class_iff _ _).1 ((key P).symm.trans ((congrArg _ hPQ).trans (key Q)))
    obtain ⟨V₂, v₂, hv₂, ⟨z, hz⟩, ⟨φ⟩⟩ := hinj t p' g hX W.hom (openPart U.ι W).hom f₁
      (IsPullback.of_hasPullback W.hom U.ι).flip eY g₁ (IsPullback.of_hasPullback W.hom g) h₁ f'₁ (IsPullback.of_hasPullback f₁ g₁)
      P Q hP hQ (v₀ v) hloc
    let W' : X.Etale := Scheme.Etale.mk (v₂ ≫ W.hom)
    let b : W' ⟶ W := MorphismProperty.Over.homMk v₂ rfl
    refine ⟨W', b, z, hz.trans ?_, Subtype.ext ?_⟩
    · exact (Scheme.Hom.comp_apply v₀ g₁ v).symm.trans congr($hv₀₁ v)
    · let H₁ := TameChange.refl p Y U.ι
      let d := pullback.fst f₁ v₂
      have hb := etale_w_id b
      let c : (openPart U.ι W').left ⟶ pullback f₁ v₂ := pullback.lift (H₁.openMap b.left hb) (pullback.fst W'.hom U.ι)
        (H₁.openMap_fst b.left hb)
      have hcd : c ≫ d = H₁.openMap b.left hb := pullback.lift_fst _ _ _
      let Φd := (SectionMap.id (restrictGroup F (openPart U.ι W).hom ⋙ forget GrpCat)).restrictTarget d d (Category.comp_id d)
      have HΦd : Φd.IsInverseImage := SectionMap.isInverseImage_id.restrictTarget d d (Category.comp_id d)
      have hΦd : SectionMap.IsGroupMap (G' := restrictGroup (restrictGroup F (openPart U.ι W).hom) d) Φd :=
        (SectionMap.isGroupMap_id (G := restrictGroup F (openPart U.ι W).hom)).restrictTarget d d (Category.comp_id d)
      have hFd := isSheaf_restrictGroup hF₁ d
      have hFW := isSheaf_restrictGroup hF (openPart U.ι W').hom
      have HΨ := H₁.isInverseImage_openGroupMap (SectionMap.isInverseImage_id (A := F ⋙ forget GrpCat)) b.left hb
      have hΨ := H₁.isGroupMap_openGroupMap (SectionMap.isGroupMap_id (G := F)) b.left hb
      obtain ⟨Φ', HΦ', hΦ', hcomp⟩ := exists_sectionMap_comp_eq hF₁ hFd hFW HΦd hΦd (H₁.openMap b.left hb) hcd HΨ hΨ
      have key (R : Torsor (openPart U.ι W).left.smallEtaleTopology (restrictGroup F (openPart U.ι W).hom)) :
          SectionMap.classMap hFd hFW HΦ' hΦ' (etaleRestrictTorsor d R).class = SectionMap.classMap hF₁ hFW HΨ hΨ R.class :=
        (congrArg (SectionMap.classMap hFd hFW HΦ' hΦ') (SectionMap.classMap_class hF₁ hFd HΦd hΦd (P' := etaleRestrictTorsor d R)
          ⟨(SectionMap.id R.obj).restrictTarget d d (Category.comp_id d), fun A N j hj g₀ x ↦ R.map_smul' _ _ _⟩)).symm.trans
          (SectionMap.classMap_comp hF₁ hFd hFW HΦd hΦd HΦ' hΦ' HΨ hΨ hcomp R.class)
      have hPQ : (etaleRestrictTorsor d P).class = (etaleRestrictTorsor d Q).class := (Torsor.class_eq_class_iff _ _).2 ⟨φ⟩
      exact (key P).symm.trans ((congrArg _ hPQ).trans (key Q))

include hX hU' in
/-- XIII 2.4 1): if `Ψ` is bijective on stalks, it is an isomorphism of sheaves: `R¹_tame i'_* F'` is the inverse image of
`R¹_tame i_* F`. -/
theorem isInverseImage_tameR1BaseChange (hinj : IsInjectiveTameBaseChangeR1 p Y hF) (hsurj : IsSurjectiveTameBaseChangeR1 p Y hF) :
    (tameR1BaseChange hF hY hX hU').IsInverseImage :=
  (isInverseImage_tameH1BaseChange hF hY hX hU' hinj hsurj).sheafify

include hX hU' in
/-- **XIII 2.4 1) for sheaves of groups, case b)**: let `F` be a sheaf of groups on `U`, locally constant with finite values and tamely
ramified along `Y` relative to `S`. For every change of base `S' ⟶ S`, the map of sheaves
`Ψ : g^*(R¹_tame i_* F) ⟶ R¹_tame i'_* F'` is an isomorphism. This is stated as: the map of sections `Ψ` makes `R¹_tame i'_* F'` the
inverse image of `R¹_tame i_* F`. -/
theorem isInverseImage_tameR1BaseChange_of_isLocallyConstantConstructible (hU : (U : Set X) = Yᶜ)
    (hfin : IsLocallyConstantConstructible (groupSheaf hF)) (htame : IsTamelyRamifiedSheaf p Y U (groupSheaf hF)) :
    (tameR1BaseChange hF hY hX hU').IsInverseImage :=
  isInverseImage_tameR1BaseChange hF hY hX hU' (isInjectiveTameBaseChangeR1 hF hU hY hfin htame)
    (isSurjectiveTameBaseChangeR1 hF hU hY hfin htame)

end Main

end SGA.SGA1.ExposeXIII
