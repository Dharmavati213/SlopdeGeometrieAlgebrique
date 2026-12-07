/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceShortExact
import SGA.SGA1.ExposeXIII.TameEtaleLocal
import SGA.SGA1.ExposeXIII.TameFromBase
import SGA.SGA1.ExposeXIII.TameProperComposition

/-!
# SGA 1, Exposé XIII, 2.10: tame coverings lift from the closed fibre

Let `A` be a strictly henselian local ring, `f : X ⟶ Spec A` proper, `Y` the support of a divisor with normal crossings relative to `A`, and `U = X - Y`. Let `U₀` be the fibre of
`U` at a geometric point over the closed point.

* `isTamelyRamifiedSheaf_locConstGroup`: a constant sheaf of finite groups is tame.
* `exists_sheaf_lift_of_isGalois_tame`: each tame Galois covering `Q` of `U₀` is the inverse image of a tame covering of `U`.

The order of the Galois group may be divisible by the residue characteristic. The lift is made from XIII 2.7 1) for tame torsors (`exists_hasInverseTorsor_of_isTameOn`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing PreGaloisCategory
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor locConstGroup isSheaf_locConstGroup etaleYoneda locConstConstantGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Constant

/-- The inverse image of a constant sheaf of groups. -/
lemma nonempty_etalePullback_locConstGroup_iso {T T' : Scheme.{u}} (m : T' ⟶ T) (C : Type u) [Group C] :
    Nonempty ((etalePullback m).obj (groupSheaf (isSheaf_locConstGroup T C)) ≅ groupSheaf (isSheaf_locConstGroup T' C)) := by
  have H₁ : Scheme.IsInverseImageMap m (groupSheaf (isSheaf_locConstGroup T C)).obj (groupSheaf (isSheaf_locConstGroup T' C)).obj fun W g ↦ (lcMap C m).family W g :=
    (isInverseImage_lcMap C m).isInverseImageMap_hom (isGroupMap_lcMap C m)
  exact ⟨asIso H₁.toHom⟩

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} (hY : IsNormalCrossingsSupport p Y) (C : Type u) [Group C] [Finite C]

/-- A constant sheaf of finite groups is locally constant with finite values. -/
lemma isLocallyConstantConstructible_locConstGroup (T : Scheme.{u}) : IsLocallyConstantConstructible (groupSheaf (isSheaf_locConstGroup T C)) :=
  (locConstConstantGroup T C).isLocallyConstantFiniteSheaf (isSheaf_locConstGroup T C)

include hY in
/-- A constant sheaf of finite groups is tame. -/
theorem isTamelyRamifiedSheaf_locConstGroup : IsTamelyRamifiedSheaf p Y U (groupSheaf (isSheaf_locConstGroup (U : Scheme.{u}) C)) := by
  obtain ⟨φ⟩ := nonempty_etalePullback_locConstGroup_iso (U.ι ≫ p) C
  refine (isTameOn_ι_iff hY).1 (isTameOn_etalePullback_of_base (B := groupSheaf (isSheaf_locConstGroup S C)) (fun Ω _ _ s ↦ ?_) φ)
  exact (isLocallyConstantConstructible_locConstGroup C S).etalePullback s

end Constant

section Lift

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {k : Type u} [Field k] [IsSepClosed k] {α : A ⟶ .of k} [IsLocalHom α.hom] {X : Scheme.{u}} {f : X ⟶ Spec A}
  [IsProper f] {U : X.Opens} [QuasiCompact U.ι] (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) {X₀ : Scheme.{u}} {e₀ : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of k)}
  (sq₀ : IsPullback e₀ f₀ f (Spec.map α)) [ConnectedSpace (e₀ ⁻¹ᵁ U : Scheme.{u})]

include hY sq₀ in
/-- **XIII 2.10, tame coverings lift**: let `A` be a strictly henselian local ring, `f : X ⟶ Spec A` proper, and `U` the complement of a divisor with normal crossings relative to
`A`. Each tame Galois covering `Q` of the geometric closed fibre `U₀` of `U` is the inverse image of a locally constant tame sheaf with finite values on `U`. -/
theorem exists_sheaf_lift_of_isGalois_tame (Q : FEt (e₀ ⁻¹ᵁ U : Scheme.{u})) [IsGalois Q]
    (hQ : IsTamelyRamifiedCovering f₀ ((e₀ ⁻¹ᵁ U : X₀.Opens) : Set X₀)ᶜ (e₀ ⁻¹ᵁ U) (fEtObj Q)) :
    ∃ B : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u), IsLocallyConstantConstructible B ∧ IsTamelyRamifiedSheaf f (U : Set X)ᶜ U B ∧
      Nonempty ((etalePullback (e₀ ∣_ U)).obj B ≅ (etaleYoneda _).obj (fEtObj Q)) := by
  let C := Aut Q
  let U₀ : X₀.Opens := e₀ ⁻¹ᵁ U
  let m₀ : (U₀ : Scheme.{u}) ⟶ U := e₀ ∣_ U
  let F := locConstGroup (U : Scheme.{u}) C
  have hF := isSheaf_locConstGroup (U : Scheme.{u}) C
  have hfin : IsLocallyConstantConstructible (groupSheaf hF) := isLocallyConstantConstructible_locConstGroup C _
  have htame := isTamelyRamifiedSheaf_locConstGroup (U := U) hY C
  have hU' : IsPullback m₀ U₀.ι U.ι e₀ := isPullback_morphismRestrict e₀ U
  have hUm : (𝟙 _ ≫ m₀) ≫ U.ι = U₀.ι ≫ e₀ := by rw [Category.id_comp, hU'.w]
  -- the torsor
  have hG₁ := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup m₀ hF) (𝟙 (U₀ : Scheme.{u}))
  have hFA := isSheaf_locConstGroup (U₀ : Scheme.{u}) C
  have HΦ := isInverseImage_lcMap C (𝟙 (U₀ : Scheme.{u}) ≫ m₀)
  have hΦ := isGroupMap_lcMap C (𝟙 (U₀ : Scheme.{u}) ≫ m₀)
  obtain ⟨ι, hι, -⟩ := SectionMap.exists_groupIso hF hG₁ hFA (isInverseImage_unitGroupOn hF (𝟙 (U₀ : Scheme.{u})))
    (isGroupMap_unitGroupOn hF (𝟙 (U₀ : Scheme.{u}))) HΦ hΦ
  let P' : Torsor (U₀ : Scheme.{u}).smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup m₀ hF) (𝟙 (U₀ : Scheme.{u}))) := (galoisTorsor Q).ofGroupHom ι
  have hP'Q : P'.toSheaf = (etaleYoneda _).obj (fEtObj Q) := rfl
  have hY₀ : IsNormalCrossingsSupport f₀ (e₀ ⁻¹' (U : Set X)ᶜ) := hY.of_isPullback sq₀
  have hP' : IsTameOn (𝟙 X₀ ≫ f₀) ((𝟙 X₀ : X₀ ⟶ X₀) ⁻¹' (e₀ ⁻¹' (U : Set X)ᶜ)) U₀.ι P'.toSheaf := by
    have h₁ : IsTameOn f₀ (e₀ ⁻¹' (U : Set X)ᶜ) U₀.ι P'.toSheaf := (isTameOn_ι_iff hY₀).2 hQ
    exact IsTamelyRamifiedSheaf.congr (Category.id_comp f₀).symm (by ext; rfl) h₁
  have hk : IsStrictlyHenselian (CommRingCat.of k) := isStrictlyHenselian_of_isSepClosed k
  obtain ⟨S₃, s₃, S₁, l, hl, R, hs₃, ⟨Θ, hΘ⟩, hRt⟩ := exists_hasInverseTorsor_of_isTameOn (compl_compl _).symm hY hF hfin htame sq₀ hU' P' hP' hUm (closedPoint k)
  -- sections of the étale schemes over the bases
  have hS₃ : Etale S₃.hom := S₃.prop
  have hS₁ : Etale S₁.hom := S₁.prop
  obtain ⟨σ₃, hσ₃⟩ := exists_section_of_isStrictlyHenselian (A := .of k) S₃.hom ⟨s₃, hs₃⟩
  obtain ⟨σ₁, hσ₁, hσ₁₃⟩ := exists_lift_of_isLocalHom α (𝟙 (Spec A)) S₁.hom (σ₃ ≫ l) (by
    rw [Category.assoc, hl, reassoc_of% hσ₃, Category.comp_id])
  let E := (Scheme.Etale.pullback U.ι).obj ((Scheme.Etale.pullback f).obj S₁)
  let E' := (Scheme.Etale.pullback U₀.ι).obj ((Scheme.Etale.pullback f₀).obj S₃)
  let mE : E'.left ⟶ E.left := SectionMap.directImageMap hUm (SectionMap.directImageMap sq₀.w l hl) (SectionMap.directImageMap_hom sq₀.w l hl)
  have hmE : mE ≫ E.hom = E'.hom ≫ 𝟙 _ ≫ m₀ := SectionMap.directImageMap_hom hUm _ _
  -- the sections of the étale schemes over `U` and `U₀`
  let a : X ⟶ ((Scheme.Etale.pullback f).obj S₁).left := pullback.lift (f ≫ σ₁) (𝟙 X) (by rw [Category.assoc, hσ₁, Category.comp_id, Category.id_comp])
  have ha₁ : a ≫ pullback.fst S₁.hom f = f ≫ σ₁ := pullback.lift_fst _ _ _
  have ha₂ : a ≫ ((Scheme.Etale.pullback f).obj S₁).hom = 𝟙 X := pullback.lift_snd _ _ _
  let a₀ : X₀ ⟶ ((Scheme.Etale.pullback f₀).obj S₃).left := pullback.lift (f₀ ≫ σ₃) (𝟙 X₀) (by rw [Category.assoc, hσ₃, Category.comp_id, Category.id_comp])
  have ha₀₁ : a₀ ≫ pullback.fst S₃.hom f₀ = f₀ ≫ σ₃ := pullback.lift_fst _ _ _
  have ha₀₂ : a₀ ≫ ((Scheme.Etale.pullback f₀).obj S₃).hom = 𝟙 X₀ := pullback.lift_snd _ _ _
  let b : (U : Scheme.{u}) ⟶ E.left := pullback.lift (U.ι ≫ a) (𝟙 _) (by rw [Category.assoc, ha₂, Category.comp_id, Category.id_comp])
  have hb₁ : b ≫ pullback.fst _ U.ι = U.ι ≫ a := pullback.lift_fst _ _ _
  have hb₂ : b ≫ E.hom = 𝟙 _ := pullback.lift_snd _ _ _
  let b₀ : (U₀ : Scheme.{u}) ⟶ E'.left := pullback.lift (U₀.ι ≫ a₀) (𝟙 _) (by rw [Category.assoc, ha₀₂, Category.comp_id, Category.id_comp])
  have hb₀₁ : b₀ ≫ pullback.fst _ U₀.ι = U₀.ι ≫ a₀ := pullback.lift_fst _ _ _
  have hb₀₂ : b₀ ≫ E'.hom = 𝟙 _ := pullback.lift_snd _ _ _
  have haa : a₀ ≫ SectionMap.directImageMap sq₀.w l hl = e₀ ≫ a := by
    apply pullback.hom_ext
    · have h₁ : SectionMap.directImageMap sq₀.w l hl ≫ pullback.fst S₁.hom f = pullback.fst S₃.hom f₀ ≫ l := SectionMap.directImageMap_fst _ _ _
      rw [Category.assoc, h₁, reassoc_of% ha₀₁, Category.assoc, ha₁, ← hσ₁₃, reassoc_of% sq₀.w]
    · have h₁ : SectionMap.directImageMap sq₀.w l hl ≫ ((Scheme.Etale.pullback f).obj S₁).hom = ((Scheme.Etale.pullback f₀).obj S₃).hom ≫ e₀ :=
        SectionMap.directImageMap_hom _ _ _
      refine (Category.assoc _ _ _).trans ((congrArg (a₀ ≫ ·) h₁).trans ?_)
      rw [reassoc_of% ha₀₂]
      exact ((Category.assoc _ _ _).trans ((congrArg (e₀ ≫ ·) ha₂).trans (Category.comp_id _))).symm
  have hbb : b₀ ≫ mE = m₀ ≫ b := by
    apply pullback.hom_ext
    · have h₁ : mE ≫ pullback.fst _ U.ι = pullback.fst _ U₀.ι ≫ SectionMap.directImageMap sq₀.w l hl := SectionMap.directImageMap_fst hUm _ _
      refine (Category.assoc _ _ _).trans ((congrArg (b₀ ≫ ·) h₁).trans ?_)
      rw [reassoc_of% hb₀₁, haa, Category.assoc, hb₁, reassoc_of% hU'.w]
    · refine (Category.assoc _ _ _).trans ((congrArg (b₀ ≫ ·) hmE).trans ?_)
      rw [reassoc_of% hb₀₂, Category.id_comp]
      exact ((Category.assoc _ _ _).trans ((congrArg (m₀ ≫ ·) hb₂).trans (Category.comp_id _))).symm
  -- the sheaf on `U`
  have hFE := isSheaf_restrictGroup hF E.hom
  have hRfin : IsLocallyConstantConstructible R.toSheaf := by
    have hfin₁ : IsLocallyConstantConstructible (groupSheaf hFE) :=
      (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin E.hom).of_iso ((Scheme.etalePullbackIsoRestrict E.hom).app (groupSheaf hF))
    exact Scheme.isLocallyConstantFiniteSheaf_torsor hFE hfin₁ R
  refine ⟨(etalePullback b).obj R.toSheaf, hRfin.etalePullback b, ?_, ?_⟩
  · -- it is tame near each point of the closed fibre, so everywhere
    refine IsTamelyRamifiedSheaf.of_etale_local hY (hRfin.etalePullback b) fun x _ ↦ ?_
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : X₀, x ⤳ e₀ y₀ := by
      have h₁ : IsClosed (f '' closure {x}) := f.isClosedMap _ isClosed_closure
      have h₂ : f x ∈ f '' closure {x} := ⟨x, subset_closure rfl, rfl⟩
      obtain ⟨x₁, hx₁, hx₁'⟩ := (IsLocalRing.specializes_closedPoint (R := A) (f x)).mem_closed h₁ h₂
      have h₃ : f x₁ = Spec.map α (closedPoint k) := hx₁'.trans (Spec_closedPoint (f := α)).symm
      obtain ⟨y₀, hy₀, -⟩ := Scheme.exists_preimage_of_isPullback sq₀ x₁ (closedPoint k) h₃
      exact ⟨y₀, hy₀ ▸ specializes_iff_mem_closure.2 hx₁⟩
    obtain ⟨V₃, d, v, hdv, hVt⟩ := hRt (a₀ y₀)
    have hdv' : d.left v = a (e₀ y₀) := by
      rw [hdv]
      exact (Scheme.Hom.comp_apply a₀ _ y₀).symm.trans ((congr($haa y₀)).trans (Scheme.Hom.comp_apply e₀ a y₀))
    -- the étale neighbourhood
    let EX := (Scheme.Etale.pullback f).obj S₁
    have hEX : Etale EX.hom := EX.prop
    have hV₃ : Etale V₃.hom := V₃.prop
    have hdw : d.left ≫ EX.hom = V₃.hom := MorphismProperty.Over.w d
    have hde : Etale d.left := by
      have h₁ : Etale (d.left ≫ EX.hom) := by rw [hdw]; exact hV₃
      exact Etale.of_comp d.left EX.hom
    have hae : Etale a := by
      have h₁ : Etale (a ≫ EX.hom) := by rw [ha₂]; infer_instance
      exact Etale.of_comp a EX.hom
    let v₄ : pullback a d.left ⟶ X := pullback.fst a d.left
    let c : pullback a d.left ⟶ V₃.left := pullback.snd a d.left
    have hv₄ : Etale v₄ := inferInstance
    have hce : Etale c := inferInstance
    have hcV : c ≫ V₃.hom = v₄ := by
      rw [← hdw, ← Category.assoc, ← pullback.condition, Category.assoc, ha₂, Category.comp_id]
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := d.left) (e₀ y₀) v hdv'.symm
    refine ⟨pullback a d.left, v₄, hv₄, ?_, ?_⟩
    · exact hy₀.mem_open v₄.isOpenMap.isOpen_range ⟨w, hw⟩
    · let i₃ : ((Scheme.Etale.pullback U.ι).obj V₃).left ⟶ V₃.left := pullback.fst V₃.hom U.ι
      let ρ : ((Scheme.Etale.pullback U.ι).obj V₃).left ⟶ E.left := ((Scheme.Etale.pullback U.ι).map d).left
      let Rd := restrictTorsorAlong U.ι d R
      have hF₃ := isSheaf_restrictGroup hF ((Scheme.Etale.pullback U.ι).obj V₃).hom
      have hfin₃ : IsLocallyConstantConstructible (groupSheaf hF₃) :=
        (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin ((Scheme.Etale.pullback U.ι).obj V₃).hom).of_iso
          ((Scheme.etalePullbackIsoRestrict ((Scheme.Etale.pullback U.ι).obj V₃).hom).app (groupSheaf hF))
      have hRdfin : IsLocallyConstantConstructible Rd.toSheaf := Scheme.isLocallyConstantFiniteSheaf_torsor hF₃ hfin₃ Rd
      let c' : (v₄ ⁻¹ᵁ U : Scheme.{u}) ⟶ ((Scheme.Etale.pullback U.ι).obj V₃).left := pullback.lift ((v₄ ⁻¹ᵁ U).ι ≫ c) (v₄ ∣_ U) (by
        rw [Category.assoc, hcV, morphismRestrict_ι])
      have hc'₁ : c' ≫ i₃ = (v₄ ⁻¹ᵁ U).ι ≫ c := pullback.lift_fst _ _ _
      have hc'₂ : c' ≫ ((Scheme.Etale.pullback U.ι).obj V₃).hom = v₄ ∣_ U := pullback.lift_snd _ _ _
      have h₁ := IsTameOn.of_weaklyEtale (hY.comp_etale V₃.hom) hRdfin hVt c (v₄ ⁻¹ᵁ U).ι c' hc'₁
      have h₂ : c ≫ V₃.hom ≫ f = v₄ ≫ f := by rw [← Category.assoc, hcV]
      have h₃ : c ⁻¹' (V₃.hom ⁻¹' (U : Set X)ᶜ) = v₄ ⁻¹' (U : Set X)ᶜ := by
        ext z
        change ¬ V₃.hom (c z) ∈ U ↔ ¬ v₄ z ∈ U
        rw [← hcV]
        exact not_congr (iff_of_eq (congrArg (· ∈ U) (Scheme.Hom.comp_apply c V₃.hom z).symm))
      have hY₄ : IsNormalCrossingsSupport (v₄ ≫ f) (v₄ ⁻¹' (U : Set X)ᶜ) := hY.comp_etale v₄
      have h₄ : IsTameOn (v₄ ≫ f) (v₄ ⁻¹' (U : Set X)ᶜ) (v₄ ⁻¹ᵁ U).ι ((etalePullback c').obj Rd.toSheaf) := IsTamelyRamifiedSheaf.congr h₂ h₃ h₁
      have hcb : c' ≫ ρ = v₄ ∣_ U ≫ b := by
        apply pullback.hom_ext
        · have h₅ : ρ ≫ pullback.fst _ U.ι = i₃ ≫ d.left := pullback.lift_fst _ _ _
          refine (Category.assoc _ _ _).trans ((congrArg (c' ≫ ·) h₅).trans ?_)
          rw [reassoc_of% hc'₁, ← pullback.condition, Category.assoc, hb₁, morphismRestrict_ι_assoc]
        · have h₅ : ρ ≫ E.hom = ((Scheme.Etale.pullback U.ι).obj V₃).hom := MorphismProperty.Over.w ((Scheme.Etale.pullback U.ι).map d)
          refine (Category.assoc _ _ _).trans ((congrArg (c' ≫ ·) h₅).trans ?_)
          rw [hc'₂]
          exact ((Category.assoc _ _ _).trans ((congrArg (v₄ ∣_ U ≫ ·) hb₂).trans (Category.comp_id _))).symm
      have j : (etalePullback c').obj Rd.toSheaf ≅ (etalePullback (v₄ ∣_ U)).obj ((etalePullback b).obj R.toSheaf) :=
        (etalePullback c').mapIso ((Scheme.etalePullbackIsoRestrict ρ).app R.toSheaf).symm ≪≫ (Scheme.etalePullbackComp c' ρ).app R.toSheaf ≪≫
          eqToIso (by rw [hcb]) ≪≫ ((Scheme.etalePullbackComp (v₄ ∣_ U) b).app R.toSheaf).symm
      exact ((isTameOn_ι_iff hY₄).1 h₄).of_iso j
  -- the comparison on `E'`
  have HΦE := (isInverseImage_unitGroupOn hF (h := m₀) (𝟙 (U₀ : Scheme.{u}))).restrict E.hom E'.hom mE hmE
  have hΦE := (isGroupMap_unitGroupOn hF (h := m₀) (𝟙 (U₀ : Scheme.{u}))).restrict E.hom E'.hom mE hmE
  obtain ⟨i⟩ := SectionMap.nonempty_toSheaf_iso (G := restrictGroup F E.hom)
    (G' := restrictGroup (restrictGroup (Scheme.etalePullbackGroup m₀ hF) (𝟙 (U₀ : Scheme.{u}))) E'.hom) HΦE hΦE hΘ
  have j₁ : (etalePullback m₀).obj ((etalePullback b).obj R.toSheaf) ≅ (etalePullback b₀).obj ((etalePullback mE).obj R.toSheaf) :=
    (Scheme.etalePullbackComp m₀ b).app R.toSheaf ≪≫ eqToIso (by rw [hbb]) ≪≫ ((Scheme.etalePullbackComp b₀ mE).app R.toSheaf).symm
  have j₂ : (etalePullback b₀).obj (etaleRestrictTorsor E'.hom P').toSheaf ≅ P'.toSheaf :=
    (etalePullback b₀).mapIso ((Scheme.etalePullbackIsoRestrict E'.hom).app P'.toSheaf).symm ≪≫ (Scheme.etalePullbackComp b₀ E'.hom).app P'.toSheaf ≪≫
      eqToIso (by rw [hb₀₂]) ≪≫ etalePullbackIdIso P'.toSheaf
  exact ⟨j₁ ≪≫ (etalePullback b₀).mapIso i ≪≫ j₂⟩

end Lift

end SGA.SGA1.ExposeXIII
