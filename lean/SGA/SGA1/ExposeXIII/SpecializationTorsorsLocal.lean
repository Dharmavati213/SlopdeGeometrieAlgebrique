/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionsStrictlyHenselian
import SGA.Foundations.Etale.TorsorClassInverseImage
import SGA.SGA1.ExposeXIII.CohomologicalPropernessRestrict

/-!
# SGA 1, Exposé XIII, 1.14: torsors and local changes of a strictly henselian base

Let `f : X ⟶ S`, and `F` a sheaf of groups on `X` such that `a₁` is surjective after every change of base (`IsSurjectiveBaseChangeR1`).

* `exists_torsor_of_isLocalHom`: let `A → A'` be a local homomorphism of strictly henselian rings over `S`. Every torsor under `F` on
  `X ×_S Spec A'` comes from `X ×_S Spec A`.

This is the torsor version of `IsCohomologicallyProperLEZero.restrictsBijectively_of_isLocalHom`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}

section Section

/-- A strictly henselian ring has a geometric point over its closed point. -/
lemma exists_isLocalHom_isSepClosed (A : CommRingCat.{u}) [IsStrictlyHenselian A] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω) (α : A ⟶ .of Ω), IsLocalHom α.hom := by
  have h₁ := (isStrictlyHenselian_iff A).1 ‹_›
  have : IsSepClosed (ResidueField A) := h₁.2
  exact ⟨ResidueField A, inferInstance, inferInstance, CommRingCat.ofHom (residue A), inferInstanceAs (IsLocalHom (residue A))⟩

/-- An étale scheme over a strictly henselian ring, with a point over the closed point, has a section through this point. -/
lemma exists_section_of_isStrictlyHenselian {A : CommRingCat.{u}} [IsStrictlyHenselian A] {W : Scheme.{u}} (w : W ⟶ Spec A) [Etale w]
    (h : closedPoint A ∈ Set.range w) : ∃ σ : Spec A ⟶ W, σ ≫ w = 𝟙 _ := by
  obtain ⟨Ω, _, _, α, hα⟩ := exists_isLocalHom_isSepClosed A
  obtain ⟨z, hz⟩ := h
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed w (Spec.map α) z
    (hz.trans ((congrArg (Spec.map α) (Subsingleton.elim _ _)).trans (Spec_closedPoint (f := α))).symm)
  obtain ⟨σ, hσ, -⟩ := Scheme.exists_lift_of_isStrictlyHenselian α (𝟙 (Spec A)) w l (by rw [hl, Category.comp_id])
  exact ⟨σ, hσ⟩

/-- Let `A → A'` be a local homomorphism of strictly henselian rings over `S`. A map from `Spec A'` to a scheme étale over `S` comes from
`Spec A`. -/
lemma exists_lift_of_isLocalHom {A A' : CommRingCat.{u}} [IsStrictlyHenselian A] [IsStrictlyHenselian A'] (φ : A ⟶ A') [IsLocalHom φ.hom]
    (a : Spec A ⟶ S) {W : Scheme.{u}} (w : W ⟶ S) [Etale w] (β : Spec A' ⟶ W) (hβ : β ≫ w = Spec.map φ ≫ a) :
    ∃ σ : Spec A ⟶ W, σ ≫ w = a ∧ Spec.map φ ≫ σ = β := by
  obtain ⟨Ω, _, _, α, hα⟩ := exists_isLocalHom_isSepClosed A'
  have hφα : IsLocalHom (φ ≫ α).hom := inferInstanceAs (IsLocalHom (α.hom.comp φ.hom))
  obtain ⟨σ, hσ, hσα⟩ := Scheme.exists_lift_of_isStrictlyHenselian (φ ≫ α) a w (Spec.map α ≫ β) (by
    rw [Category.assoc, hβ, Spec.map_comp, Category.assoc])
  refine ⟨σ, hσ, Scheme.eq_of_etale_of_closedPoint_eq w (by rw [Category.assoc, hσ, hβ]) α ?_⟩
  rw [← hσα, Spec.map_comp, Category.assoc]

end Section

section Torsor

variable {A A' : CommRingCat.{u}} [IsStrictlyHenselian A] [IsStrictlyHenselian A'] {φ : A ⟶ A'} [IsLocalHom φ.hom] {a : Spec A ⟶ S}
  {XA XA' : Scheme.{u}} {gA : XA ⟶ X} {fA : XA ⟶ Spec A} (hA : IsPullback gA fA f a) {b : XA' ⟶ XA} {fA' : XA' ⟶ Spec A'}
  (hb : IsPullback b fA' fA (Spec.map φ)) {FA : XA.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hFA : Presieve.IsSheaf XA.smallEtaleTopology (FA ⋙ forget GrpCat)) {FA' : XA'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hFA' : Presieve.IsSheaf XA'.smallEtaleTopology (FA' ⋙ forget GrpCat))
  {ΦA : SectionMap gA (F ⋙ forget GrpCat) (FA ⋙ forget GrpCat)} (HΦA : ΦA.IsInverseImage) (hΦA : ΦA.IsGroupMap)
  {Φb : SectionMap b (FA ⋙ forget GrpCat) (FA' ⋙ forget GrpCat)} (HΦb : Φb.IsInverseImage) (hΦb : Φb.IsGroupMap)

include hA hb hFA hFA' HΦA hΦA HΦb hΦb in
/-- Let `F` be a sheaf of groups on `X` such that `a₁` is surjective after every change of base. Let `A → A'` be a local homomorphism of
strictly henselian rings over `S`. Every torsor under `F` on `X ×_S Spec A'` comes from a torsor on `X ×_S Spec A`. -/
theorem exists_torsor_of_isLocalHom (H : IsSurjectiveBaseChangeR1 (𝟙 S) f hF) (P' : Torsor XA'.smallEtaleTopology FA') :
    ∃ (P : Torsor XA.smallEtaleTopology FA) (Θ : SectionMap b P.obj P'.obj), Φb.IsEquivariant Θ := by
  let h : XA' ⟶ X := b ≫ gA
  let g : Spec A' ⟶ S := Spec.map φ ≫ a
  have hX : IsPullback h fA' f g := hb.paste_horiz hA
  -- the two inverse images of the group
  have hS := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hF) (𝟙 XA')
  have hbg : b ≫ gA = 𝟙 XA' ≫ h := (Category.id_comp _).symm
  have H₂ := HΦA.comp HΦb (𝟙 XA' ≫ h) hbg
  have hΦ₂ := hΦA.comp hΦb (𝟙 XA' ≫ h) hbg
  obtain ⟨ι, hι, hιΦ⟩ := SectionMap.exists_groupIso hF hS hFA' (isInverseImage_unitGroupOn hF (𝟙 XA')) (isGroupMap_unitGroupOn hF (𝟙 XA'))
    H₂ hΦ₂
  -- the torsor comes from a scheme étale over `S`
  obtain ⟨Y₁, X₁, e, _, e', _, f₁, hsq₁, P₁, Y₂, X₂, a₂, _, b₂, hb₂, a', _, f₂, hsq₂, b', hb', w, hy, ⟨Θ⟩⟩ :=
    H g (𝟙 _) g h fA' (IsPullback.of_vert_isIso ⟨by simp⟩) hX (𝟙 _) (𝟙 _) fA' (IsPullback.of_horiz_isIso ⟨by simp⟩) (P'.ofGroupHom ι)
      (closedPoint A')
  obtain ⟨σ', hσ'⟩ := exists_section_of_isStrictlyHenselian a₂ hy
  obtain ⟨σ, hσ, hσβ⟩ := exists_lift_of_isLocalHom φ a e (σ' ≫ b₂) (by
    rw [Category.assoc, hb₂, reassoc_of% hσ', Category.id_comp])
  -- the maps to `X₁` and `X₂`
  let τ : XA' ⟶ X₂ := hsq₂.lift (𝟙 _) (fA' ≫ σ') (by rw [Category.id_comp, Category.assoc, hσ', Category.comp_id])
  have hτ₁ : τ ≫ a' = 𝟙 _ := hsq₂.lift_fst _ _ _
  have hτ₂ : τ ≫ f₂ = fA' ≫ σ' := hsq₂.lift_snd _ _ _
  let μ : XA ⟶ X₁ := hsq₁.lift gA (fA ≫ σ) (by rw [Category.assoc, hσ, hA.w])
  have hμ₁ : μ ≫ e' = gA := hsq₁.lift_fst _ _ _
  have hμ₂ : μ ≫ f₁ = fA ≫ σ := hsq₁.lift_snd _ _ _
  let m : XA' ⟶ X₁ := τ ≫ b'
  have hm : b ≫ μ = m := by
    apply hsq₁.hom_ext
    · rw [Category.assoc, hμ₁, Category.assoc, w, reassoc_of% hτ₁, Category.id_comp]
    · rw [Category.assoc, hμ₂, Category.assoc, hb', reassoc_of% hτ₂, reassoc_of% hb.w, hσβ]
  -- the inverse image on `XA`
  let ΦP := ΦA.restrictSource e' μ hμ₁
  have HΦP : ΦP.IsInverseImage := HΦA.restrictSource e' μ hμ₁
  have hΦP : SectionMap.IsGroupMap (G := restrictGroup F e') ΦP := hΦA.restrictSource e' μ hμ₁
  obtain ⟨P, ΘP, hΘP⟩ := SectionMap.exists_torsor (isSheaf_restrictGroup hF e') hFA HΦP hΦP P₁
  -- the torsor `P'` is the inverse image of `P₁`
  let P'₀ := P'.ofGroupHom ι
  let Θ₀ : SectionMap τ (etaleRestrictTorsor a' P'₀).obj P'₀.obj := (SectionMap.id P'₀.obj).restrictSource a' τ hτ₁
  let Θ₁ : SectionMap m P₁.obj P'.obj := Θ.sectionMap.comp Θ₀ m rfl
  have hΘ₁ : (ΦP.comp Φb m hm).IsEquivariant Θ₁ := fun W N j hj x p ↦ by
    let V := (Scheme.Etale.pullback b').obj W
    have hl : j ≫ W.hom = (N.hom ≫ τ) ≫ b' := by rw [hj, Category.assoc]
    let l : N.left ⟶ V.left := pullback.lift j (N.hom ≫ τ) hl
    have hl₁ : l ≫ pullback.fst W.hom b' = j := pullback.lift_fst _ _ _
    have hl₂ : l ≫ V.hom = N.hom ≫ τ := pullback.lift_snd _ _ _
    let r : N ⟶ (Scheme.Etale.map a').obj V := MorphismProperty.Over.homMk l (by
      change l ≫ V.hom ≫ a' = N.hom
      rw [reassoc_of% hl₂, hτ₁]
      exact Category.comp_id _)
    let y : (restrictGroup (Scheme.etalePullbackGroup h hF) (𝟙 XA')).obj (op ((Scheme.Etale.map a').obj V)) :=
      SectionMap.gapp (G := restrictGroup F e') (G' := (Scheme.Etale.map a').op ⋙ restrictGroup (Scheme.etalePullbackGroup h hF) (𝟙 XA'))
        ((unitGroupOn hF h (𝟙 XA')).restrict e' a' b' w) (V := V) (pullback.fst W.hom b') pullback.condition x
    have e₁ := Θ.isEquivariant_sectionMap hF w (W := W) (V := V) (pullback.fst W.hom b') pullback.condition x p
    have e₂ : Θ₁.app j hj (x • p) = P'₀.obj.map r.op (Θ.sectionMap.app (V := V) (pullback.fst W.hom b') pullback.condition (x • p)) := rfl
    have e₃ : Θ₁.app j hj p = P'₀.obj.map r.op (Θ.sectionMap.app (V := V) (pullback.fst W.hom b') pullback.condition p) := rfl
    -- the image of `x`
    let W₀ := (Scheme.Etale.map e').obj W
    have hj₀ : j ≫ W₀.hom = N.hom ≫ 𝟙 XA' ≫ h := by
      change j ≫ W.hom ≫ e' = _
      rw [reassoc_of% hl, w, reassoc_of% hτ₁]
    have e₄ : (restrictGroup (Scheme.etalePullbackGroup h hF) (𝟙 XA')).map r.op y = (unitGroupOn hF h (𝟙 XA')).gapp (W := W₀) j hj₀ x :=
      (unitGroupOn hF h (𝟙 XA')).map_app (W := W₀) (V := (Scheme.Etale.map a').obj V) (V' := N) (pullback.fst W.hom b') (by
        change pullback.fst W.hom b' ≫ W.hom ≫ e' = (pullback.snd W.hom b' ≫ a') ≫ 𝟙 XA' ≫ h
        rw [pullback.condition_assoc, w, Category.assoc]) r j hj₀ hl₁ x
    have e₅ : ι.app (op N) ((unitGroupOn hF h (𝟙 XA')).gapp (W := W₀) j hj₀ x) = (ΦP.comp Φb m hm).gapp j hj x := by
      refine (hιΦ W₀ N j hj₀ x).trans ?_
      have hk₀ : pullback.fst W.hom μ ≫ W₀.hom = ((Scheme.Etale.pullback μ).obj W).hom ≫ gA := by
        change pullback.fst W.hom μ ≫ W.hom ≫ e' = pullback.snd W.hom μ ≫ gA
        rw [pullback.condition_assoc, hμ₁]
      exact ΦA.comp_app Φb (𝟙 XA' ≫ h) hbg (W := W₀) (V := (Scheme.Etale.pullback μ).obj W) (N := N) (pullback.fst W.hom μ) hk₀
        (pullback.lift j (N.hom ≫ b) (by rw [hj, ← hm, Category.assoc])) (pullback.lift_snd _ _ _) j hj₀ (pullback.lift_fst _ _ _) x
    refine e₂.trans ((congrArg (P'₀.obj.map r.op) e₁).trans ?_)
    refine (P'₀.map_smul' r.op y _).trans ?_
    have e₆ : ι.app (op N) ((restrictGroup (Scheme.etalePullbackGroup h hF) (𝟙 XA')).map r.op y) = (ΦP.comp Φb m hm).gapp j hj x :=
      (congrArg (ι.app (op N)) e₄).trans e₅
    exact congrArg (fun z : FA'.obj (op N) ↦ z • (show P'.obj.obj (op N) from Θ₁.app j hj p)) e₆
  obtain ⟨Θ', hΘ'⟩ := SectionMap.exists_desc hFA hFA' HΦP hΦP HΦb hΦb m hm hΘP hΘ₁
  exact ⟨P, Θ', hΘ'⟩

end Torsor

end SGA.SGA1.ExposeXIII
