/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXV.AsphericalMorphisms

/-!
# SGA 4 XV 1.9 (i) for sheaves of groups: composites of `1`-aspherical morphisms

* `bijective_H1_etalePullback_iff`: for a map `m : T' → T` and a sheaf of groups `F` on `T` with inverse image `F'`, the map `H¹(T, F) → H¹(T', F')` is bijective if and only
  if every torsor on `T'` comes from exactly one torsor on `T`, up to isomorphism.
* `isOneAsphericalMorphism_comp_iff`: XV 1.9 (i). Let `g : X → Y` be `1`-aspherical for `L`, and `h : Y → Z`. Then `h` is `1`-aspherical for `L` if and only if the composite
  `X → Z` is.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (SectionMap RestrictsBijectively etalePullback etalePullbackGroup isSheaf_etalePullbackGroup etalePullbackTorsor)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup
open SGA.SGA4.ExposeXVI

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXV

section Bijective

variable {T T' : Scheme.{u}} {m : T' ⟶ T} {F : T.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf T.smallEtaleTopology (F ⋙ forget GrpCat))
  {F' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf T'.smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (H : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

/-- The map `H¹(T, F) → H¹(T', F')` is bijective if and only if every torsor on `T'` comes from exactly one torsor on `T`, up to isomorphism. The case where `F'` is the
chosen inverse image of `F`. -/
theorem bijective_H1_etalePullback_iff_unit : Function.Bijective (Scheme.H1.etalePullback m hF) ↔
    (∀ P' : Torsor T'.smallEtaleTopology (etalePullbackGroup m hF), ∃ (P : Torsor T.smallEtaleTopology F) (Θ : SectionMap m P.obj P'.obj),
      (SectionMap.unitGroup m hF).IsEquivariant Θ) ∧
    ∀ (P Q : Torsor T.smallEtaleTopology F), Nonempty (etalePullbackTorsor m hF P ≅ etalePullbackTorsor m hF Q) → Nonempty (P ≅ Q) := by
  have hu := SectionMap.isInverseImage_unitGroup (m := m) hF
  have hg := SectionMap.isGroupMap_unitGroup (m := m) hF
  constructor
  · intro hb
    refine ⟨fun P' ↦ ?_, fun P Q ⟨i⟩ ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hb.2 P'.class
      obtain ⟨P, rfl⟩ := H1.mk_surjective c
      have h₁ : (etalePullbackTorsor m hF P).class = P'.class := hc
      obtain ⟨i⟩ := (Torsor.class_eq_class_iff _ _).1 h₁
      exact ⟨P, _, (SectionMap.isEquivariant_unitTorsor hF P).postcomp i.hom⟩
    · have h₁ : (etalePullbackTorsor m hF P).class = (etalePullbackTorsor m hF Q).class := (Torsor.class_eq_class_iff _ _).2 ⟨i⟩
      exact (Torsor.class_eq_class_iff _ _).1 (hb.1 (a₁ := P.class) (a₂ := Q.class) h₁)
  · rintro ⟨hs, hi⟩
    refine ⟨fun c c' hc ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨P, rfl⟩ := H1.mk_surjective c
      obtain ⟨Q, rfl⟩ := H1.mk_surjective c'
      have h₁ : (etalePullbackTorsor m hF P).class = (etalePullbackTorsor m hF Q).class := hc
      exact (Torsor.class_eq_class_iff _ _).2 (hi P Q ((Torsor.class_eq_class_iff _ _).1 h₁))
    · obtain ⟨P', rfl⟩ := H1.mk_surjective c
      obtain ⟨P, Θ, hΘ⟩ := hs P'
      refine ⟨P.class, ?_⟩
      change (etalePullbackTorsor m hF P).class = _
      exact (Torsor.class_eq_class_iff _ _).2 (SectionMap.nonempty_torsorIso hu hg (SectionMap.isEquivariant_unitTorsor hF P) hΘ)

include hF' H hΦ in
/-- The map `H¹(T, F) → H¹(T', F')` is bijective if and only if every torsor on `T'` comes from exactly one torsor on `T`, up to isomorphism. Here `F'` is any inverse image of
`F`. -/
theorem bijective_H1_etalePullback_iff : Function.Bijective (Scheme.H1.etalePullback m hF) ↔
    (∀ P' : Torsor T'.smallEtaleTopology F', ∃ (P : Torsor T.smallEtaleTopology F) (Θ : SectionMap m P.obj P'.obj), Φ.IsEquivariant Θ) ∧
    ∀ (P Q : Torsor T.smallEtaleTopology F) (P' : Torsor T'.smallEtaleTopology F') (Θ : SectionMap m P.obj P'.obj) (Θ' : SectionMap m Q.obj P'.obj),
      Φ.IsEquivariant Θ → Φ.IsEquivariant Θ' → Nonempty (P ≅ Q) := by
  rw [bijective_H1_etalePullback_iff_unit]
  have hG := isSheaf_etalePullbackGroup m hF
  have hu := SectionMap.isInverseImage_unitGroup (m := m) hF
  have hg := SectionMap.isGroupMap_unitGroup (m := m) hF
  constructor
  · rintro ⟨hs, hi⟩
    refine ⟨fun P' ↦ ?_, fun P Q P' Θ Θ' hΘ hΘ' ↦ ?_⟩
    · -- move the torsor to the chosen inverse image
      obtain ⟨ι, hι, hιc⟩ := SectionMap.exists_groupIso hF hG hF' hu hg H hΦ
      obtain ⟨P, Θ, hΘ⟩ := hs (P'.ofGroupHom ι)
      let Θ₁ : SectionMap m P.obj P'.obj := Θ
      refine ⟨P, Θ₁, fun W V k hk x p ↦ (hΘ k hk x p).trans ?_⟩
      change ι.app (op V) ((SectionMap.unitGroup m hF).gapp k hk x) • Θ₁.app k hk p = Φ.gapp k hk x • Θ₁.app k hk p
      rw [hιc W V k hk x]
    · exact hi P Q (SectionMap.nonempty_etalePullbackTorsor_iso hF hF' H hΦ hΘ hΘ')
  · rintro ⟨hs, hi⟩
    refine ⟨fun P' ↦ ?_, fun P Q ⟨i⟩ ↦ ?_⟩
    · obtain ⟨ι, hι, hιc⟩ := SectionMap.exists_groupIso hF hF' hG H hΦ hu hg
      obtain ⟨P, Θ, hΘ⟩ := hs (P'.ofGroupHom ι)
      let Θ₁ : SectionMap m P.obj P'.obj := Θ
      refine ⟨P, Θ₁, fun W V k hk x p ↦ (hΘ k hk x p).trans ?_⟩
      change ι.app (op V) (Φ.gapp k hk x) • Θ₁.app k hk p = (SectionMap.unitGroup m hF).gapp k hk x • Θ₁.app k hk p
      rw [hιc W V k hk x]
    · obtain ⟨ι, hι, hιc⟩ := SectionMap.exists_groupIso hF hF' hG H hΦ hu hg
      have key {R : Torsor T.smallEtaleTopology F} {R' : Torsor T'.smallEtaleTopology (etalePullbackGroup m hF)} {Θ : SectionMap m R.obj R'.obj}
          (hΘ : (SectionMap.unitGroup m hF).IsEquivariant Θ) : Φ.IsEquivariant (P' := R'.ofGroupHom ι) Θ := fun W V k hk x p ↦ by
        refine (hΘ k hk x p).trans ?_
        change (SectionMap.unitGroup m hF).gapp k hk x • Θ.app k hk p = ι.app (op V) (Φ.gapp k hk x) • Θ.app k hk p
        rw [hιc W V k hk x]
      exact hi P Q _ _ _ (key ((SectionMap.isEquivariant_unitTorsor hF P).postcomp i.hom)) (key (SectionMap.isEquivariant_unitTorsor hF Q))

end Bijective

/-- **XV.1.9 (i) for sheaves of groups**: let `g : X ⟶ Y` be `1`-aspherical for `L`, and `h : Y ⟶ Z`. Then `h` is `1`-aspherical for `L` if and only if `g ≫ h` is. (In the
proof: for every sheaf of ind-`L`-groups on `Z`, the sections and the `H¹` of its inverse images on `Y` and on `X` are the same. This is the first part of 1.9 (i).) -/
theorem isOneAsphericalMorphism_comp_iff {L : Set ℕ} {X Y Z : Scheme.{u}} {g : X ⟶ Y} (hg : IsOneAsphericalMorphism L g) (h : Y ⟶ Z) :
    IsOneAsphericalMorphism L (g ≫ h) ↔ IsOneAsphericalMorphism L h := by
  -- one étale scheme over `Z` and one sheaf
  have key {Z' Y' X' : Scheme.{u}} (e : Z' ⟶ Z) [Etale e] (e₁ : Y' ⟶ Y) (h' : Y' ⟶ Z') (e₂ : X' ⟶ X) (g' : X' ⟶ Y') (hY : IsPullback e₁ h' h e)
      (hX : IsPullback e₂ g' g e₁) (F : Z'.Etaleᵒᵖ ⥤ GrpCat.{u}) (hF : Presieve.IsSheaf Z'.smallEtaleTopology (F ⋙ forget GrpCat)) (hL : IsIndLGroupSheaf L F) :
      (RestrictsBijectively (g' ≫ h') (groupSheaf hF) ∧ Function.Bijective (Scheme.H1.etalePullback (g' ≫ h') hF)) ↔
        (RestrictsBijectively h' (groupSheaf hF) ∧ Function.Bijective (Scheme.H1.etalePullback h' hF)) := by
    have he₁ : Etale e₁ := MorphismProperty.of_isPullback hY.flip ‹_›
    have hF₁ := isSheaf_etalePullbackGroup h' hF
    have hu := SectionMap.isInverseImage_unitGroup (m := h') hF
    have hug := SectionMap.isGroupMap_unitGroup (m := h') hF
    have hL₁ : IsIndLGroupSheaf L (etalePullbackGroup h' hF) := hL.inverseImage hF₁ hu hug
    obtain ⟨hs₁, hb₁⟩ := hg e₁ e₂ g' hX _ hF₁ hL₁
    have hF₂ := isSheaf_etalePullbackGroup g' hF₁
    have hv := SectionMap.isInverseImage_unitGroup (m := g') hF₁
    have hvg := SectionMap.isGroupMap_unitGroup (m := g') hF₁
    have hsec : RestrictsBijectively (g' ≫ h') (groupSheaf hF) ↔ RestrictsBijectively h' (groupSheaf hF) := by
      refine RestrictsBijectively.comp_iff_right ?_
      have hiso : IsIso (SectionMap.IsInverseImage.isInverseImageMap (A := (groupSheaf hF).obj) (A' := (groupSheaf hF₁).obj) hu).toHom := inferInstance
      exact RestrictsBijectively.of_iso (asIso (SectionMap.IsInverseImage.isInverseImageMap (A := (groupSheaf hF).obj) (A' := (groupSheaf hF₁).obj) hu).toHom).symm hs₁
    refine and_congr hsec ?_
    rw [bijective_H1_etalePullback_iff hF hF₁ hu hug, bijective_H1_etalePullback_iff hF hF₂ (hu.comp hv (g' ≫ h') rfl) (hug.comp hvg (g' ≫ h') rfl)]
    rw [bijective_H1_etalePullback_iff hF₁ hF₂ hv hvg] at hb₁
    constructor
    · rintro ⟨hsu, hin⟩
      refine ⟨fun P₁ ↦ ?_, fun P Q P₁ Θ Θ' hΘ hΘ' ↦ ?_⟩
      · obtain ⟨P₂, Θ₂, hΘ₂⟩ := SectionMap.exists_torsor hF₁ hF₂ hv hvg P₁
        obtain ⟨P, Θ, hΘ⟩ := hsu P₂
        obtain ⟨Q₁, Θ₁, hΘ₁⟩ := SectionMap.exists_torsor hF hF₁ hu hug P
        obtain ⟨Ψ, hΨ⟩ := SectionMap.exists_desc hF₁ hF₂ hu hug hv hvg (g' ≫ h') rfl hΘ₁ hΘ
        obtain ⟨i⟩ := hb₁.2 Q₁ P₁ P₂ Ψ Θ₂ hΨ hΘ₂
        exact ⟨P, _, hΘ₁.postcomp i.hom⟩
      · obtain ⟨P₂, Θ₂, hΘ₂⟩ := SectionMap.exists_torsor hF₁ hF₂ hv hvg P₁
        exact hin P Q P₂ _ _ (hΘ.comp hΘ₂ (g' ≫ h') rfl) (hΘ'.comp hΘ₂ (g' ≫ h') rfl)
    · rintro ⟨hsu, hin⟩
      refine ⟨fun P₂ ↦ ?_, fun P Q P₂ Θ Θ' hΘ hΘ' ↦ ?_⟩
      · obtain ⟨P₁, Θ₂, hΘ₂⟩ := hb₁.1 P₂
        obtain ⟨P, Θ, hΘ⟩ := hsu P₁
        exact ⟨P, _, hΘ.comp hΘ₂ (g' ≫ h') rfl⟩
      · obtain ⟨P₁, Θ₁, hΘ₁⟩ := SectionMap.exists_torsor hF hF₁ hu hug P
        obtain ⟨Q₁, Θ₁', hΘ₁'⟩ := SectionMap.exists_torsor hF hF₁ hu hug Q
        obtain ⟨Ψ, hΨ⟩ := SectionMap.exists_desc hF₁ hF₂ hu hug hv hvg (g' ≫ h') rfl hΘ₁ hΘ
        obtain ⟨Ψ', hΨ'⟩ := SectionMap.exists_desc hF₁ hF₂ hu hug hv hvg (g' ≫ h') rfl hΘ₁' hΘ'
        obtain ⟨i⟩ := hb₁.2 P₁ Q₁ P₂ Ψ Ψ' hΨ hΨ'
        exact hin P Q Q₁ _ _ (hΘ₁.postcomp i.hom) hΘ₁'
  constructor
  · intro H Z' Y' e _ e₁ h' hY F hF hL
    have hX : IsPullback (pullback.fst g e₁) (pullback.snd g e₁) g e₁ := .of_hasPullback _ _
    have hbig : IsPullback (pullback.fst g e₁) (pullback.snd g e₁ ≫ h') (g ≫ h) e := hX.paste_vert hY
    exact (key e e₁ h' _ _ hY hX F hF hL).1 (H e _ _ hbig F hF hL)
  · intro H Z' X' e _ e₂ f' hbig F hF hL
    have hY : IsPullback (pullback.fst h e) (pullback.snd h e) h e := .of_hasPullback _ _
    let g' : X' ⟶ pullback h e := pullback.lift (e₂ ≫ g) f' (by rw [Category.assoc, hbig.w])
    have hg' : g' ≫ pullback.snd h e = f' := pullback.lift_snd _ _ _
    have hX : IsPullback e₂ g' g (pullback.fst h e) := by
      refine IsPullback.of_bot (v₂₁ := pullback.snd h e) (v₂₂ := h) (h₃₁ := e) ?_ (pullback.lift_fst _ _ _).symm hY
      rw [hg']
      exact hbig
    have h₁ := (key e (pullback.fst h e) (pullback.snd h e) e₂ g' hY hX F hF hL).2 (H e _ _ hY F hF hL)
    rwa [hg'] at h₁

end SGA.SGA4.ExposeXV
