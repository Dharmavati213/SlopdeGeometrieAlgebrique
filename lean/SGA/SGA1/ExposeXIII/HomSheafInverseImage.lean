/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TorsorQuotientPushforward

/-!
# SGA 1, Exposé XIII: the inverse image of the sheaf `Hom(P, Q)`

Let `P` and `Q` be torsors under a sheaf of groups `G`.

* `isQuotient_homSheaf_prod`: `Hom(P, Q)` is the quotient of `P × Q` by the diagonal of `G × G`.
* `nonempty_etalePullback_homSheaf_iso_of_isTorsorInverseImage`: if `P'` and `Q'` are the inverse images of `P` and `Q`, then
  `Hom(P', Q')` is the inverse image of `Hom(P, Q)`.
* `IsCohomologicallyProperLEZero.baseChange_etale`: 1.5 c) for sheaves of sets, for an étale scheme over a base change.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePushforward etaleBaseChangeMap etalePullbackComp etaleBaseChangeMap_comp_horiz_app)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Diagonal

universe v w u₁

variable {D : Type u₁} [Category.{v} D] {J : GrothendieckTopology D} {G : Dᵒᵖ ⥤ GrpCat.{w}}

/-- The diagonal `G ⟶ G × G`. -/
def diagonalGroupHom (G : Dᵒᵖ ⥤ GrpCat.{w}) : G ⟶ PresheafOfGroups.prod G G where
  app U := GrpCat.ofHom ((MonoidHom.id (G.obj U)).prod (MonoidHom.id (G.obj U)))
  naturality _ _ _ := rfl

lemma diagonalGroupHom_injective (U : Dᵒᵖ) : Function.Injective ((diagonalGroupHom G).app U) := fun _ _ h ↦ congrArg _root_.Prod.fst h

variable (P Q : Torsor J G) [∀ T : D, Small.{w} (P.over T ⟶ Q.over T)]

/-- The sheaf `Hom(P, Q)` is the quotient of `P × Q` by the diagonal. -/
theorem isQuotient_homSheaf_prod : ∃ π, Torsor.IsQuotient (diagonalGroupHom G) (P.prod Q) (Torsor.homSheaf P Q) π := by
  let idP : Torsor.HomOver (𝟙 G) P P := ⟨𝟙 _, fun U g x ↦ rfl⟩
  let π : (P.prod Q).obj ⟶ (Torsor.homSheaf P Q).obj :=
    { app := fun U ↦ ↾fun x : P.obj.obj U × Q.obj.obj U ↦ (Torsor.pairToHom idP (Q' := Q)).app U x
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun (x : P.obj.obj U × Q.obj.obj U) ↦
        NatTrans.naturality_apply (Torsor.pairToHom idP (Q' := Q)) f x }
  refine ⟨π, ?_, fun {U} s ↦ Torsor.pairToHom_locally_surjective idP U s⟩
  rintro ⟨U⟩ ⟨p, q⟩ ⟨p', q'⟩
  refine (Torsor.pairToHom_eq_iff idP p p' q q').trans ⟨fun h ↦ ⟨P.diff p p', _root_.Prod.ext (P.diff_smul p p') h.symm⟩, ?_⟩
  rintro ⟨g, hg⟩
  have h₁ : g • p = p' := congrArg _root_.Prod.fst hg
  have h₂ : g • q = q' := congrArg _root_.Prod.snd hg
  have h₃ : P.diff p p' = g := P.diff_eq_iff.2 h₁
  change q' = P.diff p p' • q
  rw [h₃, h₂]

end Diagonal

section InverseImage

variable {T T' : Scheme.{u}} {m : T' ⟶ T} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {Φ : SectionMap m (G ⋙ forget GrpCat) (G' ⋙ forget GrpCat)} (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ forget GrpCat))
  (H : Φ.IsInverseImage) (h : Φ.IsGroupMap) {P Q : Torsor T.smallEtaleTopology G} {P' Q' : Torsor T'.smallEtaleTopology G'}

include hG' H h in
/-- If `P'` and `Q'` are the inverse images of `P` and `Q`, then `Hom(P', Q')` is the inverse image of `Hom(P, Q)`. -/
theorem nonempty_etalePullback_homSheaf_iso_of_isTorsorInverseImage (hP : Φ.IsTorsorInverseImage P P') (hQ : Φ.IsTorsorInverseImage Q Q') :
    Nonempty ((etalePullback m).obj (Torsor.homSheaf P Q) ≅ Torsor.homSheaf P' Q') := by
  obtain ⟨Θ, hΘ⟩ := hP
  obtain ⟨Ξ, hΞ⟩ := hQ
  have HG := H.isInverseImageMap_hom h
  have HΘ : Scheme.IsInverseImageMap m P.toSheaf.obj P'.toSheaf.obj Θ.family := HG.torsor Θ.family_naturality fun _ g x ↦ hΘ _ _ g x
  have HΞ : Scheme.IsInverseImageMap m Q.toSheaf.obj Q'.toSheaf.obj Ξ.family := HG.torsor Ξ.family_naturality fun _ g x ↦ hΞ _ _ g x
  obtain ⟨π, hπ⟩ := isQuotient_homSheaf_prod P Q
  obtain ⟨π', hπ'⟩ := isQuotient_homSheaf_prod P' Q'
  let α (W : T.Etale) : (PresheafOfGroups.prod G G).obj (op W) →* (PresheafOfGroups.prod G' G').obj (op ((Scheme.Etale.pullback m).obj W)) :=
    (h.hom W).prodMap (h.hom W)
  let θ (W : T.Etale) : (P.prod Q).obj.obj (op W) → (P'.prod Q').obj.obj (op ((Scheme.Etale.pullback m).obj W)) :=
    fun (x : P.obj.obj (op W) × Q.obj.obj (op W)) ↦ ((Θ.family W x.1, Ξ.family W x.2) :
      P'.obj.obj (op ((Scheme.Etale.pullback m).obj W)) × Q'.obj.obj (op ((Scheme.Etale.pullback m).obj W)))
  have Hθ : Scheme.IsInverseImageMap m (P.prod Q).toSheaf.obj (P'.prod Q').toSheaf.obj θ := HΘ.pair HΞ
  let π₁ : (P.prod Q).toSheaf ⟶ Torsor.homSheaf P Q := ObjectProperty.homMk (P := Presheaf.IsSheaf _) π
  have hq : Torsor.IsQuotient (diagonalGroupHom G') (P'.prod Q') ((etalePullback m).obj (Torsor.homSheaf P Q)) (Hθ.lift π₁).hom :=
    Torsor.IsQuotient.inverseImage (φ := diagonalGroupHom G) (φ' := diagonalGroupHom G') (α := α) (β := fun W ↦ h.hom W) HG
      (fun U ↦ diagonalGroupHom_injective U) hG' (fun W f ↦ rfl) Hθ
      (fun W (g : G.obj (op W) × G.obj (op W)) (x : P.obj.obj (op W) × Q.obj.obj (op W)) ↦ _root_.Prod.ext (hΘ _ _ g.1 x.1) (hΞ _ _ g.2 x.2))
      (π := π₁) hπ
  exact nonempty_iso_of_isQuotient hq hπ'

end InverseImage

section EtaleOverBaseChange

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {F : Sheaf X.smallEtaleTopology (Type u)}

/-- XIII 1.5 c) for sheaves of sets: if `(F, f)` is cohomologically proper relative to `S` in dimension `≤ 0`, then the same holds after a
change of base `S' ⟶ S`, followed by an étale morphism `Y' ⟶ Y ×_S S'`. -/
theorem IsCohomologicallyProperLEZero.baseChange_etale (hF : IsCohomologicallyProperLEZero s f F)
    {S' Y' X' : Scheme.{u}} {t : S' ⟶ S} {s' : Y' ⟶ S'} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'} (hY : g ≫ s = s' ≫ t)
    (he : Etale (pullback.lift g s' hY)) (hX : IsPullback h f' f g) : IsCohomologicallyProperLEZero s' f' ((etalePullback h).obj F) := by
  intro S'' Y'' X'' t₂ s'' g₂ h₂ f'' hY₂ hX₂
  have hY'' : (g₂ ≫ g) ≫ s = s'' ≫ t₂ ≫ t := by rw [Category.assoc, hY, reassoc_of% hY₂.w]
  have he₂ : Etale (pullback.lift (g₂ ≫ g) s'' hY'') := by
    -- it is a base change of `Y' ⟶ Y ×_S S'`
    let c : pullback s (t₂ ≫ t) ⟶ pullback s t := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ t₂) (by
      rw [Category.assoc]
      exact pullback.condition)
    have hc₁ : c ≫ pullback.fst s t = pullback.fst _ _ := pullback.lift_fst _ _ _
    have hc₂ : c ≫ pullback.snd s t = pullback.snd _ _ ≫ t₂ := pullback.lift_snd _ _ _
    have hc : IsPullback c (pullback.snd s (t₂ ≫ t)) (pullback.snd s t) t₂ := by
      refine IsPullback.of_right (h₁₂ := pullback.fst s t) (h₂₂ := t) (v₁₃ := s) ?_ hc₂ (IsPullback.of_hasPullback s t)
      rw [hc₁]
      exact IsPullback.of_hasPullback s (t₂ ≫ t)
    let e := pullback.lift g s' hY
    let e₂ := pullback.lift (g₂ ≫ g) s'' hY''
    have h₁ : e₂ ≫ pullback.snd s (t₂ ≫ t) = s'' := pullback.lift_snd _ _ _
    have h₂ : e ≫ pullback.snd s t = s' := pullback.lift_snd _ _ _
    have h₃ : IsPullback g₂ e₂ e c := by
      refine IsPullback.of_bot (by rw [h₁, h₂]; exact hY₂) ?_ hc
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, hc₁, pullback.lift_fst]
      · rw [Category.assoc, Category.assoc, hc₂, h₂, reassoc_of% h₁, hY₂.w]
    exact MorphismProperty.of_isPullback h₃ he
  have H := hF.isIso_of_etale hY'' (hX₂.paste_horiz hX)
  have := hF.isIso_of_etale hY hX
  rw [etaleBaseChangeMap_comp_horiz_app hX.w hX₂.w (hX₂.paste_horiz hX).w] at H
  set a := (etalePullbackComp g₂ g).inv.app ((etalePushforward f).obj F)
  set i := (etalePullback g₂).map ((etaleBaseChangeMap hX.w).app F)
  set j := (etaleBaseChangeMap hX₂.w).app ((etalePullback h).obj F)
  set b := (etalePushforward f'').map ((etalePullbackComp h₂ h).hom.app F)
  have : IsIso ((a ≫ i ≫ j) ≫ b) := by simpa using H
  have : IsIso (a ≫ i ≫ j) := IsIso.of_isIso_comp_right _ b
  have : IsIso (i ≫ j) := IsIso.of_isIso_comp_left a _
  exact IsIso.of_isIso_comp_left i j

end EtaleOverBaseChange

end SGA.SGA1.ExposeXIII
