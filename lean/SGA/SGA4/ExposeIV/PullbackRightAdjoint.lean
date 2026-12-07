/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Over
import SGA.SGA4.ExposeII.SheafColimits
import SGA.SGA4.ExposeIV.RightAdjoints
import SGA.SGA4.ExposeIV.SliceTopoi

/-!
# SGA 4, Exposé IV, 5.5: base change in a topos has a right adjoint

Let `f : X → Y` be an arrow of a topos. The base change functor `f^*` from objects over `Y` to
objects over `X` has a right adjoint `f_*` (5.5.3). So it keeps all colimits that exist, also those
of large diagrams.

* `isUniversalColimit_of_small`: small colimits in a topos are stable under base change
  (II.4.3 (1)).
* `isLeftAdjoint_pullback`: the right adjoint of `f^*`.
* `isUniversalColimit_topos`: II.4.3 (1) for colimits of any size.
-/

universe w v u u' v'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

section General

variable {E : Type u} [Category.{v} E] [HasPullbacks E] [HasBinaryProducts E] {X Y : E} (f : X ⟶ Y)

omit [HasBinaryProducts E] in
theorem pullback_map_left_fst {A B : Over Y} (g : A ⟶ B) :
    ((Over.pullback f).map g).left ≫ pullback.fst B.hom f = pullback.fst A.hom f ≫ g.left :=
  (congrArg (· ≫ pullback.fst _ _) (Over.pullback_map_left f _)).trans (pullback.lift_fst _ _ _)

omit [HasBinaryProducts E] in
theorem pullback_map_left_snd {A B : Over Y} (g : A ⟶ B) :
    ((Over.pullback f).map g).left ≫ pullback.snd B.hom f = pullback.snd A.hom f :=
  (congrArg (· ≫ pullback.snd _ _) (Over.pullback_map_left f _)).trans (pullback.lift_snd _ _ _)

omit [HasBinaryProducts E] in
/-- For an arrow `A → B` over `Y`, the square of `f^* A → f^* B` and `A → B` is cartesian. -/
theorem isPullback_pullback_map {A B : Over Y} (g : A ⟶ B) :
    IsPullback ((Over.pullback f).map g).left (pullback.fst A.hom f) (pullback.fst B.hom f)
      g.left := by
  refine IsPullback.of_right (t := (IsPullback.of_hasPullback B.hom f).flip) ?_
    (pullback_map_left_fst f g)
  rw [pullback_map_left_snd, Over.w g]
  exact (IsPullback.of_hasPullback A.hom f).flip

/-- If colimits of type `I` are stable under base change, then `f^*` keeps them. -/
theorem preservesColimitsOfShape_pullback {I : Type u'} [Category.{v'} I]
    (hE : ∀ {F : I ⥤ E} {c : Cocone F}, IsColimit c → IsUniversalColimit c) :
    PreservesColimitsOfShape I (Over.pullback f) where
  preservesColimit {F} := ⟨fun {c} hc => by
    let d : Cocone (F ⋙ Over.forget Y) := (Over.forget Y).mapCocone c
    have hd : IsColimit d := isColimitOfPreserves (Over.forget Y) hc
    let d' : Cocone ((F ⋙ Over.pullback f) ⋙ Over.forget X) :=
      (Over.forget X).mapCocone ((Over.pullback f).mapCocone c)
    let α : (F ⋙ Over.pullback f) ⋙ Over.forget X ⟶ F ⋙ Over.forget Y :=
      { app := fun i => pullback.fst (F.obj i).hom f
        naturality := fun i j a => pullback_map_left_fst f (F.map a) }
    obtain ⟨h⟩ := hE hd d' α (pullback.fst c.pt.hom f)
      (by
        ext i
        exact (pullback_map_left_fst f (c.ι.app i)).symm)
      (fun {i j} a => isPullback_pullback_map f (F.map a))
      fun i => isPullback_pullback_map f (c.ι.app i)
    exact ⟨isColimitOfReflects (Over.forget X) h⟩⟩

/-- If `f^*` has a right adjoint for all `f`, then all colimits are stable under base change. -/
theorem isUniversalColimit_of_isLeftAdjoint
    (hE : ∀ {X Y : E} (f : X ⟶ Y), (Over.pullback f).IsLeftAdjoint) {I : Type u'} [Category.{v'} I]
    {F : I ⥤ E} {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c := by
  intro F' c' α f hα _ hp
  have := hE f
  have h₁ : IsColimit ((Over.pullback f).mapCocone c.toOver) :=
    isColimitOfPreserves (Over.pullback f) (Over.isColimitToOver hc)
  have h₂ : IsColimit ((Over.forget c'.pt).mapCocone ((Over.pullback f).mapCocone c.toOver)) :=
    isColimitOfPreserves (Over.forget c'.pt) h₁
  let e (i : I) : pullback (c.ι.app i) f ≅ F'.obj i := (hp i).flip.isoPullback.symm
  have he₁ (i : I) : (e i).hom ≫ α.app i = pullback.fst (c.ι.app i) f :=
    (hp i).flip.isoPullback_inv_fst
  have he₂ (i : I) : (e i).hom ≫ c'.ι.app i = pullback.snd (c.ι.app i) f :=
    (hp i).flip.isoPullback_inv_snd
  let G := ((c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt) ⋙ Over.pullback f) ⋙
    Over.forget c'.pt
  let β : G ≅ F' := NatIso.ofComponents e fun {i j} a => by
    let g : (c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt).obj i ⟶
      (c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt).obj j :=
        (c.toCostructuredArrow ⋙ CostructuredArrow.toOver F c.pt).map a
    refine (hp j).hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (G.map a ≫ ·) (he₂ j)).trans
        ((pullback_map_left_snd f g).trans ((he₂ i).symm.trans
          ((congrArg ((e i).hom ≫ ·) (c'.w a)).symm.trans (Category.assoc _ _ _).symm))))
    · have h₃ := (Category.assoc _ _ _).trans (congrArg ((e i).hom ≫ ·) (α.naturality a))
      refine (Category.assoc _ _ _).trans ((congrArg (G.map a ≫ ·) (he₁ j)).trans
        ((pullback_map_left_fst f g).trans (Eq.trans ?_ h₃.symm)))
      exact (congrArg (· ≫ F.map a) (he₁ i)).symm.trans (Category.assoc _ _ _)
  let k : pullback (𝟙 c.pt) f ≅ c'.pt := asIso (pullback.snd (𝟙 c.pt) f)
  let d : Cocone G := (Over.forget c'.pt).mapCocone ((Over.pullback f).mapCocone c.toOver)
  refine ⟨IsColimit.equivOfNatIsoOfIso β d c' (Cocone.ext k fun i => ?_) h₂⟩
  have h₃ := pullback_map_left_snd f (c.toOver.ι.app i)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((e i).inv ≫ ·) h₃).trans ?_
  exact (Iso.inv_comp_eq (e i)).2 (he₂ i).symm

end General

section Topos

variable {E : Type u} [Category.{w} E] [hE : IsTopos E]

/-- II.4.3 (1) for a topos: small colimits are stable under base change. -/
theorem isUniversalColimit_of_small {I : Type w} [SmallCategory I] {F : I ⥤ E} {c : Cocone F}
    (hc : IsColimit c) : IsUniversalColimit c := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := hE.isGrothendieckTopos
  have : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  exact IsUniversalColimit.of_mapCocone e.functor
    (ExposeII.sheaf_isUniversalColimit J (isColimitOfPreserves e.functor hc))

/-- IV.5.5.3: for an arrow `f : X → Y` of a topos, the base change functor `f^*` has a right adjoint
`f_*`. -/
theorem isLeftAdjoint_pullback {X Y : E} (f : X ⟶ Y) : (Over.pullback f).IsLeftAdjoint := by
  have hY : IsTopos (Over Y) := inferInstance
  rw [isLeftAdjoint_iff_preservesColimits hY.isGrothendieckTopos]
  exact ⟨fun {I} _ => preservesColimitsOfShape_pullback f isUniversalColimit_of_small⟩

/-- II.4.3 (1) for a topos: all colimits that exist are stable under base change. (The index
category may be large.) -/
theorem isUniversalColimit_topos {I : Type u'} [Category.{v'} I] {F : I ⥤ E} {c : Cocone F}
    (hc : IsColimit c) : IsUniversalColimit c :=
  isUniversalColimit_of_isLeftAdjoint isLeftAdjoint_pullback hc

end Topos

end SGA.SGA4.ExposeIV
