/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVIII.SubsheafDescent
import SGA.Foundations.Etale.TorsorHomLift

/-!
# SGA 4 VIII 9.1–9.3: every sheaf has the inverse images that these statements need

The theorems on descent along a universally submersive morphism `f : X' ⟶ X` take the inverse images of a sheaf `A` on
`X'` and on `X'' = X' ×_X X'` as given. Here we show that they exist for every sheaf of sets `A`
(`inverseImageData`). So 9.2 and 9.3 hold for every sheaf (`existsUnique_section_etalePullback`,
`existsUnique_subsheaf_etalePullback`), and so does 9.1 (apply `existsUnique_hom` to these data).

The inverse image on `X''` is taken along the first projection. The map along the second projection comes from the
universal property of the inverse image on `X'`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA4.ExposeVIII

open SGA.SGA1.ExposeIX (UniversallySubmersive Submersive)

variable {X X' : Scheme.{u}} (f : X' ⟶ X) (A : Sheaf X.smallEtaleTopology (Type u))

/-- The inverse image of `A` on `X'' = X' ×_X X'`, along the first projection and then `f`. -/
abbrev pairPullback : Sheaf (pullback f f).smallEtaleTopology (Type u) :=
  (etalePullback (pullback.fst f f)).obj ((etalePullback f).obj A)

/-- The map from `A` to its inverse image on `X''`. -/
def pairSectionMap : SectionMap (pullback.fst f f ≫ f) A.obj (pairPullback f A).obj :=
  (SectionMap.unitSheaf f A).comp (SectionMap.unitSheaf (pullback.fst f f) ((etalePullback f).obj A)) _ rfl

/-- The projection of `(W ×_X X') ×_{X'} X''` to `W`, along the second projection of `X''`, is compatible with the projections
to `X`. -/
theorem fst_fst_hom (W : X.Etale) :
    (pullback.fst ((Etale.pullback f).obj W).hom (pullback.snd f f) ≫ pullback.fst W.hom f) ≫ W.hom =
      ((Etale.pullback (pullback.snd f f)).obj ((Etale.pullback f).obj W)).hom ≫ pullback.fst f f ≫ f := by
  have h1 : pullback.fst ((Etale.pullback f).obj W).hom (pullback.snd f f) ≫ ((Etale.pullback f).obj W).hom =
    ((Etale.pullback (pullback.snd f f)).obj ((Etale.pullback f).obj W)).hom ≫ pullback.snd f f := pullback.condition
  rw [Category.assoc, fst_hom, reassoc_of% h1, pullback.condition]

/-- The map from `A` to the direct image of its inverse image on `X''`, along the second projection and then `f`. -/
def toSecondPushforward : A ⟶ (etalePushforward f).obj ((etalePushforward (pullback.snd f f)).obj (pairPullback f A)) where
  hom :=
    { app := fun W => TypeCat.ofHom fun x => (pairSectionMap f A).app
        (V := (Etale.pullback (pullback.snd f f)).obj ((Etale.pullback f).obj W.unop))
        (pullback.fst ((Etale.pullback f).obj W.unop).hom (pullback.snd f f) ≫ pullback.fst W.unop.hom f)
        (fst_fst_hom f W.unop) x
      naturality := fun W₁ W₂ i => by
        ext x
        let i' : W₂.unop ⟶ W₁.unop := i.unop
        let j := (Etale.pullback f).map i'
        let l := (Etale.pullback (pullback.snd f f)).map j
        have hj : j.left ≫ pullback.fst W₁.unop.hom f = pullback.fst W₂.unop.hom f ≫ i'.left :=
          Etale.pullback_map_left_fst f i'
        have hl : l.left ≫ pullback.fst ((Etale.pullback f).obj W₁.unop).hom (pullback.snd f f) =
            pullback.fst ((Etale.pullback f).obj W₂.unop).hom (pullback.snd f f) ≫ j.left :=
          Etale.pullback_map_left_fst (pullback.snd f f) j
        exact ((pairSectionMap f A).map_app_eq _ (fst_fst_hom f W₁.unop) l i' _ (fst_fst_hom f W₂.unop) (by
          rw [Category.assoc, ← hj, reassoc_of% hl]) x).symm }

/-- The map from the inverse image of `A` on `X'` to the direct image of the one on `X''`, along the second projection. -/
def secondHom : (etalePullback f).obj A ⟶ (etalePushforward (pullback.snd f f)).obj (pairPullback f A) :=
  ((etaleAdjunction f).homEquiv _ _).symm (toSecondPushforward f A)

theorem secondHom_unit (W : X.Etale) (x : A.obj.obj (op W)) :
    (secondHom f A).hom.app (op ((Etale.pullback f).obj W)) (etaleUnitApp f A W x) =
      (pairSectionMap f A).app (V := (Etale.pullback (pullback.snd f f)).obj ((Etale.pullback f).obj W))
        (pullback.fst ((Etale.pullback f).obj W).hom (pullback.snd f f) ≫ pullback.fst W.hom f)
        (fst_fst_hom f W) x := by
  have h1 : (etaleAdjunction f).unit.app A ≫ (etalePushforward f).map (secondHom f A) = toSecondPushforward f A :=
    ((etaleAdjunction f).homEquiv_unit _ _ (secondHom f A)).symm.trans (Equiv.apply_symm_apply _ _)
  exact Sheaf.hom_app_congr _ h1 (op W) x

/-- The map from the inverse image of `A` on `X'` to the one on `X''`, along the second projection. -/
def secondSectionMap : SectionMap (pullback.snd f f) ((etalePullback f).obj A).obj (pairPullback f A).obj :=
  SectionMap.ofFamily (fun V s => (secondHom f A).hom.app (op V) s) (fun _ _ φ s =>
    (NatTrans.naturality_apply (secondHom f A).hom φ.op s).symm)

/-- Every sheaf of sets `A` on `X` has inverse images on `X'` and on `X'' = X' ×_X X'`, with the two maps between them. -/
def inverseImageData : InverseImageData f A.obj ((etalePullback f).obj A).obj (pairPullback f A).obj where
  Φ := SectionMap.unitSheaf f A
  Ψ := pairSectionMap f A
  Θ₁ := SectionMap.unitSheaf (pullback.fst f f) ((etalePullback f).obj A)
  Θ₂ := secondSectionMap f A
  isInverseImage := SectionMap.isInverseImage_unitSheaf f A
  isInverseImage' := (SectionMap.isInverseImage_unitSheaf f A).comp
    (SectionMap.isInverseImage_unitSheaf (pullback.fst f f) ((etalePullback f).obj A)) _ rfl
  comp₁ k hk l hl k' hk' h x := ((SectionMap.unitSheaf f A).comp_app
    (SectionMap.unitSheaf (pullback.fst f f) ((etalePullback f).obj A)) _ rfl k hk l hl k' hk' h x).symm
  comp₂ {W V Z} k hk l hl k' hk' h x := by
    let b : V ⟶ (Etale.pullback f).obj W := Etale.toPullback k hk
    have hb : b.left ≫ pullback.fst W.hom f = k := Etale.toPullback_left_fst k hk
    have hbh : b.left ≫ ((Etale.pullback f).obj W).hom = V.hom := MorphismProperty.Over.w b
    have hl' : (l ≫ b.left) ≫ ((Etale.pullback f).obj W).hom = Z.hom ≫ pullback.snd f f := by
      rw [Category.assoc, hbh, hl]
    have e1 : (SectionMap.unitSheaf f A).app k hk x = ((etalePullback f).obj A).obj.map b.op (etaleUnitApp f A W x) := rfl
    have e2 := (secondSectionMap f A).app_map l hl b (l ≫ b.left) hl' rfl (etaleUnitApp f A W x)
    let c : Z ⟶ (Etale.pullback (pullback.snd f f)).obj ((Etale.pullback f).obj W) := Etale.toPullback (l ≫ b.left) hl'
    have hc : c.left ≫ pullback.fst ((Etale.pullback f).obj W).hom (pullback.snd f f) = l ≫ b.left :=
      Etale.toPullback_left_fst (l ≫ b.left) hl'
    have e3 : (secondSectionMap f A).app (l ≫ b.left) hl' (etaleUnitApp f A W x) = (pairPullback f A).obj.map c.op
      ((secondHom f A).hom.app (op ((Etale.pullback f).obj W)) (etaleUnitApp f A W x)) := rfl
    have e4 := (pairSectionMap f A).map_app _ (fst_fst_hom f W) c k' hk' (by
      rw [reassoc_of% hc, hb, h]) x
    rw [e1, e2, e3, secondHom_unit]
    exact e4

variable {f A} [UniversallySubmersive f]

/-- VIII.9.2, for every sheaf of sets `A`: let `f : X' ⟶ X` be universally submersive, and let `U` be étale over `X`. A section of
`f^* A` over `U ×_X X'` whose two inverse images on `U ×_X X''` are equal comes from exactly one section of `A` over `U`.
The words "two inverse images" refer to the maps of `inverseImageData`. -/
theorem existsUnique_section_etalePullback {U : X.Etale}
    {s' : ((etalePullback f).obj A).obj.obj (op ((Etale.pullback f).obj U))}
    (hs : (inverseImageData f A).Compatible U s') :
    ∃! s : A.obj.obj (op U), etaleUnitApp f A U s = s' := by
  have h := InverseImageData.existsUnique_section (D := inverseImageData f A)
    ((isSheaf_iff_isSheaf_of_type _ _).1 ((etalePullback f).obj A).property)
    ((isSheaf_iff_isSheaf_of_type _ _).1 A.property) hs
  have e : ∀ s : A.obj.obj (op U), (inverseImageData f A).Φ.app (V := (Etale.pullback f).obj U)
      (pullback.fst U.hom f) (fst_hom U) s = etaleUnitApp f A U s := fun s =>
    SectionMap.ofFamily_app_fst (etaleUnitApp f A) (isInverseImageMap_unit f A).naturality U s
  simpa only [e] using h

/-- VIII.9.3, for every sheaf of sets `A`: let `f : X' ⟶ X` be universally submersive. A subsheaf of `f^* A` whose two inverse
images in the inverse image of `A` on `X'' = X' ×_X X'` are equal is the inverse image of exactly one subsheaf of `A`. The words
"inverse image" refer to the maps of `inverseImageData`. -/
theorem existsUnique_subsheaf_etalePullback (G' : Subfunctor ((etalePullback f).obj A).obj) (hG' : IsSubsheaf G')
    (hG : inverseImageSubsheaf (inverseImageData f A).Θ₁ G' = inverseImageSubsheaf (inverseImageData f A).Θ₂ G') :
    ∃! G : Subfunctor A.obj, IsSubsheaf G ∧ inverseImageSubsheaf (inverseImageData f A).Φ G = G' :=
  existsUnique_subsheaf (inverseImageData f A) G' hG' hG

end SGA.SGA4.ExposeVIII
