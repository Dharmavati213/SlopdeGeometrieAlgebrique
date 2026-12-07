/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.HigherDirectImage
import SGA.Foundations.Etale.TorsorClassInverseImage

/-!
# Maps of sections and associated sheaves

A map of sections between presheaves, along a morphism `m : T' ⟶ T`, gives a map of sections between the associated sheaves
(`SectionMap.sheafify`). If it makes `A'` the inverse image of `A` locally, then the associated sheaf of `A'` is the inverse image of
the associated sheaf of `A` (`SectionMap.IsInverseImage.sheafify`).

`SectionMap.directImage`: a map of sections between direct images, for a commutative square. `SectionMap.id_comp_app`,
`SectionMap.comp_id_app`: composites with the identity.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {T T' : Scheme.{u}}

/-- The sheaf associated with a presheaf of (large) sets on the étale site. -/
abbrev etaleSheafify (A : T.Etaleᵒᵖ ⥤ Type (u + 1)) : T.Etaleᵒᵖ ⥤ Type (u + 1) :=
  sheafify T.smallEtaleTopology A

/-- The section of the associated sheaf given by a section of a presheaf. -/
def etaleToSheafify {A : T.Etaleᵒᵖ ⥤ Type (u + 1)} {W : T.Etale} (x : A.obj (op W)) : (etaleSheafify A).obj (op W) :=
  (toSheafify T.smallEtaleTopology A).app (op W) x

lemma isSheaf_etaleSheafify (A : T.Etaleᵒᵖ ⥤ Type (u + 1)) : Presieve.IsSheaf T.smallEtaleTopology (etaleSheafify A) :=
  (isSheaf_iff_isSheaf_of_type _ _).1 ((presheafToSheaf T.smallEtaleTopology (Type (u + 1))).obj A).property

lemma map_etaleToSheafify {A : T.Etaleᵒᵖ ⥤ Type (u + 1)} {W W' : T.Etale} (b : W' ⟶ W) (x : A.obj (op W)) :
    (etaleSheafify A).map b.op (etaleToSheafify x) = etaleToSheafify (A.map b.op x) :=
  (NatTrans.naturality_apply (toSheafify T.smallEtaleTopology A) b.op x).symm

/-- Every section of the associated sheaf comes, near each point, from a section of the presheaf. -/
lemma exists_etaleToSheafify_eq {A : T.Etaleᵒᵖ ⥤ Type (u + 1)} {W : T.Etale} (z : (etaleSheafify A).obj (op W)) (w : W.left) :
    ∃ (W' : T.Etale) (b : W' ⟶ W) (x : A.obj (op W')), w ∈ Set.range b.left ∧ (etaleSheafify A).map b.op z = etaleToSheafify x := by
  obtain ⟨W', b, w', ⟨x, hx⟩, hw⟩ := (mem_smallEtaleTopology_iff _ _).1
    (Presheaf.imageSieve_mem T.smallEtaleTopology (toSheafify T.smallEtaleTopology A) z) w
  exact ⟨W', b, x, ⟨w', hw⟩, hx.symm⟩

/-- Two sections of a presheaf with the same image in the associated sheaf agree near each point. -/
lemma exists_map_eq_of_etaleToSheafify_eq {A : T.Etaleᵒᵖ ⥤ Type (u + 1)} {W : T.Etale} {x y : A.obj (op W)}
    (h : etaleToSheafify x = etaleToSheafify y) (w : W.left) :
    ∃ (W' : T.Etale) (b : W' ⟶ W), w ∈ Set.range b.left ∧ A.map b.op x = A.map b.op y := by
  obtain ⟨W', b, w', hb, hw⟩ := (mem_smallEtaleTopology_iff _ _).1
    (Presheaf.equalizerSieve_mem T.smallEtaleTopology (toSheafify T.smallEtaleTopology A) x y h) w
  exact ⟨W', b, ⟨w', hw⟩, hb⟩

namespace SectionMap

variable {m : T' ⟶ T} {A : T.Etaleᵒᵖ ⥤ Type (u + 1)} {A' : T'.Etaleᵒᵖ ⥤ Type (u + 1)}

/-- A map of sections as a map of presheaves from `A` to the direct image of the sheaf associated with `A'`. -/
def toDirectImage (Φ : SectionMap m A A') : A ⟶ (Etale.pullback m).op ⋙ etaleSheafify A' where
  app W := ↾fun x ↦ etaleToSheafify (Φ.family W.unop x)
  naturality W W' b := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change etaleToSheafify (Φ.family W'.unop (A.map b.unop.op x)) =
      (etaleSheafify A').map ((Etale.pullback m).map b.unop).op (etaleToSheafify (Φ.family W.unop x))
    rw [map_etaleToSheafify, Φ.family_naturality]

/-- The map from the sheaf associated with `A` to the direct image of the sheaf associated with `A'`. -/
def sheafifyDirectImage (Φ : SectionMap m A A') : etaleSheafify A ⟶ (Etale.pullback m).op ⋙ etaleSheafify A' :=
  sheafifyLift T.smallEtaleTopology Φ.toDirectImage ((isSheaf_iff_isSheaf_of_type _ _).2
    ((Etale.pullback m).op_comp_isSheaf_of_isSheaf_type T.smallEtaleTopology (K := T'.smallEtaleTopology) (isSheaf_etaleSheafify A')))

/-- The map between the associated sheaves. -/
def sheafify (Φ : SectionMap m A A') : SectionMap m (etaleSheafify A) (etaleSheafify A') :=
  ofFamily (fun W x ↦ Φ.sheafifyDirectImage.app (op W) x)
    fun _ _ b x ↦ (NatTrans.naturality_apply Φ.sheafifyDirectImage b.op x).symm

lemma sheafify_app_etaleToSheafify (Φ : SectionMap m A A') {W : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = V.hom ≫ m) (x : A.obj (op W)) : Φ.sheafify.app k hk (etaleToSheafify x) = etaleToSheafify (Φ.app k hk x) := by
  have h₁ : Φ.sheafifyDirectImage.app (op W) (etaleToSheafify x) = etaleToSheafify (Φ.family W x) :=
    congr(($(toSheafify_sheafifyLift T.smallEtaleTopology Φ.toDirectImage _)).app (op W) x)
  refine (congrArg ((etaleSheafify A').map (Etale.toPullback k hk).op) h₁).trans ?_
  rw [map_etaleToSheafify, Φ.map_family _ k hk (Etale.toPullback_left_fst k hk)]

/-- An inverse image of presheaves gives an inverse image of associated sheaves. -/
theorem IsInverseImage.sheafify {Φ : SectionMap m A A'} (H : Φ.IsInverseImage) : Φ.sheafify.IsInverseImage where
  exists_local V z v := by
    obtain ⟨V₁, a₁, x', ⟨v₁, rfl⟩, hx'⟩ := exists_etaleToSheafify_eq z v
    obtain ⟨V₂, a₂, W, k, hk, x, ⟨v₂, rfl⟩, hx⟩ := H.exists_local V₁ x' v₁
    refine ⟨V₂, a₂ ≫ a₁, W, k, hk, etaleToSheafify x, ⟨v₂, Scheme.Hom.comp_apply _ _ _⟩, ?_⟩
    rw [op_comp, Functor.map_comp_apply, hx', map_etaleToSheafify, hx, sheafify_app_etaleToSheafify]
  eq_local W x y V k hk h v := by
    -- near the image of `v`, the two sections come from the presheaf
    obtain ⟨W₁, b₁, x₁, ⟨w₁, hw₁⟩, hx₁⟩ := exists_etaleToSheafify_eq x (k v)
    obtain ⟨W₂, b₂, y₂, ⟨w₂, hw₂⟩, hy₂⟩ := exists_etaleToSheafify_eq ((etaleSheafify A).map b₁.op y) w₁
    let x₂ := A.map b₂.op x₁
    have hx₂ : (etaleSheafify A).map (b₂ ≫ b₁).op x = etaleToSheafify x₂ := by
      rw [op_comp, Functor.map_comp_apply, hx₁, map_etaleToSheafify]
    have hy₂' : (etaleSheafify A).map (b₂ ≫ b₁).op y = etaleToSheafify y₂ := by rw [op_comp, Functor.map_comp_apply, hy₂]
    have hw : (b₂ ≫ b₁).left w₂ = k v := (Scheme.Hom.comp_apply b₂.left b₁.left w₂).trans ((congrArg _ hw₂).trans hw₁)
    -- the fibre product of `V` and `W₂`
    obtain ⟨z, hz₁, hz₂⟩ := Pullback.exists_preimage_pullback (f := k) (g := (b₂ ≫ b₁).left) v w₂ hw.symm
    have hVe : Etale V.hom := V.prop
    have hbe : Etale (b₂ ≫ b₁).left := by
      have hW : Etale W.hom := W.prop
      have hW₂ : Etale W₂.hom := W₂.prop
      have h₁ : Etale ((b₂ ≫ b₁).left ≫ W.hom) := by rw [MorphismProperty.Over.w (b₂ ≫ b₁)]; exact hW₂
      exact Etale.of_comp (b₂ ≫ b₁).left W.hom
    let V₁ : T'.Etale := Etale.mk (pullback.fst k (b₂ ≫ b₁).left ≫ V.hom)
    let c : V₁ ⟶ V := MorphismProperty.Over.homMk (pullback.fst k (b₂ ≫ b₁).left) rfl
    let k₂ : V₁.left ⟶ W₂.left := pullback.snd k (b₂ ≫ b₁).left
    have hk₂ : k₂ ≫ W₂.hom = V₁.hom ≫ m := by
      change _ = (pullback.fst k (b₂ ≫ b₁).left ≫ V.hom) ≫ m
      rw [Category.assoc, ← hk, pullback.condition_assoc, MorphismProperty.Over.w (b₂ ≫ b₁)]
    have hk₃ : (k₂ ≫ (b₂ ≫ b₁).left) ≫ W.hom = V₁.hom ≫ m :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (MorphismProperty.Over.w (b₂ ≫ b₁))).trans hk₂)
    have h₂ : etaleToSheafify (Φ.app k₂ hk₂ x₂) = etaleToSheafify (Φ.app k₂ hk₂ y₂) := by
      rw [← sheafify_app_etaleToSheafify, ← sheafify_app_etaleToSheafify, ← hx₂, ← hy₂',
        Φ.sheafify.app_map (V := V₁) k₂ hk₂ (b₂ ≫ b₁) _ hk₃ rfl, Φ.sheafify.app_map (V := V₁) k₂ hk₂ (b₂ ≫ b₁) _ hk₃ rfl,
        ← Φ.sheafify.map_app k hk c _ hk₃ pullback.condition, ← Φ.sheafify.map_app k hk c _ hk₃ pullback.condition, h]
    obtain ⟨V₂, a, ⟨v₂, hv₂⟩, ha⟩ := exists_map_eq_of_etaleToSheafify_eq h₂ z
    have hk₄ : (a.left ≫ k₂) ≫ W₂.hom = V₂.hom ≫ m := by
      rw [Category.assoc, hk₂, ← Category.assoc, MorphismProperty.Over.w a]
    rw [Φ.map_app k₂ hk₂ a _ hk₄ rfl, Φ.map_app k₂ hk₂ a _ hk₄ rfl] at ha
    obtain ⟨W₃, b₃, w₃, hw₃, hb₃⟩ := H.eq_local W₂ x₂ y₂ V₂ _ hk₄ ha v₂
    refine ⟨W₃, b₃ ≫ b₂ ≫ b₁, w₃, ?_, ?_⟩
    · have h₃ : b₃.left w₃ = w₂ := by
        rw [hw₃, Scheme.Hom.comp_apply, hv₂]
        exact hz₂
      exact (Scheme.Hom.comp_apply b₃.left (b₂ ≫ b₁).left w₃).trans ((congrArg _ h₃).trans hw)
    · rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hx₂, hy₂', map_etaleToSheafify, map_etaleToSheafify, hb₃]

section DirectImage

variable {X X' : Scheme.{u}} {f : X ⟶ T} {f' : X' ⟶ T'} {g : X' ⟶ X} {B : X.Etaleᵒᵖ ⥤ Type (u + 1)} {B' : X'.Etaleᵒᵖ ⥤ Type (u + 1)}

/-- The map `X' ×_{T'} V ⟶ X ×_T W` of a map `V ⟶ W` over `T' ⟶ T`. -/
def directImageMap (sq : g ≫ f = f' ≫ m) {W : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) :
    ((Etale.pullback f').obj V).left ⟶ ((Etale.pullback f).obj W).left :=
  pullback.lift (pullback.fst V.hom f' ≫ k) (pullback.snd V.hom f' ≫ g)
    (by rw [Category.assoc, hk, Category.assoc, sq, pullback.condition_assoc])

lemma directImageMap_hom (sq : g ≫ f = f' ≫ m) {W : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) :
    directImageMap sq k hk ≫ ((Etale.pullback f).obj W).hom = ((Etale.pullback f').obj V).hom ≫ g := pullback.lift_snd _ _ _

lemma directImageMap_fst (sq : g ≫ f = f' ≫ m) {W : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) :
    directImageMap sq k hk ≫ pullback.fst W.hom f = pullback.fst V.hom f' ≫ k := pullback.lift_fst _ _ _

/-- The map of sections between the direct images, for a commutative square. -/
def directImage (Θ : SectionMap g B B') (sq : g ≫ f = f' ≫ m) :
    SectionMap m ((Etale.pullback f).op ⋙ B) ((Etale.pullback f').op ⋙ B') where
  app k hk x := Θ.app (directImageMap sq k hk) (directImageMap_hom sq k hk) x
  map_app {W V V'} k hk a k' hk' h x := by
    refine Θ.map_app _ _ ((Etale.pullback f').map a) _ _ (pullback.hom_ext ?_ ?_) x
    · have h₁ := directImageMap_fst sq k hk
      have h₂ := directImageMap_fst sq k' hk'
      have h₃ := Etale.pullback_map_left_fst f' a
      rw [Category.assoc]
      refine (congrArg (((Etale.pullback f').map a).left ≫ ·) h₁).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) h₃).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst V'.hom f' ≫ ·) h).trans h₂.symm)
    · have h₁ := directImageMap_hom sq k hk
      have h₂ := directImageMap_hom sq k' hk'
      have h₃ := MorphismProperty.Over.w ((Etale.pullback f').map a)
      rw [Category.assoc]
      refine (congrArg (((Etale.pullback f').map a).left ≫ ·) h₁).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) h₃).trans h₂.symm)
  app_map {W W' V} k hk b k' hk' h x := by
    refine Θ.app_map _ _ ((Etale.pullback f).map b) _ _ (pullback.hom_ext ?_ ?_) x
    · have h₁ := directImageMap_fst sq k hk
      have h₂ := directImageMap_fst sq k' hk'
      have h₃ := Etale.pullback_map_left_fst f b
      rw [Category.assoc]
      refine (congrArg (directImageMap sq k hk ≫ ·) h₃).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.left) h₁).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst V.hom f' ≫ ·) h).trans h₂.symm)
    · have h₁ := directImageMap_hom sq k hk
      have h₂ := directImageMap_hom sq k' hk'
      have h₃ := MorphismProperty.Over.w ((Etale.pullback f).map b)
      rw [Category.assoc]
      exact (congrArg (directImageMap sq k hk ≫ ·) h₃).trans (h₁.trans h₂.symm)

end DirectImage

section Id

universe w

variable {C : T.Etaleᵒᵖ ⥤ Type w} {C' : T'.Etaleᵒᵖ ⥤ Type w}

lemma id_app_id {W : T.Etale} (hk : 𝟙 W.left ≫ W.hom = W.hom ≫ 𝟙 T) (x : C.obj (op W)) : (SectionMap.id C).app (𝟙 W.left) hk x = x :=
  (congrArg (fun r : W ⟶ W ↦ C.map r.op x) (MorphismProperty.Over.Hom.ext rfl)).trans (Functor.map_id_apply C _ x)

/-- The composite with the identity on the left. -/
lemma id_comp_app (Θ : SectionMap m C C') {W : T.Etale} {N : T'.Etale} (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ m)
    (x : C.obj (op W)) : ((SectionMap.id C).comp Θ m (Category.comp_id m)).app j hj x = Θ.app j hj x := by
  rw [(SectionMap.id C).comp_app Θ m (Category.comp_id m) (V := W) (𝟙 W.left) ((Category.id_comp _).trans (Category.comp_id _).symm) j hj j
    hj (Category.comp_id j) x, id_app_id]

/-- The composite with the identity on the right. -/
lemma comp_id_app (Θ : SectionMap m C C') {W : T.Etale} {N : T'.Etale} (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ m)
    (x : C.obj (op W)) : (Θ.comp (SectionMap.id C') m (Category.id_comp m)).app j hj x = Θ.app j hj x := by
  rw [Θ.comp_app (SectionMap.id C') m (Category.id_comp m) (V := N) j hj (𝟙 N.left) ((Category.id_comp _).trans (Category.comp_id _).symm) j
    hj (Category.id_comp j) x, id_app_id]

/-- The inverse image of classes of torsors along the identity. -/
lemma classMap_eq_self {m : T ⟶ T} (hm : m = 𝟙 T) {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG hG' : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    {Φ : SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (G ⋙ CategoryTheory.forget GrpCat)} (H : Φ.IsInverseImage) (h : Φ.IsGroupMap)
    (hΦ : ∀ ⦃W N : T.Etale⦄ (j : N ⟶ W) (hj : j.left ≫ W.hom = N.hom ≫ m) (x : G.obj (op W)), Φ.gapp j.left hj x = G.map j.op x)
    (c : H1 T.smallEtaleTopology G) : classMap hG hG' H h c = c := by
  subst hm
  obtain ⟨P, rfl⟩ := H1.mk_surjective c
  refine classMap_class hG hG' H h ⟨SectionMap.id P.obj, fun W N k hk g x ↦ ?_⟩
  let j : N ⟶ W := MorphismProperty.Over.homMk k (hk.trans (Category.comp_id _))
  exact (P.map_smul' j.op g x).trans (congrArg (· • _) (hΦ j hk g).symm)

end Id

end SectionMap

end AlgebraicGeometry.Scheme
