/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMapTorsor

/-!
# Inverse images of classes of torsors

Let `Φ` be a map of sections between sheaves of groups `G` on `T` and `G'` on `T'`, which makes `G'` the inverse image of `G`.

* `SectionMap.classMap`: the map `H¹(T, G) → H¹(T', G')`.
* `SectionMap.classMap_comp`: the composite of two such maps.
* `SectionMap.id`: the identity; its restrictions are the restrictions of sections.
-/

universe w u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme.SectionMap

section Id

variable {T : Scheme.{u}} {A : T.Etaleᵒᵖ ⥤ Type w}

variable (A) in
/-- The identity, as a map of sections. -/
protected def id : SectionMap (𝟙 T) A A where
  app {W V} k hk x := A.map (show V ⟶ W from MorphismProperty.Over.homMk k (hk.trans (Category.comp_id _))).op x
  map_app k hk a k' hk' h x := by
    refine (Functor.map_comp_apply A _ _ _).symm.trans ?_
    exact congrArg (fun r : _ ⟶ _ ↦ A.map r.op x) (MorphismProperty.Over.Hom.ext h)
  app_map k hk b k' hk' h x := by
    refine (Functor.map_comp_apply A _ _ _).symm.trans ?_
    exact congrArg (fun r : _ ⟶ _ ↦ A.map r.op x) (MorphismProperty.Over.Hom.ext h)

lemma isInverseImage_id : (SectionMap.id A).IsInverseImage where
  exists_local V x' v := by
    refine ⟨V, 𝟙 V, V, 𝟙 _, (Category.id_comp _).trans (Category.comp_id _).symm, x', ⟨v, rfl⟩, ?_⟩
    exact congrArg (fun r : V ⟶ V ↦ A.map r.op x') (MorphismProperty.Over.Hom.ext rfl)
  eq_local W x y V k hk h v := by
    have hV : Etale V.hom := V.prop
    let b : V ⟶ W := MorphismProperty.Over.homMk k (hk.trans (Category.comp_id _))
    exact ⟨V, b, v, rfl, h⟩

end Id

section Group

variable {T T' T'' : Scheme.{u}} {m : T' ⟶ T} {m' : T'' ⟶ T'} {t : T'' ⟶ T} {ht : m' ≫ m = t} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}} {G'' : T''.Etaleᵒᵖ ⥤ GrpCat.{u}}

lemma isGroupMap_id : (SectionMap.id (G ⋙ CategoryTheory.forget GrpCat)).IsGroupMap :=
  fun W V k hk g g' ↦
    map_mul (G.map (show V ⟶ W from MorphismProperty.Over.homMk k (hk.trans (Category.comp_id _))).op).hom g g'

variable {Φ : SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)}
  {Φ' : SectionMap m' (G' ⋙ CategoryTheory.forget GrpCat) (G'' ⋙ CategoryTheory.forget GrpCat)}
  {Φ'' : SectionMap t (G ⋙ CategoryTheory.forget GrpCat) (G'' ⋙ CategoryTheory.forget GrpCat)}
  (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
  (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ CategoryTheory.forget GrpCat))
  (hG'' : Presieve.IsSheaf T''.smallEtaleTopology (G'' ⋙ CategoryTheory.forget GrpCat)) (H : Φ.IsInverseImage)
  (h : Φ.IsGroupMap) (H' : Φ'.IsInverseImage) (h' : Φ'.IsGroupMap) (H'' : Φ''.IsInverseImage) (h'' : Φ''.IsGroupMap)

variable (Φ) in
/-- `P'` is the inverse image of `P`. -/
def IsTorsorInverseImage (P : Torsor T.smallEtaleTopology G) (P' : Torsor T'.smallEtaleTopology G') : Prop :=
  ∃ Θ : SectionMap m P.obj P'.obj, Φ.IsEquivariant Θ

lemma IsTorsorInverseImage.of_iso {P Q : Torsor T.smallEtaleTopology G} {P' Q' : Torsor T'.smallEtaleTopology G'} (i : P ≅ Q)
    (i' : P' ≅ Q') (hP : Φ.IsTorsorInverseImage P P') : Φ.IsTorsorInverseImage Q Q' := by
  obtain ⟨Θ, hΘ⟩ := hP
  exact ⟨_, (hΘ.postcomp i'.hom).precomp i.inv⟩

include H h in
lemma IsTorsorInverseImage.nonempty_iso {P : Torsor T.smallEtaleTopology G} {P₁ P₂ : Torsor T'.smallEtaleTopology G'}
    (h₁ : Φ.IsTorsorInverseImage P P₁) (h₂ : Φ.IsTorsorInverseImage P P₂) : Nonempty (P₁ ≅ P₂) := by
  obtain ⟨Θ₁, hΘ₁⟩ := h₁
  obtain ⟨Θ₂, hΘ₂⟩ := h₂
  exact nonempty_torsorIso H h hΘ₁ hΘ₂

/-- Inverse images of torsors compose. -/
lemma IsTorsorInverseImage.comp (hcomp : ∀ ⦃W : T.Etale⦄ ⦃N : T''.Etale⦄ (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ t)
    (g : G.obj (op W)), (Φ.comp Φ' t ht).app j hj g = Φ''.app j hj g) {P : Torsor T.smallEtaleTopology G}
    {P' : Torsor T'.smallEtaleTopology G'} {P'' : Torsor T''.smallEtaleTopology G''} (h₁ : Φ.IsTorsorInverseImage P P')
    (h₂ : Φ'.IsTorsorInverseImage P' P'') : Φ''.IsTorsorInverseImage P P'' := by
  obtain ⟨Θ₁, hΘ₁⟩ := h₁
  obtain ⟨Θ₂, hΘ₂⟩ := h₂
  exact ⟨Θ₁.comp Θ₂ t ht, fun W V k hk g x ↦ (hΘ₁.comp hΘ₂ t ht k hk g x).trans (congrArg (· • _) (hcomp k hk g))⟩

/-- The class of the inverse image of a torsor. -/
def classMap (c : H1 T.smallEtaleTopology G) : H1 T'.smallEtaleTopology G' :=
  (exists_torsor hG hG' H h (H1.mk_surjective c).choose).choose.class

lemma classMap_class {P : Torsor T.smallEtaleTopology G} {P' : Torsor T'.smallEtaleTopology G'} (hP : Φ.IsTorsorInverseImage P P') :
    classMap hG hG' H h P.class = P'.class := by
  have h₁ : (H1.mk_surjective P.class).choose.class = P.class := (H1.mk_surjective P.class).choose_spec
  obtain ⟨i⟩ := (Torsor.class_eq_class_iff _ _).1 h₁
  have h₂ : Φ.IsTorsorInverseImage (H1.mk_surjective P.class).choose
      (exists_torsor hG hG' H h (H1.mk_surjective P.class).choose).choose :=
    (exists_torsor hG hG' H h (H1.mk_surjective P.class).choose).choose_spec
  exact (Torsor.class_eq_class_iff _ _).2 ((h₂.of_iso i (Iso.refl _)).nonempty_iso H h hP)

/-- Inverse images of classes compose. -/
lemma classMap_comp (hcomp : ∀ ⦃W : T.Etale⦄ ⦃N : T''.Etale⦄ (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ t)
    (g : G.obj (op W)), (Φ.comp Φ' t ht).app j hj g = Φ''.app j hj g) (c : H1 T.smallEtaleTopology G) :
    classMap hG' hG'' H' h' (classMap hG hG' H h c) = classMap hG hG'' H'' h'' c := by
  obtain ⟨P, rfl⟩ := H1.mk_surjective c
  obtain ⟨P', hP'⟩ := exists_torsor hG hG' H h P
  obtain ⟨P'', hP''⟩ := exists_torsor hG' hG'' H' h' P'
  have e₁ : classMap hG hG' H h P.class = P'.class := classMap_class hG hG' H h hP'
  have e₂ : classMap hG' hG'' H' h' P'.class = P''.class := classMap_class hG' hG'' H' h' hP''
  have e₃ : classMap hG hG'' H'' h'' P.class = P''.class :=
    classMap_class hG hG'' H'' h'' (IsTorsorInverseImage.comp hcomp hP' hP'')
  exact (congrArg _ e₁).trans (e₂.trans e₃.symm)

end Group

section Restrict

variable {T T' T'' : Scheme.{u}} {m : T' ⟶ T} {m' : T'' ⟶ T'} {A : T.Etaleᵒᵖ ⥤ Type w} {A' : T'.Etaleᵒᵖ ⥤ Type w}
  {A'' : T''.Etaleᵒᵖ ⥤ Type w}

/-- The composite of two restrictions, computed from the composite. -/
lemma restrict_comp_app (Φ : SectionMap m A A') (Φ' : SectionMap m' A' A'') {t : T'' ⟶ T} (ht : m' ≫ m = t) {T₁ T'₁ T''₁ : Scheme.{u}}
    (e : T₁ ⟶ T) [Etale e] (e' : T'₁ ⟶ T') [Etale e'] (e'' : T''₁ ⟶ T'') [Etale e''] (n : T'₁ ⟶ T₁) (hn : n ≫ e = e' ≫ m)
    (n' : T''₁ ⟶ T'₁) (hn' : n' ≫ e' = e'' ≫ m') {t₁ : T''₁ ⟶ T₁} (ht₁ : n' ≫ n = t₁) {W : T₁.Etale} {N : T''₁.Etale}
    (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ t₁) (hj' : j ≫ W.hom ≫ e = (N.hom ≫ e'') ≫ t)
    (x : A.obj (op ((Etale.map e).obj W))) :
    ((Φ.restrict e e' n hn).comp (Φ'.restrict e' e'' n' hn') t₁ ht₁).app j hj x =
      (Φ.comp Φ' t ht).app (W := (Etale.map e).obj W) (V := (Etale.map e'').obj N) j hj' x :=
  (Φ.comp_app Φ' t ht (W := (Etale.map e).obj W) (V := (Etale.map e').obj ((Etale.pullback n).obj W)) (N := (Etale.map e'').obj N)
    (pullback.fst W.hom n) (by
      change pullback.fst W.hom n ≫ W.hom ≫ e = (pullback.snd W.hom n ≫ e') ≫ m
      rw [pullback.condition_assoc, hn, Category.assoc])
    (pullback.lift j (N.hom ≫ n') (by rw [hj, Category.assoc, ht₁])) (by
      change pullback.lift j (N.hom ≫ n') _ ≫ pullback.snd W.hom n ≫ e' = (N.hom ≫ e'') ≫ m'
      rw [pullback.lift_snd_assoc, Category.assoc, hn', Category.assoc]) j hj' (pullback.lift_fst _ _ _) x).symm

end Restrict

end AlgebraicGeometry.Scheme.SectionMap
