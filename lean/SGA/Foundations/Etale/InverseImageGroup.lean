/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageTorsor
import SGA.Foundations.Etale.Restriction

/-!
# Inverse images in terms of sections: direct images and groups

* `IsInverseImageMap.of_isIso`: a sheaf isomorphic to the inverse image is an inverse image.
* `IsInverseImageMap.restrictUnit`: for `q : T' ⟶ X'` étale, the restriction to `T'` of the inverse image along
  `h : X' ⟶ X` is the inverse image along `q ≫ h`.
* `IsInverseImageMap.pushforward`: if the base change map is an isomorphism, the direct image of the inverse image
  is the inverse image of the direct image.
* `IsInverseImageMap.exists_groupIso`: two inverse images of the same sheaf of groups are isomorphic, as sheaves of
  groups.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

namespace IsInverseImageMap

section Iso

variable {T T' : Scheme.{u}} {m : T' ⟶ T} {A : Sheaf T.smallEtaleTopology (Type u)}
  {A' : Sheaf T'.smallEtaleTopology (Type u)}

/-- A sheaf isomorphic to the inverse image is an inverse image. -/
theorem of_isIso (Ψ : (etalePullback m).obj A ⟶ A') [IsIso Ψ] :
    IsInverseImageMap m A.obj A'.obj (fun W x ↦ Ψ.hom.app _ (etaleUnitApp m A W x)) where
  naturality W W' φ x := by
    rw [← (isInverseImageMap_unit m A).naturality, NatTrans.naturality_apply]
  exists_local W' x' w := by
    obtain ⟨z, rfl⟩ := (Torsor.bijective_hom_app_of_isIso Ψ (op W')).2 x'
    obtain ⟨V, a, W, k, x, hw, hx⟩ := (isInverseImageMap_unit m A).exists_local W' z w
    refine ⟨V, a, W, k, x, hw, ?_⟩
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hx]
  eq_local W x y W' k h w := by
    refine (isInverseImageMap_unit m A).eq_local W x y W' k
      ((Torsor.bijective_hom_app_of_isIso Ψ (op W')).1 ?_) w
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact h

end Iso

section Restrict

variable {X X' T' : Scheme.{u}} (h : X' ⟶ X) (q : T' ⟶ X') [Etale q]

/-- `W ×_X T' ⟶ W ×_X X'`, as schemes over `X'`. -/
def restrictProj (W : X.Etale) :
    (Etale.map q).obj ((Etale.pullback (q ≫ h)).obj W) ⟶ (Etale.pullback h).obj W :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst W.hom (q ≫ h)) (pullback.snd W.hom (q ≫ h) ≫ q)
      (pullback.condition.trans (Category.assoc _ _ _).symm))
    (pullback.lift_snd _ _ _)

lemma restrictProj_left_fst (W : X.Etale) :
    (restrictProj h q W).left ≫ pullback.fst W.hom h = pullback.fst W.hom (q ≫ h) :=
  pullback.lift_fst _ _ _

lemma restrictProj_left_snd (W : X.Etale) :
    (restrictProj h q W).left ≫ pullback.snd W.hom h = pullback.snd W.hom (q ≫ h) ≫ q :=
  pullback.lift_snd _ _ _

lemma restrictProj_naturality {W W' : X.Etale} (φ : W' ⟶ W) :
    (Etale.map q).map ((Etale.pullback (q ≫ h)).map φ) ≫ restrictProj h q W =
      restrictProj h q W' ≫ (Etale.pullback h).map φ := by
  have h₁ : ((Etale.pullback (q ≫ h)).map φ).left ≫ pullback.fst W.hom (q ≫ h) =
      pullback.fst W'.hom (q ≫ h) ≫ φ.left := pullback.lift_fst _ _ _
  have h₂ : ((Etale.pullback (q ≫ h)).map φ).left ≫ pullback.snd W.hom (q ≫ h) =
      pullback.snd W'.hom (q ≫ h) := pullback.lift_snd _ _ _
  have h₃ : ((Etale.pullback h).map φ).left ≫ pullback.fst W.hom h = pullback.fst W'.hom h ≫ φ.left :=
    pullback.lift_fst _ _ _
  have h₄ : ((Etale.pullback h).map φ).left ≫ pullback.snd W.hom h = pullback.snd W'.hom h :=
    pullback.lift_snd _ _ _
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictProj_left_fst h q W)).trans (h₁.trans ?_))
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ φ.left) (restrictProj_left_fst h q W'))))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictProj_left_snd h q W)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) h₂)).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄).trans (restrictProj_left_snd h q W'))).symm

variable {h} {A : X.Etaleᵒᵖ ⥤ Type u} {A' : X'.Etaleᵒᵖ ⥤ Type u}
  {α : ∀ W : X.Etale, A.obj (op W) → A'.obj (op ((Etale.pullback h).obj W))}

/-- The restriction to an étale `T' ⟶ X'` of the inverse image along `X' ⟶ X` is the inverse image along
`T' ⟶ X`. -/
theorem restrictEtale (H : IsInverseImageMap h A A' α) :
    IsInverseImageMap (q ≫ h) A ((Etale.map q).op ⋙ A') (fun W x ↦ A'.map (restrictProj h q W).op (α W x)) where
  naturality W W' φ x := by
    change A'.map ((Etale.map q).map ((Etale.pullback (q ≫ h)).map φ)).op
      (A'.map (restrictProj h q W).op (α W x)) = _
    rw [map_map_eq_of_comp_eq (restrictProj_naturality h q φ), H.naturality]
  exists_local W' x' t := by
    obtain ⟨V, c, U, k, x, ⟨v, hv⟩, hx⟩ := H.exists_local ((Etale.map q).obj W') x' t
    have hW' : Etale W'.hom := W'.prop
    have hcw : c.left ≫ W'.hom ≫ q = V.hom := MorphismProperty.Over.w c
    have hkw : k.left ≫ pullback.snd U.hom h = V.hom := MorphismProperty.Over.w k
    let V' : T'.Etale := Etale.mk (c.left ≫ W'.hom)
    let k' : V' ⟶ (Etale.pullback (q ≫ h)).obj U := MorphismProperty.Over.homMk
      (pullback.lift (k.left ≫ pullback.fst U.hom h) (c.left ≫ W'.hom) (by
        rw [Category.assoc, pullback.condition, reassoc_of% hkw, ← hcw]
        simp only [Category.assoc]))
      (pullback.lift_snd _ _ _)
    let b : V' ⟶ W' := MorphismProperty.Over.homMk c.left rfl
    let j : (Etale.map q).obj V' ⟶ V := MorphismProperty.Over.homMk (𝟙 V.left) (by
      refine (Category.id_comp _).trans (hcw.symm.trans ?_)
      exact (Category.assoc _ _ _).symm)
    refine ⟨V', b, U, k', x, ⟨v, hv⟩, ?_⟩
    change A'.map ((Etale.map q).map b).op x' = A'.map ((Etale.map q).map k').op
      (A'.map (restrictProj h q U).op (α U x))
    have hb : (Etale.map q).map b = j ≫ c := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    have hk : (Etale.map q).map k' ≫ restrictProj h q U = j ≫ k := by
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · change (k'.left ≫ (restrictProj h q U).left) ≫ pullback.fst U.hom h = (𝟙 _ ≫ k.left) ≫ pullback.fst U.hom h
        rw [Category.id_comp, Category.assoc, restrictProj_left_fst]
        exact pullback.lift_fst _ _ _
      · change (k'.left ≫ (restrictProj h q U).left) ≫ pullback.snd U.hom h = (𝟙 _ ≫ k.left) ≫ pullback.snd U.hom h
        rw [Category.id_comp, Category.assoc, restrictProj_left_snd, hkw]
        refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
        rw [← hcw, Category.assoc]
    rw [hb, op_comp, Functor.map_comp_apply, hx, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
      ← op_comp, hk]
  eq_local W x y W' k hk t := by
    have hk' : A'.map ((Etale.map q).map k ≫ restrictProj h q W).op (α W x) =
        A'.map ((Etale.map q).map k ≫ restrictProj h q W).op (α W y) := by
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact hk
    obtain ⟨V, b, v, hv, hb⟩ := H.eq_local _ x y _ _ hk' t
    refine ⟨V, b, v, hv.trans ?_, hb⟩
    have h₁ : (k.left ≫ (restrictProj h q W).left) ≫ pullback.fst W.hom h =
        k.left ≫ pullback.fst W.hom (q ≫ h) :=
      (Category.assoc _ _ _).trans (congrArg (k.left ≫ ·) (restrictProj_left_fst h q W))
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($h₁ t)).trans (Scheme.Hom.comp_apply _ _ _))

end Restrict

section Pushforward

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}
  {A : Sheaf X.smallEtaleTopology (Type u)} {A' : Sheaf X'.smallEtaleTopology (Type u)}
  {α : ∀ W : X.Etale, A.obj.obj (op W) → A'.obj.obj (op ((Etale.pullback h).obj W))}

/-- If the base change map is an isomorphism, the direct image of the inverse image of `A` is the inverse image of the
direct image of `A`. -/
theorem pushforward (H : IsInverseImageMap h A.obj A'.obj α) (w : h ≫ f = f' ≫ g)
    [IsIso ((etaleBaseChangeMap w).app A)] :
    IsInverseImageMap g ((etalePushforward f).obj A).obj ((etalePushforward f').obj A').obj
      (fun V x ↦ A'.obj.map ((Etale.baseChangeComparison w).app V).op (α ((Etale.pullback f).obj V) x)) := by
  let Ψ : (etalePullback g).obj ((etalePushforward f).obj A) ⟶ (etalePushforward f').obj A' :=
    (etaleBaseChangeMap w).app A ≫ (etalePushforward f').map H.toHom
  have hΨ : IsIso Ψ := inferInstance
  have key := of_isIso Ψ
  have e : (fun (V : Y.Etale) (x : ((etalePushforward f).obj A).obj.obj (op V)) ↦
      Ψ.hom.app (op ((Etale.pullback g).obj V)) (etaleUnitApp g ((etalePushforward f).obj A) V x)) =
        fun V x ↦ A'.obj.map ((Etale.baseChangeComparison w).app V).op (α ((Etale.pullback f).obj V) x) := by
    funext V x
    change H.toHom.hom.app _ (((etaleBaseChangeMap w).app A).hom.app _ _) = _
    have h₁ : ((etaleBaseChangeMap w).app A).hom.app (op ((Etale.pullback g).obj V))
        (etaleUnitApp g ((etalePushforward f).obj A) V x) =
          ((etalePullback h).obj A).obj.map ((Etale.baseChangeComparison w).app V).op
            (etaleUnitApp h A ((Etale.pullback f).obj V) x) := etaleBaseChangeMap_app_unit w A V x
    refine (congrArg _ h₁).trans ?_
    refine (NatTrans.naturality_apply H.toHom.hom ((Etale.baseChangeComparison w).app V).op _).trans ?_
    exact congrArg _ (H.toHom_unit _ x)
  exact Eq.mp (congrArg (IsInverseImageMap g ((etalePushforward f).obj A).obj ((etalePushforward f').obj A').obj) e)
    key

end Pushforward

section Group

variable {T T' : Scheme.{u}} {m : T' ⟶ T} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' G'' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {α : ∀ W : T.Etale, G.obj (op W) →* G'.obj (op ((Etale.pullback m).obj W))}
  {α' : ∀ W : T.Etale, G.obj (op W) →* G''.obj (op ((Etale.pullback m).obj W))}

/-- Two inverse images of the same sheaf of groups are isomorphic, as sheaves of groups. -/
theorem exists_groupIso (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ CategoryTheory.forget GrpCat))
    (hG'' : Presieve.IsSheaf T'.smallEtaleTopology (G'' ⋙ CategoryTheory.forget GrpCat))
    (H : IsInverseImageMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)
      fun W g ↦ α W g)
    (H' : IsInverseImageMap m (G ⋙ CategoryTheory.forget GrpCat) (G'' ⋙ CategoryTheory.forget GrpCat)
      fun W g ↦ α' W g) :
    ∃ ι : G' ⟶ G'', IsIso ι ∧ ∀ (W : T.Etale) (g : G.obj (op W)), ι.app _ (α W g) = α' W g := by
  let H₁ : IsInverseImageMap m (PresheafOfGroups.toSheaf G hG).obj (PresheafOfGroups.toSheaf G' hG').obj
    (fun W g ↦ α W g) := H
  let H₂ : IsInverseImageMap m (PresheafOfGroups.toSheaf G hG).obj (PresheafOfGroups.toSheaf G'' hG'').obj
    (fun W g ↦ α' W g) := H'
  let ψ : PresheafOfGroups.toSheaf G' hG' ⟶ PresheafOfGroups.toSheaf G'' hG'' := inv H₁.toHom ≫ H₂.toHom
  have hψ (W : T.Etale) (g : G.obj (op W)) : ψ.hom.app _ (α W g) = α' W g := by
    have h₁ := Sheaf.hom_app_congr _ (IsIso.hom_inv_id_assoc H₁.toHom H₂.toHom)
      (op ((Etale.pullback m).obj W)) (etaleUnitApp m _ W g)
    have h₂ : H₁.toHom.hom.app _ (etaleUnitApp m _ W g) = α W g := H₁.toHom_unit W g
    have h₃ : H₂.toHom.hom.app _ (etaleUnitApp m _ W g) = α' W g := H₂.toHom_unit W g
    exact (congrArg (ψ.hom.app _) h₂.symm).trans (h₁.trans h₃)
  have hk {V : T'.Etale} {W : T.Etale} (k : V ⟶ (Etale.pullback m).obj W) (g : G.obj (op W)) :
      (show G''.obj (op V) from ψ.hom.app (op V) (G'.map k.op (α W g))) = G''.map k.op (α' W g) :=
    (NatTrans.naturality_apply ψ.hom k.op (α W g)).trans (congrArg _ (hψ W g))
  have hmul {U : T'.Etaleᵒᵖ} (x y : G'.obj U) : (show G''.obj U from ψ.hom.app U (show G'.obj U from x * y)) =
      (show G''.obj U from ψ.hom.app U x) * (show G''.obj U from ψ.hom.app U y) := by
    let R : Sieve U.unop :=
      { arrows V f := G''.map f.op (show G''.obj U from ψ.hom.app U (show G'.obj U from x * y)) =
          G''.map f.op ((show G''.obj U from ψ.hom.app U x) * (show G''.obj U from ψ.hom.app U y))
        downward_closed := by
          intro V V' f hf g
          rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hf] }
    have hR : R ∈ T'.smallEtaleTopology U.unop := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
      obtain ⟨V, a, W, k, x₁, y₁, ⟨v, hv⟩, hx, hy⟩ := H₁.exists_common H₁ x y u
      refine ⟨V, a, v, ?_, hv⟩
      have hx' : G'.map a.op x = G'.map k.op (α W x₁) := hx
      have hy' : G'.map a.op y = G'.map k.op (α W y₁) := hy
      have e₁ (z : G'.obj U) (z₁ : G.obj (op W)) (hz : G'.map a.op z = G'.map k.op (α W z₁)) :
          G''.map a.op (show G''.obj U from ψ.hom.app U z) = G''.map k.op (α' W z₁) := by
        refine (NatTrans.naturality_apply ψ.hom a.op z).symm.trans ?_
        exact (congrArg (ψ.hom.app (op V)) hz).trans (hk k z₁)
      have e₂ := e₁ (x * y) ((show G.obj (op W) from x₁) * (show G.obj (op W) from y₁)) (by
        rw [map_mul, map_mul, map_mul, hx', hy'])
      change G''.map a.op (show G''.obj U from ψ.hom.app U (show G'.obj U from x * y)) = _
      rw [e₂, map_mul, map_mul, map_mul, e₁ x x₁ hx', e₁ y y₁ hy']
    exact (hG'' R hR).isSeparatedFor.ext fun V f hf ↦ hf
  let ι : G' ⟶ G'' :=
    { app U := GrpCat.ofHom (X := G'.obj U) (Y := G''.obj U)
        (MonoidHom.mk' (fun x ↦ ψ.hom.app U x) fun x y ↦ hmul x y)
      naturality U V f := by
        ext x
        exact NatTrans.naturality_apply ψ.hom f x }
  refine ⟨ι, ?_, hψ⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  have hb : Function.Bijective (ι.app U) := Torsor.bijective_hom_app_of_isIso ψ U
  exact (ConcreteCategory.isIso_iff_bijective (ι.app U)).2 hb

end Group

end IsInverseImageMap

end AlgebraicGeometry.Scheme
