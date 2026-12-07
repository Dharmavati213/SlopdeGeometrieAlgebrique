/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1BaseChange

/-!
# SGA 1, Exposé XIII, §1: the sheaf `R¹f_* F` on an étale neighbourhood

Let `g : S' ⟶ S` be étale, and `X' = X ×_S S'`. For `T` étale over `S'`, the schemes `X' ×_{S'} T` and `X ×_S T` are isomorphic. So torsors on the first one
are the same as torsors on the second one.

* `exists_isR1Inverse_of_etale`: each torsor on `X' ×_{S'} T` comes from a torsor on `X ×_S T`.
* `nonempty_iso_of_isR1Inverse`: two torsors on `X ×_S T` are isomorphic if their inverse images are isomorphic.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {h : X' ⟶ X} {g : S' ⟶ S} [Etale g] [Etale h] (hX : IsPullback h f' f g)
  (T : S'.Etale)

/-- `T`, as a scheme étale over `S`. -/
abbrev etaleImage : S.Etale := (Scheme.Etale.map g).obj T

lemma etaleImage_w : 𝟙 T.left ≫ (etaleImage (g := g) T).hom = T.hom ≫ g := Category.id_comp _

/-- The map `X' ×_{S'} T ⟶ X ×_S T`. -/
abbrev etaleChange : overEtale f' T ⟶ overEtale f (etaleImage (g := g) T) := overChange hX.w (U := etaleImage (g := g) T) (𝟙 T.left) (etaleImage_w T)

/-- The map `X ×_S T ⟶ X' ×_{S'} T`. -/
def etaleChangeInv : overEtale f (etaleImage (g := g) T) ⟶ overEtale f' T :=
  pullback.lift (overBase f (etaleImage (g := g) T))
    (hX.lift (overProj f (etaleImage (g := g) T)) (overBase f (etaleImage (g := g) T) ≫ T.hom) (by
      rw [Category.assoc]
      exact pullback.condition.symm)) (by rw [hX.lift_snd])

omit [Etale h] in
lemma etaleChangeInv_base : etaleChangeInv hX T ≫ overBase f' T = overBase f (etaleImage (g := g) T) := pullback.lift_fst _ _ _

omit [Etale h] in
lemma etaleChangeInv_proj : etaleChangeInv hX T ≫ overProj f' T ≫ h = overProj f (etaleImage (g := g) T) := by
  have h₁ : etaleChangeInv hX T ≫ overProj f' T = _ := pullback.lift_snd _ _ _
  rw [reassoc_of% h₁, hX.lift_fst]

lemma etaleChange_inv : etaleChange hX T ≫ etaleChangeInv hX T = 𝟙 _ := by
  apply pullback.hom_ext
  · change (etaleChange hX T ≫ etaleChangeInv hX T) ≫ overBase f' T = 𝟙 _ ≫ overBase f' T
    rw [Category.assoc, etaleChangeInv_base, overChange_base, Category.comp_id, Category.id_comp]
  · change (etaleChange hX T ≫ etaleChangeInv hX T) ≫ overProj f' T = 𝟙 _ ≫ overProj f' T
    apply hX.hom_ext
    · rw [Category.assoc, Category.assoc, etaleChangeInv_proj, overChange_proj, Category.id_comp]
    · have e : overProj f' T ≫ f' = overBase f' T ≫ T.hom := pullback.condition.symm
      rw [Category.assoc, Category.assoc, e, ← Category.assoc (etaleChangeInv hX T), etaleChangeInv_base, ← Category.assoc, overChange_base,
        Category.comp_id, Category.id_comp, e]

lemma etaleChangeInv_change : etaleChangeInv hX T ≫ etaleChange hX T = 𝟙 _ := by
  apply pullback.hom_ext
  · change (etaleChangeInv hX T ≫ etaleChange hX T) ≫ overBase f (etaleImage (g := g) T) = 𝟙 _ ≫ overBase f (etaleImage (g := g) T)
    rw [Category.assoc, overChange_base, Category.comp_id, etaleChangeInv_base, Category.id_comp]
  · change (etaleChangeInv hX T ≫ etaleChange hX T) ≫ overProj f (etaleImage (g := g) T) = 𝟙 _ ≫ overProj f (etaleImage (g := g) T)
    rw [Category.assoc, overChange_proj, etaleChangeInv_proj, Category.id_comp]

instance isIso_etaleChangeInv : IsIso (etaleChangeInv hX T) := ⟨etaleChange hX T, etaleChangeInv_change hX T, etaleChange_inv hX T⟩

instance isIso_etaleChange : IsIso (etaleChange hX T) := ⟨etaleChangeInv hX T, etaleChange_inv hX T, etaleChangeInv_change hX T⟩

variable (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})

/-- A map of schemes étale over `X`, from a map `V ⟶ W` over `X ×_S T ⟶ X' ×_{S'} T`. -/
def etaleChangeHom {W : (overEtale f' T).Etale} {V : (overEtale f (etaleImage (g := g) T)).Etale} (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = V.hom ≫ etaleChangeInv hX T) :
    (Scheme.Etale.map (overProj f (etaleImage (g := g) T))).obj V ⟶ (Scheme.Etale.map h).obj ((Scheme.Etale.map (overProj f' T)).obj W) :=
  MorphismProperty.Over.homMk k (by
    change k ≫ (W.hom ≫ overProj f' T) ≫ h = V.hom ≫ overProj f (etaleImage (g := g) T)
    rw [Category.assoc, reassoc_of% hk, etaleChangeInv_proj])

/-- The group on `X' ×_{S'} T` and the group on `X ×_S T` have the same sections. -/
def etaleChangeMap : SectionMap (etaleChangeInv hX T) (restrictGroup (restrictGroup F h) (overProj f' T) ⋙ forget GrpCat)
    (restrictGroup F (overProj f (etaleImage (g := g) T)) ⋙ forget GrpCat) where
  app {W V} k hk x := F.map (etaleChangeHom hX T k hk).op x
  map_app {W V V'} k hk a k' hk' hka x := by
    refine (Functor.map_comp_apply F _ _ _).symm.trans ?_
    exact congrArg (fun q : _ ⟶ _ ↦ F.map (Quiver.Hom.op q) x) (MorphismProperty.Over.Hom.ext hka)
  app_map {W W' V} k hk b k' hk' hkb x := by
    refine (Functor.map_comp_apply F _ _ _).symm.trans ?_
    exact congrArg (fun q : _ ⟶ _ ↦ F.map (Quiver.Hom.op q) x) (MorphismProperty.Over.Hom.ext hkb)

lemma isGroupMap_etaleChangeMap : SectionMap.IsGroupMap (G := restrictGroup (restrictGroup F h) (overProj f' T))
    (G' := restrictGroup F (overProj f (etaleImage (g := g) T))) (etaleChangeMap hX T F) :=
  fun _ _ k hk x y ↦ map_mul (F.map (etaleChangeHom hX T k hk).op).hom x y

lemma isInverseImage_etaleChangeMap : (etaleChangeMap hX T F).IsInverseImage where
  exists_local V x' v := by
    let W : (overEtale f' T).Etale := (Scheme.Etale.map (etaleChangeInv hX T)).obj V
    let j : (Scheme.Etale.map h).obj ((Scheme.Etale.map (overProj f' T)).obj W) ⟶ (Scheme.Etale.map (overProj f (etaleImage (g := g) T))).obj V :=
      MorphismProperty.Over.homMk (𝟙 V.left) (by
        change 𝟙 V.left ≫ V.hom ≫ overProj f (etaleImage (g := g) T) = ((V.hom ≫ etaleChangeInv hX T) ≫ overProj f' T) ≫ h
        rw [Category.id_comp, Category.assoc, Category.assoc, etaleChangeInv_proj])
    refine ⟨V, 𝟙 V, W, 𝟙 V.left, Category.id_comp _, F.map j.op x', ⟨v, rfl⟩, ?_⟩
    refine Eq.trans ?_ (Functor.map_comp_apply F _ _ _)
    refine congrArg (fun q : _ ⟶ _ ↦ F.map (Quiver.Hom.op q) x') (MorphismProperty.Over.Hom.ext ?_)
    exact (Category.id_comp (𝟙 V.left)).symm
  eq_local W x y V k hk hxy v := by
    let W' : (overEtale f' T).Etale := (Scheme.Etale.map (etaleChangeInv hX T)).obj V
    let b : W' ⟶ W := MorphismProperty.Over.homMk k hk
    refine ⟨W', b, v, rfl, ?_⟩
    let j : (Scheme.Etale.map h).obj ((Scheme.Etale.map (overProj f' T)).obj W') ⟶ (Scheme.Etale.map (overProj f (etaleImage (g := g) T))).obj V :=
      MorphismProperty.Over.homMk (𝟙 V.left) (by
        change 𝟙 V.left ≫ V.hom ≫ overProj f (etaleImage (g := g) T) = ((V.hom ≫ etaleChangeInv hX T) ≫ overProj f' T) ≫ h
        rw [Category.id_comp, Category.assoc, Category.assoc, etaleChangeInv_proj])
    have e (z : F.obj (op ((Scheme.Etale.map h).obj ((Scheme.Etale.map (overProj f' T)).obj W)))) :
        F.map ((Scheme.Etale.map h).map ((Scheme.Etale.map (overProj f' T)).map b)).op z = F.map j.op (F.map (etaleChangeHom hX T k hk).op z) := by
      refine Eq.trans ?_ (Functor.map_comp_apply F _ _ _)
      exact congrArg (fun q : _ ⟶ _ ↦ F.map (Quiver.Hom.op q) z) (MorphismProperty.Over.Hom.ext (Category.id_comp k).symm)
    exact (e x).trans ((congrArg (F.map j.op) hxy).trans (e y).symm)

/-- The section maps in the two directions, one after the other: from `X' ×_{S'} T` to itself. -/
lemma etaleChangeMap_comp_r1ChangeMap ⦃W N : (overEtale f' T).Etale⦄ (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ 𝟙 _)
    (x : (restrictGroup (restrictGroup F h) (overProj f' T)).obj (op W)) :
    ((etaleChangeMap hX T F).comp (r1ChangeMap hX.w (U := etaleImage (g := g) T) (𝟙 T.left) (etaleImage_w T) (idOn F h)) (𝟙 _)
      (etaleChange_inv hX T)).app j hj x = (SectionMap.id (restrictGroup (restrictGroup F h) (overProj f' T) ⋙ forget GrpCat)).app j hj x := by
  let V : (overEtale f (etaleImage (g := g) T)).Etale := (Scheme.Etale.map (etaleChange hX T)).obj N
  have hk : j ≫ W.hom = V.hom ≫ etaleChangeInv hX T := by
    change _ = (N.hom ≫ etaleChange hX T) ≫ etaleChangeInv hX T
    rw [Category.assoc, etaleChange_inv]
    exact hj
  refine ((etaleChangeMap hX T F).comp_app (r1ChangeMap hX.w (U := etaleImage (g := g) T) (𝟙 T.left) (etaleImage_w T) (idOn F h)) (𝟙 _)
    (etaleChange_inv hX T) (V := V) j hk (𝟙 N.left) (Category.id_comp _) j hj (Category.id_comp j) x).trans ?_
  refine (Functor.map_comp_apply F _ _ _).symm.trans ?_
  exact congrArg (fun q : _ ⟶ _ ↦ F.map (Quiver.Hom.op q) x) (MorphismProperty.Over.Hom.ext (Category.id_comp j))

/-- The section maps in the two directions, one after the other: from `X ×_S T` to itself. -/
lemma r1ChangeMap_comp_etaleChangeMap ⦃W N : (overEtale f (etaleImage (g := g) T)).Etale⦄ (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ 𝟙 _)
    (x : (restrictGroup F (overProj f (etaleImage (g := g) T))).obj (op W)) :
    ((r1ChangeMap hX.w (U := etaleImage (g := g) T) (𝟙 T.left) (etaleImage_w T) (idOn F h)).comp (etaleChangeMap hX T F) (𝟙 _)
      (etaleChangeInv_change hX T)).app j hj x = (SectionMap.id (restrictGroup F (overProj f (etaleImage (g := g) T)) ⋙ forget GrpCat)).app j hj x := by
  let V : (overEtale f' T).Etale := (Scheme.Etale.map (etaleChangeInv hX T)).obj N
  have hk : j ≫ W.hom = V.hom ≫ etaleChange hX T := by
    change _ = (N.hom ≫ etaleChangeInv hX T) ≫ etaleChange hX T
    rw [Category.assoc, etaleChangeInv_change]
    exact hj
  refine ((r1ChangeMap hX.w (U := etaleImage (g := g) T) (𝟙 T.left) (etaleImage_w T) (idOn F h)).comp_app (etaleChangeMap hX T F) (𝟙 _)
    (etaleChangeInv_change hX T) (V := V) j hk (𝟙 N.left) (Category.id_comp _) j hj (Category.id_comp j) x).trans ?_
  refine (Functor.map_comp_apply F _ _ _).symm.trans ?_
  exact congrArg (fun q : _ ⟶ _ ↦ F.map (Quiver.Hom.op q) x) (MorphismProperty.Over.Hom.ext (Category.id_comp j))

/-- A torsor is its own inverse image by the identity. -/
lemma isTorsorInverseImage_id {Z : Scheme.{u}} {G : Z.Etaleᵒᵖ ⥤ GrpCat.{u}} (P : Torsor Z.smallEtaleTopology G) :
    SectionMap.IsTorsorInverseImage (SectionMap.id (G ⋙ forget GrpCat)) P P :=
  ⟨SectionMap.id P.obj, fun _ _ k hk x y ↦ P.map_smul' (Quiver.Hom.op (MorphismProperty.Over.homMk k (hk.trans (Category.comp_id _)))) x y⟩

variable {T F} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))

include hF in
/-- Each torsor on `X' ×_{S'} T` comes from a torsor on `X ×_S T`. -/
theorem exists_isR1Inverse_of_etale (P' : R1Torsor f' (restrictGroup F h) T) : ∃ P : R1Torsor f F (etaleImage (g := g) T),
    IsR1Inverse hX.w (𝟙 T.left) (etaleImage_w T) (idOn F h) P P' := by
  let G₁ := restrictGroup (restrictGroup F h) (overProj f' T)
  let G₂ := restrictGroup F (overProj f (etaleImage (g := g) T))
  have hF' : Presieve.IsSheaf X'.smallEtaleTopology (restrictGroup F h ⋙ forget GrpCat) := isSheaf_restrictGroup hF h
  obtain ⟨R, Θ, hΘ⟩ := SectionMap.exists_torsor (G := G₁) (G' := G₂) (isSheaf_restrictGroup hF' (overProj f' T)) (isSheaf_restrictGroup hF _)
    (isInverseImage_etaleChangeMap hX T F) (isGroupMap_etaleChangeMap hX T F) P'
  obtain ⟨P'', hP''⟩ := exists_isR1Inverse (w := hX.w) (k := 𝟙 T.left) (hk := etaleImage_w T) hF hF' (isInverseImage_idOn h) (isGroupMap_idOn h) R
  have h₁ : SectionMap.IsTorsorInverseImage (SectionMap.id (G₁ ⋙ forget GrpCat)) P' P'' :=
    SectionMap.IsTorsorInverseImage.comp (G := G₁) (G' := G₂) (G'' := G₁) (etaleChangeMap_comp_r1ChangeMap hX T F) ⟨Θ, hΘ⟩ hP''
  obtain ⟨i⟩ := SectionMap.IsTorsorInverseImage.nonempty_iso SectionMap.isInverseImage_id SectionMap.isGroupMap_id h₁ (isTorsorInverseImage_id P')
  exact ⟨R, hP''.of_iso (Iso.refl R) i⟩

include hF in
/-- Two torsors on `X ×_S T` are isomorphic if their inverse images on `X' ×_{S'} T` are isomorphic. -/
theorem nonempty_iso_of_isR1Inverse {P Q : R1Torsor f F (etaleImage (g := g) T)} {P' Q' : R1Torsor f' (restrictGroup F h) T}
    (hP : IsR1Inverse hX.w (𝟙 T.left) (etaleImage_w T) (idOn F h) P P') (hQ : IsR1Inverse hX.w (𝟙 T.left) (etaleImage_w T) (idOn F h) Q Q')
    (θ : P' ≅ Q') : Nonempty (P ≅ Q) := by
  let G₁ := restrictGroup (restrictGroup F h) (overProj f' T)
  let G₂ := restrictGroup F (overProj f (etaleImage (g := g) T))
  have hF' : Presieve.IsSheaf X'.smallEtaleTopology (restrictGroup F h ⋙ forget GrpCat) := isSheaf_restrictGroup hF h
  obtain ⟨R, hR⟩ : ∃ R : R1Torsor f F (etaleImage (g := g) T), SectionMap.IsTorsorInverseImage (G := G₁) (G' := G₂) (etaleChangeMap hX T F) P' R := by
    obtain ⟨R, Θ, hΘ⟩ := SectionMap.exists_torsor (G := G₁) (G' := G₂) (isSheaf_restrictGroup hF' (overProj f' T)) (isSheaf_restrictGroup hF _)
      (isInverseImage_etaleChangeMap hX T F) (isGroupMap_etaleChangeMap hX T F) P'
    exact ⟨R, Θ, hΘ⟩
  have key {A : R1Torsor f F (etaleImage (g := g) T)} {A' : R1Torsor f' (restrictGroup F h) T}
      (hA : IsR1Inverse hX.w (𝟙 T.left) (etaleImage_w T) (idOn F h) A A')
      (hA' : SectionMap.IsTorsorInverseImage (G := G₁) (G' := G₂) (etaleChangeMap hX T F) A' R) : Nonempty (A ≅ R) := by
    have h₁ : SectionMap.IsTorsorInverseImage (SectionMap.id (G₂ ⋙ forget GrpCat)) A R :=
      SectionMap.IsTorsorInverseImage.comp (G := G₂) (G' := G₁) (G'' := G₂) (r1ChangeMap_comp_etaleChangeMap hX T F) hA hA'
    exact SectionMap.IsTorsorInverseImage.nonempty_iso SectionMap.isInverseImage_id SectionMap.isGroupMap_id (isTorsorInverseImage_id A) h₁
  obtain ⟨a⟩ := key hP hR
  obtain ⟨b⟩ := key hQ (SectionMap.IsTorsorInverseImage.of_iso (G := G₁) (G' := G₂) θ (Iso.refl R) hR)
  exact ⟨a ≪≫ b.symm⟩

end SGA.SGA1.ExposeXIII
