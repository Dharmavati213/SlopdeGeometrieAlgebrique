/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMapSheafify
import SGA.SGA1.ExposeXIII.IndFiniteGroupProper
import SGA.SGA1.ExposeXIII.LocallyConstantGroupProper
import SGA.SGA4.ExposeXII.FiniteEtaleLifts
import SGA.SGA4.ExposeXII.TorsorsAlongMorphism

/-!
# Torsors on a proper scheme under an ind-finite sheaf of groups, after a change of base

Let `f : X ⟶ Y` be proper, `g : Y' ⟶ Y`, `X' = X ×_Y Y'`, and `G` an ind-finite sheaf of groups on `X`.

* `exists_torsor_of_cover`: a torsor on `X'` that comes from `X` after a finite étale covering of `X` comes from `X`.
* `exists_torsor_of_isProper`: a torsor on `X'` under the inverse image of `G` comes from `X`, if sections of sheaves of sets do, and
  if `g` has finite étale lifts (`HasFiniteEtaleLifts`).

How it works. By the proper base change theorem for groups (SGA 1 XIII 1.4), the torsor `P₀` on `X'` comes, over a finite étale
covering `π : X'' ⟶ X`, from a torsor `R` on `X''`. So `P₀` embeds in the inverse image of `π_* R`. This is a torsor under the inverse
image of `π_* π^* G ⊃ G`, and XII 6.6 (ii) applies.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (RestrictsBijectively SectionMap IsInverseImageMap etalePullback etalePullbackGroup
  etalePullbackTorsor isSheaf_etalePullbackGroup etaleSectionsRestrict etaleUnitApp etaleRestrictTorsor
  isInverseImageMap_unit IsIndFiniteGroup)
open SGA.SGA1.ExposeXIII

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXII

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'} (hsq : IsPullback h f' f g)
  {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))

section

variable {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {a : T' ⟶ X'} [Etale a] {m : T' ⟶ T} {w : m ≫ e = a ≫ 𝟙 X' ≫ h}
  {P : Torsor T.smallEtaleTopology (restrictGroup G e)} {P₀ : Torsor X'.smallEtaleTopology (etalePullbackGroup h hG)}
  (Ξ : TorsorInverseImageMap hG w P (etaleRestrictTorsor (𝟙 X') P₀))

/-- The arrow used in `sectionApp`. -/
noncomputable def sectionArrow (W : T.Etale) (V : X'.Etale) (r : V.left ⟶ T') (hr : r ≫ a = V.hom) (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = r ≫ m) :
    V ⟶ (Scheme.Etale.map (𝟙 X')).obj ((Scheme.Etale.map a).obj ((Scheme.Etale.pullback m).obj W)) :=
  MorphismProperty.Over.homMk (pullback.lift k r hk) (by
    change pullback.lift k r hk ≫ (pullback.snd W.hom m ≫ a) ≫ 𝟙 X' = V.hom
    rw [Category.comp_id, pullback.lift_snd_assoc, hr])

/-- The map `P(W) → P₀(V)` for `k : V ⟶ W`, if `V` is over `T'`. -/
noncomputable def sectionApp {W : T.Etale} {V : X'.Etale} (r : V.left ⟶ T') (hr : r ≫ a = V.hom) (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = r ≫ m) (x : P.obj.obj (op W)) : P₀.obj.obj (op V) :=
  P₀.obj.map (sectionArrow W V r hr k hk).op (Ξ.app W x)

lemma map_sectionApp {W : T.Etale} {V V' : X'.Etale} (r : V.left ⟶ T') (hr : r ≫ a = V.hom) (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = r ≫ m) (c : V' ⟶ V) (r' : V'.left ⟶ T') (hr' : r' ≫ a = V'.hom) (k' : V'.left ⟶ W.left)
    (hk' : k' ≫ W.hom = r' ≫ m) (h₁ : c.left ≫ r = r') (h₂ : c.left ≫ k = k') (x : P.obj.obj (op W)) :
    P₀.obj.map c.op (sectionApp hG Ξ r hr k hk x) = sectionApp hG Ξ r' hr' k' hk' x := by
  refine (Functor.map_comp_apply P₀.obj _ _ _).symm.trans ?_
  refine congrArg (fun s : V' ⟶ _ ↦ P₀.obj.map s.op (Ξ.app W x)) (MorphismProperty.Over.Hom.ext ?_)
  change c.left ≫ pullback.lift k r hk = pullback.lift k' r' hk'
  subst h₁ h₂
  exact pullback.hom_ext (by simp) (by simp)

lemma sectionApp_map {W W' : T.Etale} {V : X'.Etale} (r : V.left ⟶ T') (hr : r ≫ a = V.hom) (k : V.left ⟶ W'.left)
    (hk : k ≫ W'.hom = r ≫ m) (c : W' ⟶ W) (k' : V.left ⟶ W.left) (hk' : k' ≫ W.hom = r ≫ m) (h₂ : k ≫ c.left = k')
    (x : P.obj.obj (op W)) :
    sectionApp hG Ξ r hr k hk (P.obj.map c.op x) = sectionApp hG Ξ r hr k' hk' x := by
  have h₁ : Ξ.app W' (P.obj.map c.op x) = P₀.obj.map ((Scheme.Etale.map (𝟙 X')).map ((Scheme.Etale.map a).map
    ((Scheme.Etale.pullback m).map c))).op (Ξ.app W x) := (Ξ.naturality c x).symm
  refine (congrArg _ h₁).trans ((Functor.map_comp_apply P₀.obj _ _ _).symm.trans ?_)
  refine congrArg (fun s : V ⟶ _ ↦ P₀.obj.map s.op (Ξ.app W x)) (MorphismProperty.Over.Hom.ext ?_)
  change pullback.lift k r hk ≫ ((Scheme.Etale.pullback m).map c).left = pullback.lift k' r hk'
  subst h₂
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Scheme.Etale.pullback_map_left_fst, pullback.lift_fst_assoc, pullback.lift_fst]
  · have h₃ : ((Scheme.Etale.pullback m).map c).left ≫ pullback.snd W.hom m = pullback.snd W'.hom m :=
      MorphismProperty.Over.w ((Scheme.Etale.pullback m).map c)
    rw [Category.assoc, h₃, pullback.lift_snd, pullback.lift_snd]

lemma sectionApp_smul {W : T.Etale} {V : X'.Etale} (r : V.left ⟶ T') (hr : r ≫ a = V.hom) (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = r ≫ m) (hk₁ : k ≫ ((Scheme.Etale.map e).obj W).hom = V.hom ≫ h)
    (γ : (restrictGroup G e).obj (op W)) (x : P.obj.obj (op W)) :
    sectionApp hG Ξ r hr k hk (γ • x) =
      (SectionMap.unitGroup h hG).gapp (W := (Scheme.Etale.map e).obj W) k hk₁ γ • sectionApp hG Ξ r hr k hk x := by
  let s := sectionArrow (m := m) W V r hr k hk
  have h₁ : Ξ.app W (γ • x) = (show (restrictGroup (etalePullbackGroup h hG) (𝟙 X')).obj _ from
    inverseImageGroupMap hG w W γ) • Ξ.app W x := Ξ.map_smul W γ x
  refine (congrArg (P₀.obj.map s.op) h₁).trans ?_
  refine (P₀.map_smul' s.op (inverseImageGroupMap hG w W γ) (Ξ.app W x)).trans ?_
  refine congrArg (· • sectionApp hG Ξ r hr k hk x) ?_
  let G₀ := etalePullbackGroup h hG
  let t := ((Scheme.etaleUnitGroup h hG).app (op ((Scheme.Etale.map e).obj W))) γ
  change G₀.map s.op (G₀.map (inverseImageProj w W).op t) = G₀.map (Scheme.Etale.toPullback (W := (Scheme.Etale.map e).obj W) k hk₁).op t
  refine (Functor.map_comp_apply G₀ _ _ _).symm.trans ?_
  refine congrArg (fun q : V ⟶ _ ↦ G₀.map q.op t) (Scheme.Etale.toPullback_hom_ext ?_)
  have h₃ : (inverseImageProj w W).left ≫ pullback.fst ((Scheme.Etale.map e).obj W).hom h = pullback.fst W.hom m :=
    pullback.lift_fst _ _ _
  refine Eq.trans ?_ (Scheme.Etale.toPullback_left_fst (W := (Scheme.Etale.map e).obj W) k hk₁).symm
  change (pullback.lift k r hk ≫ (inverseImageProj w W).left) ≫ _ = k
  rw [Category.assoc, h₃, pullback.lift_fst]

end

section Direct

/-- A map of sections is an inverse image if its family of maps is one. -/
lemma isInverseImage_of_family {T T' : Scheme.{u}} {m : T' ⟶ T} {A : T.Etaleᵒᵖ ⥤ Type u} {A' : T'.Etaleᵒᵖ ⥤ Type u}
    (Φ : SectionMap m A A') (H : IsInverseImageMap m A A' Φ.family) : Φ.IsInverseImage where
  exists_local V x' v := by
    obtain ⟨V', c, W, k, x, hv, hx⟩ := H.exists_local V x' v
    have hk : (k.left ≫ pullback.fst W.hom m) ≫ W.hom = V'.hom ≫ m := by
      have h₁ : k.left ≫ pullback.snd W.hom m = V'.hom := MorphismProperty.Over.w k
      rw [Category.assoc, pullback.condition, ← Category.assoc, h₁]
    exact ⟨V', c, W, k.left ≫ pullback.fst W.hom m, hk, x, hv, hx.trans (Φ.map_family k _ hk rfl x)⟩
  eq_local W x y V k hk hxy v := by
    have e₁ := Φ.map_family (Scheme.Etale.toPullback k hk) k hk (Scheme.Etale.toPullback_left_fst k hk)
    obtain ⟨V', c, w, hw, h₂⟩ := H.eq_local W x y V (Scheme.Etale.toPullback k hk) (by rw [e₁, e₁, hxy]) v
    refine ⟨V', c, w, hw.trans ?_, h₂⟩
    exact (Scheme.Hom.comp_apply _ _ v).symm.trans congr($(Scheme.Etale.toPullback_left_fst k hk) v)

section DirectImageMap

variable {T T' Z Z' : Scheme.{u}} {f : Z ⟶ T} {g : Z' ⟶ Z} {f' : Z' ⟶ T'} {m : T' ⟶ T}

lemma map_comp_directImageMap (sq : g ≫ f = f' ≫ m) {W : T.Etale} {V V' : T'.Etale} (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = V.hom ≫ m) (a : V' ⟶ V) (k' : V'.left ⟶ W.left) (hk' : k' ≫ W.hom = V'.hom ≫ m)
    (h : a.left ≫ k = k') : ((Scheme.Etale.pullback f').map a).left ≫ SectionMap.directImageMap sq k hk =
      SectionMap.directImageMap sq k' hk' := by
  refine pullback.hom_ext ?_ ?_
  · have h₁ := SectionMap.directImageMap_fst sq k hk
    have h₂ := SectionMap.directImageMap_fst sq k' hk'
    have h₃ := Scheme.Etale.pullback_map_left_fst f' a
    rw [Category.assoc]
    refine (congrArg (((Scheme.Etale.pullback f').map a).left ≫ ·) h₁).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) h₃).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst V'.hom f' ≫ ·) h).trans h₂.symm)
  · have h₁ := SectionMap.directImageMap_hom sq k hk
    have h₂ := SectionMap.directImageMap_hom sq k' hk'
    have h₃ := MorphismProperty.Over.w ((Scheme.Etale.pullback f').map a)
    rw [Category.assoc]
    refine (congrArg (((Scheme.Etale.pullback f').map a).left ≫ ·) h₁).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) h₃).trans h₂.symm)

lemma directImageMap_comp_map (sq : g ≫ f = f' ≫ m) {W W' : T.Etale} {V : T'.Etale} (k : V.left ⟶ W'.left)
    (hk : k ≫ W'.hom = V.hom ≫ m) (b : W' ⟶ W) (k' : V.left ⟶ W.left) (hk' : k' ≫ W.hom = V.hom ≫ m)
    (h : k ≫ b.left = k') : SectionMap.directImageMap sq k hk ≫ ((Scheme.Etale.pullback f).map b).left =
      SectionMap.directImageMap sq k' hk' := by
  refine pullback.hom_ext ?_ ?_
  · have h₁ := SectionMap.directImageMap_fst sq k hk
    have h₂ := SectionMap.directImageMap_fst sq k' hk'
    have h₃ := Scheme.Etale.pullback_map_left_fst f b
    rw [Category.assoc]
    refine (congrArg (SectionMap.directImageMap sq k hk ≫ ·) h₃).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.left) h₁).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst V.hom f' ≫ ·) h).trans h₂.symm)
  · have h₁ := SectionMap.directImageMap_hom sq k hk
    have h₂ := SectionMap.directImageMap_hom sq k' hk'
    have h₃ := MorphismProperty.Over.w ((Scheme.Etale.pullback f).map b)
    rw [Category.assoc]
    exact (congrArg (SectionMap.directImageMap sq k hk ≫ ·) h₃).trans (h₁.trans h₂.symm)

end DirectImageMap

/-- The map of sections between the direct images, for a commutative square. (The same as `SectionMap.directImage`, which is for
sheaves with values in the next universe.) -/
noncomputable def sectionMapDirectImage {T T' Z Z' : Scheme.{u}} {f : Z ⟶ T} {g : Z' ⟶ Z} {f' : Z' ⟶ T'} {m : T' ⟶ T}
    {B : Z.Etaleᵒᵖ ⥤ Type u} {B' : Z'.Etaleᵒᵖ ⥤ Type u} (Θ : SectionMap g B B') (sq : g ≫ f = f' ≫ m) :
    SectionMap m ((Scheme.Etale.pullback f).op ⋙ B) ((Scheme.Etale.pullback f').op ⋙ B') where
  app k hk x := Θ.app (SectionMap.directImageMap sq k hk) (SectionMap.directImageMap_hom sq k hk) x
  map_app {W V V'} k hk a k' hk' h x := by
    exact Θ.map_app _ _ ((Scheme.Etale.pullback f').map a) _ _ (map_comp_directImageMap sq k hk a k' hk' h) x
  app_map {W W' V} k hk b k' hk' h x := by
    exact Θ.app_map _ _ ((Scheme.Etale.pullback f).map b) _ _ (directImageMap_comp_map sq k hk b k' hk' h) x

/-- The direct image of an inverse image, by a finite or integral morphism, is an inverse image. -/
lemma isInverseImage_directImage {Z Z' : Scheme.{u}} {p : Z ⟶ X} {i : Z' ⟶ Z} {p' : Z' ⟶ X'} (sq : IsPullback i p' p h)
    [IsIntegralHom p] {B : Z.Etaleᵒᵖ ⥤ Type u} {B' : Z'.Etaleᵒᵖ ⥤ Type u} (hB : Presieve.IsSheaf Z.smallEtaleTopology B)
    (hB' : Presieve.IsSheaf Z'.smallEtaleTopology B') {Θ : SectionMap i B B'} (HΘ : Θ.IsInverseImage) :
    (sectionMapDirectImage Θ sq.w).IsInverseImage := by
  let sB : Sheaf Z.smallEtaleTopology (Type u) := ⟨B, (isSheaf_iff_isSheaf_of_type _ _).2 hB⟩
  let sB' : Sheaf Z'.smallEtaleTopology (Type u) := ⟨B', (isSheaf_iff_isSheaf_of_type _ _).2 hB'⟩
  have : IsIso ((Scheme.etaleBaseChangeMap sq.w).app sB) := Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom sq sB
  have H₁ := IsInverseImageMap.pushforward (A := sB) (A' := sB') HΘ.isInverseImageMap sq.w
  refine isInverseImage_of_family _ ?_
  have e : (sectionMapDirectImage Θ sq.w).family = fun V x ↦ sB'.obj.map ((Scheme.Etale.baseChangeComparison sq.w).app V).op
      (Θ.family ((Scheme.Etale.pullback p).obj V) x) := by
    funext V x
    refine (Θ.map_family ((Scheme.Etale.baseChangeComparison sq.w).app V) _ (SectionMap.directImageMap_hom sq.w _ _) ?_ x).symm
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans (Scheme.Etale.baseChangeComparisonHom_fst_fst sq.w V.hom)).trans ?_
      exact (SectionMap.directImageMap_fst sq.w (W := V) (V := (Scheme.Etale.pullback h).obj V) (pullback.fst V.hom h)
        pullback.condition).symm
    · refine ((Category.assoc _ _ _).trans (Scheme.Etale.baseChangeComparisonHom_fst_snd sq.w V.hom)).trans ?_
      exact (SectionMap.directImageMap_hom sq.w (W := V) (V := (Scheme.Etale.pullback h).obj V) (pullback.fst V.hom h)
        pullback.condition).symm
  rw [e]
  exact H₁

end Direct

section Cover

variable {T T' Z Z' : Scheme.{u}} {e : T ⟶ X} [Etale e] {a : T' ⟶ X'} [Etale a] {m : T' ⟶ T} {w : m ≫ e = a ≫ 𝟙 X' ≫ h}
  {P : Torsor T.smallEtaleTopology (restrictGroup G e)} {P₀ : Torsor X'.smallEtaleTopology (etalePullbackGroup h hG)}
  (Ξ : TorsorInverseImageMap hG w P (etaleRestrictTorsor (𝟙 X') P₀)) {c : Z ⟶ T} [Etale c] {π₀ : Z' ⟶ X'} [Etale π₀]
  {i : Z' ⟶ Z} {d : Z' ⟶ T'} (hsqπ : IsPullback i π₀ (c ≫ e) h) (hd : d ≫ a = π₀) (hdb : d ≫ m = i ≫ c)

omit [Etale a] in
include hd in
lemma cover_hom (V : X'.Etale) : (pullback.snd V.hom π₀ ≫ d) ≫ a =
    ((Scheme.Etale.map π₀).obj ((Scheme.Etale.pullback π₀).obj V)).hom := by
  rw [Category.assoc, hd]
  rfl

omit [Etale e] [Etale π₀] in
include hdb in
lemma cover_comp {W : X.Etale} {V : X'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ h) :
    SectionMap.directImageMap hsqπ.w k hk ≫
      ((Scheme.Etale.map c).obj ((Scheme.Etale.pullback (c ≫ e)).obj W)).hom = (pullback.snd V.hom π₀ ≫ d) ≫ m := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (SectionMap.directImageMap_hom hsqπ.w k hk))).trans ?_
  rw [Category.assoc, Category.assoc, hdb]
  rfl

/-- The map of sections between the direct images of `P` and of `P₀`. -/
noncomputable def coverSectionMap : SectionMap h ((Scheme.Etale.pullback (c ≫ e)).op ⋙ (Scheme.Etale.map c).op ⋙ P.obj)
    ((Scheme.Etale.pullback π₀).op ⋙ (Scheme.Etale.map π₀).op ⋙ P₀.obj) where
  app {W V} k hk x := sectionApp hG Ξ (W := (Scheme.Etale.map c).obj ((Scheme.Etale.pullback (c ≫ e)).obj W))
    (V := (Scheme.Etale.map π₀).obj ((Scheme.Etale.pullback π₀).obj V)) (pullback.snd V.hom π₀ ≫ d) (cover_hom hd V)
    (SectionMap.directImageMap hsqπ.w k hk) (cover_comp hsqπ hdb k hk) x
  map_app {W V V'} k hk q k' hk' hkk x := by
    refine map_sectionApp hG Ξ _ (cover_hom hd V) _ (cover_comp hsqπ hdb k hk)
      ((Scheme.Etale.map π₀).map ((Scheme.Etale.pullback π₀).map q)) _ (cover_hom hd V') _
      (cover_comp hsqπ hdb k' hk') ?_ (map_comp_directImageMap hsqπ.w k hk q k' hk' hkk) x
    have h₁ : ((Scheme.Etale.pullback π₀).map q).left ≫ ((Scheme.Etale.pullback π₀).obj V).hom =
      ((Scheme.Etale.pullback π₀).obj V').hom := MorphismProperty.Over.w ((Scheme.Etale.pullback π₀).map q)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d) h₁)
  app_map {W W' V} k hk q k' hk' hkk x :=
    sectionApp_map hG Ξ _ (cover_hom hd V) _ (cover_comp hsqπ hdb k hk)
      ((Scheme.Etale.map c).map ((Scheme.Etale.pullback (c ≫ e)).map q)) _
      (cover_comp hsqπ hdb k' hk') (directImageMap_comp_map hsqπ.w k hk q k' hk' hkk) x

lemma cover_comp' {W : X.Etale} {V : X'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ h) :
    SectionMap.directImageMap hsqπ.w k hk ≫ ((Scheme.Etale.map (c ≫ e)).obj ((Scheme.Etale.pullback (c ≫ e)).obj W)).hom =
      ((Scheme.Etale.map π₀).obj ((Scheme.Etale.pullback π₀).obj V)).hom ≫ h := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (c ≫ e)) (SectionMap.directImageMap_hom hsqπ.w k hk))).trans ?_
  rw [Category.assoc, hsqπ.w]
  exact (Category.assoc _ _ _).symm

lemma coverSectionMap_smul {W : X.Etale} {V : X'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ h)
    (γ : (restrictGroup G (c ≫ e)).obj (op ((Scheme.Etale.pullback (c ≫ e)).obj W)))
    (x : P.obj.obj (op ((Scheme.Etale.map c).obj ((Scheme.Etale.pullback (c ≫ e)).obj W)))) :
    (coverSectionMap hG Ξ hsqπ hd hdb).app k hk
      ((show (restrictGroup G e).obj (op ((Scheme.Etale.map c).obj ((Scheme.Etale.pullback (c ≫ e)).obj W))) from
        (restrictGroupComp G e c).hom.app (op ((Scheme.Etale.pullback (c ≫ e)).obj W)) γ) • x) =
      (show (etalePullbackGroup h hG).obj (op ((Scheme.Etale.map π₀).obj ((Scheme.Etale.pullback π₀).obj V))) from
        (SectionMap.unitGroup h hG).gapp (W := (Scheme.Etale.map (c ≫ e)).obj ((Scheme.Etale.pullback (c ≫ e)).obj W))
        (V := (Scheme.Etale.map π₀).obj ((Scheme.Etale.pullback π₀).obj V))
        (SectionMap.directImageMap hsqπ.w k hk) (cover_comp' hsqπ k hk) γ) •
      (show P₀.obj.obj (op ((Scheme.Etale.map π₀).obj ((Scheme.Etale.pullback π₀).obj V))) from
        (coverSectionMap hG Ξ hsqπ hd hdb).app k hk x) := by
  let W₁ := (Scheme.Etale.pullback (c ≫ e)).obj W
  let V₂ := (Scheme.Etale.map π₀).obj ((Scheme.Etale.pullback π₀).obj V)
  have hκ₁ : SectionMap.directImageMap hsqπ.w k hk ≫ ((Scheme.Etale.map e).obj ((Scheme.Etale.map c).obj W₁)).hom =
      V₂.hom ≫ h := by
    refine Eq.trans ?_ (cover_comp' hsqπ k hk)
    exact congrArg (SectionMap.directImageMap hsqπ.w k hk ≫ ·) (Category.assoc _ _ _)
  refine (sectionApp_smul hG Ξ (W := (Scheme.Etale.map c).obj W₁) (V := V₂) (pullback.snd V.hom π₀ ≫ d) (cover_hom hd V)
    (SectionMap.directImageMap hsqπ.w k hk) (cover_comp hsqπ hdb k hk) hκ₁ _ x).trans ?_
  refine congrArg (fun q : (etalePullbackGroup h hG).obj (op V₂) ↦ q • _) ?_
  let β : (Scheme.Etale.map e).obj ((Scheme.Etale.map c).obj W₁) ⟶ (Scheme.Etale.map (c ≫ e)).obj W₁ :=
    MorphismProperty.Over.homMk (𝟙 W₁.left) ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
  exact (SectionMap.unitGroup h hG).app_map (W' := (Scheme.Etale.map e).obj ((Scheme.Etale.map c).obj W₁)) (V := V₂) (SectionMap.directImageMap hsqπ.w k hk) hκ₁ β _ (cover_comp' hsqπ k hk)
    (Category.comp_id _) γ

/-- The map `P₀ ⟶ π₀_* π₀^* P₀`. -/
noncomputable def coverHomOver [IsIntegralHom π₀] : Torsor.HomOver (toPushforwardRestrict (F := etalePullbackGroup h hG) π₀) P₀
    ((etaleRestrictTorsor π₀ P₀).pushforward (Scheme.Etale.pullback π₀) (Iso.refl _)
      (isLocallyTrivialAlong_of_isIntegralHom (f := π₀) _)) where
  hom :=
    { app U := P₀.obj.map ((Scheme.Etale.mapPullbackAdj π₀).counit.app U.unop).op
      naturality U V q := by
        change P₀.obj.map q ≫ P₀.obj.map _ = P₀.obj.map _ ≫ P₀.obj.map _
        rw [← P₀.obj.map_comp, ← P₀.obj.map_comp]
        exact congrArg P₀.obj.map (Quiver.Hom.unop_inj ((Scheme.Etale.mapPullbackAdj π₀).counit.naturality q.unop).symm) }
  map_smul U γ x := P₀.map_smul' ((Scheme.Etale.mapPullbackAdj π₀).counit.app U.unop).op γ x

include Ξ hsqπ hd hdb in
/-- A torsor `P₀` on `X'` which comes, over a finite étale covering of `X`, from a torsor on this covering, comes from a torsor on
`X`, if sections of sheaves of sets on `X'` come from `X`. -/
theorem exists_torsor_of_cover [IsIntegralHom (c ≫ e)] [Surjective (c ≫ e)]
    (H : ∀ A : Sheaf X.smallEtaleTopology (Type u), Function.Surjective (etaleSectionsRestrict h A)) :
    ∃ P : Torsor X.smallEtaleTopology G, Nonempty (etalePullbackTorsor h hG P ≅ P₀) := by
  have hπ₀ : IsIntegralHom π₀ := MorphismProperty.of_isPullback hsqπ inferInstance
  have hπ₀s : Surjective π₀ := MorphismProperty.of_isPullback hsqπ inferInstance
  let Φ := SectionMap.unitGroup h hG
  have HΦ : Φ.IsInverseImage := SectionMap.isInverseImage_unitGroup hG
  have hΦ : Φ.IsGroupMap := SectionMap.isGroupMap_unitGroup hG
  let Φ₁ := sectionMapDirectImage (Φ.restrict (c ≫ e) π₀ i hsqπ.w) hsqπ.w
  have HΦ₁ : Φ₁.IsInverseImage := isInverseImage_directImage hsqπ (isSheaf_restrictGroup hG (c ≫ e))
    (isSheaf_restrictGroup (isSheaf_etalePullbackGroup h hG) π₀) (HΦ.restrict (c ≫ e) π₀ i hsqπ.w)
  have hΦ₁ : SectionMap.IsGroupMap (G := pushforwardGroup (c ≫ e) (restrictGroup G (c ≫ e)))
      (G' := pushforwardGroup π₀ (restrictGroup (etalePullbackGroup h hG) π₀)) Φ₁ := fun W V k hk g g' ↦
    hΦ.restrict (c ≫ e) π₀ i hsqπ.w (SectionMap.directImageMap hsqπ.w k hk) (SectionMap.directImageMap_hom hsqπ.w k hk) g g'
  let R : Torsor _ (restrictGroup G (c ≫ e)) := (etaleRestrictTorsor c P).ofGroupHom (restrictGroupComp G e c).hom
  let Q := R.pushforward (Scheme.Etale.pullback (c ≫ e)) (Iso.refl _)
    (isLocallyTrivialAlong_of_isIntegralHom (f := c ≫ e) R)
  let Q₀ := (etaleRestrictTorsor π₀ P₀).pushforward (Scheme.Etale.pullback π₀) (Iso.refl _)
    (isLocallyTrivialAlong_of_isIntegralHom (f := π₀) _)
  have hΘ : SectionMap.IsEquivariant (G := pushforwardGroup (c ≫ e) (restrictGroup G (c ≫ e)))
      (G' := pushforwardGroup π₀ (restrictGroup (etalePullbackGroup h hG) π₀)) (P := Q) (P' := Q₀) Φ₁
      (coverSectionMap hG Ξ hsqπ hd hdb) := fun W V k hk γ x ↦ coverSectionMap_smul hG Ξ hsqπ hd hdb k hk γ x
  obtain ⟨P, Ψ, hΨ⟩ := exists_torsor_sectionMap_of_homOver h hG (isSheaf_etalePullbackGroup h hG) HΦ hΦ HΦ₁ hΦ₁
    (φ := toPushforwardRestrict (F := G) (c ≫ e)) (injective_toPushforwardRestrict hG (c ≫ e))
    (injective_toPushforwardRestrict (isSheaf_etalePullbackGroup h hG) π₀) (fun W V k hk γ ↦ by
      let q₀ := (Scheme.Etale.mapPullbackAdj π₀).counit.app V
      let q := (Scheme.Etale.mapPullbackAdj (c ≫ e)).counit.app W
      have hq₀ : q₀.left = pullback.fst V.hom π₀ := by
        exact Scheme.Etale.mapPullbackAdj_counit_app_left _ _
      have hq : q.left = pullback.fst W.hom (c ≫ e) := by
        exact Scheme.Etale.mapPullbackAdj_counit_app_left _ _
      have hw : (q₀.left ≫ k) ≫ W.hom =
          ((Scheme.Etale.map π₀).obj ((Scheme.Etale.pullback π₀).obj V)).hom ≫ h := by
        rw [Category.assoc, hk, ← Category.assoc]
        exact congrArg (· ≫ h) (MorphismProperty.Over.w q₀)
      have h₁ := Φ.map_app k hk q₀ (q₀.left ≫ k) hw rfl γ
      have h₂ := Φ.app_map (W' := (Scheme.Etale.map (c ≫ e)).obj ((Scheme.Etale.pullback (c ≫ e)).obj W)) (V := (Scheme.Etale.map π₀).obj ((Scheme.Etale.pullback π₀).obj V))
        (SectionMap.directImageMap hsqπ.w k hk) (cover_comp' hsqπ k hk) q (q₀.left ≫ k) hw (by
          rw [hq, hq₀]
          exact SectionMap.directImageMap_fst hsqπ.w k hk) γ
      exact h₁.trans h₂.symm)
    hΘ (coverHomOver hG) H
  exact ⟨P, SectionMap.nonempty_torsorIso HΦ hΦ (SectionMap.isEquivariant_unitTorsor hG P) hΨ⟩

end Cover

include hsq in
/-- Let `f : X ⟶ Y` be proper, `G` an ind-finite sheaf of groups on `X` and `X' = X ×_Y Y'`. Suppose that sections of sheaves of
sets on `X'` come from `X`, and that `Y' ⟶ Y` has finite étale lifts at a point. Then every torsor on `X'` under the inverse image
of `G` comes from a torsor on `X`. -/
theorem exists_torsor_of_isProper [IsProper f] (hfin : IsIndFiniteGroup G) (y' : Y')
    (H : ∀ A : Sheaf X.smallEtaleTopology (Type u), Function.Surjective (etaleSectionsRestrict h A))
    (HL : HasFiniteEtaleLifts g y') (P₀ : Torsor X'.smallEtaleTopology (etalePullbackGroup h hG)) :
    ∃ P : Torsor X.smallEtaleTopology G, Nonempty (etalePullbackTorsor h hG P ≅ P₀) := by
  obtain ⟨Y₁, X₁, e, _, e', _, f₁, hsq₁, P, Y₂, X₂, a, _, b, hb, a', _, f₂, hsq₂, b', hb', w, hy, ⟨Ξ⟩⟩ :=
    isSurjectiveBaseChangeR1_of_isProper (𝟙 Y) f hG hfin g (𝟙 Y') g h f' (IsPullback.of_vert_isIso ⟨by simp⟩) hsq
      (𝟙 Y') (𝟙 X') f' (IsPullback.of_horiz_isIso ⟨by simp⟩) (etaleRestrictTorsor (𝟙 X') P₀) y'
  have hb₁ : b ≫ e = a ≫ g := by simpa using hb
  have w₁ : b' ≫ e' = a' ≫ h := by simpa using w
  obtain ⟨Z, ρ, _, _, _, l, hl, n, hn₁, hn₂⟩ := HL e a b hb₁ hy
  -- the finite étale covering of `X`
  let c : pullback f ρ ⟶ X₁ := hsq₁.lift (pullback.fst f ρ) (pullback.snd f ρ ≫ l) (by
    rw [Category.assoc, hl, pullback.condition])
  have hc : c ≫ e' = pullback.fst f ρ := hsq₁.lift_fst _ _ _
  have hc₁ : c ≫ f₁ = pullback.snd f ρ ≫ l := hsq₁.lift_snd _ _ _
  let π : pullback f ρ ⟶ X := c ≫ e'
  have hπf : IsFinite π := by
    rw [show π = pullback.fst f ρ from hc]
    infer_instance
  have hπe : Etale π := by
    rw [show π = pullback.fst f ρ from hc]
    infer_instance
  have hπs : Surjective π := by
    rw [show π = pullback.fst f ρ from hc]
    infer_instance
  have hce : Etale c := Etale.of_comp c e'
  -- its inverse image on `X'`
  let i : pullback h π ⟶ pullback f ρ := pullback.snd h π
  let π₀ : pullback h π ⟶ X' := pullback.fst h π
  have hsqπ : IsPullback i π₀ π h := (IsPullback.of_hasPullback h π).flip
  have hu : (i ≫ pullback.snd f ρ) ≫ ρ = (π₀ ≫ f') ≫ g := by
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← hc, ← hsq.w]
    exact hsqπ.w_assoc f
  let v : pullback h π ⟶ pullback ρ g := pullback.lift (i ≫ pullback.snd f ρ) (π₀ ≫ f') hu
  let d : pullback h π ⟶ X₂ := hsq₂.lift π₀ (v ≫ n) (by rw [Category.assoc, hn₁, pullback.lift_snd])
  have hd : d ≫ a' = π₀ := hsq₂.lift_fst _ _ _
  have hdb : d ≫ b' = i ≫ c := by
    refine hsq₁.hom_ext ?_ ?_
    · rw [Category.assoc, w₁, reassoc_of% hd]
      exact hsqπ.w.symm.trans (Category.assoc _ _ _).symm
    · have h₁ : d ≫ f₂ = v ≫ n := hsq₂.lift_snd _ _ _
      rw [Category.assoc, hb', reassoc_of% h₁, hn₂, pullback.lift_fst_assoc, Category.assoc, Category.assoc, hc₁]
  exact exists_torsor_of_cover hG Ξ hsqπ hd hdb H

end SGA.SGA4.ExposeXII
