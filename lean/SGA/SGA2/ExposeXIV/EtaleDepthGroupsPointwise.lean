/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthGroups
import SGA.SGA1.ExposeXIII.TorsorSpread

/-!
# SGA 2, XIV.1: étale depth of sheaves of groups, point by point

Let `U` be a retrocompact open subset of `X`, with complement `Y`, and `F` an étale sheaf of groups on `X`.

* `hasEtaleDepthGroup_iff_strictLocalization` (XIV.1.1 2°, (i) ⇔ (iii)).
* `HasEtaleDepthGroupAt` (XIV.1.7): étale depth `≥ n` at a point, for a sheaf of groups.
* `hasEtaleDepthGroup_iff_hasEtaleDepthGroupAt` (XIV.1.8): the étale `Y`-depth is the infimum of the étale
  depths at the points of `Y`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing
open SGA.SGA1.ExposeXIII (restrictGroup isSheaf_restrictGroup pushforwardGroup)

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

/-! ### Maps of sections -/

section SectionMaps

variable {T T' : Scheme.{u}} {m : T' ⟶ T}

/-- A map of sections whose family of maps gives an inverse image is an inverse image. -/
theorem isInverseImage_of_family {A : T.Etaleᵒᵖ ⥤ Type u} {A' : T'.Etaleᵒᵖ ⥤ Type u}
    {Θ : SectionMap m A A'} (H : IsInverseImageMap m A A' Θ.family) : Θ.IsInverseImage where
  exists_local V x' v := by
    obtain ⟨V', a, W, k, x, hv, hx⟩ := H.exists_local V x' v
    have hk : (k.left ≫ pullback.fst W.hom m) ≫ W.hom = V'.hom ≫ m := by
      have h₁ : k.left ≫ pullback.snd W.hom m = V'.hom := MorphismProperty.Over.w k
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
    exact ⟨V', a, W, _, hk, x, hv, hx.trans (Θ.map_family k _ hk rfl x)⟩
  eq_local W x y V k hk h v := by
    have e (x : A.obj (op W)) : A'.map (Etale.toPullback k hk).op (Θ.family W x) = Θ.app k hk x :=
      Θ.map_family _ k hk (Etale.toPullback_left_fst k hk) x
    obtain ⟨W', b, w, hw, hb⟩ := H.eq_local W x y V (Etale.toPullback k hk)
      ((e x).trans (h.trans (e y).symm)) v
    refine ⟨W', b, w, hw.trans ?_, hb⟩
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans congr($(Etale.toPullback_left_fst k hk) v)

/-- A map of sections between torsors, equivariant over an inverse image of groups, is an inverse image. -/
theorem isInverseImage_of_isEquivariant {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
    {Φ : SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)}
    (H : Φ.IsInverseImage) (h : Φ.IsGroupMap) {P : Torsor T.smallEtaleTopology G}
    {P' : Torsor T'.smallEtaleTopology G'} {Θ : SectionMap m P.obj P'.obj} (hΘ : Φ.IsEquivariant Θ) :
    Θ.IsInverseImage :=
  isInverseImage_of_family ((H.isInverseImageMap_hom h).torsor (P := P) (P' := P') Θ.family_naturality
    (fun _ g x ↦ hΘ _ _ g x))

/-- Composing an inverse image with an isomorphism of sheaves. -/
theorem isInverseImage_precomp {A A₁ : T.Etaleᵒᵖ ⥤ Type u} {A' : T'.Etaleᵒᵖ ⥤ Type u} {Θ : SectionMap m A A'}
    (H : Θ.IsInverseImage) (φ : A₁ ⟶ A) (hφ : ∀ W, Function.Bijective (φ.app W)) :
    (Θ.precomp φ).IsInverseImage where
  exists_local V x' v := by
    obtain ⟨V', a, W, k, hk, x, hv, hx⟩ := H.exists_local V x' v
    obtain ⟨y, rfl⟩ := (hφ _).2 x
    exact ⟨V', a, W, k, hk, y, hv, hx⟩
  eq_local W x y V k hk h v := by
    obtain ⟨W', b, w, hw, hb⟩ := H.eq_local W (φ.app _ x) (φ.app _ y) V k hk h v
    refine ⟨W', b, w, hw, (hφ _).1 ?_⟩
    have k₁ := NatTrans.naturality_apply φ b.op x
    have k₂ := NatTrans.naturality_apply φ b.op y
    exact k₁.trans (hb.trans k₂.symm)

/-- The restriction of a sheaf to an étale scheme is an inverse image. -/
def restrictSectionMap (A : T.Etaleᵒᵖ ⥤ Type u) (e : T' ⟶ T) [Etale e] :
    SectionMap e A ((Etale.map e).op ⋙ A) :=
  (SectionMap.id A).restrictTarget e e (Category.comp_id e)

theorem isInverseImage_restrictSectionMap (A : T.Etaleᵒᵖ ⥤ Type u) (e : T' ⟶ T) [Etale e] :
    (restrictSectionMap A e).IsInverseImage :=
  SectionMap.isInverseImage_id.restrictTarget e e (Category.comp_id e)

variable (G : T.Etaleᵒᵖ ⥤ GrpCat.{u}) (e : T' ⟶ T) [Etale e]

/-- The restriction of a sheaf of groups to an étale scheme, as a map of sections. -/
abbrev restrictGroupSectionMap :
    SectionMap e (G ⋙ CategoryTheory.forget GrpCat) (restrictGroup G e ⋙ CategoryTheory.forget GrpCat) :=
  restrictSectionMap (G ⋙ CategoryTheory.forget GrpCat) e

theorem isGroupMap_restrictGroupSectionMap : (restrictGroupSectionMap G e).IsGroupMap :=
  SectionMap.isGroupMap_id.restrictTarget e e (Category.comp_id e)

end SectionMaps

/-! ### Sections of direct images -/

/-- A section, over the base change `S'` of `S ⟶ T` along a weakly étale morphism, of the inverse image of
a sheaf on `S`: near each point it comes from étale `T`-schemes. -/
theorem exists_nonempty_of_inverseImage {T T' S S' : Scheme.{u}} {f : S ⟶ T} {p : T' ⟶ T} {h : S' ⟶ S}
    {f' : S' ⟶ T'} (hsq : IsPullback h f' f p) [QuasiCompact f] [QuasiSeparated f] [WeaklyEtale p]
    {B : Sheaf S.smallEtaleTopology (Type u)} {B' : Sheaf S'.smallEtaleTopology (Type u)}
    {Θ : SectionMap h B.obj B'.obj} (H : Θ.IsInverseImage) (b' : B'.obj.obj (op (Etale.top S')))
    (t' : T') : ∃ (N : T.Etale) (n : N.left), N.hom n = p t' ∧
      Nonempty (B.obj.obj (op ((Etale.pullback f).obj N))) := by
  have := isIso_etaleBaseChangeMap_of_weaklyEtale hsq B
  have H₂ := IsInverseImageMap.pushforward (A := B) (A' := B') H.isInverseImageMap hsq.w
  obtain ⟨V, a, W, k, x, ⟨v, hv⟩, -⟩ := H₂.exists_local (Etale.top T')
    (B'.obj.map (Etale.pullbackTopIso f').hom.op b') t'
  refine ⟨W, pullback.fst W.hom p (k.left v), ?_, ⟨x⟩⟩
  have hk : k.left ≫ pullback.snd W.hom p = V.hom := MorphismProperty.Over.w k
  have ha : a.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
  have h₁ : k.left ≫ pullback.fst W.hom p ≫ W.hom = a.left ≫ p := by
    rw [pullback.condition, reassoc_of% hk, ha]
  have h₂ := congr($h₁ v)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hv] at h₂
  exact h₂

/-! ### Local models -/

/-- A strictly henselian local scheme, weakly étale over `X`, with closed point over `y`, and the inverse
image of the sheaf of groups `F` on it. For example: the strict localization at a geometric point. -/
structure GroupLocalModel {X : Scheme.{u}} (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat)) (y : X) where
  /-- The local ring. -/
  ring : CommRingCat.{u}
  [isStrictlyHenselian : IsStrictlyHenselian ring]
  /-- The morphism to `X`. -/
  toX : Spec ring ⟶ X
  [weaklyEtale : WeaklyEtale toX]
  toX_closedPoint : toX (closedPoint ring) = y
  /-- The inverse image of `F`. -/
  group : (Spec ring).Etaleᵒᵖ ⥤ GrpCat.{u}
  isSheaf : Presieve.IsSheaf (Spec ring).smallEtaleTopology (group ⋙ CategoryTheory.forget GrpCat)
  /-- The inverse image of sections. -/
  map : SectionMap toX (F ⋙ CategoryTheory.forget GrpCat) (group ⋙ CategoryTheory.forget GrpCat)
  isInverseImage : map.IsInverseImage
  isGroupMap : map.IsGroupMap

attribute [instance] GroupLocalModel.isStrictlyHenselian GroupLocalModel.weaklyEtale

/-- Every torsor on an open subset of a local model, under the sheaf of groups of the model, is trivial. -/
def H1IsTrivial {T : Scheme.{u}} (V : T.Opens) (G : T.Etaleᵒᵖ ⥤ GrpCat.{u}) : Prop :=
  ∀ R : Torsor V.toScheme.smallEtaleTopology (restrictGroup G V.ι), Nonempty (R.obj.obj (op (Etale.top _)))

namespace GroupLocalModel

variable {X : Scheme.{u}} {U : X.Opens} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat)} {y : X}

/-- The local model of the sheaf of sets. -/
def toLocalModel (M : GroupLocalModel F hF y) : LocalModel (PresheafOfGroups.toSheaf F hF) y where
  ring := M.ring
  toX := M.toX
  toX_closedPoint := M.toX_closedPoint
  sheaf := PresheafOfGroups.toSheaf M.group M.isSheaf
  map := M.map
  isInverseImage := M.isInverseImage

/-- The condition of XIV.1.1 2° (iii), at one point. -/
def HasDepthAlong (M : GroupLocalModel F hF y) (U : X.Opens) (n : ℕ) : Prop :=
  M.toLocalModel.HasDepthAlong U n ∧ (3 ≤ n → H1IsTrivial (M.toX ⁻¹ᵁ U) M.group)

/-- The condition of XIV.1.7 at one point. -/
def HasPointDepth (M : GroupLocalModel F hF y) (n : ℕ) : Prop :=
  M.toLocalModel.HasPointDepth n ∧ (3 ≤ n → H1IsTrivial (puncturedSpec M.ring) M.group)

/-- A local model at a point of an étale scheme over `X`. -/
def lift (M : GroupLocalModel F hF y) {W : Scheme.{u}} (g : W ⟶ X) [Etale g] (k : Spec M.ring ⟶ W)
    (hk : k ≫ g = M.toX) {w : W} (hw : k (closedPoint M.ring) = w) :
    GroupLocalModel (restrictGroup F g) (isSheaf_restrictGroup hF g) w where
  ring := M.ring
  toX := k
  weaklyEtale :=
    have h₁ : WeaklyEtale (k ≫ g) := by rw [hk]; exact M.weaklyEtale
    WeaklyEtale.of_comp k g
  toX_closedPoint := hw
  group := M.group
  isSheaf := M.isSheaf
  map := M.map.restrictSource g k hk
  isInverseImage := M.isInverseImage.restrictSource g k hk
  isGroupMap := M.isGroupMap.restrictSource g k hk

theorem HasPointDepth.lift {M : GroupLocalModel F hF y} {n : ℕ} (h : M.HasPointDepth n) {W : Scheme.{u}}
    (g : W ⟶ X) [Etale g] (k : Spec M.ring ⟶ W) (hk : k ≫ g = M.toX) {w : W}
    (hw : k (closedPoint M.ring) = w) : (M.lift g k hk hw).HasPointDepth n := h

theorem HasDepthAlong.lift {M : GroupLocalModel F hF y} {n : ℕ} (h : M.HasDepthAlong U n) {W : Scheme.{u}}
    (g : W ⟶ X) [Etale g] (k : Spec M.ring ⟶ W) (hk : k ≫ g = M.toX) {w : W}
    (hw : k (closedPoint M.ring) = w) : (M.lift g k hk hw).HasDepthAlong (g ⁻¹ᵁ U) n := by
  have h₁ : M.toX ⁻¹ᵁ U = k ⁻¹ᵁ (g ⁻¹ᵁ U) := by rw [← hk]; rfl
  obtain ⟨h₂, h₃⟩ := h
  refine ⟨?_, fun hn ↦ ?_⟩
  · change HasSectionDepth (k ⁻¹ᵁ (g ⁻¹ᵁ U)) _ n
    rw [← h₁]
    exact h₂
  · change H1IsTrivial (k ⁻¹ᵁ (g ⁻¹ᵁ U)) _
    rw [← h₁]
    exact h₃ hn

theorem exists_lift (M : GroupLocalModel F hF y) {W : X.Etale} {w : W.left} (hw : W.hom w = y) :
    ∃ k : Spec M.ring ⟶ W.left, k ≫ W.hom = M.toX ∧ k (closedPoint M.ring) = w :=
  M.toLocalModel.exists_lift hw

end GroupLocalModel

/-! ### XIV.1.1 2°, (iii) ⇒ (i) -/

section Local

variable {T : Scheme.{u}} {V : T.Opens} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)}

/-- Near a point with a local model on which torsors are trivial, a torsor on `V` is trivial. -/
theorem exists_nonempty_of_h1IsTrivial [QuasiCompact V.ι] {t : T} (M : GroupLocalModel G hG t)
    (hM : H1IsTrivial (M.toX ⁻¹ᵁ V) M.group)
    (R : Torsor V.toScheme.smallEtaleTopology (restrictGroup G V.ι)) :
    ∃ (N : T.Etale) (n : N.left), N.hom n = t ∧ Nonempty (R.obj.obj (op ((Etale.pullback V.ι).obj N))) := by
  let V' := M.toX ⁻¹ᵁ V
  let Φ : SectionMap (M.toX ∣_ V) (restrictGroup G V.ι ⋙ CategoryTheory.forget GrpCat)
      (restrictGroup M.group V'.ι ⋙ CategoryTheory.forget GrpCat) :=
    M.map.restrict V.ι V'.ι (M.toX ∣_ V) (morphismRestrict_ι M.toX V)
  have hΦ : Φ.IsInverseImage := M.isInverseImage.restrict V.ι V'.ι _ (morphismRestrict_ι M.toX V)
  have hΦg : Φ.IsGroupMap := M.isGroupMap.restrict V.ι V'.ι _ (morphismRestrict_ι M.toX V)
  obtain ⟨R', Θ, hΘ⟩ := SectionMap.exists_torsor (isSheaf_restrictGroup hG V.ι)
    (isSheaf_restrictGroup M.isSheaf V'.ι) hΦ hΦg R
  obtain ⟨b'⟩ := hM R'
  have hsq : IsPullback (M.toX ∣_ V) V'.ι V.ι M.toX := isPullback_morphismRestrict M.toX V
  obtain ⟨N, n, hn, hN⟩ := exists_nonempty_of_inverseImage hsq (B := R.toSheaf) (B' := R'.toSheaf) (Θ := Θ)
    (isInverseImage_of_isEquivariant hΦ hΦg hΘ) b' (closedPoint M.ring)
  exact ⟨N, n, hn.trans M.toX_closedPoint, hN⟩

/-- The image of an étale scheme. -/
def etaleImage {T : Scheme.{u}} (N : T.Etale) : Set T := Set.range (N.hom : N.left ⟶ T)

/-- A torsor on `V` has sections near each point of `V`. -/
theorem exists_nonempty_of_mem (R : Torsor V.toScheme.smallEtaleTopology (restrictGroup G V.ι)) {t : T}
    (ht : t ∈ V) : ∃ (N : T.Etale) (n : N.left), N.hom n = t ∧
      Nonempty (R.obj.obj (op ((Etale.pullback V.ι).obj N))) := by
  obtain ⟨M, a, v, ⟨x⟩, hv⟩ := (mem_smallEtaleTopology_iff _ _).1
    (R.nonemptySieve_mem (Etale.top V.toScheme)) ⟨t, ht⟩
  let b : (Etale.pullback V.ι).obj ((Etale.map V.ι).obj M) ⟶ M :=
    MorphismProperty.Over.homMk (pullback.fst (M.hom ≫ V.ι) V.ι) (by
      rw [← cancel_mono V.ι, Category.assoc, pullback.condition]
      rfl)
  refine ⟨(Etale.map V.ι).obj M, v, ?_, ⟨R.obj.map b.op x⟩⟩
  have h₁ : a.left = M.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
  have h₂ : M.hom v = ⟨t, ht⟩ := congr($h₁.symm v).trans hv
  exact (Scheme.Hom.comp_apply M.hom V.ι v).trans (congrArg V.ι h₂)

/-- A torsor on `V` with sections near each point of `T` is trivial locally on `T`. -/
theorem isLocallyTrivialAlong_of_exists (R : Torsor V.toScheme.smallEtaleTopology (restrictGroup G V.ι))
    (h : ∀ t : T, ∃ (N : T.Etale) (n : N.left), N.hom n = t ∧
      Nonempty (R.obj.obj (op ((Etale.pullback V.ι).obj N)))) :
    R.IsLocallyTrivialAlong T.smallEtaleTopology (Etale.pullback V.ι) := by
  intro W
  refine (mem_smallEtaleTopology_iff _ _).2 fun w ↦ ?_
  obtain ⟨N, n, hn, ⟨x⟩⟩ := h (W.hom w)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := N.hom) w n hn.symm
  exact ⟨Etale.fibreProd W N, Etale.fibreFst W N, z,
    ⟨R.obj.map ((Etale.pullback V.ι).map (Etale.fibreSnd W N)).op x⟩, hz⟩

/-- A point of a local model other than the closed point does not go to the closed point of `T`, nor to
other points of a closed set of which this point is a maximal point. -/
theorem GroupLocalModel.notMem_of_ne {t : T} (M : GroupLocalModel G hG t) {C : Set T}
    (hC : ∀ t' ∈ C, t' ⤳ t → t' = t) {z : Spec M.ring} (hz : z ≠ closedPoint M.ring) : M.toX z ∉ C :=
  fun h ↦ hz (WeaklyEtale.eq_of_specializes M.toX (IsLocalRing.specializes_closedPoint z)
    ((hC _ h (by
      have h₁ := (IsLocalRing.specializes_closedPoint z).map M.toX.continuous
      rwa [M.toX_closedPoint] at h₁)).trans M.toX_closedPoint.symm))

/-- The group `G|E`, for `V ⊆ E ⊆ T`, is the direct image of `G|V`, if the depth is `≥ 2`. -/
def isoPushforwardRestrictOfLE (h : HasEtaleDepth V (PresheafOfGroups.toSheaf G hG) 2) {E : T.Opens}
    (hVE : V ≤ E) : restrictGroup G E.ι ≅ pushforwardGroup (T.homOfLE hVE) (restrictGroup G V.ι) :=
  let m (N : E.toScheme.Etale) : (Etale.map V.ι).obj ((Etale.pullback (T.homOfLE hVE)).obj N) ⟶
      (Etale.map E.ι).obj N := MorphismProperty.Over.homMk (pullback.fst N.hom (T.homOfLE hVE)) (by
    change pullback.fst N.hom (T.homOfLE hVE) ≫ N.hom ≫ E.ι = pullback.snd N.hom (T.homOfLE hVE) ≫ V.ι
    rw [pullback.condition_assoc, Scheme.homOfLE_ι])
  isoPushforwardGroup (T.homOfLE hVE) (fun N ↦ G.map (m N).op)
    (fun N N' b ↦ by
      change G.map ((Etale.map E.ι).map b).op ≫ G.map (m N').op =
        G.map (m N).op ≫ G.map ((Etale.map V.ι).map ((Etale.pullback (T.homOfLE hVE)).map b)).op
      rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp]
      refine congrArg (fun r : (Etale.map V.ι).obj ((Etale.pullback (T.homOfLE hVE)).obj N') ⟶
        (Etale.map E.ι).obj N ↦ G.map r.op) (MorphismProperty.Over.Hom.ext ?_)
      exact (Etale.pullback_map_left_fst (T.homOfLE hVE) b).symm)
    fun N ↦ by
      refine (h (m N) ⟨?_, ?_⟩).2 le_rfl
      · change IsOpenImmersion (pullback.fst N.hom (T.homOfLE hVE))
        infer_instance
      · change Set.range (pullback.fst N.hom (T.homOfLE hVE)) = (N.hom ≫ E.ι) ⁻¹' (V : Set T)
        rw [IsOpenImmersion.range_pullbackFst, Scheme.opensRange_homOfLE]
        rfl

/-- **XIV.1.8, the local to global part for `n = 3`**: if `G` has depth `≥ 2` along the complement of `V`,
and torsors are trivial on the punctured local models at the points of this complement, then torsors on
`V` are trivial locally on `T`. -/
theorem isLocallyTrivialAlong_of_hasPointDepth [QuasiCompact V.ι]
    (h : HasEtaleDepth V (PresheafOfGroups.toSheaf G hG) 2)
    (hM : ∀ t, t ∉ V → ∃ M : GroupLocalModel G hG t, H1IsTrivial (puncturedSpec M.ring) M.group)
    (R : Torsor V.toScheme.smallEtaleTopology (restrictGroup G V.ι)) :
    R.IsLocallyTrivialAlong T.smallEtaleTopology (Etale.pullback V.ι) := by
  refine isLocallyTrivialAlong_of_exists R ?_
  let E : T.Opens := ⟨{t | ∃ (N : T.Etale) (n : N.left), N.hom n = t ∧
      Nonempty (R.obj.obj (op ((Etale.pullback V.ι).obj N)))}, by
    have h₁ : {t | ∃ (N : T.Etale) (n : N.left), N.hom n = t ∧
        Nonempty (R.obj.obj (op ((Etale.pullback V.ι).obj N)))} =
        ⋃ (N : T.Etale) (_ : Nonempty (R.obj.obj (op ((Etale.pullback V.ι).obj N)))),
          etaleImage N := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨N, n, hn, hN⟩
        exact ⟨N, hN, n, hn⟩
      · rintro ⟨N, hN, n, hn⟩
        exact ⟨N, n, hn, hN⟩
    rw [h₁]
    refine isOpen_iUnion fun N ↦ isOpen_iUnion fun _ ↦ ?_
    have hN : Etale (N.hom : N.left ⟶ T) := N.prop
    exact (N.hom : N.left ⟶ T).isOpenMap.isOpen_range⟩
  have hVE : V ≤ E := fun t ht ↦ exists_nonempty_of_mem R ht
  by_contra hne
  push Not at hne
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨t, ht, hmax⟩ := exists_maximal_point E.isOpen.isClosed_compl ⟨t₀, fun ⟨N, n, hn, hN⟩ ↦
    (ht₀ N n hn).false hN.some⟩
  obtain ⟨M, hM⟩ := hM t fun hV ↦ ht (hVE hV)
  refine ht ?_
  -- the torsor extends to `E`
  let v : V.toScheme ⟶ E.toScheme := T.homOfLE hVE
  have hv : v ≫ E.ι = V.ι := T.homOfLE_ι hVE
  have hR : R.IsLocallyTrivialAlong E.toScheme.smallEtaleTopology (Etale.pullback v) := by
    intro N
    refine (mem_smallEtaleTopology_iff _ _).2 fun n ↦ ?_
    obtain ⟨N₁, n₁, hn₁, ⟨x⟩⟩ : E.ι (N.hom n) ∈ E := (N.hom n).2
    have hN : Etale (N.hom : N.left ⟶ E.toScheme) := N.prop
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := N.hom ≫ E.ι) (g := N₁.hom) n n₁
      ((Scheme.Hom.comp_apply _ _ _).trans hn₁.symm)
    have hN₁ : Etale (N₁.hom : N₁.left ⟶ T) := N₁.prop
    let N₂ : E.toScheme.Etale := Etale.mk (pullback.fst (N.hom ≫ E.ι) N₁.hom ≫ N.hom)
    let b : N₂ ⟶ N := MorphismProperty.Over.homMk (pullback.fst (N.hom ≫ E.ι) N₁.hom) rfl
    have hc : pullback.snd (N.hom ≫ E.ι) N₁.hom ≫ N₁.hom = N₂.hom ≫ E.ι :=
      pullback.condition.symm.trans (Category.assoc _ _ _).symm
    let c : (Etale.pullback v).obj N₂ ⟶ (Etale.pullback V.ι).obj N₁ :=
      MorphismProperty.Over.homMk (pullback.lift (pullback.fst N₂.hom v ≫ pullback.snd _ _)
        (pullback.snd N₂.hom v) (by
          rw [Category.assoc, hc, pullback.condition_assoc, hv])) (pullback.lift_snd _ _ _)
    exact ⟨N₂, b, z, ⟨R.obj.map c.op x⟩, hz⟩
  let Q := R.pushforward (Etale.pullback v) (isoPushforwardRestrictOfLE h hVE) hR
  -- the inverse image on the punctured local scheme has a section
  let D := puncturedSpec M.ring
  have hDr : Set.range (D.ι ≫ M.toX) ⊆ Set.range E.ι := by
    rw [Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact not_not.1 (M.notMem_of_ne hmax z.2)
  let d : D.toScheme ⟶ E.toScheme := IsOpenImmersion.lift E.ι (D.ι ≫ M.toX) hDr
  have hd : d ≫ E.ι = D.ι ≫ M.toX := IsOpenImmersion.lift_fac _ _ _
  let Φ : SectionMap d (restrictGroup G E.ι ⋙ CategoryTheory.forget GrpCat)
      (restrictGroup M.group D.ι ⋙ CategoryTheory.forget GrpCat) := M.map.restrict E.ι D.ι d hd
  have hΦ : Φ.IsInverseImage := M.isInverseImage.restrict E.ι D.ι d hd
  have hΦg : Φ.IsGroupMap := M.isGroupMap.restrict E.ι D.ι d hd
  obtain ⟨Q', Θ, hΘ⟩ := SectionMap.exists_torsor (isSheaf_restrictGroup hG E.ι)
    (isSheaf_restrictGroup M.isSheaf D.ι) hΦ hΦg Q
  have hΘi : Θ.IsInverseImage := isInverseImage_of_isEquivariant hΦ hΦg hΘ
  obtain ⟨q'⟩ := hM Q'
  -- restrict it to the inverse image of `V`
  let V' := M.toX ⁻¹ᵁ V
  have hV'D : V' ≤ D := le_puncturedSpec fun hc ↦ ht (hVE (M.toX_closedPoint ▸ hc))
  let δ : V'.toScheme ⟶ D.toScheme := (Spec M.ring).homOfLE hV'D
  have hδ : δ ≫ D.ι = V'.ι := (Spec M.ring).homOfLE_ι hV'D
  have hsq₁ : (M.toX ∣_ V) ≫ v = δ ≫ d := by
    rw [← cancel_mono E.ι, Category.assoc, hv, Category.assoc, hd, reassoc_of% hδ, morphismRestrict_ι]
  let Θ₁ : SectionMap (M.toX ∣_ V) ((Etale.map v).op ⋙ Q.obj) ((Etale.map δ).op ⋙ Q'.obj) :=
    Θ.restrict v δ (M.toX ∣_ V) hsq₁
  have hΘ₁ : Θ₁.IsInverseImage := hΘi.restrict v δ (M.toX ∣_ V) hsq₁
  let ε : (Etale.map v).op ⋙ (Etale.pullback v).op ⋙ R.obj ⟶ R.obj :=
    { app M := R.obj.map ((Etale.mapPullbackAdj v).unit.app M.unop).op
      naturality M M' b := by
        change R.obj.map ((Etale.pullback v).map ((Etale.map v).map b.unop)).op ≫ _ = _
        rw [← R.obj.map_comp, ← R.obj.map_comp, ← op_comp]
        exact congrArg (fun r : M'.unop ⟶ _ ↦ R.obj.map r.op)
          ((Etale.mapPullbackAdj v).unit.naturality b.unop).symm }
  -- a section over an étale scheme over `V`, seen through `ε`
  have hε : ∀ M : V.toScheme.Etale, Function.Bijective (ε.app (op M)) := by
    intro M
    have hi : IsIso ((Etale.mapPullbackAdj v).unit.app M) := by
      let b : (Etale.pullback v).obj ((Etale.map v).obj M) ⟶ M :=
        MorphismProperty.Over.homMk (pullback.fst (M.hom ≫ v) v) (by
          rw [← cancel_mono v, Category.assoc, pullback.condition]
          rfl)
      have h₁ : ((Etale.mapPullbackAdj v).unit.app M).left ≫ pullback.fst (M.hom ≫ v) v = 𝟙 _ :=
        Etale.mapPullbackAdj_unit_app_left_fst v M
      have h₂ : ((Etale.mapPullbackAdj v).unit.app M).left ≫ pullback.snd (M.hom ≫ v) v = M.hom :=
        Etale.mapPullbackAdj_unit_app_left_snd v M
      refine ⟨b, MorphismProperty.Over.Hom.ext h₁, MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)⟩
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
        rw [← cancel_mono v, Category.assoc]
        refine pullback.condition.trans ?_
        exact congrArg (· ≫ v) (Category.id_comp _).symm
    exact (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (R.obj.map _)))
  have hεi : IsIso ε := by
    have : ∀ M, IsIso (ε.app M) := fun M ↦ (isIso_iff_bijective _).2 (hε M.unop)
    exact NatIso.isIso_of_isIso_app ε
  have hΘ₂ := isInverseImage_precomp hΘ₁ (inv ε) fun W ↦
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso ((inv ε).app W)))
  obtain ⟨N, n, hn, hN⟩ := exists_nonempty_of_inverseImage (isPullback_morphismRestrict M.toX V)
    (B := R.toSheaf) (B' := (etaleRestrict δ).obj Q'.toSheaf) hΘ₂
    (Q'.obj.map ((Etale.isTerminalTop D.toScheme).from ((Etale.map δ).obj (Etale.top V'.toScheme))).op q')
    (closedPoint M.ring)
  exact ⟨N, n, hn.trans M.toX_closedPoint, hN⟩

/-- Local triviality for torsors on any scheme `S` with an open immersion onto `V`, under any inverse image
of `G`. -/
theorem exists_nonempty_of_isLocallyTrivialAlong (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (hloc : ∀ R₀ : Torsor V.toScheme.smallEtaleTopology (restrictGroup G V.ι),
      R₀.IsLocallyTrivialAlong T.smallEtaleTopology (Etale.pullback V.ι))
    {S : Scheme.{u}} (s : S ⟶ T) [IsOpenImmersion s] (hs : Set.range s = V) {K : S.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hK : Presieve.IsSheaf S.smallEtaleTopology (K ⋙ CategoryTheory.forget GrpCat))
    {Φ : SectionMap s (G ⋙ CategoryTheory.forget GrpCat) (K ⋙ CategoryTheory.forget GrpCat)}
    (H : Φ.IsInverseImage) (h : Φ.IsGroupMap) (R : Torsor S.smallEtaleTopology K) (t : T) :
    ∃ (N : T.Etale) (n : N.left), N.hom n = t ∧ Nonempty (R.obj.obj (op ((Etale.pullback s).obj N))) := by
  let e : V.toScheme ≅ S := IsOpenImmersion.isoOfRangeEq V.ι s (by rw [hs, Opens.range_ι])
  have he : e.hom ≫ s = V.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he' : e.inv ≫ V.ι = s := by rw [← he, Iso.inv_hom_id_assoc]
  obtain ⟨ι, hι, -⟩ := SectionMap.exists_groupIso hG (isSheaf_restrictGroup hG V.ι)
    (isSheaf_restrictGroup hK e.hom) (isInverseImage_restrictSectionMap _ V.ι)
    (isGroupMap_restrictGroupSectionMap G V.ι) (H.restrictTarget e.hom V.ι he)
    (h.restrictTarget e.hom V.ι he)
  let R₀ := (etaleRestrictTorsor e.hom R).ofGroupHom ι
  obtain ⟨N, a, n, ⟨x⟩, hn⟩ := (mem_smallEtaleTopology_iff _ _).1 (hloc R₀ (Etale.top T)) t
  let b : (Etale.pullback s).obj N ⟶ (Etale.map e.hom).obj ((Etale.pullback V.ι).obj N) :=
    MorphismProperty.Over.homMk (pullback.lift (pullback.fst N.hom s) (pullback.snd N.hom s ≫ e.inv) (by
      rw [Category.assoc, he', pullback.condition])) (by
      change pullback.lift _ _ _ ≫ pullback.snd N.hom V.ι ≫ e.hom = pullback.snd N.hom s
      rw [pullback.lift_snd_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  have ha : a.left = N.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
  have x' : R.obj.obj (op ((Etale.map e.hom).obj ((Etale.pullback V.ι).obj N))) := x
  exact ⟨N, n, (congr($ha.symm n)).trans hn, ⟨R.obj.map b.op x'⟩⟩

end Local

/-! ### XIV.1.1 2°, (i) ⇒ (iii) -/

section Global

variable {X : Scheme.{u}} (U : X.Opens) (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)

/-- **XIV.1.1 2°, (i) ⇒ (iii)** for `n = 3`: if `F` has étale depth `≥ 3` along the complement of the
retrocompact open set `U`, every torsor on the part over `U` of a strict localization, under the inverse
image of `F`, is trivial. -/
theorem HasEtaleDepthGroup.h1IsTrivial [QuasiCompact U.ι] {hF} (h : HasEtaleDepthGroup U F hF 3)
    {K : (Spec ξ.strictLocalization).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hK : Presieve.IsSheaf (Spec ξ.strictLocalization).smallEtaleTopology (K ⋙ CategoryTheory.forget GrpCat))
    {Φ : SectionMap ξ.fromSpecStrictLocalization (F ⋙ CategoryTheory.forget GrpCat)
      (K ⋙ CategoryTheory.forget GrpCat)} (H : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap) :
    H1IsTrivial (ξ.fromSpecStrictLocalization ⁻¹ᵁ U) K := by
  intro R
  let p := ξ.fromSpecStrictLocalization
  let U' := p ⁻¹ᵁ U
  have hsq : IsPullback (p ∣_ U) U'.ι U.ι p := isPullback_morphismRestrict p U
  -- the part over `U` as a limit
  let e : U'.toScheme ≅ pullback p U.ι := hsq.flip.isoPullback
  have he₁ : e.hom ≫ pullback.fst p U.ι = U'.ι := hsq.flip.isoPullback_hom_fst
  have he₂ : e.hom ≫ pullback.snd p U.ι = p ∣_ U := hsq.flip.isoPullback_hom_snd
  let c₀ := ξ.affineEtaleNbhdPullbackCone U.ι
  let c := c₀.extend e.hom
  have hc : IsLimit c := IsLimit.extendIso (s := c₀) (show U'.toScheme ⟶ c₀.pt from e.hom)
    (ξ.isLimitAffineEtaleNbhdPullbackCone U.ι)
  let t := Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd U.ι ξ
  have hp : ∀ k, c.π.app k ≫ t.app k = p ∣_ U := fun k ↦ by
    change (e.hom ≫ c₀.π.app k) ≫ t.app k = _
    rw [Category.assoc, Scheme.Hom.affineEtaleNbhdPullbackCone_π_app_snd, he₂]
  let Φ₁ : SectionMap (p ∣_ U) (restrictGroup F U.ι ⋙ CategoryTheory.forget GrpCat)
      (restrictGroup K U'.ι ⋙ CategoryTheory.forget GrpCat) := Φ.restrict U.ι U'.ι _ hsq.w
  have hΦ₁ : Φ₁.IsInverseImage := H.restrict U.ι U'.ι _ hsq.w
  have hΦ₁g : Φ₁.IsGroupMap := hΦ.restrict U.ι U'.ι _ hsq.w
  have hw : ∀ k, WeaklyEtale (c.π.app k) := fun k ↦ by
    have := SGA.SGA1.ExposeXIII.weaklyEtale_affineEtaleNbhdPullbackCone U.ι ξ k
    exact inferInstanceAs (WeaklyEtale (e.hom ≫ c₀.π.app k))
  obtain ⟨l, P, ⟨Θ⟩⟩ := SGA.SGA1.ExposeXIII.exists_torsor_of_isLimit (c := c) hc t hp
    (isSheaf_restrictGroup hF U.ι) (isSheaf_restrictGroup hK U'.ι) (hΦ₁.isInverseImageMap_hom hΦ₁g) R
  -- `P` is trivial near the point
  let W := l.nbhd
  have hW : Etale W.hom := W.prop
  let s : pullback W.hom U.ι ⟶ W.left := pullback.fst W.hom U.ι
  let r : pullback W.hom U.ι ⟶ U.toScheme := pullback.snd W.hom U.ι
  have hs : Set.range s = (W.hom ⁻¹ᵁ U : W.left.Opens) := by
    rw [IsOpenImmersion.range_pullbackFst, Scheme.Opens.opensRange_ι]
  let Ψ : SectionMap s (restrictGroup F W.hom ⋙ CategoryTheory.forget GrpCat)
      (restrictGroup (restrictGroup F U.ι) r ⋙ CategoryTheory.forget GrpCat) :=
    (restrictGroupSectionMap F U.ι).restrict W.hom r s pullback.condition
  have hΨ : Ψ.IsInverseImage :=
    (isInverseImage_restrictSectionMap _ U.ι).restrict W.hom r s pullback.condition
  have hΨg : Ψ.IsGroupMap := (isGroupMap_restrictGroupSectionMap F U.ι).restrict W.hom r s pullback.condition
  let w₀ : W.left := ξ.etaleNbhdHom W l.point (closedPoint _)
  obtain ⟨N, n, hn, ⟨x⟩⟩ := exists_nonempty_of_isLocallyTrivialAlong (T := W.left) (V := W.hom ⁻¹ᵁ U)
    (isSheaf_restrictGroup hF W.hom)
    (((hasEtaleDepthGroup_iff_locallyTrivial U F hF 3).1 h).2 le_rfl W) s hs
    (isSheaf_restrictGroup (isSheaf_restrictGroup hF U.ι) r) hΨ hΨg P w₀
  -- the strict localization goes to `N`
  have hN : Etale (N.hom : N.left ⟶ W.left) := N.prop
  obtain ⟨k, hk, -⟩ := exists_lift_of_closedPoint (ξ.etaleNbhdHom W l.point) (N.hom : N.left ⟶ W.left) n hn
  have hcl : c.π.app l ≫ s = U'.ι ≫ ξ.etaleNbhdHom W l.point := by
    have h₁ := (ξ.isPullback_affineEtaleNbhdPullbackCone U.ι l).w
    change (e.hom ≫ c₀.π.app l) ≫ s = _
    rw [Category.assoc, ← he₁, Category.assoc]
    exact congrArg (e.hom ≫ ·) h₁
  have hN₁ : Etale (((Etale.pullback s).obj N).hom) := ((Etale.pullback s).obj N).prop
  let q₁ : U'.toScheme ⟶ ((Etale.pullback s).obj N).left :=
    pullback.lift (U'.ι ≫ k) (c.π.app l) (by rw [Category.assoc, hk, hcl])
  have hq₁ : q₁ ≫ ((Etale.pullback s).obj N).hom = c.π.app l := pullback.lift_snd _ _ _
  let q : Etale.top U'.toScheme ⟶ (Etale.pullback (c.π.app l)).obj ((Etale.pullback s).obj N) :=
    MorphismProperty.Over.homMk (pullback.lift q₁ (𝟙 _) (by rw [hq₁]; exact (Category.id_comp _).symm))
      (pullback.lift_snd _ _ _)
  exact ⟨R.obj.map q.op (Θ.app _ x)⟩

/-- The strict localization at a geometric point, with the inverse image of `F`. -/
def GroupLocalModel.ofGeometricPoint : GroupLocalModel F hF ξ.imagePoint where
  ring := ξ.strictLocalization
  toX := ξ.fromSpecStrictLocalization
  toX_closedPoint := ξ.fromSpecStrictLocalization_closedPoint
  group := etalePullbackGroup ξ.fromSpecStrictLocalization hF
  isSheaf := isSheaf_etalePullbackGroup _ hF
  map := SectionMap.unitGroup _ hF
  isInverseImage := SectionMap.isInverseImage_unitGroup hF
  isGroupMap := SectionMap.isGroupMap_unitGroup hF

theorem GroupLocalModel.exists_ofGeometricPoint {Q : ∀ y, GroupLocalModel F hF y → Prop} {y : X}
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X), ξ.imagePoint = y →
      Q ξ.imagePoint (.ofGeometricPoint F hF ξ)) : ∃ M : GroupLocalModel F hF y, Q y M := by
  have hy := imagePoint_fromSpecAlgClosure y
  have h₁ := h _ (X.fromSpecAlgClosure y) hy
  obtain ⟨y', hy', M, hM⟩ : ∃ y', y' = y ∧ ∃ M : GroupLocalModel F hF y', Q y' M := ⟨_, hy, _, h₁⟩
  subst hy'
  exact ⟨M, hM⟩

/-- **XIV.1.1 2°, (iii) ⇒ (i)**, with local models instead of strict localizations. -/
theorem hasEtaleDepthGroup_of_localModel [QuasiCompact U.ι] {n : ℕ}
    (h : ∀ y, y ∉ U → ∃ M : GroupLocalModel F hF y, M.HasDepthAlong U n) :
    HasEtaleDepthGroup U F hF n := by
  refine (hasEtaleDepthGroup_iff_locallyTrivial U F hF n).2
    ⟨hasEtaleDepth_of_localModel fun y hy ↦ ?_, fun hn W R ↦ ?_⟩
  · obtain ⟨M, hM⟩ := h y hy
    exact ⟨M.toLocalModel, hM.1⟩
  · have hqc : QuasiCompact (W.hom ⁻¹ᵁ U).ι :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict W.hom U) inferInstance
    refine isLocallyTrivialAlong_of_exists R fun w ↦ ?_
    by_cases hw : w ∈ W.hom ⁻¹ᵁ U
    · exact exists_nonempty_of_mem R hw
    · obtain ⟨M, hM⟩ := h (W.hom w) hw
      obtain ⟨k, hk, hkw⟩ := M.exists_lift rfl
      exact exists_nonempty_of_h1IsTrivial (hG := isSheaf_restrictGroup hF W.hom)
        (M.lift W.hom k hk hkw) ((hM.lift W.hom k hk hkw).2 hn) R

/-- **XIV.1.1 2°, (i) ⇔ (iii)**, for `U` retrocompact: `F` has étale `Y`-depth `≥ n` (`Y` the complement of
`U`, `n ≤ 3`) if and only if, for every geometric point of `Y`, with strict localization `X̄`, inverse
image `F̄` of `F` and `Ū` of `U` on `X̄`, the map `H⁰(X̄, F̄) → H⁰(Ū, F̄)` is injective if `n ≥ 1` and
bijective if `n ≥ 2`, and `H¹(Ū, F̄)` is trivial if `n ≥ 3`. Geometric points have values in separably
closed fields. -/
theorem hasEtaleDepthGroup_iff_strictLocalization [QuasiCompact U.ι] (n : ℕ) :
    HasEtaleDepthGroup U F hF n ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X),
      ξ.imagePoint ∉ U → HasSectionDepth (ξ.fromSpecStrictLocalization ⁻¹ᵁ U)
          (PresheafOfGroups.toSheaf (etalePullbackGroup ξ.fromSpecStrictLocalization hF)
            (isSheaf_etalePullbackGroup _ hF)) n ∧
        (3 ≤ n → H1IsTrivial (ξ.fromSpecStrictLocalization ⁻¹ᵁ U)
          (etalePullbackGroup ξ.fromSpecStrictLocalization hF)) := by
  constructor
  · intro h Ω _ _ ξ _
    refine ⟨?_, fun hn ↦ ?_⟩
    · exact (h.1.of_weaklyEtale U (SectionMap.isInverseImage_unitGroup hF)).hasSectionDepth
    · exact (h.mono hn).h1IsTrivial U F ξ (isSheaf_etalePullbackGroup _ hF)
        (SectionMap.isInverseImage_unitGroup hF) (SectionMap.isGroupMap_unitGroup hF)
  · intro h
    refine hasEtaleDepthGroup_of_localModel U F hF fun y hy ↦ ?_
    exact GroupLocalModel.exists_ofGeometricPoint F hF (Q := fun _ M ↦ M.HasDepthAlong U n)
      fun Ω _ _ ξ hξ ↦ h Ω ξ (hξ ▸ hy)

/-! ### XIV.1.7 and XIV.1.8 -/

/-- **XIV.1.8, the local to global part**, with local models instead of strict localizations. -/
theorem hasEtaleDepthGroup_of_hasPointDepth [QuasiCompact U.ι] {n : ℕ}
    (h : ∀ y, y ∉ U → ∃ M : GroupLocalModel F hF y, M.HasPointDepth n) :
    HasEtaleDepthGroup U F hF n := by
  have h₀ : HasEtaleDepth U (PresheafOfGroups.toSheaf F hF) n :=
    hasEtaleDepth_of_hasPointDepth fun y hy ↦ by
      obtain ⟨M, hM⟩ := h y hy
      exact ⟨M.toLocalModel, hM.1⟩
  refine (hasEtaleDepthGroup_iff_locallyTrivial U F hF n).2 ⟨h₀, fun hn W R ↦ ?_⟩
  have hqc : QuasiCompact (W.hom ⁻¹ᵁ U).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict W.hom U) inferInstance
  refine isLocallyTrivialAlong_of_hasPointDepth (hG := isSheaf_restrictGroup hF W.hom)
    ((h₀.mono U _ (by lia)).etaleRestrict W.hom) (fun w hw ↦ ?_) R
  obtain ⟨M, hM⟩ := h (W.hom w) hw
  obtain ⟨k, hk, hkw⟩ := M.exists_lift rfl
  exact ⟨M.lift W.hom k hk hkw, hM.2 hn⟩

/-- **XIV.1.7**, sheaves of groups: `F` has étale depth `≥ n` at the point `x` if, for every geometric point
`x̄` over `x`, the inverse image of `F` on the strict localization `X̄` at `x̄` has étale depth `≥ n` along
the closed point. (SGA takes one geometric point over `x`.) -/
def HasEtaleDepthGroupAt (x : X) (n : ℕ) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X), ξ.imagePoint = x →
    HasEtaleDepthGroup (puncturedSpec ξ.strictLocalization)
      (etalePullbackGroup ξ.fromSpecStrictLocalization hF) (isSheaf_etalePullbackGroup _ hF) n

variable {F hF} in
/-- If torsors on the part of a strictly henselian local scheme over `V` are trivial, and the depth along
the complement of `V` is `≥ 2`, torsors on the larger punctured local scheme are trivial. -/
theorem h1IsTrivial_of_le {A : CommRingCat.{u}} [IsLocalRing A] {K : (Spec A).Etaleᵒᵖ ⥤ GrpCat.{u}}
    {hK : Presieve.IsSheaf (Spec A).smallEtaleTopology (K ⋙ CategoryTheory.forget GrpCat)}
    {V D : (Spec A).Opens} (hVD : V ≤ D) (hV : HasEtaleDepth V (PresheafOfGroups.toSheaf K hK) 2)
    (h : H1IsTrivial V K) : H1IsTrivial D K := by
  intro R
  let δ : V.toScheme ⟶ D.toScheme := (Spec A).homOfLE hVD
  have hδ : δ ≫ D.ι = V.ι := (Spec A).homOfLE_ι hVD
  have hr : Set.range δ = D.ι ⁻¹ᵁ V := by
    rw [← Scheme.opensRange_homOfLE hVD]
    rfl
  -- the restriction to `V` is trivial
  have hloc : ∀ R₀ : Torsor V.toScheme.smallEtaleTopology (restrictGroup K V.ι),
      Nonempty (R₀.obj.obj (op (Etale.top _))) := h
  obtain ⟨ι, hι, -⟩ := SectionMap.exists_groupIso hK (isSheaf_restrictGroup hK V.ι)
    (isSheaf_restrictGroup (isSheaf_restrictGroup hK D.ι) δ) (isInverseImage_restrictSectionMap _ V.ι)
    (isGroupMap_restrictGroupSectionMap K V.ι)
    ((isInverseImage_restrictSectionMap (K ⋙ CategoryTheory.forget GrpCat) D.ι).restrictTarget δ V.ι hδ)
    ((isGroupMap_restrictGroupSectionMap K D.ι).restrictTarget δ V.ι hδ)
  obtain ⟨x⟩ := hloc ((etaleRestrictTorsor δ R).ofGroupHom ι)
  have x' : R.obj.obj (op ((Etale.map δ).obj (Etale.top V.toScheme))) := x
  -- and extends
  have hR : HasEtaleDepth (D.ι ⁻¹ᵁ V) R.toSheaf 2 :=
    hasEtaleDepth_torsor (hG := isSheaf_restrictGroup hK D.ι) (hV.etaleRestrict D.ι) R
  let i : (Etale.map δ).obj (Etale.top V.toScheme) ⟶ Etale.top D.toScheme :=
    (Etale.isTerminalTop D.toScheme).from _
  have hil : i.left = δ := (Category.comp_id _).symm.trans
    ((MorphismProperty.Over.w i).trans (Category.id_comp δ))
  obtain ⟨z, -⟩ := ((hR i ⟨by rw [hil]; infer_instance, by rw [hil]; exact hr⟩).2 le_rfl).2 x'
  exact ⟨z⟩

/-- **XIV.1.8.1**, sheaves of groups: étale depth along the complement of a retrocompact open set gives
étale depth at its points. For `n = 3` and a strict localization `X̄` with closed point `x̄`, the conclusion
is stated as: `H⁰(X̄, F̄) → H⁰(X̄ - x̄, F̄)` is bijective and `H¹(X̄ - x̄, F̄)` is trivial. -/
theorem HasEtaleDepthGroup.hasPointDepth [QuasiCompact U.ι] {hF} {n : ℕ} (h : HasEtaleDepthGroup U F hF n)
    (hξ : ξ.imagePoint ∉ U) : (GroupLocalModel.ofGeometricPoint F hF ξ).HasPointDepth n := by
  have hle : ξ.fromSpecStrictLocalization ⁻¹ᵁ U ≤ puncturedSpec ξ.strictLocalization :=
    (LocalModel.ofGeometricPoint (PresheafOfGroups.toSheaf F hF) ξ).preimage_le_puncturedSpec hξ
  have h₁ : HasEtaleDepth (ξ.fromSpecStrictLocalization ⁻¹ᵁ U) (PresheafOfGroups.toSheaf
      (etalePullbackGroup ξ.fromSpecStrictLocalization hF) (isSheaf_etalePullbackGroup _ hF)) n :=
    h.1.of_weaklyEtale U (SectionMap.isInverseImage_unitGroup hF)
  refine ⟨(h₁.of_le hle).hasSectionDepth, fun hn ↦ ?_⟩
  exact h1IsTrivial_of_le (hK := isSheaf_etalePullbackGroup _ hF) hle (h₁.mono _ _ (by lia))
    ((h.mono hn).h1IsTrivial U F ξ (isSheaf_etalePullbackGroup _ hF)
      (SectionMap.isInverseImage_unitGroup hF) (SectionMap.isGroupMap_unitGroup hF))

/-- On a strictly henselian local scheme, étale depth along the closed point can be read on
`H⁰(X̄, K) → H⁰(X̄ - x̄, K)` and on `H¹(X̄ - x̄, K)` (no finiteness is needed). -/
theorem hasEtaleDepthGroup_puncturedSpec_iff {A : CommRingCat.{u}} [IsStrictlyHenselian A]
    (K : (Spec A).Etaleᵒᵖ ⥤ GrpCat.{u})
    (hK : Presieve.IsSheaf (Spec A).smallEtaleTopology (K ⋙ CategoryTheory.forget GrpCat)) (n : ℕ) :
    HasEtaleDepthGroup (puncturedSpec A) K hK n ↔
      HasSectionDepth (puncturedSpec A) (PresheafOfGroups.toSheaf K hK) n ∧
        (3 ≤ n → H1IsTrivial (puncturedSpec A) K) := by
  let D := puncturedSpec A
  rw [hasEtaleDepthGroup_iff_locallyTrivial, ← hasEtaleDepth_puncturedSpec_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ ⟨fun h R ↦ ?_, fun h W R ↦ ?_⟩
  · obtain ⟨N, n, hn, ⟨x⟩⟩ := exists_nonempty_of_isLocallyTrivialAlong (T := Spec A) (V := D)
      (isSheaf_restrictGroup hK (𝟙 (Spec A))) (h (Etale.top (Spec A))) D.ι D.range_ι
      (isSheaf_restrictGroup hK D.ι)
      ((isInverseImage_restrictSectionMap (K ⋙ CategoryTheory.forget GrpCat) D.ι).restrictSource (𝟙 _) D.ι
        (Category.comp_id _))
      ((isGroupMap_restrictGroupSectionMap K D.ι).restrictSource (𝟙 _) D.ι (Category.comp_id _)) R
      (closedPoint A)
    have hN : Etale (N.hom : N.left ⟶ Spec A) := N.prop
    obtain ⟨k, hk, -⟩ := exists_lift_of_closedPoint (𝟙 (Spec A)) (N.hom : N.left ⟶ Spec A) n hn
    let q : Etale.top D.toScheme ⟶ (Etale.pullback D.ι).obj N :=
      MorphismProperty.Over.homMk (pullback.lift (D.ι ≫ k) (𝟙 _) (by
        rw [Category.assoc, hk, Category.comp_id, Category.id_comp])) (pullback.lift_snd _ _ _)
    exact ⟨R.obj.map q.op x⟩
  · have hW : Etale W.hom := W.prop
    let V : W.left.Opens := W.hom ⁻¹ᵁ D
    refine isLocallyTrivialAlong_of_exists (T := W.left) (V := V) R fun w ↦ ?_
    by_cases hw : w ∈ V
    · exact exists_nonempty_of_mem R hw
    -- the part over the closed point: a section through the point
    have hw' : W.hom w = closedPoint A := not_not.1 hw
    obtain ⟨σ, hσ, hσw⟩ := exists_lift_of_closedPoint (𝟙 (Spec A)) W.hom w hw'
    have hσe : Etale σ := by
      have h₁ : Etale (σ ≫ W.hom) := by
        rw [hσ]
        infer_instance
      exact Etale.of_comp σ W.hom
    have hσD : ∀ a : Spec A, σ a ∈ V ↔ a ∈ D := fun a ↦ by
      change W.hom (σ a) ∈ D ↔ a ∈ D
      rw [← Scheme.Hom.comp_apply, hσ]
      rfl
    have hjr : Set.range (D.ι ≫ σ) ⊆ Set.range V.ι := by
      rw [Opens.range_ι]
      rintro _ ⟨a, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact (hσD _).2 a.2
    let j : D.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι (D.ι ≫ σ) hjr
    have hj : j ≫ V.ι = D.ι ≫ σ := IsOpenImmersion.lift_fac _ _ _
    have hje : Etale j := by
      have h₁ : Etale (j ≫ V.ι) := by
        rw [hj]
        infer_instance
      exact Etale.of_comp j V.ι
    have hjD : j ≫ V.ι ≫ W.hom = D.ι := by rw [reassoc_of% hj, hσ, Category.comp_id]
    let G := restrictGroup K W.hom
    have hG : Presieve.IsSheaf W.left.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat) :=
      isSheaf_restrictGroup hK W.hom
    let Φ : SectionMap V.ι (G ⋙ CategoryTheory.forget GrpCat)
        (restrictGroup G V.ι ⋙ CategoryTheory.forget GrpCat) := restrictGroupSectionMap G V.ι
    let Φ' : SectionMap (V.ι ≫ W.hom) (K ⋙ CategoryTheory.forget GrpCat)
        (restrictGroup G V.ι ⋙ CategoryTheory.forget GrpCat) :=
      (restrictGroupSectionMap K W.hom).restrictTarget V.ι (V.ι ≫ W.hom) rfl
    have hΦ' : Φ'.IsInverseImage :=
      (isInverseImage_restrictSectionMap (K ⋙ CategoryTheory.forget GrpCat) W.hom).restrictTarget V.ι
        (V.ι ≫ W.hom) rfl
    have hΦ'g : Φ'.IsGroupMap :=
      (isGroupMap_restrictGroupSectionMap K W.hom).restrictTarget V.ι (V.ι ≫ W.hom) rfl
    obtain ⟨ι, hι, -⟩ := SectionMap.exists_groupIso hK (isSheaf_restrictGroup hK D.ι)
      (isSheaf_restrictGroup (isSheaf_restrictGroup hG V.ι) j) (isInverseImage_restrictSectionMap _ D.ι)
      (isGroupMap_restrictGroupSectionMap K D.ι) (hΦ'.restrictTarget j D.ι hjD)
      (hΦ'g.restrictTarget j D.ι hjD)
    obtain ⟨x⟩ := h ((etaleRestrictTorsor j R).ofGroupHom ι)
    have x' : R.obj.obj (op ((Etale.map j).obj (Etale.top D.toScheme))) := x
    let N : W.left.Etale := Etale.mk σ
    refine ⟨N, closedPoint A, hσw, ?_⟩
    have hr : Set.range (pullback.fst σ V.ι) ⊆ Set.range D.ι := by
      rw [IsOpenImmersion.range_pullbackFst, Opens.range_ι, Opens.opensRange_ι]
      intro a ha
      exact (hσD a).1 ha
    let b₀ : pullback σ V.ι ⟶ D.toScheme := IsOpenImmersion.lift D.ι (pullback.fst σ V.ι) hr
    have hb₀ : b₀ ≫ D.ι = pullback.fst σ V.ι := IsOpenImmersion.lift_fac _ _ _
    let b : (Etale.pullback V.ι).obj N ⟶ (Etale.map j).obj (Etale.top D.toScheme) :=
      MorphismProperty.Over.homMk b₀ (by
        change b₀ ≫ 𝟙 _ ≫ j = pullback.snd σ V.ι
        rw [Category.id_comp, ← cancel_mono V.ι, Category.assoc, hj, reassoc_of% hb₀, pullback.condition])
    exact ⟨R.obj.map b.op x'⟩

/-- **XIV.1.8**, sheaves of groups: if `U` is retrocompact, `F` has étale depth `≥ n` along the complement
of `U` if and only if it has étale depth `≥ n` at each of its points. -/
theorem hasEtaleDepthGroup_iff_hasEtaleDepthGroupAt [QuasiCompact U.ι] (n : ℕ) :
    HasEtaleDepthGroup U F hF n ↔ ∀ y, y ∉ U → HasEtaleDepthGroupAt F hF y n := by
  constructor
  · intro h y hy Ω _ _ ξ hξ
    rw [hasEtaleDepthGroup_puncturedSpec_iff]
    exact h.hasPointDepth U F ξ (hξ ▸ hy)
  · intro h
    refine hasEtaleDepthGroup_of_hasPointDepth U F hF fun y hy ↦ ?_
    refine GroupLocalModel.exists_ofGeometricPoint F hF (Q := fun _ M ↦ M.HasPointDepth n)
      fun Ω _ _ ξ hξ ↦ ?_
    exact (hasEtaleDepthGroup_puncturedSpec_iff _ _ n).1 (h y hy Ω ξ hξ)

end Global

end SGA.SGA2.ExposeXIV
