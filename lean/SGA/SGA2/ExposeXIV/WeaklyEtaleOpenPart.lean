/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthSets
import SGA.Foundations.Etale.WeaklyEtaleBaseChange
import SGA.Foundations.Etale.SectionMapSheafify
import SGA.Foundations.Etale.InverseImageRestrict

/-!
# SGA 2, XIV.1: étale depth and weakly étale changes of base

Let `U` be an open subset of `X`, `p : X' ⟶ X` a weakly étale morphism (for example a strict
localization), `F` an étale sheaf of sets on `X` and `F'` its inverse image on `X'`, given by a map of
sections `Θ`.

* `openSectionMap`: the maps `F(W ×_X U) → F'(W' ×_X' U')`.
* `isInverseImage_openSectionMap`: if `U` is retrocompact, the sheaf `W' ↦ F'(W' ×_X' U')` is the inverse
  image of the sheaf `W ↦ F(W ×_X U)`.
* `HasEtaleDepth.of_weaklyEtale`: if `F` has étale `Y`-depth `≥ n`, so has its inverse image.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

variable {X X' : Scheme.{u}} {p : X' ⟶ X} (U : X.Opens)

/-- The open part over `U`, as a functor. -/
def openPartFunctor : X.Etale ⥤ X.Etale := Etale.pullback U.ι ⋙ Etale.map U.ι

theorem openPartFunctor_map_comp_openPartι {W W' : X.Etale} (b : W' ⟶ W) :
    (openPartFunctor U).map b ≫ openPartι U W = openPartι U W' ≫ b :=
  (Etale.mapPullbackAdj U.ι).counit.naturality b

/-- The presheaf `W ↦ F(W ×_X U)`. -/
abbrev openSections (A : X.Etaleᵒᵖ ⥤ Type u) : X.Etaleᵒᵖ ⥤ Type u := (openPartFunctor U).op ⋙ A

theorem isSheaf_openSections (F : Sheaf X.smallEtaleTopology (Type u)) :
    Presheaf.IsSheaf X.smallEtaleTopology (openSections U F.obj) :=
  ((etalePushforward U.ι).obj ((etaleRestrict U.ι).obj F)).property

/-- The map `W' ×_X' U' ⟶ W ×_X U` given by a map `W' ⟶ W` over `X' ⟶ X`. -/
def openPartLift {W : X.Etale} {V : X'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ p) :
    (openPart (p ⁻¹ᵁ U) V).left ⟶ (openPart U W).left :=
  SectionMap.directImageMap (f := U.ι) (f' := (p ⁻¹ᵁ U).ι) (g := p ∣_ U) (m := p)
    (morphismRestrict_ι p U) k hk

theorem openPartLift_openPartι {W : X.Etale} {V : X'.Etale} (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = V.hom ≫ p) :
    openPartLift U k hk ≫ (openPartι U W).left = (openPartι (p ⁻¹ᵁ U) V).left ≫ k :=
  SectionMap.directImageMap_fst _ k hk

theorem openPartLift_hom {W : X.Etale} {V : X'.Etale} (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = V.hom ≫ p) :
    openPartLift U k hk ≫ (openPart U W).hom = (openPart (p ⁻¹ᵁ U) V).hom ≫ p := by
  have h₁ : (openPart U W).hom = (openPartι U W).left ≫ W.hom :=
    (MorphismProperty.Over.w (openPartι U W)).symm
  have h₂ : (openPart (p ⁻¹ᵁ U) V).hom = (openPartι (p ⁻¹ᵁ U) V).left ≫ V.hom :=
    (MorphismProperty.Over.w (openPartι (p ⁻¹ᵁ U) V)).symm
  rw [h₁, h₂, ← Category.assoc, openPartLift_openPartι, Category.assoc, hk, Category.assoc]

theorem eq_openPartLift {W : X.Etale} {V : X'.Etale} (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = V.hom ≫ p) (l : (openPart (p ⁻¹ᵁ U) V).left ⟶ (openPart U W).left)
    (hl : l ≫ (openPartι U W).left = (openPartι (p ⁻¹ᵁ U) V).left ≫ k) : l = openPartLift U k hk := by
  have := (isOpenPart_openPartι U W).isOpenImmersion
  rw [← cancel_mono (openPartι U W).left, hl, openPartLift_openPartι]

variable {A : X.Etaleᵒᵖ ⥤ Type u} {A' : X'.Etaleᵒᵖ ⥤ Type u}

/-- The maps `F(W ×_X U) → F'(W' ×_X' U')`. -/
def openSectionMap (Θ : SectionMap p A A') :
    SectionMap p (openSections U A) (openSections (p ⁻¹ᵁ U) A') where
  app {W V} k hk x := Θ.app (W := openPart U W) (V := openPart (p ⁻¹ᵁ U) V) (openPartLift U k hk)
    (openPartLift_hom U k hk) x
  map_app {W V V'} k hk a k' hk' h x := by
    refine Θ.map_app (V := openPart (p ⁻¹ᵁ U) V) (V' := openPart (p ⁻¹ᵁ U) V') _ _
      ((openPartFunctor (p ⁻¹ᵁ U)).map a) _ _ ?_ x
    refine eq_openPartLift U k' hk' _ ?_
    have h₁ : ((openPartFunctor (p ⁻¹ᵁ U)).map a).left ≫ (openPartι (p ⁻¹ᵁ U) V).left =
        (openPartι (p ⁻¹ᵁ U) V').left ≫ a.left :=
      congrArg (·.left) (openPartFunctor_map_comp_openPartι (p ⁻¹ᵁ U) a)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (openPartLift_openPartι U k hk)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) h₁).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)
  app_map {W W' V} k hk b k' hk' h x := by
    refine Θ.app_map (V := openPart (p ⁻¹ᵁ U) V) (W := openPart U W) (W' := openPart U W') _ _
      ((openPartFunctor U).map b) _ _ ?_ x
    refine eq_openPartLift U k' hk' _ ?_
    have h₁ : ((openPartFunctor U).map b).left ≫ (openPartι U W).left =
        (openPartι U W').left ≫ b.left :=
      congrArg (·.left) (openPartFunctor_map_comp_openPartι U b)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.left) (openPartLift_openPartι U k hk)).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)

/-- The maps `F(W) → F(W ×_X U)` are compatible with a map of sections. -/
theorem openSectionMap_map (Θ : SectionMap p A A') {W : X.Etale} {V : X'.Etale} (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = V.hom ≫ p) (x : A.obj (op W)) :
    (openSectionMap U Θ).app k hk (A.map (openPartι U W).op x) =
      A'.map (openPartι (p ⁻¹ᵁ U) V).op (Θ.app k hk x) := by
  have hc : ((openPartι (p ⁻¹ᵁ U) V).left ≫ k) ≫ W.hom = (openPart (p ⁻¹ᵁ U) V).hom ≫ p := by
    rw [Category.assoc, hk, ← Category.assoc]
    exact congrArg (· ≫ p) (MorphismProperty.Over.w (openPartι (p ⁻¹ᵁ U) V))
  have h₁ := Θ.app_map (W := W) (W' := openPart U W) (V := openPart (p ⁻¹ᵁ U) V) (openPartLift U k hk)
    (openPartLift_hom U k hk) (openPartι U W) ((openPartι (p ⁻¹ᵁ U) V).left ≫ k) hc
    (openPartLift_openPartι U k hk) x
  exact h₁.trans (Θ.map_app k hk (openPartι (p ⁻¹ᵁ U) V) _ hc rfl x).symm

theorem map_op_comp₃ {C : Type*} [Category* C] (B : Cᵒᵖ ⥤ Type u) {W₁ W₂ W₃ W₄ : C} (a : W₁ ⟶ W₂)
    (b : W₂ ⟶ W₃) (c : W₃ ⟶ W₄) (x : B.obj (op W₄)) :
    B.map (a ≫ b ≫ c).op x = B.map a.op (B.map b.op (B.map c.op x)) := by
  rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]

/-- If `U` is retrocompact and `p` weakly étale, the sheaf `W' ↦ F'(W' ×_X' U')` is the inverse image of
the sheaf `W ↦ F(W ×_X U)`. -/
theorem isInverseImage_openSectionMap [WeaklyEtale p] [QuasiCompact U.ι]
    {F : Sheaf X.smallEtaleTopology (Type u)} {F' : Sheaf X'.smallEtaleTopology (Type u)}
    {Θ : SectionMap p F.obj F'.obj} (H : Θ.IsInverseImage) :
    (openSectionMap U Θ).IsInverseImage := by
  let U' := p ⁻¹ᵁ U
  have hsq : IsPullback (p ∣_ U) U'.ι U.ι p :=
    isPullback_morphismRestrict p U
  have hw : (p ∣_ U) ≫ U.ι = U'.ι ≫ p := hsq.w
  have := isIso_etaleBaseChangeMap_of_weaklyEtale hsq ((etaleRestrict U.ι).obj F)
  have H₂ := IsInverseImageMap.pushforward (A := (etaleRestrict U.ι).obj F)
    (A' := (etaleRestrict U'.ι).obj F') (IsInverseImageMap.restrictSquare hw H.isInverseImageMap) hsq.w
  -- the comparison of the two descriptions of the map of sections
  have key : ∀ {W : X.Etale} {V : X'.Etale} (a : V ⟶ (Etale.pullback p).obj W) (k : V.left ⟶ W.left)
      (hk : k ≫ W.hom = V.hom ≫ p) (_ : a.left ≫ pullback.fst W.hom p = k)
      (x : F.obj.obj (op (openPart U W))),
      F'.obj.map ((Etale.map U'.ι).map ((Etale.pullback U'.ι).map a)).op
        (F'.obj.map ((Etale.map U'.ι).map ((Etale.baseChangeComparison hsq.w).app W)).op
          (F'.obj.map (Etale.squareProj hw ((Etale.pullback U.ι).obj W)).op
            (Θ.family (openPart U W) x))) = (openSectionMap U Θ).app k hk x := by
    intro W V a k hk ha x
    refine (map_op_comp₃ F'.obj _ _ _ _).symm.trans ?_
    refine Θ.map_family (W := openPart U W) (V := openPart U' V) _ (openPartLift U k hk)
      (openPartLift_hom U k hk) ?_ x
    refine eq_openPartLift U k hk _ ?_
    have h₁ : (Etale.squareProj hw ((Etale.pullback U.ι).obj W)).left ≫
        pullback.fst (((Etale.pullback U.ι).obj W).hom ≫ U.ι) p = pullback.fst _ _ :=
      Etale.squareProj_left_fst hw _
    have h₂ : ((Etale.baseChangeComparison hsq.w).app W).left ≫
        pullback.fst ((Etale.pullback U.ι).obj W).hom (p ∣_ U) ≫ pullback.fst W.hom U.ι =
          pullback.fst _ _ ≫ pullback.fst W.hom p :=
      Etale.baseChangeComparisonHom_fst_fst' hsq.w W
    have h₃ : ((Etale.pullback U'.ι).map a).left ≫ pullback.fst ((Etale.pullback p).obj W).hom U'.ι =
        pullback.fst V.hom U'.ι ≫ a.left := Etale.pullback_map_left_fst U'.ι a
    refine (Category.assoc _ _ _).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (((Etale.pullback U'.ι).map a).left ≫ ·) ?_)
      (((reassoc_of% h₃) (pullback.fst W.hom p)).trans (congrArg (pullback.fst V.hom U'.ι ≫ ·) ha)))
    refine Eq.trans ?_ h₂
    refine (Category.assoc _ _ _).trans (congrArg (((Etale.baseChangeComparison hsq.w).app W).left ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst W.hom U.ι) h₁)
  constructor
  · intro V x' v
    obtain ⟨V', a, W, k, x, hv, hx⟩ := H₂.exists_local V x' v
    have hk : (k.left ≫ pullback.fst W.hom p) ≫ W.hom = V'.hom ≫ p := by
      have h₁ : k.left ≫ pullback.snd W.hom p = V'.hom := MorphismProperty.Over.w k
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
    exact ⟨V', a, W, _, hk, x, hv, hx.trans (key k _ hk rfl x)⟩
  · intro W x y V k hk h v
    obtain ⟨W', b, w, hw', hb⟩ := H₂.eq_local W x y V (Etale.toPullback k hk)
      ((key _ k hk (Etale.toPullback_left_fst k hk) x).trans
        (h.trans (key _ k hk (Etale.toPullback_left_fst k hk) y).symm)) v
    refine ⟨W', b, w, hw'.trans ?_, hb⟩
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans congr($(Etale.toPullback_left_fst k hk) v)

/-! ### Sections given locally -/

/-- Two sections of a sheaf that agree near each point are equal. -/
theorem eq_of_forall_exists_map_eq {B : X.Etaleᵒᵖ ⥤ Type u} (hB : Presieve.IsSheaf X.smallEtaleTopology B)
    {W : X.Etale} {x y : B.obj (op W)} (h : ∀ w : W.left, ∃ (V : X.Etale) (a : V ⟶ W),
      w ∈ Set.range a.left ∧ B.map a.op x = B.map a.op y) : x = y := by
  let R : Sieve W :=
    { arrows V f := B.map f.op x = B.map f.op y
      downward_closed := by
        intro V V' f hf g
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hf] }
  have hR : R ∈ X.smallEtaleTopology W := (mem_smallEtaleTopology_iff _ _).2 fun w ↦ by
    obtain ⟨V, a, ⟨v, hv⟩, ha⟩ := h w
    exact ⟨V, a, v, ha, hv⟩
  exact (hB R hR).isSeparatedFor.ext fun _ _ hf ↦ hf

/-- Let `η : A ⟶ B` be an injective map of sheaves. A section of `B` that comes near each point from a
section of `A` comes from a section of `A`. -/
theorem exists_app_eq_of_forall_exists {A B : X.Etaleᵒᵖ ⥤ Type u}
    (hA : Presieve.IsSheaf X.smallEtaleTopology A) (hB : Presieve.IsSheaf X.smallEtaleTopology B) (η : A ⟶ B)
    (hη : ∀ W : X.Etale, Function.Injective (η.app (op W))) {W : X.Etale} (z : B.obj (op W))
    (h : ∀ w : W.left, ∃ (V : X.Etale) (a : V ⟶ W) (x : A.obj (op V)),
      w ∈ Set.range a.left ∧ η.app (op V) x = B.map a.op z) : ∃ x : A.obj (op W), η.app (op W) x = z := by
  let R : Sieve W :=
    { arrows V f := ∃ x : A.obj (op V), η.app (op V) x = B.map f.op z
      downward_closed := by
        rintro V V' f ⟨x, hx⟩ g
        refine ⟨A.map g.op x, ?_⟩
        rw [op_comp, Functor.map_comp_apply, ← hx]
        exact NatTrans.naturality_apply η g.op x }
  have hR : R ∈ X.smallEtaleTopology W := (mem_smallEtaleTopology_iff _ _).2 fun w ↦ by
    obtain ⟨V, a, x, ⟨v, hv⟩, ha⟩ := h w
    exact ⟨V, a, v, ⟨x, ha⟩, hv⟩
  let s : Presieve.FamilyOfElements A R.arrows := fun V f hf ↦ hf.choose
  have hs : ∀ (V : X.Etale) (f : V ⟶ W) (hf : R f), η.app (op V) (s f hf) = B.map f.op z :=
    fun V f hf ↦ hf.choose_spec
  have hc : s.Compatible := by
    intro V₁ V₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
    refine hη Z ?_
    have k₁ := NatTrans.naturality_apply η g₁.op (s f₁ h₁)
    have k₂ := NatTrans.naturality_apply η g₂.op (s f₂ h₂)
    refine k₁.trans (Eq.trans ?_ k₂.symm)
    rw [hs, hs, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e]
  obtain ⟨x, hx, -⟩ := hA R hR s hc
  refine ⟨x, (hB R hR).isSeparatedFor.ext fun V f hf ↦ ?_⟩
  have k := NatTrans.naturality_apply η f.op x
  exact k.symm.trans ((congrArg (η.app (op V)) (hx f hf)).trans (hs V f hf))

/-! ### Inverse images of injective and of bijective maps -/

section Transfer

variable {B : X.Etaleᵒᵖ ⥤ Type u} {B' : X'.Etaleᵒᵖ ⥤ Type u} {Φ : SectionMap p A A'} {Ψ : SectionMap p B B'}
  {η : A ⟶ B} {η' : A' ⟶ B'}

/-- The inverse image of an injective map of sheaves is injective. -/
theorem injective_of_isInverseImage (hΦ : Φ.IsInverseImage) (hΨ : Ψ.IsInverseImage)
    (hA' : Presieve.IsSheaf X'.smallEtaleTopology A')
    (hη : ∀ ⦃W : X.Etale⦄ ⦃V : X'.Etale⦄ (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ p)
      (x : A.obj (op W)), Ψ.app k hk (η.app (op W) x) = η'.app (op V) (Φ.app k hk x))
    (h : ∀ W : X.Etale, Function.Injective (η.app (op W))) (V : X'.Etale) :
    Function.Injective (η'.app (op V)) := by
  intro x' y' hxy
  refine eq_of_forall_exists_map_eq hA' fun v ↦ ?_
  obtain ⟨V₁, a, W, k, x, y, ⟨v₁, hv₁⟩, hx, hy⟩ :=
    hΦ.isInverseImageMap.exists_common hΦ.isInverseImageMap x' y' v
  have hk : (k.left ≫ pullback.fst W.hom p) ≫ W.hom = V₁.hom ≫ p := by
    have h₁ : k.left ≫ pullback.snd W.hom p = V₁.hom := MorphismProperty.Over.w k
    rw [Category.assoc, pullback.condition, reassoc_of% h₁]
  rw [Φ.map_family k _ hk rfl] at hx hy
  have h₁ : Ψ.app _ hk (η.app _ x) = Ψ.app _ hk (η.app _ y) := by
    rw [hη, hη, ← hx, ← hy]
    have k₁ := NatTrans.naturality_apply η' a.op x'
    have k₂ := NatTrans.naturality_apply η' a.op y'
    exact k₁.trans ((congrArg (B'.map a.op) hxy).trans k₂.symm)
  obtain ⟨W₁, b, w, hw, hb⟩ := hΨ.eq_local W _ _ V₁ _ hk h₁ v₁
  have hb' : A.map b.op x = A.map b.op y := by
    refine h W₁ ?_
    have k₁ := NatTrans.naturality_apply η b.op x
    have k₂ := NatTrans.naturality_apply η b.op y
    exact k₁.trans (hb.trans k₂.symm)
  obtain ⟨V₂, c, l, ⟨v₂, hv₂⟩, hl⟩ := exists_etale_lift_of_left_eq k b v₁ w
    (hw.trans (Scheme.Hom.comp_apply _ _ _))
  have hl₁ : c.left ≫ k.left ≫ pullback.fst W.hom p = (l.left ≫ pullback.fst W₁.hom p) ≫ b.left := by
    have h₂ : l.left ≫ ((Etale.pullback p).map b).left = c.left ≫ k.left := congrArg (·.left) hl
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst W.hom p) h₂.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (l.left ≫ ·) (Etale.pullback_map_left_fst p b)).trans ?_)
    exact (Category.assoc _ _ _).symm
  have hl₂ : (l.left ≫ pullback.fst W₁.hom p) ≫ W₁.hom = V₂.hom ≫ p := by
    have h₁ : l.left ≫ pullback.snd W₁.hom p = V₂.hom := MorphismProperty.Over.w l
    rw [Category.assoc, pullback.condition, reassoc_of% h₁]
  have hl₃ : (c.left ≫ k.left ≫ pullback.fst W.hom p) ≫ W.hom = V₂.hom ≫ p := by
    rw [hl₁, Category.assoc, MorphismProperty.Over.w b, hl₂]
  refine ⟨V₂, c ≫ a, ⟨v₂, ?_⟩, ?_⟩
  · exact (Scheme.Hom.comp_apply c.left a.left v₂).trans ((congrArg _ hv₂).trans hv₁)
  · rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hx, hy, Φ.map_app _ hk c _ hl₃ rfl,
      Φ.map_app _ hk c _ hl₃ rfl, ← Φ.app_map _ hl₂ b _ hl₃ hl₁.symm, ← Φ.app_map _ hl₂ b _ hl₃ hl₁.symm,
      hb']

/-- The inverse image of a bijective map of sheaves is bijective. -/
theorem bijective_of_isInverseImage (hΦ : Φ.IsInverseImage) (hΨ : Ψ.IsInverseImage)
    (hA' : Presieve.IsSheaf X'.smallEtaleTopology A') (hB' : Presieve.IsSheaf X'.smallEtaleTopology B')
    (hη : ∀ ⦃W : X.Etale⦄ ⦃V : X'.Etale⦄ (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ p)
      (x : A.obj (op W)), Ψ.app k hk (η.app (op W) x) = η'.app (op V) (Φ.app k hk x))
    (h : ∀ W : X.Etale, Function.Bijective (η.app (op W))) (V : X'.Etale) :
    Function.Bijective (η'.app (op V)) := by
  have hinj := injective_of_isInverseImage hΦ hΨ hA' hη fun W ↦ (h W).1
  refine ⟨hinj V, fun z ↦ ?_⟩
  refine exists_app_eq_of_forall_exists hA' hB' η' hinj z fun v ↦ ?_
  obtain ⟨V₁, a, W, k, hk, y, hv, hy⟩ := hΨ.exists_local V z v
  obtain ⟨x, rfl⟩ := (h W).2 y
  exact ⟨V₁, a, Φ.app k hk x, hv, (hη k hk x).symm.trans hy.symm⟩

end Transfer

/-! ### Étale depth -/

/-- The map of presheaves `F(W) → F(W ×_X U)`. -/
def toOpenSections (B : X.Etaleᵒᵖ ⥤ Type u) : B ⟶ openSections U B where
  app W := B.map (openPartι U W.unop).op
  naturality W W' b := by
    change B.map b ≫ B.map _ = B.map _ ≫ B.map ((openPartFunctor U).op.map b)
    rw [← B.map_comp, ← B.map_comp]
    exact congrArg (fun r : openPart U W'.unop ⟶ W.unop ↦ B.map r.op)
      (openPartFunctor_map_comp_openPartι U b.unop).symm

theorem isSheaf_type (F : Sheaf X.smallEtaleTopology (Type u)) :
    Presieve.IsSheaf X.smallEtaleTopology F.obj := (isSheaf_iff_isSheaf_of_type _ _).1 F.property

theorem isSheaf_type_openSections (F : Sheaf X.smallEtaleTopology (Type u)) :
    Presieve.IsSheaf X.smallEtaleTopology (openSections U F.obj) :=
  (isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_openSections U F)

/-- Étale depth does not decrease under a weakly étale change of base, for example to a strict
localization (a step of XIV.1.1 1° and of XIV.1.8.1), if `U` is retrocompact: if `F` has étale `Y`-depth
`≥ n`, so has its inverse image along a weakly étale `p : X' ⟶ X`, for the inverse image of `Y`. -/
theorem HasEtaleDepth.of_weaklyEtale [WeaklyEtale p] [QuasiCompact U.ι]
    {F : Sheaf X.smallEtaleTopology (Type u)} {F' : Sheaf X'.smallEtaleTopology (Type u)}
    {Θ : SectionMap p F.obj F'.obj} (H : Θ.IsInverseImage) {n : ℕ} (h : HasEtaleDepth U F n) :
    HasEtaleDepth (p ⁻¹ᵁ U) F' n := by
  rw [hasEtaleDepth_iff] at h ⊢
  have H₂ := isInverseImage_openSectionMap U H
  refine fun V ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · exact injective_of_isInverseImage (η := toOpenSections U F.obj) (η' := toOpenSections (p ⁻¹ᵁ U) F'.obj)
      H H₂ (isSheaf_type F') (fun W V k hk x ↦ openSectionMap_map U Θ k hk x) (fun W ↦ (h W).1 hn) V
  · exact bijective_of_isInverseImage (η := toOpenSections U F.obj) (η' := toOpenSections (p ⁻¹ᵁ U) F'.obj)
      H H₂ (isSheaf_type F') (isSheaf_type_openSections _ F')
      (fun W V k hk x ↦ openSectionMap_map U Θ k hk x) (fun W ↦ (h W).2 hn) V

end SGA.SGA2.ExposeXIV
