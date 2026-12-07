/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMap
import SGA.SGA1.ExposeIX.Submersive

/-!
# SGA 4 VIII 9.1–9.2: étale sheaves and universally submersive morphisms

Let `f : X' ⟶ X` be universally submersive, and `X'' = X' ×_X X'`. Let `A` be an étale sheaf of sets on `X`, with inverse
images `A'` on `X'` and `A''` on `X''`.

* 9.2: a section of `A'` whose two inverse images in `A''` are equal comes from exactly one section of `A`
  (`existsUnique_section`). This is proved over each étale `X`-scheme.
* 9.1, second part: a map `A' ⟶ B'` whose two inverse images `A'' ⟶ B''` are equal comes from exactly one map `A ⟶ B`
  (`existsUnique_hom`).

Inverse images are described by maps of sections (`Scheme.SectionMap.IsInverseImage`).

The idea: compare the given section `s'` of `A'` with a section `x` of `A`. The set of points where they agree is open in `X'`.
It is the inverse image of a set of points of `X`, since the two inverse images of `s'` are equal. This set is open, because
`f` is universally submersive.
-/

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA4.ExposeVIII

open SGA.SGA1.ExposeIX (UniversallySubmersive Submersive)

variable {X X' : Scheme.{u}}

/-- Lifting of a point along an étale map, with arrows of schemes. -/
theorem exists_etale_lift {T T' : Scheme.{u}} {m : T' ⟶ T} {W V : T.Etale} {Z : T'.Etale} (k : Z.left ⟶ W.left)
    (hk : k ≫ W.hom = Z.hom ≫ m) (a : V ⟶ W) (z : Z.left) (v : V.left) (h : a.left v = k z) :
    ∃ (Z' : T'.Etale) (b : Z' ⟶ Z) (z' : Z'.left) (l : Z'.left ⟶ V.left), l ≫ V.hom = Z'.hom ≫ m ∧ b.left z' = z ∧
      l ≫ a.left = b.left ≫ k := by
  obtain ⟨Z', b, l, ⟨z', hz'⟩, hl⟩ := exists_etale_lift_of_left_eq (Etale.toPullback k hk) a z v
    (h.trans (congr($(Etale.toPullback_left_fst k hk) z).symm.trans (Scheme.Hom.comp_apply _ _ _)))
  refine ⟨Z', b, z', l.left ≫ pullback.fst V.hom m, ?_, hz', ?_⟩
  · have h1 : l.left ≫ pullback.snd V.hom m = Z'.hom := MorphismProperty.Over.w l
    rw [Category.assoc, pullback.condition, reassoc_of% h1]
  · have h2 : l.left ≫ ((Etale.pullback m).map a).left ≫ pullback.fst W.hom m =
        b.left ≫ (Etale.toPullback k hk).left ≫ pullback.fst W.hom m := by
      have h3 := congrArg (fun r : Z' ⟶ _ => r.left ≫ pullback.fst W.hom m) hl
      exact (Category.assoc _ _ _).symm.trans (h3.trans (Category.assoc _ _ _))
    rw [Etale.toPullback_left_fst, Etale.pullback_map_left_fst] at h2
    rw [Category.assoc]
    exact h2

variable (f : X' ⟶ X)

/-- The first projection of `W ×_X X''` to `W ×_X X'`. -/
def pairFst (W : X.Etale) : ((Etale.pullback (pullback.fst f f ≫ f)).obj W).left ⟶ ((Etale.pullback f).obj W).left :=
  pullback.lift (pullback.fst W.hom (pullback.fst f f ≫ f)) (pullback.snd W.hom (pullback.fst f f ≫ f) ≫ pullback.fst f f)
    ((pullback.condition (f := W.hom) (g := pullback.fst f f ≫ f)).trans (Category.assoc _ _ _).symm)

/-- The second projection of `W ×_X X''` to `W ×_X X'`. -/
def pairSnd (W : X.Etale) : ((Etale.pullback (pullback.fst f f ≫ f)).obj W).left ⟶ ((Etale.pullback f).obj W).left :=
  pullback.lift (pullback.fst W.hom (pullback.fst f f ≫ f)) (pullback.snd W.hom (pullback.fst f f ≫ f) ≫ pullback.snd f f)
    ((pullback.condition (f := W.hom) (g := pullback.fst f f ≫ f)).trans
      ((congrArg (fun r => pullback.snd W.hom (pullback.fst f f ≫ f) ≫ r) (pullback.condition (f := f) (g := f))).trans
        (Category.assoc _ _ _).symm))

theorem pairFst_fst (W : X.Etale) : pairFst f W ≫ pullback.fst W.hom f = pullback.fst W.hom (pullback.fst f f ≫ f) :=
  pullback.lift_fst _ _ _

theorem pairSnd_fst (W : X.Etale) : pairSnd f W ≫ pullback.fst W.hom f = pullback.fst W.hom (pullback.fst f f ≫ f) :=
  pullback.lift_fst _ _ _

theorem pairFst_hom (W : X.Etale) : pairFst f W ≫ ((Etale.pullback f).obj W).hom =
    ((Etale.pullback (pullback.fst f f ≫ f)).obj W).hom ≫ pullback.fst f f :=
  pullback.lift_snd _ _ _

theorem pairSnd_hom (W : X.Etale) : pairSnd f W ≫ ((Etale.pullback f).obj W).hom =
    ((Etale.pullback (pullback.fst f f ≫ f)).obj W).hom ≫ pullback.snd f f :=
  pullback.lift_snd _ _ _

theorem app_congr {T T' : Scheme.{u}} {m : T' ⟶ T} {A : T.Etaleᵒᵖ ⥤ Type w} {A' : T'.Etaleᵒᵖ ⥤ Type w}
    (Φ : SectionMap m A A') {W : T.Etale} {V : T'.Etale} {k k' : V.left ⟶ W.left} (h : k = k')
    (hk : k ≫ W.hom = V.hom ≫ m) (hk' : k' ≫ W.hom = V.hom ≫ m) (x : A.obj (op W)) : Φ.app k hk x = Φ.app k' hk' x := by
  subst h
  rfl

/-- Two points of `W ×_X X'` with the same image in `W` come from a point of `W ×_X X''`. -/
theorem exists_pair (W : X.Etale) (w₁ w₂ : ((Etale.pullback f).obj W).left)
    (h : pullback.fst W.hom f w₁ = pullback.fst W.hom f w₂) :
    ∃ z : ((Etale.pullback (pullback.fst f f ≫ f)).obj W).left, pairFst f W z = w₁ ∧ pairSnd f W z = w₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.fst W.hom f) (g := pullback.fst W.hom f)
    w₁ w₂ h
  let P := pullback (pullback.fst W.hom f) (pullback.fst W.hom f)
  let r₁ : P ⟶ pullback W.hom f := pullback.fst (pullback.fst W.hom f) (pullback.fst W.hom f)
  let r₂ : P ⟶ pullback W.hom f := pullback.snd (pullback.fst W.hom f) (pullback.fst W.hom f)
  have hr : r₁ ≫ pullback.fst W.hom f = r₂ ≫ pullback.fst W.hom f := pullback.condition
  have hf : (r₁ ≫ pullback.snd W.hom f) ≫ f = (r₂ ≫ pullback.snd W.hom f) ≫ f := by
    have hc : pullback.fst W.hom f ≫ W.hom = pullback.snd W.hom f ≫ f := pullback.condition
    rw [Category.assoc, Category.assoc, ← hc, reassoc_of% hr]
  let t : P ⟶ pullback f f := pullback.lift (r₁ ≫ pullback.snd W.hom f) (r₂ ≫ pullback.snd W.hom f) hf
  have ht₁ : t ≫ pullback.fst f f = r₁ ≫ pullback.snd W.hom f := pullback.lift_fst _ _ _
  have ht₂ : t ≫ pullback.snd f f = r₂ ≫ pullback.snd W.hom f := pullback.lift_snd _ _ _
  let q : P ⟶ pullback W.hom (pullback.fst f f ≫ f) := pullback.lift (r₁ ≫ pullback.fst W.hom f) t (by
    rw [reassoc_of% ht₁, Category.assoc, pullback.condition])
  have hq₁ : q ≫ pullback.fst W.hom (pullback.fst f f ≫ f) = r₁ ≫ pullback.fst W.hom f := pullback.lift_fst _ _ _
  have hq₂ : q ≫ pullback.snd W.hom (pullback.fst f f ≫ f) = t := pullback.lift_snd _ _ _
  have e₁ : q ≫ pairFst f W = r₁ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pairFst_fst, hq₁]
    · rw [Category.assoc]
      refine (congrArg (fun k => q ≫ k) (pairFst_hom f W)).trans ?_
      change q ≫ pullback.snd W.hom (pullback.fst f f ≫ f) ≫ pullback.fst f f = _
      rw [reassoc_of% hq₂, ht₁]
  have e₂ : q ≫ pairSnd f W = r₂ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pairSnd_fst, hq₁, hr]
    · rw [Category.assoc]
      refine (congrArg (fun k => q ≫ k) (pairSnd_hom f W)).trans ?_
      change q ≫ pullback.snd W.hom (pullback.fst f f ≫ f) ≫ pullback.snd f f = _
      rw [reassoc_of% hq₂, ht₂]
  exact ⟨q z, (Scheme.Hom.comp_apply q (pairFst f W) z).symm.trans (congr($e₁ z).trans hz₁),
    (Scheme.Hom.comp_apply q (pairSnd f W) z).symm.trans (congr($e₂ z).trans hz₂)⟩

variable [UniversallySubmersive f]

/-- An open subset of `W ×_X X'` that is a union of fibres over `W` comes from an open subset of `W`. -/
theorem exists_opens_of_saturated (W : X.Etale) (T : Set ((Etale.pullback f).obj W).left) (hT : IsOpen T)
    (hsat : ∀ w₁ w₂ : ((Etale.pullback f).obj W).left, pullback.fst W.hom f w₁ = pullback.fst W.hom f w₂ → w₁ ∈ T → w₂ ∈ T) :
    ∃ O : W.left.Opens, ∀ w' : ((Etale.pullback f).obj W).left, pullback.fst W.hom f w' ∈ O ↔ w' ∈ T := by
  have h1 : UniversallySubmersive (pullback.fst W.hom f) := inferInstance
  have h2 : Submersive (pullback.fst W.hom f) := inferInstance
  have h3 : (pullback.fst W.hom f) ⁻¹' ((pullback.fst W.hom f) '' T) = T := by
    ext w
    constructor
    · rintro ⟨w₁, hw₁, h⟩
      exact hsat w₁ w h hw₁
    · exact fun hw => ⟨w, hw, rfl⟩
  refine ⟨⟨(pullback.fst W.hom f) '' T, ?_⟩, fun w' => ?_⟩
  · rw [← (SGA.SGA1.ExposeIX.Scheme.Hom.isQuotientMap (pullback.fst W.hom f)).isOpen_preimage, h3]
    exact hT
  · change w' ∈ (pullback.fst W.hom f) ⁻¹' ((pullback.fst W.hom f) '' T) ↔ _
    rw [h3]

section Sections

variable {f} {A : X.Etaleᵒᵖ ⥤ Type w} {A' : X'.Etaleᵒᵖ ⥤ Type w} {A'' : (pullback f f).Etaleᵒᵖ ⥤ Type w}

/-- The inverse images of a sheaf `A` on `X`, on `X'` and on `X'' = X' ×_X X'`, and the maps between their sections. The theorems
below take such data as given. That every sheaf `A` has such data is well known, but it is not proved in this file. -/
structure InverseImageData (f : X' ⟶ X) (A : X.Etaleᵒᵖ ⥤ Type w) (A' : X'.Etaleᵒᵖ ⥤ Type w)
    (A'' : (pullback f f).Etaleᵒᵖ ⥤ Type w) where
  /-- The map from `A` to `A'`. -/
  Φ : SectionMap f A A'
  /-- The map from `A` to `A''`. -/
  Ψ : SectionMap (pullback.fst f f ≫ f) A A''
  /-- The map from `A'` to `A''` along the first projection. -/
  Θ₁ : SectionMap (pullback.fst f f) A' A''
  /-- The map from `A'` to `A''` along the second projection. -/
  Θ₂ : SectionMap (pullback.snd f f) A' A''
  /-- `A'` is the inverse image of `A`. -/
  isInverseImage : Φ.IsInverseImage
  /-- `A''` is the inverse image of `A`. -/
  isInverseImage' : Ψ.IsInverseImage
  comp₁ {W : X.Etale} {V : X'.Etale} {Z : (pullback f f).Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ f)
    (l : Z.left ⟶ V.left) (hl : l ≫ V.hom = Z.hom ≫ pullback.fst f f) (k' : Z.left ⟶ W.left)
    (hk' : k' ≫ W.hom = Z.hom ≫ pullback.fst f f ≫ f) (h : l ≫ k = k') (x : A.obj (op W)) :
    Θ₁.app l hl (Φ.app k hk x) = Ψ.app k' hk' x
  comp₂ {W : X.Etale} {V : X'.Etale} {Z : (pullback f f).Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ f)
    (l : Z.left ⟶ V.left) (hl : l ≫ V.hom = Z.hom ≫ pullback.snd f f) (k' : Z.left ⟶ W.left)
    (hk' : k' ≫ W.hom = Z.hom ≫ pullback.fst f f ≫ f) (h : l ≫ k = k') (x : A.obj (op W)) :
    Θ₂.app l hl (Φ.app k hk x) = Ψ.app k' hk' x

variable (D : InverseImageData f A A' A'')

/-- The two inverse images of a section of `A'` over `U ×_X X'` are equal (on `U ×_X X''`). -/
def InverseImageData.Compatible (U : X.Etale) (s' : A'.obj (op ((Etale.pullback f).obj U))) : Prop :=
  ∀ (Z : (pullback f f).Etale) (k₁ k₂ : Z.left ⟶ ((Etale.pullback f).obj U).left)
    (hk₁ : k₁ ≫ ((Etale.pullback f).obj U).hom = Z.hom ≫ pullback.fst f f)
    (hk₂ : k₂ ≫ ((Etale.pullback f).obj U).hom = Z.hom ≫ pullback.snd f f),
    k₁ ≫ pullback.fst U.hom f = k₂ ≫ pullback.fst U.hom f → D.Θ₁.app k₁ hk₁ s' = D.Θ₂.app k₂ hk₂ s'

omit [UniversallySubmersive f] in
theorem fst_hom (W : X.Etale) : pullback.fst W.hom f ≫ W.hom = ((Etale.pullback f).obj W).hom ≫ f :=
  pullback.condition

variable {D}

omit [UniversallySubmersive f] in
/-- The arrow over `X'` given by an arrow `Z ⟶ W ×_X X'`. -/
theorem comp_fst_hom {W : X.Etale} {Z : X'.Etale} (a : Z ⟶ (Etale.pullback f).obj W) :
    (a.left ≫ pullback.fst W.hom f) ≫ W.hom = Z.hom ≫ f := by
  have h1 : a.left ≫ ((Etale.pullback f).obj W).hom = Z.hom := MorphismProperty.Over.w a
  rw [Category.assoc, fst_hom, reassoc_of% h1]

variable (hA' : Presieve.IsSheaf X'.smallEtaleTopology A')

include hA' in
/-- Near a point of `U ×_X X'`, a compatible section of `A'` comes from an étale neighbourhood of the image of the point
in `U`. -/
theorem InverseImageData.exists_near {U : X.Etale} {s' : A'.obj (op ((Etale.pullback f).obj U))}
    (hs : D.Compatible U s') (v : ((Etale.pullback f).obj U).left) :
    ∃ (W : X.Etale) (b : W ⟶ U) (w : W.left) (t : A.obj (op W)), b.left w = pullback.fst U.hom f v ∧
      ∀ {Z : X'.Etale} (k : Z.left ⟶ W.left) (hk : k ≫ W.hom = Z.hom ≫ f) (a : Z ⟶ (Etale.pullback f).obj U),
        a.left ≫ pullback.fst U.hom f = k ≫ b.left → D.Φ.app k hk t = A'.map a.op s' := by
  obtain ⟨V₁, a₁, W₁, k₁, hk₁, x₁, ⟨v₁, hv₁⟩, hx₁⟩ := D.isInverseImage.exists_local _ s' v
  -- An étale scheme `W` over `U`, with a section `x` of `A`.
  let W : X.Etale := Etale.fibreProd W₁ U
  let b : W ⟶ U := Etale.fibreSnd W₁ U
  let x : A.obj (op W) := A.map (Etale.fibreFst W₁ U).op x₁
  let k : V₁.left ⟶ W.left := pullback.lift k₁ (a₁.left ≫ pullback.fst U.hom f) (hk₁.trans (comp_fst_hom a₁).symm)
  have hkf : k ≫ (Etale.fibreFst W₁ U).left = k₁ := pullback.lift_fst _ _ _
  have hkb : k ≫ b.left = a₁.left ≫ pullback.fst U.hom f := pullback.lift_snd _ _ _
  have hk : k ≫ W.hom = V₁.hom ≫ f := by
    rw [← MorphismProperty.Over.w b]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun r => r ≫ U.hom) hkb).trans (comp_fst_hom a₁))
  have hx : D.Φ.app k hk x = A'.map a₁.op s' := (D.Φ.app_map k hk (Etale.fibreFst W₁ U) k₁ hk₁ hkf x₁).trans hx₁.symm
  let W' := (Etale.pullback f).obj W
  let q : W' ⟶ (Etale.pullback f).obj U := (Etale.pullback f).map b
  have hq : q.left ≫ pullback.fst U.hom f = pullback.fst W.hom f ≫ b.left := Etale.pullback_map_left_fst f b
  -- The points where `s'` and `x` agree.
  let T : Set W'.left := {w' | ∃ (Z : X'.Etale) (a : Z ⟶ W'), w' ∈ Set.range a.left ∧
    A'.map (a ≫ q).op s' = D.Φ.app (a.left ≫ pullback.fst W.hom f) (comp_fst_hom a) x}
  have hTo : IsOpen T := by
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro w' ⟨Z, a, hw', h⟩
    exact ⟨Set.range a.left, fun w hw => ⟨Z, a, hw, h⟩, a.left.isOpenMap.isOpen_range, hw'⟩
  -- The point that we start with.
  let c₁ : V₁ ⟶ W' := Etale.toPullback k hk
  have hc₁ : c₁.left ≫ pullback.fst W.hom f = k := Etale.toPullback_left_fst k hk
  have hc₁q : c₁ ≫ q = a₁ := by
    refine Etale.toPullback_hom_ext ?_
    have h1 : c₁.left ≫ q.left ≫ pullback.fst U.hom f = a₁.left ≫ pullback.fst U.hom f := by
      rw [hq, reassoc_of% hc₁, hkb]
    exact (Category.assoc _ _ _).trans h1
  have hmem : c₁.left v₁ ∈ T := by
    refine ⟨V₁, c₁, ⟨v₁, rfl⟩, ?_⟩
    exact (congrArg (fun r : V₁ ⟶ (Etale.pullback f).obj U => A'.map r.op s') hc₁q).trans
      (hx.symm.trans (app_congr D.Φ hc₁.symm _ _ x))
  -- The set is a union of fibres.
  have hsat : ∀ w₁ w₂ : W'.left, pullback.fst W.hom f w₁ = pullback.fst W.hom f w₂ → w₁ ∈ T → w₂ ∈ T := by
    rintro w₁ w₂ h12 ⟨Z₁, d₁, ⟨z₁, hz₁⟩, hd₁⟩
    obtain ⟨z, hzf, hzs⟩ := exists_pair f W w₁ w₂ h12
    obtain ⟨V₂, d₂, W₂, k₂, hk₂, y, ⟨v₂, hv₂⟩, hy⟩ := D.isInverseImage.exists_local W' (A'.map q.op s') w₂
    obtain ⟨Z₃, b₃, z₃, m₁, hm₁, hz₃, hb₃⟩ := exists_etale_lift (m := pullback.fst f f) (pairFst f W) (pairFst_hom f W) d₁ z z₁
      (hz₁.trans hzf.symm)
    obtain ⟨Z₄, b₄, z₄, m₂, hm₂, hz₄, hb₄⟩ := exists_etale_lift (m := pullback.snd f f) (b₃.left ≫ pairSnd f W) (by
        have h1 : b₃.left ≫ ((Etale.pullback (pullback.fst f f ≫ f)).obj W).hom = Z₃.hom := MorphismProperty.Over.w b₃
        rw [Category.assoc, pairSnd_hom, reassoc_of% h1]) d₂ z₃ v₂ (by
        rw [hv₂, Scheme.Hom.comp_apply, hz₃, hzs])
    have hb₄h : b₄.left ≫ Z₃.hom = Z₄.hom := MorphismProperty.Over.w b₄
    have hb₃h : b₃.left ≫ ((Etale.pullback (pullback.fst f f ≫ f)).obj W).hom = Z₃.hom := MorphismProperty.Over.w b₃
    -- The arrow from `Z₄` to `W`.
    let n : Z₄.left ⟶ W.left := b₄.left ≫ b₃.left ≫ pullback.fst W.hom (pullback.fst f f ≫ f)
    have hn : n ≫ W.hom = Z₄.hom ≫ pullback.fst f f ≫ f := by
      have h1 : pullback.fst W.hom (pullback.fst f f ≫ f) ≫ W.hom =
        ((Etale.pullback (pullback.fst f f ≫ f)).obj W).hom ≫ pullback.fst f f ≫ f := pullback.condition
      simp only [n, Category.assoc]
      rw [h1, reassoc_of% hb₃h, reassoc_of% hb₄h]
    have hn₁ : (b₄.left ≫ m₁) ≫ d₁.left ≫ pullback.fst W.hom f = n := by
      rw [Category.assoc, reassoc_of% hb₃, pairFst_fst]
    have hn₂ : m₂ ≫ d₂.left ≫ pullback.fst W.hom f = n := by
      rw [reassoc_of% hb₄, pairSnd_fst]
    have hm₁' : (b₄.left ≫ m₁) ≫ Z₁.hom = Z₄.hom ≫ pullback.fst f f := by
      rw [Category.assoc, hm₁, reassoc_of% hb₄h]
    -- On `Z₄` the sections `x` and `y` of `A` agree.
    have hd₁h : (d₁ ≫ q).left ≫ ((Etale.pullback f).obj U).hom = Z₁.hom := MorphismProperty.Over.w _
    have hd₂h : (d₂ ≫ q).left ≫ ((Etale.pullback f).obj U).hom = V₂.hom := MorphismProperty.Over.w _
    have hκ₂ : (m₂ ≫ k₂) ≫ W₂.hom = Z₄.hom ≫ pullback.fst f f ≫ f := by
      rw [Category.assoc, hk₂, reassoc_of% hm₂, pullback.condition]
    have hl₁ : ((b₄.left ≫ m₁) ≫ (d₁ ≫ q).left) ≫ ((Etale.pullback f).obj U).hom = Z₄.hom ≫ pullback.fst f f := by
      rw [Category.assoc, hd₁h, hm₁']
    have hl₂ : (m₂ ≫ (d₂ ≫ q).left) ≫ ((Etale.pullback f).obj U).hom = Z₄.hom ≫ pullback.snd f f := by
      rw [Category.assoc, hd₂h, hm₂]
    have hqd : ∀ {Z : X'.Etale} (d : Z ⟶ W'), (d ≫ q).left ≫ pullback.fst U.hom f =
        (d.left ≫ pullback.fst W.hom f) ≫ b.left := fun d => by
      refine (Category.assoc _ _ _).trans ?_
      rw [hq, Category.assoc]
    have e1 : D.Ψ.app n hn x = D.Ψ.app (m₂ ≫ k₂) hκ₂ y := by
      have o1 := D.comp₁ (d₁.left ≫ pullback.fst W.hom f) (comp_fst_hom d₁) (b₄.left ≫ m₁) hm₁' n hn hn₁ x
      have o2 := D.Θ₁.app_map (b₄.left ≫ m₁) hm₁' (d₁ ≫ q) ((b₄.left ≫ m₁) ≫ (d₁ ≫ q).left) hl₁ rfl s'
      have o3 := D.Θ₂.app_map m₂ hm₂ (d₂ ≫ q) (m₂ ≫ (d₂ ≫ q).left) hl₂ rfl s'
      have o4 := D.comp₂ k₂ hk₂ m₂ hm₂ (m₂ ≫ k₂) hκ₂ rfl y
      have u₁ : ((b₄.left ≫ m₁) ≫ (d₁ ≫ q).left) ≫ pullback.fst U.hom f = n ≫ b.left := by
        refine (Category.assoc _ _ _).trans ((congrArg (fun r => (b₄.left ≫ m₁) ≫ r) (hqd d₁)).trans ?_)
        exact (Category.assoc _ _ _).symm.trans (congrArg (fun r => r ≫ b.left) hn₁)
      have u₂ : (m₂ ≫ (d₂ ≫ q).left) ≫ pullback.fst U.hom f = n ≫ b.left := by
        refine (Category.assoc _ _ _).trans ((congrArg (fun r => m₂ ≫ r) (hqd d₂)).trans ?_)
        exact (Category.assoc _ _ _).symm.trans (congrArg (fun r => r ≫ b.left) hn₂)
      have o5 := hs Z₄ _ _ hl₁ hl₂ (u₁.trans u₂.symm)
      rw [← o1, ← hd₁, o2, o5, ← o3, ← o4, ← hy, op_comp, Functor.map_comp_apply]
    let W₃ : X.Etale := Etale.fibreProd W₂ W
    let κ₂ : V₂.left ⟶ W₃.left := pullback.lift k₂ (d₂.left ≫ pullback.fst W.hom f) (hk₂.trans (comp_fst_hom d₂).symm)
    have hκf : κ₂ ≫ (Etale.fibreFst W₂ W).left = k₂ := pullback.lift_fst _ _ _
    have hκs : κ₂ ≫ (Etale.fibreSnd W₂ W).left = d₂.left ≫ pullback.fst W.hom f := pullback.lift_snd _ _ _
    have hκh : κ₂ ≫ W₃.hom = V₂.hom ≫ f := by
      rw [← MorphismProperty.Over.w (Etale.fibreFst W₂ W)]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (fun r => r ≫ W₂.hom) hκf).trans hk₂)
    have hκ : (m₂ ≫ κ₂) ≫ W₃.hom = Z₄.hom ≫ pullback.fst f f ≫ f := by
      rw [Category.assoc, hκh, reassoc_of% hm₂, pullback.condition]
    have e2 : D.Ψ.app (m₂ ≫ κ₂) hκ (A.map (Etale.fibreFst W₂ W).op y) =
        D.Ψ.app (m₂ ≫ κ₂) hκ (A.map (Etale.fibreSnd W₂ W).op x) := by
      rw [D.Ψ.app_map (m₂ ≫ κ₂) hκ (Etale.fibreFst W₂ W) (m₂ ≫ k₂) hκ₂ (by rw [Category.assoc, hκf]) y,
        D.Ψ.app_map (m₂ ≫ κ₂) hκ (Etale.fibreSnd W₂ W) n hn (by rw [Category.assoc, hκs, hn₂]) x, e1]
    obtain ⟨W₄, c, w₄, hw₄, hc⟩ := D.isInverseImage'.eq_local W₃ _ _ Z₄ (m₂ ≫ κ₂) hκ e2 z₄
    -- Go back to a neighbourhood of `w₂`.
    obtain ⟨V₅, b₅, v₅, l₅, hl₅, hv₅, hb₅⟩ := exists_etale_lift κ₂ hκh c (m₂ z₄) w₄ (by
      rw [hw₄, Scheme.Hom.comp_apply])
    refine ⟨V₅, b₅ ≫ d₂, ⟨v₅, ?_⟩, ?_⟩
    · have h1 : (b₅ ≫ d₂).left v₅ = d₂.left (b₅.left v₅) := Scheme.Hom.comp_apply b₅.left d₂.left v₅
      rw [h1, hv₅, ← Scheme.Hom.comp_apply, hb₄, Scheme.Hom.comp_apply, hz₄, Scheme.Hom.comp_apply, hz₃, hzs]
    · have h5 : b₅.left ≫ V₂.hom = V₅.hom := MorphismProperty.Over.w b₅
      have hk₅ : (b₅.left ≫ k₂) ≫ W₂.hom = V₅.hom ≫ f := by rw [Category.assoc, hk₂, reassoc_of% h5]
      have hk₅' : (b₅.left ≫ d₂.left ≫ pullback.fst W.hom f) ≫ W.hom = V₅.hom ≫ f := by
        rw [Category.assoc, comp_fst_hom, reassoc_of% h5]
      have hκ₅ : (l₅ ≫ c.left) ≫ W₃.hom = V₅.hom ≫ f := by
        rw [hb₅, Category.assoc, hκh, reassoc_of% h5]
      have p1 : A'.map ((b₅ ≫ d₂) ≫ q).op s' = A'.map b₅.op (A'.map d₂.op (A'.map q.op s')) := by
        rw [Category.assoc, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      have p2 : A'.map b₅.op (D.Φ.app k₂ hk₂ y) = D.Φ.app (b₅.left ≫ k₂) hk₅ y := D.Φ.map_app k₂ hk₂ b₅ _ hk₅ rfl y
      have p3 := D.Φ.app_map (l₅ ≫ c.left) hκ₅ (Etale.fibreFst W₂ W) (b₅.left ≫ k₂) hk₅ (by
        rw [hb₅, Category.assoc, hκf]) y
      have p4 := D.Φ.app_map (l₅ ≫ c.left) hκ₅ (Etale.fibreSnd W₂ W) (b₅.left ≫ d₂.left ≫ pullback.fst W.hom f) hk₅' (by
        rw [hb₅, Category.assoc, hκs]) x
      have p5 := D.Φ.app_map l₅ hl₅ c (l₅ ≫ c.left) hκ₅ rfl (A.map (Etale.fibreFst W₂ W).op y)
      have p6 := D.Φ.app_map l₅ hl₅ c (l₅ ≫ c.left) hκ₅ rfl (A.map (Etale.fibreSnd W₂ W).op x)
      rw [p1, hy, p2, ← p3, ← p5, hc, p6, p4]
      exact app_congr D.Φ (Category.assoc _ _ _).symm _ _ x
  -- The open subset of `W`.
  obtain ⟨O, hO⟩ := exists_opens_of_saturated f W T hTo hsat
  have hWh : Etale W.hom := W.prop
  let W₀ : X.Etale := Etale.mk (O.ι ≫ W.hom)
  let j : W₀ ⟶ W := MorphismProperty.Over.homMk O.ι rfl
  have hj : j.left = O.ι := rfl
  have hv₀ : pullback.fst W.hom f (c₁.left v₁) ∈ O := (hO _).2 hmem
  refine ⟨W₀, j ≫ b, ⟨pullback.fst W.hom f (c₁.left v₁), hv₀⟩, A.map j.op x, ?_, ?_⟩
  · have h1 : (j ≫ b).left (⟨pullback.fst W.hom f (c₁.left v₁), hv₀⟩ : O.toScheme) =
        b.left (pullback.fst W.hom f (c₁.left v₁)) := Scheme.Hom.comp_apply j.left b.left _
    refine h1.trans ?_
    have h2 : c₁.left ≫ pullback.fst W.hom f ≫ b.left = a₁.left ≫ pullback.fst U.hom f := by
      rw [reassoc_of% hc₁, hkb]
    have h3 := congr($h2 v₁)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hv₁] at h3
    exact h3
  · intro Z k hk a ha
    have hkj : (k ≫ j.left) ≫ W.hom = Z.hom ≫ f := by
      rw [Category.assoc, MorphismProperty.Over.w j, hk]
    let c : Z ⟶ W' := Etale.toPullback (k ≫ j.left) hkj
    have hcf : c.left ≫ pullback.fst W.hom f = k ≫ j.left := Etale.toPullback_left_fst _ _
    have hcq : c ≫ q = a := by
      refine Etale.toPullback_hom_ext ?_
      have h1 : c.left ≫ q.left ≫ pullback.fst U.hom f = a.left ≫ pullback.fst U.hom f := by
        rw [hq, reassoc_of% hcf, ha]
        rfl
      exact (Category.assoc _ _ _).trans h1
    -- Check the equality near each point of `Z`.
    let S : Sieve Z :=
      { arrows := fun Y g => A'.map g.op (D.Φ.app k hk (A.map j.op x)) = A'.map g.op (A'.map a.op s')
        downward_closed := by
          intro Y Y' g hg h
          rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hg] }
    have hS : S ∈ X'.smallEtaleTopology Z := by
      refine (mem_smallEtaleTopology_iff _ _).2 fun z => ?_
      have hcz : c.left z ∈ T := by
        rw [← hO]
        have h1 : pullback.fst W.hom f (c.left z) = O.ι (k z) :=
          (Scheme.Hom.comp_apply c.left (pullback.fst W.hom f) z).symm.trans
            (congr($hcf z).trans (Scheme.Hom.comp_apply k j.left z))
        rw [h1]
        exact (k z).2
      obtain ⟨Z₆, a₆, ⟨z₆, hz₆⟩, h₆⟩ := hcz
      obtain ⟨Z₇, r, r', z₇, hr, hz₇, -⟩ := Etale.exists_fibreProd_of_left_eq c a₆ z z₆ hz₆.symm
      refine ⟨Z₇, r, z₇, ?_, hz₇⟩
      change A'.map r.op (D.Φ.app k hk (A.map j.op x)) = A'.map r.op (A'.map a.op s')
      have hrh : r.left ≫ Z.hom = Z₇.hom := MorphismProperty.Over.w r
      have hr'h : r'.left ≫ Z₆.hom = Z₇.hom := MorphismProperty.Over.w r'
      have hrl : r.left ≫ c.left = r'.left ≫ a₆.left := congrArg (fun t : Z₇ ⟶ W' => t.left) hr
      have hk₇ : (r.left ≫ k ≫ j.left) ≫ W.hom = Z₇.hom ≫ f := by
        rw [Category.assoc, hkj, reassoc_of% hrh]
      have q1 := D.Φ.app_map k hk j (k ≫ j.left) hkj rfl x
      have q2 := D.Φ.map_app (k ≫ j.left) hkj r (r.left ≫ k ≫ j.left) hk₇ rfl x
      have q3 := D.Φ.map_app (a₆.left ≫ pullback.fst W.hom f) (comp_fst_hom a₆) r' (r.left ≫ k ≫ j.left) hk₇ (by
        rw [← Category.assoc, ← hrl, Category.assoc, hcf]) x
      rw [q1, q2, ← q3, ← h₆, ← Functor.map_comp_apply, ← op_comp, ← Category.assoc, ← hr, Category.assoc, hcq,
        op_comp, Functor.map_comp_apply]
    exact (hA' _ hS).isSeparatedFor.ext fun Y g hg => hg

omit [UniversallySubmersive f] in
/-- VIII.9.2, injectivity: for a surjective `f`, two sections of `A` with the same inverse image on `X'` are equal. -/
theorem InverseImageData.injective [Surjective f] (hA : Presieve.IsSheaf X.smallEtaleTopology A) {W : X.Etale}
    (x y : A.obj (op W)) (h : D.Φ.app (V := (Etale.pullback f).obj W) (pullback.fst W.hom f) (fst_hom W) x =
      D.Φ.app (V := (Etale.pullback f).obj W) (pullback.fst W.hom f) (fst_hom W) y) : x = y := by
  let S : Sieve W :=
    { arrows := fun Y g => A.map g.op x = A.map g.op y
      downward_closed := by
        intro Y Y' g hg l
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hg] }
  have hS : S ∈ X.smallEtaleTopology W := by
    refine (mem_smallEtaleTopology_iff _ _).2 fun w => ?_
    obtain ⟨v, hv⟩ := (pullback.fst W.hom f).surjective w
    obtain ⟨W', b, w', hw', hb⟩ := D.isInverseImage.eq_local W x y _ _ _ h v
    exact ⟨W', b, w', hb, hw'.trans hv⟩
  exact (hA _ hS).isSeparatedFor.ext fun Y g hg => hg

include hA' in
/-- VIII.9.2: let `f : X' ⟶ X` be universally submersive, and let `A'` and `A''` be the inverse images of the sheaf `A` on `X'` and
on `X'' = X' ×_X X'`. Let `U` be étale over `X`. A section of `A'` over `U ×_X X'` whose two inverse images in `A''` are equal
comes from exactly one section of `A` over `U`. (SGA says this for `U = X`; its 9.1 is the general case.) -/
theorem InverseImageData.existsUnique_section (hA : Presieve.IsSheaf X.smallEtaleTopology A) {U : X.Etale}
    {s' : A'.obj (op ((Etale.pullback f).obj U))} (hs : D.Compatible U s') :
    ∃! s : A.obj (op U), D.Φ.app (V := (Etale.pullback f).obj U) (pullback.fst U.hom f) (fst_hom U) s = s' := by
  have hsurj : Surjective f := inferInstance
  choose W b w t hw ht using fun v => InverseImageData.exists_near hA' hs v
  have hcov : Sieve.generate (Presieve.ofArrows W b) ∈ X.smallEtaleTopology U := by
    refine (mem_smallEtaleTopology_iff _ _).2 fun u => ?_
    obtain ⟨v, hv⟩ := (pullback.fst U.hom f).surjective u
    exact ⟨W v, b v, w v, Sieve.le_generate _ _ _ (Presieve.ofArrows.mk v), (hw v).trans hv⟩
  -- The local sections are compatible.
  have key : ∀ (v : ((Etale.pullback f).obj U).left) {Z : X.Etale} (g : Z ⟶ W v) (c : Z ⟶ U), g ≫ b v = c →
      D.Φ.app (V := (Etale.pullback f).obj Z) (pullback.fst Z.hom f) (fst_hom Z) (A.map g.op (t v)) =
        A'.map ((Etale.pullback f).map c).op s' := by
    intro v Z g c hc
    have h1 : (pullback.fst Z.hom f ≫ g.left) ≫ (W v).hom = ((Etale.pullback f).obj Z).hom ≫ f := by
      rw [Category.assoc, MorphismProperty.Over.w g, fst_hom]
    have h2 : ((Etale.pullback f).map c).left ≫ pullback.fst U.hom f = (pullback.fst Z.hom f ≫ g.left) ≫ (b v).left := by
      have h3 : c.left = g.left ≫ (b v).left := congrArg (fun r : Z ⟶ U => r.left) hc.symm
      refine (Etale.pullback_map_left_fst f c).trans ?_
      rw [h3, Category.assoc]
    exact (D.Φ.app_map (V := (Etale.pullback f).obj Z) (pullback.fst Z.hom f) (fst_hom Z) g
      (pullback.fst Z.hom f ≫ g.left) h1 rfl (t v)).trans
        (ht v (Z := (Etale.pullback f).obj Z) (pullback.fst Z.hom f ≫ g.left) h1 ((Etale.pullback f).map c) h2)
  have hcomp : Presieve.Arrows.Compatible A b t := by
    intro v v' Z g g' hg
    exact D.injective hA _ _ ((key v g _ rfl).trans (key v' g' _ hg.symm).symm)
  obtain ⟨s, hs', -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 ((Presieve.isSheafFor_iff_generate _).2 (hA _ hcov)) t hcomp
  have hex : D.Φ.app (V := (Etale.pullback f).obj U) (pullback.fst U.hom f) (fst_hom U) s = s' := by
    -- Check the equality near each point.
    let S : Sieve ((Etale.pullback f).obj U) :=
      { arrows := fun Y g => A'.map g.op (D.Φ.app (V := (Etale.pullback f).obj U) (pullback.fst U.hom f) (fst_hom U) s) =
          A'.map g.op s'
        downward_closed := by
          intro Y Y' g hg l
          rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hg] }
    have hS : S ∈ X'.smallEtaleTopology ((Etale.pullback f).obj U) := by
      refine (mem_smallEtaleTopology_iff _ _).2 fun v => ?_
      obtain ⟨Z, c, z, l, hl, hz, hlc⟩ := exists_etale_lift (m := f) (Z := (Etale.pullback f).obj U)
        (pullback.fst U.hom f) (fst_hom U) (b v) v (w v) (hw v)
      refine ⟨Z, c, z, ?_, hz⟩
      have h1 := D.Φ.map_app (pullback.fst U.hom f) (fst_hom U) c (c.left ≫ pullback.fst U.hom f) (comp_fst_hom c) rfl s
      have hlb : (l ≫ (b v).left) ≫ U.hom = Z.hom ≫ f := by rw [hlc, comp_fst_hom]
      have h2 := D.Φ.app_map l hl (b v) (l ≫ (b v).left) hlb rfl s
      have h3 := app_congr D.Φ hlc hlb (comp_fst_hom c) s
      change A'.map c.op _ = A'.map c.op s'
      rw [h1, ← h3, ← h2, hs' v]
      exact ht v l hl c hlc.symm
    exact (hA' _ hS).isSeparatedFor.ext fun Y g hg => hg
  exact ⟨s, hex, fun y hy => D.injective hA _ _ (hy.trans hex.symm)⟩

/-! ### Maps of sheaves -/

variable {B : X.Etaleᵒᵖ ⥤ Type w} {B' : X'.Etaleᵒᵖ ⥤ Type w} {B'' : (pullback f f).Etaleᵒᵖ ⥤ Type w}

/-- VIII.9.1, second part: let `f : X' ⟶ X` be universally submersive, and let `A` and `B` be étale sheaves on `X`, with inverse
images `A'`, `B'` on `X'` and `A''`, `B''` on `X'' = X' ×_X X'`. Let `u' : A' ⟶ B'` be a map whose two inverse images are the
same map `u'' : A'' ⟶ B''`. Then `u'` comes from exactly one map `A ⟶ B`. So the functor from the sheaves on `X` to the sheaves
on `X'` with descent data is fully faithful. -/
theorem existsUnique_hom (DA : InverseImageData f A A' A'') (DB : InverseImageData f B B' B'')
    (hB : Presieve.IsSheaf X.smallEtaleTopology B) (hB' : Presieve.IsSheaf X'.smallEtaleTopology B') (u' : A' ⟶ B')
    (u'' : A'' ⟶ B'')
    (h₁ : ∀ {V : X'.Etale} {Z : (pullback f f).Etale} (k : Z.left ⟶ V.left) (hk : k ≫ V.hom = Z.hom ≫ pullback.fst f f)
      (x : A'.obj (op V)), DB.Θ₁.app k hk (u'.app _ x) = u''.app _ (DA.Θ₁.app k hk x))
    (h₂ : ∀ {V : X'.Etale} {Z : (pullback f f).Etale} (k : Z.left ⟶ V.left) (hk : k ≫ V.hom = Z.hom ≫ pullback.snd f f)
      (x : A'.obj (op V)), DB.Θ₂.app k hk (u'.app _ x) = u''.app _ (DA.Θ₂.app k hk x)) :
    ∃! φ : A ⟶ B, ∀ {W : X.Etale} {V : X'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ f) (x : A.obj (op W)),
      DB.Φ.app k hk (φ.app _ x) = u'.app _ (DA.Φ.app k hk x) := by
  have hsurj : Surjective f := inferInstance
  -- The section of `B` defined by a section of `A`.
  have hcompat : ∀ (U : X.Etale) (x : A.obj (op U)), DB.Compatible U
      (u'.app _ (DA.Φ.app (V := (Etale.pullback f).obj U) (pullback.fst U.hom f) (fst_hom U) x)) := by
    intro U x Z k₁ k₂ hk₁ hk₂ hk
    have e₁ : (k₁ ≫ pullback.fst U.hom f) ≫ U.hom = Z.hom ≫ pullback.fst f f ≫ f := by
      rw [Category.assoc, fst_hom, reassoc_of% hk₁]
    have e₂ : (k₂ ≫ pullback.fst U.hom f) ≫ U.hom = Z.hom ≫ pullback.fst f f ≫ f := by
      rw [Category.assoc, fst_hom, reassoc_of% hk₂, pullback.condition]
    rw [h₁, h₂, DA.comp₁ _ _ k₁ hk₁ _ e₁ rfl x, DA.comp₂ _ _ k₂ hk₂ _ e₂ rfl x, app_congr DA.Ψ hk e₁ e₂ x]
  choose φ hφ hφu using fun (U : X.Etale) (x : A.obj (op U)) =>
    InverseImageData.existsUnique_section hB' hB (hcompat U x)
  have hnat : ∀ {U W : X.Etale} (g : W ⟶ U) (x : A.obj (op U)), φ W (A.map g.op x) = B.map g.op (φ U x) := by
    intro U W g x
    refine (hφu W (A.map g.op x) _ ?_).symm
    have e₁ : (pullback.fst W.hom f ≫ g.left) ≫ U.hom = ((Etale.pullback f).obj W).hom ≫ f := by
      rw [Category.assoc, MorphismProperty.Over.w g, fst_hom]
    have e₂ : ((Etale.pullback f).map g).left ≫ pullback.fst U.hom f = pullback.fst W.hom f ≫ g.left :=
      Etale.pullback_map_left_fst f g
    have o1 := DB.Φ.app_map (V := (Etale.pullback f).obj W) (pullback.fst W.hom f) (fst_hom W) g _ e₁ rfl (φ U x)
    have o2 := DB.Φ.map_app (pullback.fst U.hom f) (fst_hom U) ((Etale.pullback f).map g) _ e₁ e₂ (φ U x)
    have o3 := DA.Φ.app_map (V := (Etale.pullback f).obj W) (pullback.fst W.hom f) (fst_hom W) g _ e₁ rfl x
    have o4 := DA.Φ.map_app (pullback.fst U.hom f) (fst_hom U) ((Etale.pullback f).map g) _ e₁ e₂ x
    have o5 := congrArg (fun r => (ConcreteCategory.hom r) (DA.Φ.app (V := (Etale.pullback f).obj U)
      (pullback.fst U.hom f) (fst_hom U) x)) (u'.naturality ((Etale.pullback f).map g).op)
    refine o1.trans (o2.symm.trans ((congrArg _ (hφ U x)).trans ?_))
    refine o5.symm.trans (congrArg (u'.app _) ?_)
    exact o4.trans o3.symm
  let Φ₀ : A ⟶ B :=
    { app := fun W => ↾fun x => φ W.unop x
      naturality := fun U W g => by
        ext x
        exact hnat g.unop x }
  refine ⟨Φ₀, fun {W V} k hk x => ?_, fun ψ hψ => ?_⟩
  · -- An arrow `V ⟶ W` goes through `W ×_X X'`.
    let c : V ⟶ (Etale.pullback f).obj W := Etale.toPullback k hk
    have hc : c.left ≫ pullback.fst W.hom f = k := Etale.toPullback_left_fst k hk
    have o1 := DB.Φ.map_app (pullback.fst W.hom f) (fst_hom W) c k hk hc (φ W x)
    have o2 := DA.Φ.map_app (pullback.fst W.hom f) (fst_hom W) c k hk hc x
    have o3 := congrArg (fun r => (ConcreteCategory.hom r) (DA.Φ.app (V := (Etale.pullback f).obj W)
      (pullback.fst W.hom f) (fst_hom W) x)) (u'.naturality c.op)
    refine o1.symm.trans ((congrArg _ (hφ W x)).trans (o3.symm.trans ?_))
    exact congrArg (u'.app _) o2
  · ext W x
    refine hφu W.unop x _ ?_
    exact hψ (V := (Etale.pullback f).obj W.unop) (pullback.fst W.unop.hom f) (fst_hom W.unop) x

end Sections

end SGA.SGA4.ExposeVIII
