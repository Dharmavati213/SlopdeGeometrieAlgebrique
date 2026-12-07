/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageGroup
import SGA.Foundations.Etale.InverseImagePair
import SGA.Foundations.Etale.InverseImageRestrict

/-!
# Maps of sections along a morphism of schemes

Let `m : T' ⟶ T` be a morphism, `A` a presheaf on the étale site of `T` and `A'` one on that of `T'`. A `SectionMap m A A'`
gives a map `A(W) → A'(V)` for every commutative square `V → W`, `T' → T` with `V` étale over `T'` and `W` étale over `T`.
This is the same as a map from `A` to the direct image of `A'`, but composites and restrictions to étale schemes need no
computation with fibre products.

* `SectionMap.comp`, `SectionMap.restrict`: composites, and restrictions to étale schemes.
* `SectionMap.IsInverseImage`: `A'` is the inverse image of `A` (as in `Scheme.IsInverseImageMap`). It passes to
  composites and restrictions.
* `SectionMap.exists_torsor`, `nonempty_torsorIso`, `exists_desc`: existence, uniqueness and transitivity of the inverse image
  of a torsor.
-/

universe w u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {T T' T'' : Scheme.{u}}

/-- The map from `V` to the inverse image of `W` defined by a map `V ⟶ W` over `T' ⟶ T`. -/
def Etale.toPullback {m : T' ⟶ T} {W : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) :
    V ⟶ (Etale.pullback m).obj W :=
  MorphismProperty.Over.homMk (pullback.lift k V.hom hk) (pullback.lift_snd _ _ _)

lemma Etale.toPullback_left_fst {m : T' ⟶ T} {W : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = V.hom ≫ m) : (Etale.toPullback k hk).left ≫ pullback.fst W.hom m = k :=
  pullback.lift_fst _ _ _

lemma Etale.toPullback_hom_ext {m : T' ⟶ T} {W : T.Etale} {V : T'.Etale} {a b : V ⟶ (Etale.pullback m).obj W}
    (h : a.left ≫ pullback.fst W.hom m = b.left ≫ pullback.fst W.hom m) : a = b :=
  MorphismProperty.Over.Hom.ext (pullback.hom_ext h
    ((MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm))

/-- A map of sections along `m : T' ⟶ T`: a map `A(W) → A'(V)` for every `k : V ⟶ W` over `m`, compatible with
restrictions. -/
structure SectionMap (m : T' ⟶ T) (A : T.Etaleᵒᵖ ⥤ Type w) (A' : T'.Etaleᵒᵖ ⥤ Type w) where
  /-- The map `A(W) → A'(V)`. -/
  app {W : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) : A.obj (op W) → A'.obj (op V)
  map_app {W : T.Etale} {V V' : T'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (a : V' ⟶ V)
    (k' : V'.left ⟶ W.left) (hk' : k' ≫ W.hom = V'.hom ≫ m) (h : a.left ≫ k = k') (x : A.obj (op W)) :
    A'.map a.op (app k hk x) = app k' hk' x
  app_map {W W' : T.Etale} {V : T'.Etale} (k : V.left ⟶ W'.left) (hk : k ≫ W'.hom = V.hom ≫ m) (b : W' ⟶ W)
    (k' : V.left ⟶ W.left) (hk' : k' ≫ W.hom = V.hom ≫ m) (h : k ≫ b.left = k') (x : A.obj (op W)) :
    app k hk (A.map b.op x) = app k' hk' x

namespace SectionMap

variable {m : T' ⟶ T} {m' : T'' ⟶ T'} {A B : T.Etaleᵒᵖ ⥤ Type w} {A' B' : T'.Etaleᵒᵖ ⥤ Type w} {A'' : T''.Etaleᵒᵖ ⥤ Type w}

/-- A family of maps `A(W) → A'(W ×_T T')` compatible with restrictions defines a map of sections. -/
def ofFamily (α : ∀ W : T.Etale, A.obj (op W) → A'.obj (op ((Etale.pullback m).obj W)))
    (hα : ∀ ⦃W W' : T.Etale⦄ (φ : W' ⟶ W) (x : A.obj (op W)),
      A'.map ((Etale.pullback m).map φ).op (α W x) = α W' (A.map φ.op x)) : SectionMap m A A' where
  app k hk x := A'.map (Etale.toPullback k hk).op (α _ x)
  map_app k hk a k' hk' h x := by
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 3
    refine congrArg Quiver.Hom.op (Etale.toPullback_hom_ext ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (a.left ≫ ·) (Etale.toPullback_left_fst k hk)).trans ?_)
    exact h.trans (Etale.toPullback_left_fst k' hk').symm
  app_map k hk b k' hk' h x := by
    rw [← hα, ← Functor.map_comp_apply, ← op_comp]
    congr 3
    refine congrArg Quiver.Hom.op (Etale.toPullback_hom_ext ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Etale.pullback_map_left_fst m b)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.left) (Etale.toPullback_left_fst k hk)).trans ?_)
    exact h.trans (Etale.toPullback_left_fst k' hk').symm

lemma ofFamily_app (α : ∀ W : T.Etale, A.obj (op W) → A'.obj (op ((Etale.pullback m).obj W)))
    (hα : ∀ ⦃W W' : T.Etale⦄ (φ : W' ⟶ W) (x : A.obj (op W)),
      A'.map ((Etale.pullback m).map φ).op (α W x) = α W' (A.map φ.op x)) {W : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = V.hom ≫ m) (a : V ⟶ (Etale.pullback m).obj W) (ha : a.left ≫ pullback.fst W.hom m = k) (x : A.obj (op W)) :
    (ofFamily α hα).app k hk x = A'.map a.op (α W x) := by
  have h : Etale.toPullback k hk = a := Etale.toPullback_hom_ext ((Etale.toPullback_left_fst k hk).trans ha.symm)
  exact congrArg (fun r : V ⟶ (Etale.pullback m).obj W ↦ A'.map r.op (α W x)) h

lemma ofFamily_app_fst (α : ∀ W : T.Etale, A.obj (op W) → A'.obj (op ((Etale.pullback m).obj W)))
    (hα : ∀ ⦃W W' : T.Etale⦄ (φ : W' ⟶ W) (x : A.obj (op W)),
      A'.map ((Etale.pullback m).map φ).op (α W x) = α W' (A.map φ.op x)) (W : T.Etale) (x : A.obj (op W)) :
    (ofFamily α hα).app (V := (Etale.pullback m).obj W) (pullback.fst W.hom m) pullback.condition x = α W x := by
  refine (ofFamily_app α hα _ _ (𝟙 _) (Category.id_comp _) x).trans ?_
  rw [op_id]
  exact FunctorToTypes.map_id_apply _ _

/-- The maps `A(W) → A'(W ×_T T')` of a map of sections. -/
def family (Φ : SectionMap m A A') (W : T.Etale) (x : A.obj (op W)) : A'.obj (op ((Etale.pullback m).obj W)) :=
  Φ.app (V := (Etale.pullback m).obj W) (pullback.fst W.hom m) pullback.condition x

lemma family_naturality (Φ : SectionMap m A A') ⦃W W' : T.Etale⦄ (φ : W' ⟶ W) (x : A.obj (op W)) :
    A'.map ((Etale.pullback m).map φ).op (Φ.family W x) = Φ.family W' (A.map φ.op x) := by
  have h₁ : pullback.fst W'.hom m ≫ φ.left ≫ W.hom = pullback.snd W'.hom m ≫ m := by
    rw [MorphismProperty.Over.w φ, pullback.condition]
  refine (Φ.map_app _ _ _ (pullback.fst W'.hom m ≫ φ.left) ((Category.assoc _ _ _).trans h₁) ?_ x).trans ?_
  · exact Etale.pullback_map_left_fst m φ
  · exact (Φ.app_map _ _ φ _ _ rfl x).symm

lemma map_family (Φ : SectionMap m A A') {W : T.Etale} {V : T'.Etale} (a : V ⟶ (Etale.pullback m).obj W)
    (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (h : a.left ≫ pullback.fst W.hom m = k) (x : A.obj (op W)) :
    A'.map a.op (Φ.family W x) = Φ.app k hk x :=
  Φ.map_app _ _ a k hk h x

/-- `A'` is the inverse image of `A`: see `Scheme.IsInverseImageMap`. -/
structure IsInverseImage (Φ : SectionMap m A A') : Prop where
  exists_local (V : T'.Etale) (x' : A'.obj (op V)) (v : V.left) :
    ∃ (V' : T'.Etale) (a : V' ⟶ V) (W : T.Etale) (k : V'.left ⟶ W.left) (hk : k ≫ W.hom = V'.hom ≫ m) (x : A.obj (op W)),
      v ∈ Set.range a.left ∧ A'.map a.op x' = Φ.app k hk x
  eq_local (W : T.Etale) (x y : A.obj (op W)) (V : T'.Etale) (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m)
    (h : Φ.app k hk x = Φ.app k hk y) (v : V.left) :
    ∃ (W' : T.Etale) (b : W' ⟶ W) (w : W'.left), b.left w = k v ∧ A.map b.op x = A.map b.op y

lemma IsInverseImage.isInverseImageMap {A : T.Etaleᵒᵖ ⥤ Type u} {A' : T'.Etaleᵒᵖ ⥤ Type u} {Φ : SectionMap m A A'}
    (H : Φ.IsInverseImage) : IsInverseImageMap m A A' Φ.family where
  naturality := Φ.family_naturality
  exists_local V x' v := by
    obtain ⟨V', a, W, k, hk, x, hv, hx⟩ := H.exists_local V x' v
    refine ⟨V', a, W, Etale.toPullback k hk, x, hv, hx.trans ?_⟩
    exact (Φ.map_family _ k hk (Etale.toPullback_left_fst k hk) x).symm
  eq_local W x y V a h v := by
    have hw : (a.left ≫ pullback.fst W.hom m) ≫ W.hom = V.hom ≫ m := by
      have h₁ : a.left ≫ pullback.snd W.hom m = V.hom := MorphismProperty.Over.w a
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
    rw [Φ.map_family a _ hw rfl, Φ.map_family a _ hw rfl] at h
    obtain ⟨W', b, w, hw, hb⟩ := H.eq_local W x y V _ _ h v
    exact ⟨W', b, w, hw.trans (Scheme.Hom.comp_apply _ _ _), hb⟩

lemma isInverseImage_ofFamily {A : T.Etaleᵒᵖ ⥤ Type u} {A' : T'.Etaleᵒᵖ ⥤ Type u}
    {α : ∀ W : T.Etale, A.obj (op W) → A'.obj (op ((Etale.pullback m).obj W))} (H : IsInverseImageMap m A A' α) :
    (ofFamily α H.naturality).IsInverseImage where
  exists_local V x' v := by
    obtain ⟨V', a, W, k, x, hv, hx⟩ := H.exists_local V x' v
    have hw : (k.left ≫ pullback.fst W.hom m) ≫ W.hom = V'.hom ≫ m := by
      have h₁ : k.left ≫ pullback.snd W.hom m = V'.hom := MorphismProperty.Over.w k
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
    exact ⟨V', a, W, _, hw, x, hv, hx.trans (ofFamily_app α H.naturality _ hw k rfl x).symm⟩
  eq_local W x y V k hk h v := by
    obtain ⟨W', b, w, hw, hb⟩ := H.eq_local W x y V (Etale.toPullback k hk) h v
    refine ⟨W', b, w, hw.trans ?_, hb⟩
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans congr($(Etale.toPullback_left_fst k hk) v)

/-- The composite of two maps of sections, along a morphism `t` equal to the composite. -/
def comp (Φ : SectionMap m A A') (Φ' : SectionMap m' A' A'') (t : T'' ⟶ T) (ht : m' ≫ m = t) : SectionMap t A A'' where
  app {W V} k hk x := Φ'.app (W := (Etale.pullback m).obj W)
    (pullback.lift k (V.hom ≫ m') (by rw [hk, Category.assoc, ht])) (pullback.lift_snd _ _ _) (Φ.family W x)
  map_app {W V V'} k hk a k' hk' h x := by
    refine Φ'.map_app _ _ a _ _ (pullback.hom_ext ?_ ?_) _
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, h]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, MorphismProperty.Over.w a]
  app_map {W W' V} k hk b k' hk' h x := by
    rw [← Φ.family_naturality b x]
    refine Φ'.app_map _ _ _ _ _ (pullback.hom_ext ?_ ?_) _
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Etale.pullback_map_left_fst m b)).trans ?_)
      rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst, h]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Etale.pullback_map_left_snd m b)).trans ?_)
      rw [pullback.lift_snd, pullback.lift_snd]

/-- The composite, computed with any intermediate étale scheme. -/
lemma comp_app (Φ : SectionMap m A A') (Φ' : SectionMap m' A' A'') (t : T'' ⟶ T) (ht : m' ≫ m = t) {W : T.Etale} {V : T'.Etale}
    {N : T''.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (l : N.left ⟶ V.left) (hl : l ≫ V.hom = N.hom ≫ m')
    (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ t) (h : l ≫ k = j) (x : A.obj (op W)) :
    (Φ.comp Φ' t ht).app j hj x = Φ'.app l hl (Φ.app k hk x) := by
  rw [← Φ.map_family (Etale.toPullback k hk) k hk (Etale.toPullback_left_fst k hk) x]
  refine (Φ'.app_map l hl _ _ _ (pullback.hom_ext ?_ ?_) _).symm
  · rw [Category.assoc, Etale.toPullback_left_fst, h, pullback.lift_fst]
  · rw [pullback.lift_snd, ← hl, Category.assoc]
    congr 1
    exact pullback.lift_snd _ _ _

/-- A composite of inverse images is an inverse image. -/
theorem IsInverseImage.comp {Φ : SectionMap m A A'} {Φ' : SectionMap m' A' A''} (H : Φ.IsInverseImage) (H' : Φ'.IsInverseImage)
    (t : T'' ⟶ T) (ht : m' ≫ m = t) : (Φ.comp Φ' t ht).IsInverseImage where
  exists_local N x'' n := by
    obtain ⟨N₁, a, V, l, hl, x', ⟨n₁, rfl⟩, hx'⟩ := H'.exists_local N x'' n
    obtain ⟨V₁, b, W, k, hk, x, ⟨v₁, hv₁⟩, hx⟩ := H.exists_local V x' (l n₁)
    obtain ⟨z, hz₁, -⟩ := Pullback.exists_preimage_pullback (f := l) (g := b.left) n₁ v₁ hv₁.symm
    have hN₁ : Etale N₁.hom := N₁.prop
    have hb : Etale b.left := by
      have hV : Etale V.hom := V.prop
      have hV₁ : Etale V₁.hom := V₁.prop
      have h₁ : Etale (b.left ≫ V.hom) := by rw [MorphismProperty.Over.w b]; exact hV₁
      exact Etale.of_comp b.left V.hom
    let N₂ : T''.Etale := Etale.mk (pullback.fst l b.left ≫ N₁.hom)
    let c : N₂ ⟶ N₁ := MorphismProperty.Over.homMk (pullback.fst l b.left) rfl
    have hl₂ : pullback.snd l b.left ≫ V₁.hom = N₂.hom ≫ m' := by
      change _ = (pullback.fst l b.left ≫ N₁.hom) ≫ m'
      rw [Category.assoc, ← hl, pullback.condition_assoc, MorphismProperty.Over.w b]
    have hj : (pullback.snd l b.left ≫ k) ≫ W.hom = N₂.hom ≫ t := by
      rw [Category.assoc, hk, reassoc_of% hl₂, ht]
    refine ⟨N₂, c ≫ a, W, pullback.snd l b.left ≫ k, hj, x, ⟨z, ?_⟩, ?_⟩
    · exact (Scheme.Hom.comp_apply c.left a.left z).trans (congrArg _ hz₁)
    · have hc : (pullback.snd l b.left ≫ b.left) ≫ V.hom = N₂.hom ≫ m' :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (MorphismProperty.Over.w b)).trans hl₂)
      have h₁ : A''.map (c ≫ a).op x'' = A''.map c.op (A''.map a.op x'') := by
        rw [op_comp, Functor.map_comp_apply]
      have h₂ : c.left ≫ l = pullback.snd l b.left ≫ b.left := pullback.condition
      refine h₁.trans ((congrArg _ hx').trans ?_)
      refine (Φ'.map_app l hl c _ hc h₂ x').trans ?_
      refine (Φ'.app_map (V := N₂) (pullback.snd l b.left) hl₂ b _ hc rfl x').symm.trans ?_
      refine (congrArg (Φ'.app (V := N₂) (pullback.snd l b.left) hl₂) hx).trans ?_
      exact (Φ.comp_app Φ' t ht k hk (V := V₁) (N := N₂) (pullback.snd l b.left) hl₂ _ hj rfl x).symm
  eq_local W x y N j hj h n := by
    obtain ⟨V₁, b, v₁, hv₁, hb⟩ := H'.eq_local ((Etale.pullback m).obj W) (Φ.family W x) (Φ.family W y) N
      (pullback.lift j (N.hom ≫ m') (by rw [hj, Category.assoc, ht])) (pullback.lift_snd _ _ _) h n
    have hk₁ : (b.left ≫ pullback.fst W.hom m) ≫ W.hom = V₁.hom ≫ m := by
      have h₁ : b.left ≫ pullback.snd W.hom m = V₁.hom := MorphismProperty.Over.w b
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
    rw [Φ.map_family b _ hk₁ rfl, Φ.map_family b _ hk₁ rfl] at hb
    obtain ⟨W₁, c, w, hw, hc⟩ := H.eq_local W x y V₁ _ hk₁ hb v₁
    refine ⟨W₁, c, w, hw.trans ?_, hc⟩
    refine (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ hv₁).trans ?_)
    refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
    exact congr($(pullback.lift_fst j (N.hom ≫ m') (by rw [hj, Category.assoc, ht])) n)

/-- The restriction of a map of sections to schemes étale over `T` and `T'`. -/
def restrict (Φ : SectionMap m A A') {T₁ T'₁ : Scheme.{u}} (e : T₁ ⟶ T) [Etale e] (e' : T'₁ ⟶ T') [Etale e'] (m₁ : T'₁ ⟶ T₁)
    (hm₁ : m₁ ≫ e = e' ≫ m) : SectionMap m₁ ((Etale.map e).op ⋙ A) ((Etale.map e').op ⋙ A') where
  app {W V} k hk x := Φ.app (W := (Etale.map e).obj W) (V := (Etale.map e').obj V) k (by
    change k ≫ W.hom ≫ e = (V.hom ≫ e') ≫ m
    rw [reassoc_of% hk, hm₁, Category.assoc]) x
  map_app k hk a k' hk' h x := Φ.map_app _ _ ((Etale.map e').map a) _ _ h x
  app_map k hk b k' hk' h x := Φ.app_map _ _ ((Etale.map e).map b) _ _ h x

/-- The restriction of an inverse image is an inverse image. -/
theorem IsInverseImage.restrict {Φ : SectionMap m A A'} (H : Φ.IsInverseImage) {T₁ T'₁ : Scheme.{u}} (e : T₁ ⟶ T) [Etale e]
    (e' : T'₁ ⟶ T') [Etale e'] (m₁ : T'₁ ⟶ T₁) (hm₁ : m₁ ≫ e = e' ≫ m) : (Φ.restrict e e' m₁ hm₁).IsInverseImage where
  exists_local V x' v := by
    obtain ⟨N, a, W, k, hk, x, ⟨n, hn⟩, hx⟩ := H.exists_local ((Etale.map e').obj V) x' v
    have hV : Etale V.hom := V.prop
    have hae : Etale a.left := by
      have h₁ : Etale ((Etale.map e').obj V).hom := ((Etale.map e').obj V).prop
      have hN : Etale N.hom := N.prop
      have h₂ : Etale (a.left ≫ ((Etale.map e').obj V).hom) := by rw [MorphismProperty.Over.w a]; exact hN
      exact Etale.of_comp a.left ((Etale.map e').obj V).hom
    let av : N.left ⟶ V.left := a.left
    have hav : Etale av := hae
    let V' : T'₁.Etale := Etale.mk (av ≫ V.hom)
    let a' : V' ⟶ V := MorphismProperty.Over.homMk av rfl
    have hN : N.hom = (av ≫ V.hom) ≫ e' := (MorphismProperty.Over.w a).symm.trans (Category.assoc _ _ _).symm
    let W₁ : T₁.Etale := (Etale.pullback e).obj W
    have hkl : k ≫ W.hom = ((av ≫ V.hom) ≫ m₁) ≫ e := by
      rw [hk, hN, Category.assoc _ m₁, hm₁, Category.assoc _ e']
    let k' : V'.left ⟶ W₁.left := pullback.lift k ((av ≫ V.hom) ≫ m₁) hkl
    have hk' : k' ≫ W₁.hom = V'.hom ≫ m₁ := pullback.lift_snd _ _ _
    let c : (Etale.map e).obj W₁ ⟶ W := MorphismProperty.Over.homMk (pullback.fst W.hom e) pullback.condition
    let j : (Etale.map e').obj V' ⟶ N := MorphismProperty.Over.homMk (𝟙 N.left) ((Category.id_comp _).trans hN)
    refine ⟨V', a', W₁, k', hk', A.map c.op x, ⟨n, hn⟩, ?_⟩
    have hj : (Etale.map e').map a' = j ≫ a := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    have h₁ : A'.map ((Etale.map e').map a').op x' = A'.map j.op (A'.map a.op x') := by
      rw [hj, op_comp, Functor.map_comp_apply]
    refine h₁.trans ((congrArg (A'.map j.op) hx).trans ?_)
    have hc : (k' ≫ pullback.fst W.hom e) ≫ W.hom = ((Etale.map e').obj V').hom ≫ m := by
      have h₂ : k' ≫ pullback.fst W.hom e = k := pullback.lift_fst _ _ _
      rw [h₂, hk, hN]
      rfl
    have hk'' : k' ≫ ((Etale.map e).obj W₁).hom = ((Etale.map e').obj V').hom ≫ m := by
      change k' ≫ pullback.snd W.hom e ≫ e = _
      rw [← hc, Category.assoc, pullback.condition]
    have h₃ : j.left ≫ k = k' ≫ pullback.fst W.hom e := (Category.id_comp k).trans (pullback.lift_fst _ _ _).symm
    have h₄ := Φ.app_map (W := W) (W' := (Etale.map e).obj W₁) (V := (Etale.map e').obj V') k' hk'' c
      (k' ≫ pullback.fst W.hom e) hc rfl x
    exact (Φ.map_app k hk j _ hc h₃ x).trans h₄.symm
  eq_local W x y V k hk h v := by
    obtain ⟨W', b, w, hw, hb⟩ := H.eq_local ((Etale.map e).obj W) x y ((Etale.map e').obj V) k _ h v
    have hbe : Etale b.left := by
      have h₁ : Etale ((Etale.map e).obj W).hom := ((Etale.map e).obj W).prop
      have hW' : Etale W'.hom := W'.prop
      have h₂ : Etale (b.left ≫ ((Etale.map e).obj W).hom) := by rw [MorphismProperty.Over.w b]; exact hW'
      exact Etale.of_comp b.left ((Etale.map e).obj W).hom
    have hWe : Etale W.hom := W.prop
    let bv : W'.left ⟶ W.left := b.left
    have hbv : Etale bv := hbe
    let W₁ : T₁.Etale := Etale.mk (bv ≫ W.hom)
    let b' : W₁ ⟶ W := MorphismProperty.Over.homMk bv rfl
    let j : (Etale.map e).obj W₁ ⟶ W' := MorphismProperty.Over.homMk (𝟙 W'.left)
      ((Category.id_comp _).trans ((MorphismProperty.Over.w b).symm.trans (Category.assoc _ _ _).symm))
    have hj : (Etale.map e).map b' = j ≫ b := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    refine ⟨W₁, b', w, hw, ?_⟩
    change A.map ((Etale.map e).map b').op x = A.map ((Etale.map e).map b').op y
    rw [hj, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hb]

/-- The restriction of a map of sections to a scheme étale over `T`, for a morphism that factors through it. -/
def restrictSource (Φ : SectionMap m A A') {T₁ : Scheme.{u}} (e : T₁ ⟶ T) [Etale e] (m₁ : T' ⟶ T₁) (hm₁ : m₁ ≫ e = m) :
    SectionMap m₁ ((Etale.map e).op ⋙ A) A' where
  app {W V} k hk x := Φ.app (W := (Etale.map e).obj W) k (by
    change k ≫ W.hom ≫ e = V.hom ≫ m
    rw [reassoc_of% hk, hm₁]) x
  map_app k hk a k' hk' h x := Φ.map_app _ _ a _ _ h x
  app_map k hk b k' hk' h x := Φ.app_map _ _ ((Etale.map e).map b) _ _ h x

/-- If `A'` is the inverse image of `A`, it is the inverse image of `A|T₁`, for `T' ⟶ T₁ ⟶ T` with `T₁` étale over `T`. -/
theorem IsInverseImage.restrictSource {Φ : SectionMap m A A'} (H : Φ.IsInverseImage) {T₁ : Scheme.{u}} (e : T₁ ⟶ T) [Etale e]
    (m₁ : T' ⟶ T₁) (hm₁ : m₁ ≫ e = m) : (Φ.restrictSource e m₁ hm₁).IsInverseImage where
  exists_local V x' v := by
    obtain ⟨N, a, W, k, hk, x, hv, hx⟩ := H.exists_local V x' v
    let W₁ : T₁.Etale := (Etale.pullback e).obj W
    have hkl : k ≫ W.hom = (N.hom ≫ m₁) ≫ e := by rw [hk, Category.assoc, hm₁]
    let k' : N.left ⟶ W₁.left := pullback.lift k (N.hom ≫ m₁) hkl
    have hk' : k' ≫ W₁.hom = N.hom ≫ m₁ := pullback.lift_snd _ _ _
    let c : (Etale.map e).obj W₁ ⟶ W := MorphismProperty.Over.homMk (pullback.fst W.hom e) pullback.condition
    have hk'' : k' ≫ ((Etale.map e).obj W₁).hom = N.hom ≫ m := by
      change k' ≫ pullback.snd W.hom e ≫ e = _
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) hk').trans ((Category.assoc _ _ _).trans
        (congrArg (N.hom ≫ ·) hm₁)))
    refine ⟨N, a, W₁, k', hk', A.map c.op x, hv, hx.trans ?_⟩
    exact (Φ.app_map (W := W) (W' := (Etale.map e).obj W₁) k' hk'' c k hk (pullback.lift_fst _ _ _) x).symm
  eq_local W x y V k hk h v := by
    obtain ⟨W', b, w, hw, hb⟩ := H.eq_local ((Etale.map e).obj W) x y V k _ h v
    have hbe : Etale b.left := by
      have h₁ : Etale ((Etale.map e).obj W).hom := ((Etale.map e).obj W).prop
      have hW' : Etale W'.hom := W'.prop
      have h₂ : Etale (b.left ≫ ((Etale.map e).obj W).hom) := by rw [MorphismProperty.Over.w b]; exact hW'
      exact Etale.of_comp b.left ((Etale.map e).obj W).hom
    have hWe : Etale W.hom := W.prop
    let bv : W'.left ⟶ W.left := b.left
    have hbv : Etale bv := hbe
    let W₁ : T₁.Etale := Etale.mk (bv ≫ W.hom)
    let b' : W₁ ⟶ W := MorphismProperty.Over.homMk bv rfl
    let j : (Etale.map e).obj W₁ ⟶ W' := MorphismProperty.Over.homMk (𝟙 W'.left)
      ((Category.id_comp _).trans ((MorphismProperty.Over.w b).symm.trans (Category.assoc _ _ _).symm))
    have hj : (Etale.map e).map b' = j ≫ b := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    refine ⟨W₁, b', w, hw, ?_⟩
    change A.map ((Etale.map e).map b').op x = A.map ((Etale.map e).map b').op y
    rw [hj, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hb]

/-- The restriction of a map of sections to a scheme étale over `T'`. -/
def restrictTarget (Φ : SectionMap m A A') {T'₁ : Scheme.{u}} (e' : T'₁ ⟶ T') [Etale e'] (m₁ : T'₁ ⟶ T)
    (hm₁ : e' ≫ m = m₁) : SectionMap m₁ A ((Etale.map e').op ⋙ A') where
  app {W V} k hk x := Φ.app (V := (Etale.map e').obj V) k (by
    change k ≫ W.hom = (V.hom ≫ e') ≫ m
    rw [hk, ← hm₁, Category.assoc]) x
  map_app k hk a k' hk' h x := Φ.map_app _ _ ((Etale.map e').map a) _ _ h x
  app_map k hk b k' hk' h x := Φ.app_map _ _ b _ _ h x

/-- The restriction of an inverse image to a scheme étale over `T'` is an inverse image. -/
theorem IsInverseImage.restrictTarget {Φ : SectionMap m A A'} (H : Φ.IsInverseImage) {T'₁ : Scheme.{u}} (e' : T'₁ ⟶ T')
    [Etale e'] (m₁ : T'₁ ⟶ T) (hm₁ : e' ≫ m = m₁) : (Φ.restrictTarget e' m₁ hm₁).IsInverseImage where
  exists_local V x' v := by
    obtain ⟨N, a, W, k, hk, x, ⟨n, hn⟩, hx⟩ := H.exists_local ((Etale.map e').obj V) x' v
    have hV : Etale V.hom := V.prop
    have hae : Etale a.left := by
      have h₁ : Etale ((Etale.map e').obj V).hom := ((Etale.map e').obj V).prop
      have hN : Etale N.hom := N.prop
      have h₂ : Etale (a.left ≫ ((Etale.map e').obj V).hom) := by rw [MorphismProperty.Over.w a]; exact hN
      exact Etale.of_comp a.left ((Etale.map e').obj V).hom
    let av : N.left ⟶ V.left := a.left
    have hav : Etale av := hae
    let V' : T'₁.Etale := Etale.mk (av ≫ V.hom)
    let a' : V' ⟶ V := MorphismProperty.Over.homMk av rfl
    have hN : N.hom = (av ≫ V.hom) ≫ e' := (MorphismProperty.Over.w a).symm.trans (Category.assoc _ _ _).symm
    let j : (Etale.map e').obj V' ⟶ N := MorphismProperty.Over.homMk (𝟙 N.left) ((Category.id_comp _).trans hN)
    have hj : (Etale.map e').map a' = j ≫ a := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    have hk' : k ≫ W.hom = V'.hom ≫ m₁ := by
      rw [hk, hN, ← hm₁]
      exact Category.assoc _ _ _
    refine ⟨V', a', W, k, hk', x, ⟨n, hn⟩, ?_⟩
    have h₁ : A'.map ((Etale.map e').map a').op x' = A'.map j.op (A'.map a.op x') := by
      rw [hj, op_comp, Functor.map_comp_apply]
    refine h₁.trans ((congrArg (A'.map j.op) hx).trans ?_)
    exact Φ.map_app k hk j k _ (Category.id_comp k) x
  eq_local W x y V k hk h v := H.eq_local W x y ((Etale.map e').obj V) k _ h v

/-- A map of presheaves after a map of sections. -/
def postcomp {A₁ : T'.Etaleᵒᵖ ⥤ Type w} (Θ : SectionMap m A A') (φ : A' ⟶ A₁) : SectionMap m A A₁ where
  app k hk x := φ.app _ (Θ.app k hk x)
  map_app k hk a k' hk' h x := by rw [← NatTrans.naturality_apply, Θ.map_app k hk a k' hk' h]
  app_map k hk b k' hk' h x := by rw [Θ.app_map k hk b k' hk' h]

/-- A map of presheaves before a map of sections. -/
def precomp {A₁ : T.Etaleᵒᵖ ⥤ Type w} (φ : A₁ ⟶ A) (Θ : SectionMap m A A') : SectionMap m A₁ A' where
  app k hk x := Θ.app k hk (φ.app _ x)
  map_app k hk a k' hk' h x := Θ.map_app k hk a k' hk' h _
  app_map k hk b k' hk' h x := by rw [NatTrans.naturality_apply, Θ.app_map k hk b k' hk' h]

end SectionMap

/-- Restricting in two steps or in one step. -/
def Etale.mapCompHom {T₁ T₂ : Scheme.{u}} (e₁ : T₁ ⟶ T) [Etale e₁] (e₂ : T₂ ⟶ T₁) [Etale e₂] (e₃ : T₂ ⟶ T) [Etale e₃]
    (h : e₂ ≫ e₁ = e₃) (W : T₂.Etale) : (Etale.map e₃).obj W ⟶ (Etale.map e₁).obj ((Etale.map e₂).obj W) :=
  MorphismProperty.Over.homMk (𝟙 W.left) (by
    refine (Category.id_comp _).trans ?_
    change (W.hom ≫ e₂) ≫ e₁ = W.hom ≫ e₃
    rw [Category.assoc, h])

lemma Etale.mapCompHom_naturality {T₁ T₂ : Scheme.{u}} (e₁ : T₁ ⟶ T) [Etale e₁] (e₂ : T₂ ⟶ T₁) [Etale e₂] (e₃ : T₂ ⟶ T)
    [Etale e₃] (h : e₂ ≫ e₁ = e₃) {W W' : T₂.Etale} (f : W' ⟶ W) :
    (Etale.map e₃).map f ≫ Etale.mapCompHom e₁ e₂ e₃ h W =
      Etale.mapCompHom e₁ e₂ e₃ h W' ≫ (Etale.map e₁).map ((Etale.map e₂).map f) :=
  MorphismProperty.Over.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The restriction in two steps, as a presheaf. -/
def restrictTwice {T₁ T₂ : Scheme.{u}} (e₁ : T₁ ⟶ T) [Etale e₁] (e₂ : T₂ ⟶ T₁) [Etale e₂] (e₃ : T₂ ⟶ T) [Etale e₃]
    (h : e₂ ≫ e₁ = e₃) (A : T.Etaleᵒᵖ ⥤ Type w) : (Etale.map e₂).op ⋙ (Etale.map e₁).op ⋙ A ⟶ (Etale.map e₃).op ⋙ A where
  app W := A.map (Etale.mapCompHom e₁ e₂ e₃ h W.unop).op
  naturality W W' f := by
    change A.map _ ≫ A.map _ = A.map _ ≫ A.map _
    rw [← A.map_comp, ← A.map_comp]
    exact congrArg A.map (congrArg Quiver.Hom.op (Etale.mapCompHom_naturality e₁ e₂ e₃ h f.unop).symm)

end AlgebraicGeometry.Scheme
