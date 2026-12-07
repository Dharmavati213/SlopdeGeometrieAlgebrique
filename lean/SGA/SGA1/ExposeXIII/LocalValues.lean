/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocallyConstantFunctions
import SGA.Foundations.Etale.SectionMapRestrict
import SGA.Foundations.Etale.SectionsStrictlyHenselian
import SGA.SGA1.ExposeXIII.CohomologicalProperness

/-!
# Sections that represent every germ exactly once

Let `A` be a sheaf of sets on `S`, `V` an étale scheme over `S`, and `x : E → A(V)` a family of sections.

* `IsGoodAt x p`, for a point `p` of `V`: every germ of `A` at `p` is the germ of exactly one section `x e`.
* `isGoodAt_of_bijective`: a criterion with a geometric point.
* `isClopen_isGoodAt`: if `A` becomes locally constant with finite values on a scheme `Z` over `S`, then the set of points of `Z ×_S V` whose
  image in `V` is good is open and closed.
* `nonempty_iso_constantSheaf_of_forall_isGoodAt`: if all the points of `V` are good, `A` is constant on `V`.

This is the part of SGA 4 IX 2.11 (used in SGA 1 XIII 1.16) which does not use specializations.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback etaleRestrict ConstantValue)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Constant

variable {X : Scheme.{u}} {A : Sheaf X.smallEtaleTopology (Type u)} {E : Type u}

/-- A sheaf whose sections are the locally constant functions with values in `E` is isomorphic to the constant sheaf. -/
theorem nonempty_iso_of_constantValue (κ : ConstantValue A E) : Nonempty (A ≅ (constantSheaf X.smallEtaleTopology (Type u)).obj E) := by
  let J := X.smallEtaleTopology
  let P : X.Etaleᵒᵖ ⥤ Type u := (Functor.const X.Etaleᵒᵖ).obj E
  let τ : P ⟶ A.obj :=
    { app W := ↾fun e ↦ κ.γ W.unop e
      naturality W W' a := ConcreteCategory.hom_ext _ _ fun e ↦ (κ.map_γ a.unop e).symm }
  have hinj : Presheaf.IsLocallyInjective J τ := ⟨fun {W} e e' h ↦ by
    rw [Scheme.mem_smallEtaleTopology_iff]
    intro w
    exact ⟨W.unop, 𝟙 _, w, κ.γ_injective W.unop w h, rfl⟩⟩
  have hsurj : Presheaf.IsLocallySurjective J τ := ⟨fun {W} x ↦ by
    rw [Scheme.mem_smallEtaleTopology_iff]
    intro w
    obtain ⟨V, a, e, ⟨v, hv⟩, h⟩ := κ.exists_local W x w
    exact ⟨V, a, v, ⟨e, h.symm⟩, hv⟩⟩
  have hW : J.W τ := J.W_of_isLocallyBijective τ
  have hiso : IsIso ((presheafToSheaf J (Type u)).map τ) := (J.W_iff τ).1 hW
  exact ⟨(asIso ((presheafToSheaf J (Type u)).map τ) ≪≫ asIso ((sheafificationAdjunction J (Type u)).counit.app A)).symm⟩

end Constant

section Good

variable {S : Scheme.{u}} {A : Sheaf S.smallEtaleTopology (Type u)} {V : S.Etale} {E : Type u} (x : E → A.obj.obj (op V))

/-- Every germ of `A` at the point `p` of `V` is the germ of exactly one section `x e`. -/
def IsGoodAt (p : V.left) : Prop :=
  (∀ (e e' : E) (W : S.Etale) (b : W ⟶ V) (w : W.left), b.left w = p → A.obj.map b.op (x e) = A.obj.map b.op (x e') → e = e') ∧
    ∀ (W : S.Etale) (b : W ⟶ V) (w : W.left) (y : A.obj.obj (op W)), b.left w = p →
      ∃ (e : E) (W' : S.Etale) (c : W' ⟶ W), w ∈ Set.range c.left ∧ A.obj.map c.op y = A.obj.map (c ≫ b).op (x e)

instance etale_left {W W' : S.Etale} (b : W ⟶ W') : Etale b.left := by
  have hW : Etale W.hom := W.prop
  have hW' : Etale W'.hom := W'.prop
  have h₁ : Etale (b.left ≫ W'.hom) := by rw [MorphismProperty.Over.w b]; exact hW
  exact Etale.of_comp b.left W'.hom

variable {x}

/-- Let `τ` be a geometric point of `V`. If the global sections of the inverse image of `A` on `Spec K` are the values of the sections
`x e`, each one once, then the image of `τ` is good. -/
theorem isGoodAt_of_bijective {K : Type u} [Field K] [IsSepClosed K] {m : Spec (.of K) ⟶ S} {A' : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)}
    {Θ : SectionMap m A.obj A'.obj} (H : Θ.IsInverseImage) (τ : Spec (.of K) ⟶ V.left)
    (hτ : τ ≫ V.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ m)
    (hb : Function.Bijective fun e ↦ Θ.app (W := V) (V := Scheme.Etale.top (Spec (.of K))) τ hτ (x e)) {p : V.left}
    (hp : τ (IsLocalRing.closedPoint K) = p) : IsGoodAt x p := by
  have key {W : S.Etale} (b : W ⟶ V) (w : W.left) (hw : b.left w = p) : ∃ l : Spec (.of K) ⟶ W.left, l ≫ b.left = τ ∧
      l (IsLocalRing.closedPoint K) = w := by
    obtain ⟨l, hl, hl'⟩ := Scheme.exists_fac_of_etale_of_isSepClosed b.left τ w
      (hw.trans (hp.symm.trans (congrArg τ (Subsingleton.elim (α := ↥(Spec (.of K))) _ _))))
    exact ⟨l, hl, (congrArg l (Subsingleton.elim (α := ↥(Spec (.of K))) _ _)).trans hl'⟩
  have hlh {W : S.Etale} {b : W ⟶ V} {l : Spec (.of K) ⟶ W.left} (hl : l ≫ b.left = τ) :
      l ≫ W.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ m := by
    rw [← hτ, ← hl, Category.assoc, MorphismProperty.Over.w b]
  refine ⟨fun e e' W b w hw h ↦ hb.1 ?_, fun W b w y hw ↦ ?_⟩
  · obtain ⟨l, hl, -⟩ := key b w hw
    have h₁ (e) := Θ.app_map (V := Scheme.Etale.top (Spec (.of K))) l (hlh hl) b τ hτ hl (x e)
    exact (h₁ e).symm.trans ((congrArg _ h).trans (h₁ e'))
  · obtain ⟨l, hl, hlw⟩ := key b w hw
    obtain ⟨e, he⟩ := hb.2 (Θ.app (W := W) (V := Scheme.Etale.top (Spec (.of K))) l (hlh hl) y)
    have h₁ := Θ.app_map (V := Scheme.Etale.top (Spec (.of K))) l (hlh hl) b τ hτ hl (x e)
    obtain ⟨W', c, w', hw', hc⟩ := H.eq_local W y (A.obj.map b.op (x e)) (Scheme.Etale.top (Spec (.of K))) l (hlh hl)
      (he.symm.trans h₁.symm) (IsLocalRing.closedPoint K)
    refine ⟨e, W', c, ⟨w', hw'.trans hlw⟩, hc.trans ?_⟩
    rw [op_comp, Functor.map_comp_apply]

/-- If all the points of an étale `V` are good, `A` is constant on `V`. -/
theorem nonempty_iso_constantSheaf_of_forall_isGoodAt {V' : Scheme.{u}} {v : V' ⟶ S} [Etale v]
    (a : Scheme.Etale.mk v ⟶ V) (h : ∀ p : V', IsGoodAt x (a.left p)) :
    Nonempty ((etalePullback v).obj A ≅ (constantSheaf V'.smallEtaleTopology (Type u)).obj E) := by
  let A' := (etaleRestrict v).obj A
  let r (W : V'.Etale) : (Scheme.Etale.map v).obj W ⟶ V := MorphismProperty.Over.homMk (W.hom ≫ a.left) (by
    rw [Category.assoc, MorphismProperty.Over.w a]
    rfl)
  have hr {W W' : V'.Etale} (b : W' ⟶ W) : (Scheme.Etale.map v).map b ≫ r W = r W' := MorphismProperty.Over.Hom.ext (by
    change b.left ≫ W.hom ≫ a.left = W'.hom ≫ a.left
    rw [← Category.assoc, MorphismProperty.Over.w b])
  let κ : ConstantValue A' E :=
    { γ W e := A.obj.map (r W).op (x e)
      map_γ {W W'} b e := by
        change A.obj.map ((Scheme.Etale.map v).map b).op (A.obj.map (r W).op (x e)) = _
        rw [← Functor.map_comp_apply, ← op_comp, hr]
      exists_local W y w := by
        obtain ⟨e, W', c, ⟨w', hw'⟩, hc⟩ := (h (W.hom w)).2 ((Scheme.Etale.map v).obj W) (r W) w y (Scheme.Hom.comp_apply _ _ _)
        let W₁ : V'.Etale := @Scheme.Etale.mk _ _ (c.left ≫ W.hom) (by
          have hW : Etale W.hom := W.prop
          have hc : Etale c.left := etale_left c
          infer_instance)
        let b : W₁ ⟶ W := MorphismProperty.Over.homMk c.left rfl
        let j : (Scheme.Etale.map v).obj W₁ ⟶ W' := MorphismProperty.Over.homMk (𝟙 _) (by
          have h₁ := MorphismProperty.Over.w c
          refine (Category.id_comp _).trans (h₁.symm.trans ?_)
          exact (Category.assoc _ _ _).symm)
        have hj : (Scheme.Etale.map v).map b = j ≫ c := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
        refine ⟨W₁, b, e, ⟨w', hw'⟩, ?_⟩
        change A.obj.map ((Scheme.Etale.map v).map b).op y = A.obj.map (r W₁).op (x e)
        rw [← hr b, hj, op_comp, Functor.map_comp_apply, hc, ← Functor.map_comp_apply, ← op_comp, Category.assoc]
      γ_injective W w e e' he := (h (W.hom w)).1 e e' ((Scheme.Etale.map v).obj W) (r W) w (Scheme.Hom.comp_apply _ _ _) he }
  obtain ⟨i⟩ := nonempty_iso_of_constantValue κ
  exact ⟨(Scheme.etalePullbackIsoRestrict v).app A ≪≫ i⟩

section Values

variable {T : Scheme.{u}} {m : T ⟶ S} {B : Sheaf T.smallEtaleTopology (Type u)} {Θ : SectionMap m A.obj B.obj} (H : Θ.IsInverseImage)
  {F : Type u} (κ : ConstantValue B F)

/-- Two sections with the same value at a point agree near the point. -/
lemma exists_map_eq_of_val_eq {Q : T.Etale} {y z : B.obj.obj (op Q)} {q : Q.left} (h : κ.val y q = κ.val z q) :
    ∃ (Q' : T.Etale) (a : Q' ⟶ Q) (q' : Q'.left), a.left q' = q ∧ B.obj.map a.op y = B.obj.map a.op z := by
  obtain ⟨Q₁, a₁, ⟨q₁, hq₁⟩, h₁⟩ := κ.val_spec y q
  obtain ⟨Q₂, a₂, ⟨q₂, hq₂⟩, h₂⟩ := κ.val_spec z q
  obtain ⟨Z, p₁, p₂, t, hp, ht₁, ht₂⟩ := Scheme.Etale.exists_fibreProd_of_left_eq a₁ a₂ q₁ q₂ (hq₁.trans hq₂.symm)
  refine ⟨Z, p₁ ≫ a₁, t, (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ ht₁).trans hq₁), ?_⟩
  have e₁ : B.obj.map (p₁ ≫ a₁).op y = κ.γ Z (κ.val y q) := by rw [op_comp, Functor.map_comp_apply, h₁, κ.map_γ]
  have e₂ : B.obj.map (p₁ ≫ a₁).op z = κ.γ Z (κ.val z q) := by rw [hp, op_comp, Functor.map_comp_apply, h₂, κ.map_γ]
  rw [e₁, e₂, h]

/-- A scheme étale over `V`, pulled back to an étale `Q ⟶ T` over `V`. -/
lemma exists_pullback_etale {Q : T.Etale} {V : S.Etale} (k : Q.left ⟶ V.left) (hk : k ≫ V.hom = Q.hom ≫ m) {W : S.Etale} (b : W ⟶ V)
    (q : Q.left) (w : W.left) (h : b.left w = k q) : ∃ (Q' : T.Etale) (a : Q' ⟶ Q) (k' : Q'.left ⟶ W.left) (q' : Q'.left),
      k' ≫ W.hom = Q'.hom ≫ m ∧ k' ≫ b.left = a.left ≫ k ∧ a.left q' = q ∧ k' q' = w := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := k) (g := b.left) q w h.symm
  have hQ : Etale Q.hom := Q.prop
  have hb : Etale b.left := etale_left b
  let Q' : T.Etale := Scheme.Etale.mk (pullback.fst k b.left ≫ Q.hom)
  have hcond : pullback.snd k b.left ≫ b.left = pullback.fst k b.left ≫ k := pullback.condition.symm
  refine ⟨Q', MorphismProperty.Over.homMk (pullback.fst k b.left) rfl, pullback.snd k b.left, z, ?_, hcond, hz₁, hz₂⟩
  have h₁ : W.hom = b.left ≫ V.hom := (MorphismProperty.Over.w b).symm
  change _ = (pullback.fst k b.left ≫ Q.hom) ≫ m
  rw [h₁, ← Category.assoc, hcond, Category.assoc, hk, Category.assoc]

include H in
/-- On a scheme `T` over `S` on which `A` becomes constant, a point is good if the values of the sections `x e` at this point are all the
possible values, each one once. -/
theorem isGoodAt_iff_bijective_val (Q : T.Etale) (k : Q.left ⟶ V.left) (hk : k ≫ V.hom = Q.hom ≫ m) (q : Q.left) :
    IsGoodAt x (k q) ↔ Function.Bijective fun e ↦ κ.val (Θ.app k hk (x e)) q := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun e e' h ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨Q', a, q', hq', h₁⟩ := exists_map_eq_of_val_eq κ h
      have hk' : (a.left ≫ k) ≫ V.hom = Q'.hom ≫ m := by rw [Category.assoc, hk, ← Category.assoc, MorphismProperty.Over.w a]
      rw [Θ.map_app k hk a _ hk' rfl, Θ.map_app k hk a _ hk' rfl] at h₁
      obtain ⟨W', b, w, hw, h₂⟩ := H.eq_local V (x e) (x e') Q' (a.left ≫ k) hk' h₁ q'
      exact hinj e e' W' b w (hw.trans ((Scheme.Hom.comp_apply _ _ _).trans (congrArg k hq'))) h₂
    · obtain ⟨Q', a, W, k', hk', y, ⟨q', hq'⟩, hy⟩ := H.exists_local Q (κ.γ Q c) q
      have hak : (a.left ≫ k) ≫ V.hom = Q'.hom ≫ m := by rw [Category.assoc, hk, ← Category.assoc, MorphismProperty.Over.w a]
      have hWe : Etale W.hom := W.prop
      have hVe : Etale V.hom := V.prop
      let W₁ : S.Etale := Scheme.Etale.mk (pullback.fst W.hom V.hom ≫ W.hom)
      let p₁ : W₁ ⟶ W := MorphismProperty.Over.homMk (pullback.fst W.hom V.hom) rfl
      let p₂ : W₁ ⟶ V := MorphismProperty.Over.homMk (pullback.snd W.hom V.hom) pullback.condition.symm
      let j : Q'.left ⟶ W₁.left := pullback.lift k' (a.left ≫ k) (hk'.trans hak.symm)
      have hj₁ : j ≫ p₁.left = k' := pullback.lift_fst _ _ _
      have hj₂ : j ≫ p₂.left = a.left ≫ k := pullback.lift_snd _ _ _
      have hj : j ≫ W₁.hom = Q'.hom ≫ m := by
        rw [← MorphismProperty.Over.w p₂, ← Category.assoc, hj₂]
        exact hak
      obtain ⟨e, W', d, ⟨w', hw'⟩, hd⟩ := hsurj W₁ p₂ (j q') (A.obj.map p₁.op y) (by
        rw [← Scheme.Hom.comp_apply, hj₂, Scheme.Hom.comp_apply, hq'])
      obtain ⟨Q'', a', k'', q'', hk'', hkd, hq'', -⟩ := exists_pullback_etale j hj d q' w' hw'
      refine ⟨e, κ.val_eq _ q (a' ≫ a) q'' ((Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ hq'').trans hq')) ?_⟩
      have e₁ : B.obj.map (a' ≫ a).op (Θ.app k hk (x e)) = Θ.app k'' hk'' (A.obj.map (d ≫ p₂).op (x e)) := by
        rw [Θ.app_map k'' hk'' (d ≫ p₂) (k'' ≫ (d ≫ p₂).left) (by rw [Category.assoc, MorphismProperty.Over.w (d ≫ p₂), hk'']) rfl]
        refine Θ.map_app k hk (a' ≫ a) _ _ ?_ (x e)
        change (a'.left ≫ a.left) ≫ k = k'' ≫ d.left ≫ p₂.left
        rw [reassoc_of% hkd, hj₂, Category.assoc]
      have e₂ : κ.γ Q'' c = Θ.app k'' hk'' (A.obj.map d.op (A.obj.map p₁.op y)) := by
        rw [← Functor.map_comp_apply, ← op_comp, Θ.app_map k'' hk'' (d ≫ p₁) (k'' ≫ (d ≫ p₁).left)
          (by rw [Category.assoc, MorphismProperty.Over.w (d ≫ p₁), hk'']) rfl]
        rw [← κ.map_γ (a' ≫ a), op_comp, Functor.map_comp_apply, hy]
        refine Θ.map_app k' hk' a' _ _ ?_ y
        change a'.left ≫ k' = k'' ≫ d.left ≫ p₁.left
        rw [reassoc_of% hkd, hj₁]
      change B.obj.map (a' ≫ a).op (Θ.app k hk (x e)) = κ.γ Q'' c
      rw [e₁, e₂, hd]
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun e e' W b w hw h ↦ hinj ?_, fun W b w y hw ↦ ?_⟩
    · obtain ⟨Q', a, k', q', hk', hkb, rfl, -⟩ := exists_pullback_etale k hk b q w hw
      have h₁ (e) : κ.val (Θ.app k hk (x e)) (a.left q') = κ.val (Θ.app k' hk' (A.obj.map b.op (x e))) q' := by
        have hkb' : (k' ≫ b.left) ≫ V.hom = Q'.hom ≫ m := by rw [Category.assoc, MorphismProperty.Over.w b, hk']
        rw [← κ.val_map a, Θ.map_app k hk a _ hkb' hkb.symm, Θ.app_map k' hk' b _ hkb' rfl]
      change κ.val (Θ.app k hk (x e)) (a.left q') = κ.val (Θ.app k hk (x e')) (a.left q')
      rw [h₁, h₁, h]
    · obtain ⟨Q', a, k', q', hk', hkb, rfl, rfl⟩ := exists_pullback_etale k hk b q w hw
      have hkb' : (k' ≫ b.left) ≫ V.hom = Q'.hom ≫ m := by rw [Category.assoc, MorphismProperty.Over.w b, hk']
      obtain ⟨e, he⟩ := hsurj (κ.val (Θ.app k' hk' y) q')
      have h₁ : κ.val (Θ.app k' hk' y) q' = κ.val (Θ.app k' hk' (A.obj.map b.op (x e))) q' := by
        rw [Θ.app_map k' hk' b _ hkb' rfl, ← he]
        change κ.val (Θ.app k hk (x e)) (a.left q') = _
        rw [← κ.val_map a, Θ.map_app k hk a _ hkb' hkb.symm]
      obtain ⟨Q₂, a₂, q₂, hq₂, h₂⟩ := exists_map_eq_of_val_eq κ h₁
      have hk₂ : (a₂.left ≫ k') ≫ W.hom = Q₂.hom ≫ m := by rw [Category.assoc, hk', ← Category.assoc, MorphismProperty.Over.w a₂]
      rw [Θ.map_app k' hk' a₂ _ hk₂ rfl, Θ.map_app k' hk' a₂ _ hk₂ rfl] at h₂
      obtain ⟨W', d, w', hw', h₃⟩ := H.eq_local W _ _ Q₂ _ hk₂ h₂ q₂
      refine ⟨e, W', d, ⟨w', hw'.trans ((Scheme.Hom.comp_apply _ _ _).trans (congrArg k' hq₂))⟩, h₃.trans ?_⟩
      rw [op_comp, Functor.map_comp_apply]

end Values

section Clopen

/-- The inverse image of `A`, as a map of sections. -/
noncomputable abbrev sheafUnitMap {T : Scheme.{u}} (m : T ⟶ S) (A : Sheaf S.smallEtaleTopology (Type u)) :
    SectionMap m A.obj ((etalePullback m).obj A).obj :=
  SectionMap.ofFamily (Scheme.etaleUnitApp m A) (Scheme.isInverseImageMap_unit m A).naturality

lemma isInverseImage_sheafUnitMap {T : Scheme.{u}} (m : T ⟶ S) (A : Sheaf S.smallEtaleTopology (Type u)) :
    (sheafUnitMap m A).IsInverseImage :=
  SectionMap.isInverseImage_ofFamily (Scheme.isInverseImageMap_unit m A)

/-- Let `Z` be a scheme over `S` on which `A` becomes locally constant with finite values, and `P = Z ×_S V`. The set of points of `P`
whose image in `V` is good is open and closed. Only the maps `P ⟶ Z` (étale) and `P ⟶ V` over `S` are used. -/
theorem isClopen_isGoodAt [Finite E] {Z P : Scheme.{u}} {z : Z ⟶ S} (hZ : Scheme.IsLocallyConstantFiniteSheaf ((etalePullback z).obj A))
    (π : P ⟶ Z) [Etale π] (ρ : P ⟶ V.left) (hρ : ρ ≫ V.hom = π ≫ z) : IsClopen {p : P | IsGoodAt x (ρ p)} := by
  have key (p : P) : ∃ O : Set P, IsOpen O ∧ p ∈ O ∧ ∀ p' ∈ O, (IsGoodAt x (ρ p') ↔ IsGoodAt x (ρ p)) := by
    obtain ⟨W, e, he, w, hw, F, hF, ⟨i⟩⟩ := hZ (π p)
    obtain ⟨κ⟩ := Scheme.nonempty_constantValue i.symm
    let Θ := (sheafUnitMap z A).comp (sheafUnitMap e ((etalePullback z).obj A)) (e ≫ z) rfl
    have H : Θ.IsInverseImage := (isInverseImage_sheafUnitMap z A).comp (isInverseImage_sheafUnitMap e _) (e ≫ z) rfl
    obtain ⟨q, hq₁, hq₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := e) (g := π) w p hw
    let Q : W.Etale := Scheme.Etale.mk (pullback.fst e π)
    let k : Q.left ⟶ V.left := pullback.snd e π ≫ ρ
    have hk : k ≫ V.hom = Q.hom ≫ e ≫ z := by
      change (pullback.snd e π ≫ ρ) ≫ V.hom = pullback.fst e π ≫ e ≫ z
      rw [Category.assoc, hρ, pullback.condition_assoc]
    have hiff (r : Q.left) := isGoodAt_iff_bijective_val (x := x) H κ Q k hk r
    let O : Set Q.left := ⋂ e₀ : E, {r | κ.val (Θ.app k hk (x e₀)) r = κ.val (Θ.app k hk (x e₀)) q}
    have hO : IsOpen O := isOpen_iInter_of_finite fun e₀ ↦ (κ.isLocallyConstant_val _).isOpen_fiber _
    have hsnd : Etale (pullback.snd e π) := inferInstance
    refine ⟨(pullback.snd e π) '' O, (pullback.snd e π).isOpenMap O hO, ⟨q, Set.mem_iInter.2 fun _ ↦ rfl, hq₂⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h₁ (r : Q.left) : ρ (pullback.snd e π r) = k r := (Scheme.Hom.comp_apply _ _ _).symm
    have h₂ : ρ p = k q := by rw [← h₁, hq₂]
    rw [h₁, h₂, hiff, hiff]
    have h₃ : (fun e₀ ↦ κ.val (Θ.app k hk (x e₀)) r) = fun e₀ ↦ κ.val (Θ.app k hk (x e₀)) q := funext fun e₀ ↦ Set.mem_iInter.1 hr e₀
    rw [h₃]
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro p hp
    obtain ⟨O, hO, hpO, h⟩ := key p
    exact ⟨O, fun p' hp' hg ↦ hp ((h p' hp').1 hg), hO, hpO⟩
  · rw [isOpen_iff_forall_mem_open]
    intro p hp
    obtain ⟨O, hO, hpO, h⟩ := key p
    exact ⟨O, fun p' hp' ↦ (h p' hp').2 hp, hO, hpO⟩

end Clopen

end Good

end SGA.SGA1.ExposeXIII
