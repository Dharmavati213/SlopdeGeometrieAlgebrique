/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.LocallyBijective
import SGA.Foundations.Etale.TorsorUnit
import SGA.Foundations.EtaleStalkProper

/-!
# Inverse images of étale sheaves, in terms of sections

Let `m : T' ⟶ T` be a morphism of schemes, `A` a sheaf of sets on `T` and `A'` one on `T'`. Maps
`α : A(W) → A'(W ×_T T')` make `A'` the inverse image of `A` when two things hold
(`Scheme.IsInverseImageMap`):

* every section of `A'` comes locally from a section of `A`;
* if two sections of `A` become equal in `A'`, they are equal near the points concerned.

This avoids comparing inverse images along composite morphisms. We show:

* `isInverseImageMap_unit`: the maps `A(W) → (m^* A)(W ×_T T')` have these properties;
* `IsInverseImageMap.lift`: a map of sheaves `A → B` on `T` gives a map `A' → m^* B`;
* `IsInverseImageMap.exists_common`: finitely many (two) sections of `A'` come from the same étale `W ⟶ T`.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {T T' : Scheme.{u}}

/-- The maps `α : A(W) → A'(W ×_T T')` make `A'` the inverse image of `A` along `m : T' ⟶ T`. -/
structure IsInverseImageMap (m : T' ⟶ T) (A : T.Etaleᵒᵖ ⥤ Type u) (A' : T'.Etaleᵒᵖ ⥤ Type u)
    (α : ∀ W : T.Etale, A.obj (op W) → A'.obj (op ((Etale.pullback m).obj W))) : Prop where
  naturality ⦃W W' : T.Etale⦄ (φ : W' ⟶ W) (x : A.obj (op W)) :
    A'.map ((Etale.pullback m).map φ).op (α W x) = α W' (A.map φ.op x)
  exists_local (W' : T'.Etale) (x' : A'.obj (op W')) (w : W'.left) :
    ∃ (V : T'.Etale) (a : V ⟶ W') (W : T.Etale) (k : V ⟶ (Etale.pullback m).obj W)
      (x : A.obj (op W)), w ∈ Set.range a.left ∧ A'.map a.op x' = A'.map k.op (α W x)
  eq_local (W : T.Etale) (x y : A.obj (op W)) (W' : T'.Etale) (k : W' ⟶ (Etale.pullback m).obj W)
    (h : A'.map k.op (α W x) = A'.map k.op (α W y)) (w : W'.left) :
    ∃ (V : T.Etale) (a : V ⟶ W) (v : V.left), a.left v = pullback.fst W.hom m (k.left w) ∧
      A.map a.op x = A.map a.op y

/-- The fibre product of two étale `T`-schemes, as an étale `T`-scheme. -/
def Etale.fibreProd (U V : T.Etale) : T.Etale :=
  haveI : Etale V.hom := V.prop
  haveI : Etale U.hom := U.prop
  Etale.mk (pullback.fst U.hom V.hom ≫ U.hom)

/-- The first projection. -/
def Etale.fibreFst (U V : T.Etale) : Etale.fibreProd U V ⟶ U :=
  MorphismProperty.Over.homMk (pullback.fst U.hom V.hom) rfl

/-- The second projection. -/
def Etale.fibreSnd (U V : T.Etale) : Etale.fibreProd U V ⟶ V :=
  MorphismProperty.Over.homMk (pullback.snd U.hom V.hom) pullback.condition.symm

lemma Etale.exists_fibreProd_of_left_eq {U V W : T.Etale} (a : U ⟶ W) (b : V ⟶ W) (x : U.left) (y : V.left)
    (h : a.left x = b.left y) :
    ∃ (Z : T.Etale) (p : Z ⟶ U) (q : Z ⟶ V) (z : Z.left), p ≫ a = q ≫ b ∧ p.left z = x ∧ q.left z = y := by
  obtain ⟨z, hz₁, hz₂⟩ := Pullback.exists_preimage_pullback (f := a.left) (g := b.left) x y h
  have hV : Etale V.hom := V.prop
  let Z : T.Etale := Etale.mk (pullback.snd a.left b.left ≫ V.hom)
  refine ⟨Z, MorphismProperty.Over.homMk (pullback.fst a.left b.left) ?_,
    MorphismProperty.Over.homMk (pullback.snd a.left b.left) rfl, z, ?_, hz₁, hz₂⟩
  · change pullback.fst a.left b.left ≫ U.hom = pullback.snd a.left b.left ≫ V.hom
    rw [← MorphismProperty.Over.w a, pullback.condition_assoc, MorphismProperty.Over.w b]
  · exact MorphismProperty.Over.Hom.ext pullback.condition

lemma map_map_eq_of_comp_eq {A : T.Etaleᵒᵖ ⥤ Type u} {U U' V W : T.Etale} {a : U ⟶ W} {p : V ⟶ U}
    {b : U' ⟶ W} {q : V ⟶ U'} (h : p ≫ a = q ≫ b) (x : A.obj (op W)) :
    A.map p.op (A.map a.op x) = A.map q.op (A.map b.op x) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]

/-- A map to the inverse image of a fibre product. -/
def Etale.liftFibreProd {m : T' ⟶ T} {V : T'.Etale} {W₁ W₂ : T.Etale} (k₁ : V ⟶ (Etale.pullback m).obj W₁)
    (k₂ : V ⟶ (Etale.pullback m).obj W₂) : V ⟶ (Etale.pullback m).obj (Etale.fibreProd W₁ W₂) :=
  have h₁ : k₁.left ≫ pullback.snd W₁.hom m = V.hom := MorphismProperty.Over.w k₁
  have h₂ : k₂.left ≫ pullback.snd W₂.hom m = V.hom := MorphismProperty.Over.w k₂
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.lift (k₁.left ≫ pullback.fst W₁.hom m) (k₂.left ≫ pullback.fst W₂.hom m) (by
        rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition, reassoc_of% h₁,
          reassoc_of% h₂])) V.hom (by
      change pullback.lift _ _ _ ≫ pullback.fst W₁.hom W₂.hom ≫ W₁.hom = _
      rw [pullback.lift_fst_assoc, Category.assoc, pullback.condition, reassoc_of% h₁]))
    (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
lemma Etale.liftFibreProd_fst {m : T' ⟶ T} {V : T'.Etale} {W₁ W₂ : T.Etale}
    (k₁ : V ⟶ (Etale.pullback m).obj W₁) (k₂ : V ⟶ (Etale.pullback m).obj W₂) :
    liftFibreProd k₁ k₂ ≫ (Etale.pullback m).map (fibreFst W₁ W₂) = k₁ := by
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback_map_left_fst _ _)).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    exact pullback.lift_fst _ _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback_map_left_snd _ _)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (MorphismProperty.Over.w k₁).symm

@[reassoc (attr := simp)]
lemma Etale.liftFibreProd_snd {m : T' ⟶ T} {V : T'.Etale} {W₁ W₂ : T.Etale}
    (k₁ : V ⟶ (Etale.pullback m).obj W₁) (k₂ : V ⟶ (Etale.pullback m).obj W₂) :
    liftFibreProd k₁ k₂ ≫ (Etale.pullback m).map (fibreSnd W₁ W₂) = k₂ := by
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback_map_left_fst _ _)).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    exact pullback.lift_snd _ _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback_map_left_snd _ _)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (MorphismProperty.Over.w k₂).symm

/-- For `k : W' ⟶ W ×_T T'` and an étale `a : V ⟶ W`, every point `w` of `W'` whose image in `W` is in the image of `V`
has an étale neighbourhood `V' ⟶ W'` with a map to `V ×_T T'`. -/
lemma exists_etale_lift_of_left_eq {m : T' ⟶ T} {W V : T.Etale} {W' : T'.Etale}
    (k : W' ⟶ (Etale.pullback m).obj W) (a : V ⟶ W) (w : W'.left) (v : V.left)
    (hv : a.left v = pullback.fst W.hom m (k.left w)) :
    ∃ (V' : T'.Etale) (b : V' ⟶ W') (l : V' ⟶ (Etale.pullback m).obj V),
      w ∈ Set.range b.left ∧ l ≫ (Etale.pullback m).map a = b ≫ k := by
  obtain ⟨z, hz, -⟩ := Pullback.exists_preimage_pullback (f := k.left ≫ pullback.fst W.hom m) (g := a.left) w v
    ((Scheme.Hom.comp_apply _ _ _).trans hv.symm)
  have hW' : Etale W'.hom := W'.prop
  let V' : T'.Etale := Etale.mk (pullback.fst (k.left ≫ pullback.fst W.hom m) a.left ≫ W'.hom)
  have hk : k.left ≫ pullback.snd W.hom m = W'.hom := MorphismProperty.Over.w k
  have ha : a.left ≫ W.hom = V.hom := MorphismProperty.Over.w a
  have hc : pullback.fst (k.left ≫ pullback.fst W.hom m) a.left ≫ k.left ≫ pullback.fst W.hom m =
    pullback.snd _ _ ≫ a.left := pullback.condition
  let b : V' ⟶ W' := MorphismProperty.Over.homMk (pullback.fst (k.left ≫ pullback.fst W.hom m) a.left) rfl
  let l₀ : V'.left ⟶ pullback V.hom m :=
    pullback.lift (pullback.snd (k.left ≫ pullback.fst W.hom m) a.left) V'.hom (by
      change _ = (pullback.fst (k.left ≫ pullback.fst W.hom m) a.left ≫ W'.hom) ≫ m
      rw [← ha, ← reassoc_of% hc, pullback.condition, reassoc_of% hk, Category.assoc])
  let l : V' ⟶ (Etale.pullback m).obj V := MorphismProperty.Over.homMk l₀ (pullback.lift_snd _ _ _)
  refine ⟨V', b, l, ⟨z, hz⟩, ?_⟩
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Etale.pullback_map_left_fst _ _)).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    exact hc.symm.trans (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Etale.pullback_map_left_snd _ _)).trans ?_)
    refine (pullback.lift_snd _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) hk.symm).trans (Category.assoc _ _ _).symm

namespace IsInverseImageMap

variable {m : T' ⟶ T} {A : T.Etaleᵒᵖ ⥤ Type u} {A' : T'.Etaleᵒᵖ ⥤ Type u}
  {α : ∀ W : T.Etale, A.obj (op W) → A'.obj (op ((Etale.pullback m).obj W))}
  (H : IsInverseImageMap m A A' α)

include H

/-- Sections of two inverse images (of `A` and `B`) come locally from the same étale `W ⟶ T`. -/
lemma exists_common {B : T.Etaleᵒᵖ ⥤ Type u} {B' : T'.Etaleᵒᵖ ⥤ Type u}
    {β : ∀ W : T.Etale, B.obj (op W) → B'.obj (op ((Etale.pullback m).obj W))}
    (H' : IsInverseImageMap m B B' β) {W' : T'.Etale} (x' : A'.obj (op W')) (y' : B'.obj (op W'))
    (w : W'.left) :
    ∃ (V : T'.Etale) (a : V ⟶ W') (W : T.Etale) (k : V ⟶ (Etale.pullback m).obj W)
      (x : A.obj (op W)) (y : B.obj (op W)), w ∈ Set.range a.left ∧
      A'.map a.op x' = A'.map k.op (α W x) ∧ B'.map a.op y' = B'.map k.op (β W y) := by
  obtain ⟨V₁, a₁, W₁, k₁, x, ⟨v₁, h₁⟩, hx⟩ := H.exists_local W' x' w
  obtain ⟨V₂, a₂, W₂, k₂, y, ⟨v₂, h₂⟩, hy⟩ := H'.exists_local W' y' w
  obtain ⟨V, p, q, v, hpq, hp, hq⟩ := Etale.exists_fibreProd_of_left_eq a₁ a₂ v₁ v₂ (h₁.trans h₂.symm)
  let k := Etale.liftFibreProd (p ≫ k₁) (q ≫ k₂)
  refine ⟨V, p ≫ a₁, _, k, A.map (Etale.fibreFst W₁ W₂).op x, B.map (Etale.fibreSnd W₁ W₂).op y,
    ⟨v, ?_⟩, ?_, ?_⟩
  · exact (Scheme.Hom.comp_apply p.left a₁.left v).trans ((congrArg _ hp).trans h₁)
  · rw [op_comp, Functor.map_comp_apply, hx, ← H.naturality]
    refine map_map_eq_of_comp_eq ?_ _
    rw [Etale.liftFibreProd_fst]
  · rw [hpq, op_comp, Functor.map_comp_apply, hy, ← H'.naturality]
    refine map_map_eq_of_comp_eq ?_ _
    rw [Etale.liftFibreProd_snd]

/-- If two sections of `A` become equal in `A'` over `W'`, they are equal near `W'`, in the following form: every
point of `W'` has an étale neighbourhood `V' ⟶ W'` with a map to the inverse image of some `V ⟶ W` on which
the sections are equal. -/
lemma exists_map_eq {W : T.Etale} {x y : A.obj (op W)} {W' : T'.Etale} (k : W' ⟶ (Etale.pullback m).obj W)
    (h : A'.map k.op (α W x) = A'.map k.op (α W y)) (w : W'.left) :
    ∃ (V' : T'.Etale) (b : V' ⟶ W') (V : T.Etale) (a : V ⟶ W) (l : V' ⟶ (Etale.pullback m).obj V),
      w ∈ Set.range b.left ∧ l ≫ (Etale.pullback m).map a = b ≫ k ∧ A.map a.op x = A.map a.op y := by
  obtain ⟨V, a, v, hv, hxy⟩ := H.eq_local W x y W' k h w
  obtain ⟨V', b, l, hw, hl⟩ := exists_etale_lift_of_left_eq k a w v hv
  exact ⟨V', b, V, a, l, hw, hl, hxy⟩

end IsInverseImageMap

/-- The map `A(W) → (m^* A)(W ×_T T')`. -/
def etaleUnitApp (m : T' ⟶ T) (A : Sheaf T.smallEtaleTopology (Type u)) (W : T.Etale)
    (x : A.obj.obj (op W)) : ((etalePullback m).obj A).obj.obj (op ((Etale.pullback m).obj W)) :=
  ((etaleAdjunction m).unit.app A).hom.app (op W) x

/-- The maps `A(W) → (m^* A)(W ×_T T')` make `m^* A` the inverse image of `A`. -/
theorem isInverseImageMap_unit (m : T' ⟶ T) (A : Sheaf T.smallEtaleTopology (Type u)) :
    IsInverseImageMap m A.obj ((etalePullback m).obj A).obj (etaleUnitApp m A) where
  naturality W W' φ x :=
    (NatTrans.naturality_apply ((etaleAdjunction m).unit.app A).hom φ.op x).symm
  exists_local W' x' w := by
    let x := W'.left.fromSpecAlgClosure w
    let s := x ≫ W'.hom
    let ŵ : (pointSmallEtale s).fiber.obj W' := Over.homMk x rfl
    let A' := (etalePullback m).obj A
    obtain ⟨p, hp⟩ := ((isIso_iff_bijective ((sheafFiberEtalePullbackIso m s).hom.app A)).1
      inferInstance).2 ((pointSmallEtale s).toPresheafFiber W' ŵ A'.obj x')
    obtain ⟨W, w₀, t, rfl⟩ := (pointSmallEtale (s ≫ m)).toPresheafFiber_jointly_surjective (P := A.obj) p
    have hp' := (sheafFiberEtalePullbackIso_hom_app_toPresheafFiber m s A W w₀ t).symm.trans hp
    let W₁ := (Etale.pullback m).obj W
    let v₀ : (pointSmallEtale s).fiber.obj W₁ := (pointSmallEtaleFiberHom m s).app W w₀
    -- a common refinement
    let N := Etale.fibreProd W' W₁
    have hv₀ : v₀.left ≫ W₁.hom = s := Over.w v₀
    have hl : x ≫ W'.hom = v₀.left ≫ W₁.hom := hv₀.symm
    let n₀ : Spec (.of (AlgebraicClosure (W'.left.residueField w))) ⟶ pullback W'.hom W₁.hom :=
      pullback.lift x v₀.left hl
    let n : (pointSmallEtale s).fiber.obj N := Over.homMk n₀ (by
      change pullback.lift x v₀.left hl ≫ pullback.fst _ _ ≫ W'.hom = s
      rw [pullback.lift_fst_assoc])
    have h₁ : (pointSmallEtale s).fiber.map (Etale.fibreFst W' W₁) n = ŵ :=
      Over.OverMorphism.ext (pullback.lift_fst x v₀.left hl)
    have h₂ : (pointSmallEtale s).fiber.map (Etale.fibreSnd W' W₁) n = v₀ :=
      Over.OverMorphism.ext (pullback.lift_snd x v₀.left hl)
    change (pointSmallEtale s).toPresheafFiber W₁ v₀ A'.obj _ = _ at hp'
    rw [← h₁, ← h₂, ← GrothendieckTopology.Point.toPresheafFiber_w_apply,
      ← GrothendieckTopology.Point.toPresheafFiber_w_apply,
      GrothendieckTopology.Point.toPresheafFiber_eq_iff'] at hp'
    obtain ⟨V, g, v, hv, hg⟩ := hp'
    refine ⟨V, g ≫ Etale.fibreFst W' W₁, W, g ≫ Etale.fibreSnd W' W₁, t, ?_, ?_⟩
    · obtain ⟨p, hp⟩ : ∃ p, x p = w := ⟨_, Scheme.fromSpecAlgClosure_apply _ _⟩
      refine ⟨v.left p, Eq.trans ?_ hp⟩
      have h₃ : v.left ≫ g.left = n₀ := congrArg CommaMorphism.left hv
      have h₄ : v.left ≫ (g ≫ Etale.fibreFst W' W₁).left = x := by
        change v.left ≫ g.left ≫ pullback.fst _ _ = x
        rw [reassoc_of% h₃]
        exact pullback.lift_fst x v₀.left hl
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans congr($h₄ p)
    · rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact hg.symm
  eq_local W x y W' k h w := by
    obtain ⟨V, a, v, hV, hv⟩ := range_subset_etaleAgreementLocus m k h ⟨w, rfl⟩
    exact ⟨V, a, v, hv.trans (Scheme.Hom.comp_apply _ _ _), hV⟩

section Lift

variable {m : T' ⟶ T} {A B : Sheaf T.smallEtaleTopology (Type u)} {A' : Sheaf T'.smallEtaleTopology (Type u)}
  {α : ∀ W : T.Etale, A.obj.obj (op W) → A'.obj.obj (op ((Etale.pullback m).obj W))}

namespace IsInverseImageMap

variable (H : IsInverseImageMap m A.obj A'.obj α)

/-- The map of sheaves `m^* A ⟶ A'`. -/
def toHom : (etalePullback m).obj A ⟶ A' :=
  ((etaleAdjunction m).homEquiv A A').symm
    (ObjectProperty.homMk (P := Presheaf.IsSheaf _)
      { app W := ↾fun x ↦ α W.unop x
        naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x ↦ (H.naturality φ.unop x).symm })

lemma toHom_unit (W : T.Etale) (x : A.obj.obj (op W)) :
    H.toHom.hom.app _ (etaleUnitApp m A W x) = α W x := by
  have h := ((etaleAdjunction m).homEquiv A A').apply_symm_apply
    (ObjectProperty.homMk (P := Presheaf.IsSheaf _)
      { app W := ↾fun x ↦ α W.unop x
        naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x ↦ (H.naturality φ.unop x).symm })
  rw [Adjunction.homEquiv_unit] at h
  exact Sheaf.hom_app_congr _ h (op W) x

instance isIso_toHom : IsIso H.toHom := by
  have Hu := isInverseImageMap_unit m A
  have hk {W : T.Etale} {V : T'.Etale} (k : V ⟶ (Etale.pullback m).obj W) (x : A.obj.obj (op W)) :
      H.toHom.hom.app _ (((etalePullback m).obj A).obj.map k.op (etaleUnitApp m A W x)) =
        A'.obj.map k.op (α W x) := by
    rw [NatTrans.naturality_apply, H.toHom_unit]
  have h₁ : Presheaf.IsLocallyInjective T'.smallEtaleTopology H.toHom.hom := by
    refine ⟨fun {U} x y hxy ↦ (mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    obtain ⟨V, a, W, k, x₁, y₁, ⟨v, rfl⟩, hx, hy⟩ := Hu.exists_common Hu x y u
    have h₁ : A'.obj.map k.op (α W x₁) = A'.obj.map k.op (α W y₁) := by
      rw [← hk, ← hk, ← hx, ← hy, NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]
    obtain ⟨V', b, V₁, a₁, l, ⟨v', rfl⟩, hl, h₂⟩ := H.exists_map_eq k h₁ v
    refine ⟨V', b ≫ a, v', ?_, Scheme.Hom.comp_apply b.left a.left v'⟩
    change ((etalePullback m).obj A).obj.map (b ≫ a).op x = ((etalePullback m).obj A).obj.map (b ≫ a).op y
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hx, hy, ← map_map_eq_of_comp_eq hl,
      ← map_map_eq_of_comp_eq hl]
    rw [Hu.naturality, Hu.naturality, h₂]
  have h₂ : Presheaf.IsLocallySurjective T'.smallEtaleTopology H.toHom.hom := by
    refine ⟨fun {U} x ↦ (mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    obtain ⟨V, a, W, k, x₁, ⟨v, hv⟩, hx⟩ := H.exists_local U x u
    exact ⟨V, a, v, ⟨_, (hk k x₁).trans hx.symm⟩, hv⟩
  exact (Sheaf.isLocallyBijective_iff_isIso H.toHom).1 ⟨h₁, h₂⟩

/-- A map of sheaves `π : A ⟶ B` on `T` gives a map `A' ⟶ m^* B`, if `A'` is the inverse image of `A`. -/
def lift (π : A ⟶ B) : A' ⟶ (etalePullback m).obj B :=
  inv H.toHom ≫ (etalePullback m).map π

lemma lift_app (π : A ⟶ B) (W : T.Etale) (x : A.obj.obj (op W)) :
    (H.lift π).hom.app _ (α W x) = etaleUnitApp m B W (π.hom.app (op W) x) := by
  rw [← H.toHom_unit]
  have h₁ := Sheaf.hom_app_congr _ (IsIso.hom_inv_id_assoc H.toHom ((etalePullback m).map π))
    (op ((Etale.pullback m).obj W)) (etaleUnitApp m A W x)
  refine Eq.trans h₁ ?_
  exact (Sheaf.hom_app_congr _ ((etaleAdjunction m).unit.naturality π) (op W) x).symm

end IsInverseImageMap

end Lift

end AlgebraicGeometry.Scheme
