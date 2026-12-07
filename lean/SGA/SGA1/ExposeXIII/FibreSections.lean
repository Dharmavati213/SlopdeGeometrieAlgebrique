/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.SpecializationConstructible

/-!
# Sections over a geometric fibre

Let `f : X ⟶ S`, `F` a sheaf of sets on `X`, and `s : Spec Ω ⟶ S` a geometric point, such that the base change map
`s^* f_* F ⟶ Γ(X_s, F)` is an isomorphism.

* `exists_app_eq_of_isIso_etaleBaseChangeMap`: every section of `F` over the geometric fibre `X_s` comes from a section of `F` over
  `X ×_S W`, for an étale neighbourhood `W` of `s`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap RestrictsBijectively etaleUnitApp SectionMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- A section over a geometric point of an inverse image comes from an étale neighbourhood of the point. -/
lemma exists_etale_app_eq_of_isSepClosed {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (A : Sheaf S.smallEtaleTopology (Type u)) (z : ((etalePullback s).obj A).obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))) :
    ∃ (W : S.Etale) (k : Spec (.of Ω) ⟶ W.left) (hk : k ≫ W.hom = (Scheme.Etale.top (Spec (.of Ω))).hom ≫ s) (y : A.obj.obj (op W)),
      (sheafUnitMap s A).app (W := W) (V := Scheme.Etale.top (Spec (.of Ω))) k hk y = z := by
  let top := Scheme.Etale.top (Spec (.of Ω))
  obtain ⟨V', a, W, k, hk, y, ⟨v', hv'⟩, hy⟩ := (isInverseImage_sheafUnitMap s A).exists_local top z (closedPoint Ω)
  have hV : Etale V'.hom := V'.prop
  obtain ⟨σ, hσ, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V'.hom (𝟙 (Spec (.of Ω))) v'
    (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)
  let r : top ⟶ V' := MorphismProperty.Over.homMk σ hσ
  have hr : r ≫ a = 𝟙 _ := (Scheme.Etale.isTerminalTop _).hom_ext _ _
  have hσk : (σ ≫ k) ≫ W.hom = top.hom ≫ s := by
    rw [Category.assoc, hk, reassoc_of% hσ]
    exact (Category.id_comp s).symm
  refine ⟨W, σ ≫ k, hσk, y, ?_⟩
  refine ((sheafUnitMap s A).map_app k hk r (σ ≫ k) hσk rfl y).symm.trans ?_
  rw [← hy, ← Functor.map_comp_apply, ← op_comp, hr, op_id, Functor.map_id_apply]

/-- If the base change map is an isomorphism, every section of `F` over a geometric fibre `X_s` comes from a section over `X ×_S W`, for an
étale neighbourhood `W` of `s`. -/
theorem exists_app_eq_of_isIso_etaleBaseChangeMap {X S X' : Scheme.{u}} {f : X ⟶ S} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s : Spec (.of Ω) ⟶ S} {m : X' ⟶ X} {fs : X' ⟶ Spec (.of Ω)} (w : m ≫ f = fs ≫ s) (F : Sheaf X.smallEtaleTopology (Type u))
    [IsIso ((etaleBaseChangeMap w).app F)] (σ : ((etalePullback m).obj F).obj.obj (op (Scheme.Etale.top X'))) :
    ∃ (W : S.Etale) (k : Spec (.of Ω) ⟶ W.left) (_ : k ≫ W.hom = s) (k' : X' ⟶ pullback W.hom f)
      (_ : k' ≫ pullback.fst W.hom f = fs ≫ k) (hk' : k' ≫ pullback.snd W.hom f = (Scheme.Etale.top X').hom ≫ m)
      (y : F.obj.obj (op ((Scheme.Etale.pullback f).obj W))),
      (sheafUnitMap m F).app (W := (Scheme.Etale.pullback f).obj W) (V := Scheme.Etale.top X') k' hk' y = σ := by
  let A := (etalePushforward f).obj F
  let β : (etalePullback s).obj A ⟶ (etalePushforward fs).obj ((etalePullback m).obj F) := (etaleBaseChangeMap w).app F
  have hβi : IsIso β := inferInstanceAs (IsIso ((etaleBaseChangeMap w).app F))
  have hβ : Function.Bijective (β.hom.app (op (Scheme.Etale.top (Spec (.of Ω))))) := RestrictsBijectively.bijective_hom_app (asIso β) _
  let B := (etalePullback m).obj F
  obtain ⟨z, hz⟩ : ∃ z : ((etalePullback s).obj A).obj.obj (op (Scheme.Etale.top (Spec (.of Ω)))),
      β.hom.app (op (Scheme.Etale.top (Spec (.of Ω)))) z = B.obj.map (Scheme.Etale.pullbackTopIso fs).hom.op σ := hβ.2 _
  obtain ⟨W, k, hk, y, hy⟩ := exists_etale_app_eq_of_isSepClosed s A z
  let top := Scheme.Etale.top (Spec (.of Ω))
  let r : top ⟶ (Scheme.Etale.pullback s).obj W := Scheme.Etale.toPullback (m := s) (W := W) (V := top) k hk
  have hr₁ : r.left ≫ pullback.fst W.hom s = k := Scheme.Etale.toPullback_left_fst (m := s) (W := W) (V := top) k hk
  -- the arrow from `X'`
  let q : Scheme.Etale.top X' ⟶ (Scheme.Etale.pullback m).obj ((Scheme.Etale.pullback f).obj W) :=
    (Scheme.Etale.pullbackTopIso fs).inv ≫ (Scheme.Etale.pullback fs).map r ≫ (Scheme.Etale.baseChangeComparison w).app W
  have key : σ = B.obj.map q.op (etaleUnitApp m F _ y) := by
    have h₁ : β.hom.app (op top) z = B.obj.map ((Scheme.Etale.pullback fs).map r).op
        (B.obj.map ((Scheme.Etale.baseChangeComparison w).app W).op (etaleUnitApp m F _ y)) := by
      rw [← hy]
      refine (NatTrans.naturality_apply β.hom r.op (etaleUnitApp s A W y)).trans ?_
      exact congrArg (B.obj.map ((Scheme.Etale.pullback fs).map r).op) (Scheme.etaleBaseChangeMap_app_unit w F W y)
    have h₂ : B.obj.map (Scheme.Etale.pullbackTopIso fs).inv.op (B.obj.map (Scheme.Etale.pullbackTopIso fs).hom.op σ) = σ := by
      rw [← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id, Functor.map_id_apply]
    have h₃ (a₁ : Scheme.Etale.top X' ⟶ (Scheme.Etale.pullback fs).obj top)
        (a₂ : (Scheme.Etale.pullback fs).obj top ⟶ (Scheme.Etale.pullback fs).obj ((Scheme.Etale.pullback s).obj W))
        (a₃ : (Scheme.Etale.pullback fs).obj ((Scheme.Etale.pullback s).obj W) ⟶
          (Scheme.Etale.pullback m).obj ((Scheme.Etale.pullback f).obj W)) (u) :
        B.obj.map a₁.op (B.obj.map a₂.op (B.obj.map a₃.op u)) = B.obj.map (a₁ ≫ a₂ ≫ a₃).op u := by
      rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    refine h₂.symm.trans ((congrArg (B.obj.map (Scheme.Etale.pullbackTopIso fs).inv.op) (hz.symm.trans h₁)).trans ?_)
    exact h₃ _ _ _ _
  have hq₂ : q.left ≫ pullback.snd (pullback.snd W.hom f) m = 𝟙 X' := MorphismProperty.Over.w q
  have hq₁ : (q.left ≫ pullback.fst (pullback.snd W.hom f) m) ≫ pullback.fst W.hom f = fs ≫ k := by
    have e₁ : q.left = (Scheme.Etale.pullbackTopIso fs).inv.left ≫ ((Scheme.Etale.pullback fs).map r).left ≫
        Scheme.Etale.baseChangeComparisonHom w W.hom := rfl
    have e₂ := Scheme.Etale.baseChangeComparisonHom_fst_fst w W.hom
    have e₃ : ((Scheme.Etale.pullback fs).map r).left ≫ pullback.fst (pullback.snd W.hom s) fs = pullback.fst top.hom fs ≫ r.left :=
      Scheme.Etale.pullback_map_left_fst fs r
    have e₄ : (Scheme.Etale.pullbackTopIso fs).inv.left ≫ pullback.fst (Scheme.Etale.top (Spec (.of Ω))).hom fs = fs := by
      rw [Scheme.Etale.pullbackTopIso_inv_eq]
      exact pullback.lift_fst _ _ _
    rw [e₁]
    simp only [Category.assoc]
    rw [e₂, ← Category.assoc ((Scheme.Etale.pullback fs).map r).left, e₃, Category.assoc, hr₁, ← Category.assoc, e₄]
  have hk' : (q.left ≫ pullback.fst (pullback.snd W.hom f) m) ≫ pullback.snd W.hom f = (Scheme.Etale.top X').hom ≫ m := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hq₂]
    rfl
  refine ⟨W, k, hk.trans (Category.id_comp s), q.left ≫ pullback.fst (pullback.snd W.hom f) m, hq₁, hk', y, ?_⟩
  rw [key]
  exact SectionMap.ofFamily_app _ _ _ _ q rfl y

end SGA.SGA1.ExposeXIII
