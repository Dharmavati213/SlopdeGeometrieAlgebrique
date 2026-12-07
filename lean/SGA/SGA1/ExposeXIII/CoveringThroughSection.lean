/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.FibreSections
import SGA.SGA1.ExposeXIII.LocallyConstantSheaves

/-!
# SGA 1, Exposé XIII, 4.1: a covering with a section over a geometric fibre

Let `f : X ⟶ S`, and `E` an étale scheme over `X` such that `f_* E` is locally constant with finite values and commutes with the base change to
a geometric point `s`.

* `exists_covering_through_section`: let `σ` be a section of `E` over the geometric fibre `X_s`. Then there are an étale covering `T` of `S`,
  with a point over `s`, and a map `X ×_S T ⟶ E` over `X`, which is `σ` over this point.

This is the step "`E` has a section" of the proof of XIII 4.1. SGA takes for `T` a covering on which `f_* E` is constant.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap etaleUnitApp etaleYoneda IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- A section over `X'` of an étale scheme `E` over `X` is a section of the inverse image of the sheaf represented by `E`. -/
lemma exists_section_eq {X X' : Scheme.{u}} (m : X' ⟶ X) (E : X.Etale) (σ : X' ⟶ E.left) (hσ : σ ≫ E.hom = m) :
    ∃ x : ((etalePullback m).obj ((etaleYoneda X).obj E)).obj.obj (op (Scheme.Etale.top X')),
      ∀ (W : X.Etale) (k' : X' ⟶ W.left) (hk' : k' ≫ W.hom = (Scheme.Etale.top X').hom ≫ m) (y : W ⟶ E),
        (sheafUnitMap m ((etaleYoneda X).obj E)).app (W := W) (V := Scheme.Etale.top X') k' hk' y = x → k' ≫ y.left = σ := by
  let ι := Scheme.etalePullbackYonedaIso m E
  let τ : Scheme.Etale.top X' ⟶ (Scheme.Etale.pullback m).obj E :=
    Scheme.Etale.toPullback (m := m) (W := E) (V := Scheme.Etale.top X') σ (hσ.trans (Category.id_comp m).symm)
  have hτ : τ.left ≫ pullback.fst E.hom m = σ := Scheme.Etale.toPullback_left_fst (m := m) (W := E) (V := Scheme.Etale.top X') σ _
  refine ⟨ι.inv.hom.app _ τ, fun W k' hk' y h ↦ ?_⟩
  let r : Scheme.Etale.top X' ⟶ (Scheme.Etale.pullback m).obj W :=
    Scheme.Etale.toPullback (m := m) (W := W) (V := Scheme.Etale.top X') k' hk'
  have hr : r.left ≫ pullback.fst W.hom m = k' := Scheme.Etale.toPullback_left_fst (m := m) (W := W) (V := Scheme.Etale.top X') k' hk'
  have h₁ : ι.hom.hom.app (op (Scheme.Etale.top X')) (((etalePullback m).obj ((etaleYoneda X).obj E)).obj.map r.op
      (etaleUnitApp m ((etaleYoneda X).obj E) W y)) = r ≫ (Scheme.Etale.pullback m).map y := by
    refine (NatTrans.naturality_apply ι.hom.hom r.op _).trans ?_
    exact congrArg (((etaleYoneda X').obj ((Scheme.Etale.pullback m).obj E)).obj.map r.op) (Scheme.etalePullbackYonedaIso_hom_unit m E W y)
  have h₂ : ι.hom.hom.app (op (Scheme.Etale.top X')) (ι.inv.hom.app (op (Scheme.Etale.top X')) τ) = τ := by
    have h₃ := congrArg (fun a ↦ a.hom.app (op (Scheme.Etale.top X')) τ) ι.inv_hom_id
    exact h₃
  have h₃ : r ≫ (Scheme.Etale.pullback m).map y = τ := h₁.symm.trans ((congrArg (ι.hom.hom.app (op (Scheme.Etale.top X'))) h).trans h₂)
  rw [← hτ, ← h₃]
  change _ = (r.left ≫ ((Scheme.Etale.pullback m).map y).left) ≫ pullback.fst E.hom m
  rw [Category.assoc, Scheme.Etale.pullback_map_left_fst, ← Category.assoc, hr]

/-- **The main step of XIII 4.1**: let `E` be étale over `X`, such that `f_* E` is locally constant with finite values and commutes with the base
change to a geometric point `s` of `S`. Let `σ` be a section of `E` over the geometric fibre `X_s`. There are an étale covering `T` of `S`, a
point `t` of `T` over `s`, and a map `X ×_S T ⟶ E` over `X`, whose restriction to the fibre at `t` is `σ`. -/
theorem exists_covering_through_section {X S X' : Scheme.{u}} {f : X ⟶ S} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s : Spec (.of Ω) ⟶ S} {m : X' ⟶ X} {fs : X' ⟶ Spec (.of Ω)} (w : m ≫ f = fs ≫ s) (E : X.Etale)
    (hbc : IsIso ((etaleBaseChangeMap w).app ((etaleYoneda X).obj E)))
    (hlc : IsLocallyConstantFiniteSheaf ((etalePushforward f).obj ((etaleYoneda X).obj E))) (σ : X' ⟶ E.left) (hσ : σ ≫ E.hom = m) :
    ∃ (T : S.Etale) (_ : IsFinite T.hom) (t : Spec (.of Ω) ⟶ T.left) (_ : t ≫ T.hom = s) (ψ : pullback T.hom f ⟶ E.left)
      (_ : ψ ≫ E.hom = pullback.snd T.hom f) (k' : X' ⟶ pullback T.hom f), k' ≫ pullback.fst T.hom f = fs ≫ t ∧
        k' ≫ pullback.snd T.hom f = m ∧ k' ≫ ψ = σ := by
  obtain ⟨x, hx⟩ := exists_section_eq m E σ hσ
  obtain ⟨W, k, hk, k', hk'₁, hk'₂, y, hy⟩ := exists_app_eq_of_isIso_etaleBaseChangeMap w ((etaleYoneda X).obj E) x
  let y' : (Scheme.Etale.pullback f).obj W ⟶ E := y
  have hy' : k' ≫ y'.left = σ := hx ((Scheme.Etale.pullback f).obj W) k' hk'₂ y' hy
  obtain ⟨T, hT, ⟨i⟩⟩ := exists_etaleYoneda_iso hlc
  -- the map from `X ×_S T`
  let A := (etalePushforward f).obj ((etaleYoneda X).obj E)
  let ψ : (Scheme.Etale.pullback f).obj T ⟶ E := (i.hom.hom.app (op T) (𝟙 T) : A.obj.obj (op T))
  let g : W ⟶ T := i.inv.hom.app (op W) (y : A.obj.obj (op W))
  have h₁ : i.hom.hom.app (op W) (i.inv.hom.app (op W) (y : A.obj.obj (op W))) = y := by
    have h₂ := congrArg (fun a ↦ a.hom.app (op W) (y : A.obj.obj (op W))) i.inv_hom_id
    exact h₂
  have hg : (Scheme.Etale.pullback f).map g ≫ ψ = y' := by
    have h₂ := NatTrans.naturality_apply i.hom.hom g.op (𝟙 T)
    have h₃ : ((etaleYoneda S).obj T).obj.map g.op (𝟙 T) = g := Category.comp_id g
    rw [h₃] at h₂
    exact h₂.symm.trans h₁
  have hgl : g.left ≫ T.hom = W.hom := MorphismProperty.Over.w g
  refine ⟨T, hT, k ≫ g.left, by rw [Category.assoc, hgl, hk], ψ.left, MorphismProperty.Over.w ψ,
    k' ≫ ((Scheme.Etale.pullback f).map g).left, ?_, ?_, ?_⟩
  · have e₁ : ((Scheme.Etale.pullback f).map g).left ≫ pullback.fst T.hom f = pullback.fst W.hom f ≫ g.left :=
      Scheme.Etale.pullback_map_left_fst f g
    rw [Category.assoc, e₁, ← Category.assoc, hk'₁, Category.assoc]
  · have e₁ : ((Scheme.Etale.pullback f).map g).left ≫ pullback.snd T.hom f = pullback.snd W.hom f :=
      MorphismProperty.Over.w ((Scheme.Etale.pullback f).map g)
    rw [Category.assoc, e₁, hk'₂]
    exact Category.id_comp m
  · have e₁ : ((Scheme.Etale.pullback f).map g).left ≫ ψ.left = y'.left := congrArg (·.left) hg
    rw [Category.assoc, e₁, hy']

end SGA.SGA1.ExposeXIII
