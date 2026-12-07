/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.EtaleStalkProperLimit
import SGA.SGA1.ExposeXIII.ConstantGroupModel

/-!
# SGA 1, Exposé XIII, 1.4: maps between coverings near a geometric point

Notation of `SGA.SGA1.ExposeXIII.ConstantGroupModel`. The covering `V'` of `X'` and the covering `V` of `X ×_Y k`
(`k` an étale neighbourhood in `Y`) agree over the strict localization of `Y'`.

* `exists_equivariant_hom`: there is an étale neighbourhood `N` of the point in `Y'`, with a map `N ⟶ k`, and a map from
  the inverse image of `V` on `X' ×_{Y'} N` to `V'`, compatible with the actions.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Limit

variable {T Y X : Scheme.{u}} (f : T ⟶ Y) [QuasiCompact f] [QuasiSeparated f] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Y)

/-- Finitely many pairs of maps over `X`, from a neighbourhood to a scheme étale over `X`, which agree over the strict
localization, agree over a smaller neighbourhood. -/
lemma exists_common_eq {C : Type u} [Finite C] (t : T ⟶ X) {E : Scheme.{u}} (p : E ⟶ X) [Etale p] (k : y.AffineEtaleNbhd)
    (a b : C → ((y.affineEtaleNbhdPullbackDiagram f).obj k ⟶ E))
    (ha : ∀ c, a c ≫ p = pullback.snd k.nbhd.hom f ≫ t) (hb : ∀ c, b c ≫ p = pullback.snd k.nbhd.hom f ≫ t)
    (hab : ∀ c, (y.affineEtaleNbhdPullbackCone f).π.app k ≫ a c = (y.affineEtaleNbhdPullbackCone f).π.app k ≫ b c) :
    ∃ (k' : y.AffineEtaleNbhd) (u : k' ⟶ k), ∀ c, (y.affineEtaleNbhdPullbackDiagram f).map u ≫ a c =
      (y.affineEtaleNbhdPullbackDiagram f).map u ≫ b c := by
  classical
  let D := y.affineEtaleNbhdPullbackDiagram f
  let τ : D ⟶ (Functor.const _).obj X :=
    { app k := pullback.snd k.nbhd.hom f ≫ t
      naturality k k' g := by
        have h₁ : D.map g ≫ pullback.snd k'.nbhd.hom f = pullback.snd k.nbhd.hom f :=
          (pullback.lift_snd _ _ _).trans (Category.comp_id _)
        change D.map g ≫ pullback.snd k'.nbhd.hom f ≫ t = (pullback.snd k.nbhd.hom f ≫ t) ≫ 𝟙 _
        rw [Category.comp_id, reassoc_of% h₁] }
  have h (c : C) : ∃ (k' : y.AffineEtaleNbhd) (u : k' ⟶ k), D.map u ≫ a c = D.map u ≫ b c :=
    Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType D τ p (y.affineEtaleNbhdPullbackCone f)
      (y.isLimitAffineEtaleNbhdPullbackCone f) (a c) (b c) (ha c).symm (hb c).symm (hab c)
  choose k' u hu using h
  have := Fintype.ofFinite C
  obtain ⟨S, hS⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image fun c ↦ Over.mk (u c))
  refine ⟨S.left, S.hom, fun c ↦ ?_⟩
  obtain ⟨v⟩ := hS (X := Over.mk (u c)) (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  have hv : v.left ≫ u c = S.hom := Over.w v
  rw [← hv, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (D.map v.left ≫ ·) (hu c)

end Limit

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}

/-- Two maps from a strict localization to a scheme étale over the base, which agree at the geometric point, are
equal. -/
lemma strictLocalization_hom_ext {Y₃ Y₁ : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y₃ : Spec (.of Ω) ⟶ Y₃)
    (r : Y₃ ⟶ Y) (e : Y₁ ⟶ Y) [Etale e] {a b : Spec y₃.strictLocalization ⟶ Y₁}
    (ha : a ≫ e = y₃.fromSpecStrictLocalization ≫ r) (hb : b ≫ e = y₃.fromSpecStrictLocalization ≫ r)
    (hab : y₃.toSpecStrictLocalization ≫ a = y₃.toSpecStrictLocalization ≫ b) : a = b := by
  let a' : Spec y₃.strictLocalization ⟶ pullback e r := pullback.lift a y₃.fromSpecStrictLocalization ha
  let b' : Spec y₃.strictLocalization ⟶ pullback e r := pullback.lift b y₃.fromSpecStrictLocalization hb
  have h₁ : a' = b' := by
    refine y₃.eq_of_comp_toSpecStrictLocalization (pullback.snd e r) (pullback.lift_snd _ _ _)
      (pullback.lift_snd _ _ _) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, hab]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [← pullback.lift_fst a y₃.fromSpecStrictLocalization ha, ← pullback.lift_fst b y₃.fromSpecStrictLocalization hb]
  exact congrArg (· ≫ pullback.fst e r) h₁

section Spread

variable [QuasiCompact f] [QuasiSeparated f] (hsq : IsPullback h f' f g) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (y : Spec (.of Ω) ⟶ Y') {C : Type u} [Finite C] (V' : FiniteEtaleOver X') (act' : C → (V' ⟶ V'))
  (k : (y ≫ g).AffineEtaleNbhd) (V : FiniteEtaleOver (pullback k.nbhd.hom f)) (act : C → (V ⟶ V))
  (P : pullback V'.hom (pullback.snd y.fromSpecStrictLocalization f') ⟶ V.left)
  (hP : IsPullback P (pullback.snd V'.hom (pullback.snd y.fromSpecStrictLocalization f')) V.hom
        (Scheme.strictLocalizationPullbackMap hsq.w y ≫ ((y ≫ g).affineEtaleNbhdPullbackCone f).π.app k))
  (hact : ∀ c : C, pullback.map V'.hom (pullback.snd y.fromSpecStrictLocalization f') V'.hom
        (pullback.snd y.fromSpecStrictLocalization f') (act' c).left (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans (MorphismProperty.Over.w (act' c)).symm) (by simp) ≫ P =
            P ≫ (act c).left)

include hP hact in
/-- Over an étale neighbourhood `N` of the point in `Y'`, there is a map from the inverse image of `V` to `V'`, compatible
with the actions. -/
theorem exists_equivariant_hom :
    ∃ (N : Scheme.{u}) (n : N ⟶ Y') (_ : Etale n) (ν : N ⟶ k.nbhd.left) (_ : ν ≫ k.nbhd.hom = n ≫ g)
      (M : Scheme.{u}) (m : M ⟶ X') (_ : Etale m) (m₁ : M ⟶ N) (_ : IsPullback m m₁ f' n)
      (b : M ⟶ pullback k.nbhd.hom f) (_ : b ≫ pullback.fst k.nbhd.hom f = m₁ ≫ ν)
      (_ : b ≫ pullback.snd k.nbhd.hom f = m ≫ h) (σ : pullback V.hom b ⟶ V'.left),
      (∃ z : Spec (.of Ω) ⟶ N, z ≫ n = y) ∧ σ ≫ V'.hom = pullback.snd V.hom b ≫ m ∧
      ∀ c, pullback.map V.hom b V.hom b (act c).left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (MorphismProperty.Over.w (act c)).symm) (by simp) ≫ σ =
          σ ≫ (act' c).left := by
  have hVfin : IsFinite V.hom := V.prop.1
  have hV'et : Etale V'.hom := V'.prop.2
  let e := k.nbhd.hom
  have he : Etale e := k.nbhd.prop
  let X₁ := pullback e f
  -- the neighbourhood `Y₃ = Y' ×_Y k`
  let a₀ : pullback g e ⟶ Y' := pullback.fst g e
  let b₀ : pullback g e ⟶ k.nbhd.left := pullback.snd g e
  have hab₀ : b₀ ≫ e = a₀ ≫ g := pullback.condition.symm
  let X₃ := pullback f' a₀
  let a' : X₃ ⟶ X' := pullback.fst f' a₀
  let f₃ : X₃ ⟶ pullback g e := pullback.snd f' a₀
  have haf : a' ≫ f' = f₃ ≫ a₀ := pullback.condition
  have hb' : (f₃ ≫ b₀) ≫ e = (a' ≫ h) ≫ f := by
    rw [Category.assoc, hab₀, Category.assoc, hsq.w, reassoc_of% haf]
  let b' : X₃ ⟶ X₁ := pullback.lift (f₃ ≫ b₀) (a' ≫ h) hb'
  have hb'₁ : b' ≫ pullback.fst e f = f₃ ≫ b₀ := pullback.lift_fst _ _ _
  have hb'₂ : b' ≫ pullback.snd e f = a' ≫ h := pullback.lift_snd _ _ _
  have hkp : k.point.left ≫ e = y ≫ g := Over.w k.point
  let y₃ : Spec (.of Ω) ⟶ pullback g e := pullback.lift y k.point.left hkp.symm
  have hy₃ : y₃ ≫ a₀ = y := pullback.lift_fst _ _ _
  have hy₃' : y₃ ≫ b₀ = k.point.left := pullback.lift_snd _ _ _
  -- the inverse image of `V`
  let T := pullback V.hom b'
  let t₁ : T ⟶ V.left := pullback.fst V.hom b'
  let t₂ : T ⟶ X₃ := pullback.snd V.hom b'
  have ht : t₁ ≫ V.hom = t₂ ≫ b' := pullback.condition
  have hf' : QuasiCompact f' := MorphismProperty.of_isPullback hsq inferInstance
  have hf'' : QuasiSeparated f' := MorphismProperty.of_isPullback hsq inferInstance
  let fT : T ⟶ pullback g e := t₂ ≫ f₃
  have hfT₁ : QuasiCompact fT := inferInstance
  have hfT₂ : QuasiSeparated fT := inferInstance
  -- the map over the strict localization
  let B := pullback y₃.fromSpecStrictLocalization fT
  let r₁ : B ⟶ Spec y₃.strictLocalization := pullback.fst _ _
  let r₂ : B ⟶ T := pullback.snd _ _
  have hr : r₁ ≫ y₃.fromSpecStrictLocalization = r₂ ≫ t₂ ≫ f₃ := pullback.condition
  let ψ : Spec y₃.strictLocalization ⟶ Spec y.strictLocalization :=
    a₀.strictLocalizationMap y₃ ≫ (Scheme.Hom.strictLocalizationIsoOfEq hy₃).hom
  have hψ : ψ ≫ y.fromSpecStrictLocalization = y₃.fromSpecStrictLocalization ≫ a₀ := by
    rw [Category.assoc, Scheme.Hom.strictLocalizationIsoOfEq_hom_fromSpecStrictLocalization,
      Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
  have hψ' : y₃.toSpecStrictLocalization ≫ ψ = y.toSpecStrictLocalization := by
    rw [← Category.assoc, Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap,
      Scheme.Hom.toSpecStrictLocalization_strictLocalizationIsoOfEq_hom]
  let j : B ⟶ pullback y.fromSpecStrictLocalization f' := pullback.lift (r₁ ≫ ψ) (r₂ ≫ t₂ ≫ a') (by
    rw [Category.assoc, hψ, reassoc_of% hr, Category.assoc, Category.assoc, haf])
  have hj₁ : j ≫ pullback.fst _ _ = r₁ ≫ ψ := pullback.lift_fst _ _ _
  have hj₂ : j ≫ pullback.snd _ _ = r₂ ≫ t₂ ≫ a' := pullback.lift_snd _ _ _
  let q := Scheme.strictLocalizationPullbackMap hsq.w y
  have hloc : ψ ≫ g.strictLocalizationMap y ≫ (y ≫ g).etaleNbhdHom k.nbhd k.point =
      y₃.fromSpecStrictLocalization ≫ b₀ := by
    refine strictLocalization_hom_ext y₃ (a₀ ≫ g) e ?_ ?_ ?_
    · have h₁ : (y ≫ g).etaleNbhdHom k.nbhd k.point ≫ e = (y ≫ g).fromSpecStrictLocalization :=
        Scheme.Hom.etaleNbhdHom_comp_hom _ _ _
      refine ((Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (g.strictLocalizationMap y ≫ ·) h₁)))).trans ?_
      rw [Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, reassoc_of% hψ]
    · rw [Category.assoc, hab₀]
    · rw [reassoc_of% hψ', Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap_assoc,
        Scheme.Hom.toSpecStrictLocalization_etaleNbhdHom,
        Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization_assoc, hy₃']
  have hcompat : (r₂ ≫ t₁) ≫ V.hom = j ≫ q ≫ ((y ≫ g).affineEtaleNbhdPullbackCone f).π.app k := by
    have p₁ : ((y ≫ g).affineEtaleNbhdPullbackCone f).π.app k ≫ pullback.fst e f =
        pullback.fst _ _ ≫ (y ≫ g).etaleNbhdHom k.nbhd k.point := pullback.lift_fst _ _ _
    have p₂ : ((y ≫ g).affineEtaleNbhdPullbackCone f).π.app k ≫ pullback.snd e f =
        pullback.snd _ _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    rw [Category.assoc, ht]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hb'₁, Category.assoc, Category.assoc, p₁,
        Scheme.strictLocalizationPullbackMap_fst_assoc, reassoc_of% hj₁, hloc, reassoc_of% hr]
    · rw [Category.assoc, Category.assoc, hb'₂, Category.assoc, Category.assoc, p₂,
        Scheme.strictLocalizationPullbackMap_snd, reassoc_of% hj₂]
  let z : B ⟶ pullback V'.hom (pullback.snd y.fromSpecStrictLocalization f') := hP.lift (r₂ ≫ t₁) j hcompat
  have hz₁ : z ≫ P = r₂ ≫ t₁ := hP.lift_fst _ _ _
  have hz₂ : z ≫ pullback.snd _ _ = j := hP.lift_snd _ _ _
  let τ : B ⟶ V'.left := z ≫ pullback.fst _ _
  have hτ : τ ≫ V'.hom = r₂ ≫ t₂ ≫ a' := by
    rw [Category.assoc, pullback.condition, reassoc_of% hz₂, hj₂]
  -- it comes from a neighbourhood
  let ET : T.Etale := Scheme.Etale.mk (pullback.snd V'.hom (t₂ ≫ a'))
  obtain ⟨k₃, s₃, hs₃⟩ := fT.exists_etaleNbhd_hom_of_strictLocalization y₃ ET
    (pullback.lift τ r₂ hτ) (pullback.lift_snd _ _ _)
  let σ₀ : (y₃.affineEtaleNbhdPullbackDiagram fT).obj k₃ ⟶ V'.left := s₃.left ≫ pullback.fst V'.hom (t₂ ≫ a')
  have hs₃' : s₃.left ≫ pullback.snd V'.hom (t₂ ≫ a') = pullback.snd k₃.nbhd.hom fT := MorphismProperty.Over.w s₃
  have hσ₀ : σ₀ ≫ V'.hom = pullback.snd k₃.nbhd.hom fT ≫ t₂ ≫ a' := by
    rw [Category.assoc, pullback.condition, reassoc_of% hs₃']
  have hσ₀' : (y₃.affineEtaleNbhdPullbackCone fT).π.app k₃ ≫ σ₀ = τ := by
    rw [← Category.assoc, hs₃, pullback.lift_fst]
  -- the action on `T`
  let ρ (c : C) : T ⟶ T := pullback.map V.hom b' V.hom b' (act c).left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (MorphismProperty.Over.w (act c)).symm) (by simp)
  have hρ₁ (c : C) : ρ c ≫ t₁ = t₁ ≫ (act c).left := pullback.lift_fst _ _ _
  have hρ₂ (c : C) : ρ c ≫ t₂ = t₂ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hρf (c : C) : ρ c ≫ fT = fT := by rw [reassoc_of% hρ₂]
  let ρk (k : y₃.AffineEtaleNbhd) (c : C) : (y₃.affineEtaleNbhdPullbackDiagram fT).obj k ⟶
      (y₃.affineEtaleNbhdPullbackDiagram fT).obj k :=
    pullback.map _ _ _ _ (𝟙 _) (ρ c) (𝟙 _) (by simp) (by rw [Category.comp_id, hρf])
  have hρk₁ (k) (c : C) : ρk k c ≫ pullback.fst k.nbhd.hom fT = pullback.fst k.nbhd.hom fT :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hρk₂ (k) (c : C) : ρk k c ≫ pullback.snd k.nbhd.hom fT = pullback.snd k.nbhd.hom fT ≫ ρ c :=
    pullback.lift_snd _ _ _
  let ρB (c : C) : B ⟶ B := pullback.map _ _ _ _ (𝟙 _) (ρ c) (𝟙 _) (by simp) (by rw [Category.comp_id, hρf])
  have hρB₁ (c : C) : ρB c ≫ r₁ = r₁ := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hρB₂ (c : C) : ρB c ≫ r₂ = r₂ ≫ ρ c := pullback.lift_snd _ _ _
  have hact' (c : C) : (act' c).left ≫ V'.hom = V'.hom := MorphismProperty.Over.w (act' c)
  have hτρ (c : C) : ρB c ≫ τ = τ ≫ (act' c).left := by
    let A := pullback.map V'.hom (pullback.snd y.fromSpecStrictLocalization f') V'.hom
        (pullback.snd y.fromSpecStrictLocalization f') (act' c).left (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans (MorphismProperty.Over.w (act' c)).symm) (by simp)
    have hA₁ : A ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (act' c).left := pullback.lift_fst _ _ _
    have hA₂ : A ≫ pullback.snd _ _ = pullback.snd _ _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have hA₃ : A ≫ P = P ≫ (act c).left := hact c
    have hzz : ρB c ≫ z = z ≫ A := by
      apply hP.hom_ext
      · rw [Category.assoc, Category.assoc, hz₁, hA₃, reassoc_of% hz₁, reassoc_of% hρB₂, hρ₁]
      · rw [Category.assoc, Category.assoc, hz₂, hA₂, hz₂]
        apply pullback.hom_ext
        · rw [Category.assoc, hj₁, reassoc_of% hρB₁]
        · rw [Category.assoc, hj₂, reassoc_of% hρB₂, reassoc_of% hρ₂]
    rw [reassoc_of% hzz, hA₁]
    exact (Category.assoc _ _ _).symm
  obtain ⟨k₄, u, hu⟩ := exists_common_eq fT y₃ (t₂ ≫ a') V'.hom k₃ (fun c ↦ ρk k₃ c ≫ σ₀)
    (fun c ↦ σ₀ ≫ (act' c).left)
    (fun c ↦ by rw [Category.assoc, hσ₀, reassoc_of% hρk₂, reassoc_of% hρ₂])
    (fun c ↦ by rw [Category.assoc, hact', hσ₀])
    (fun c ↦ by
      have h₁ : (y₃.affineEtaleNbhdPullbackCone fT).π.app k₃ ≫ ρk k₃ c =
          ρB c ≫ (y₃.affineEtaleNbhdPullbackCone fT).π.app k₃ := by
        apply pullback.hom_ext
        · simp only [Scheme.Hom.affineEtaleNbhdPullbackCone_π_app, pullback.map, Category.assoc, ρk, ρB,
            limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app, limit.lift_π_assoc, cospan_left,
            Category.comp_id, Category.id_comp]
        · simp only [Scheme.Hom.affineEtaleNbhdPullbackCone_π_app, pullback.map, Category.assoc, ρk, ρB,
            limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app, limit.lift_π_assoc, cospan_right,
            Category.comp_id, Category.id_comp]
      rw [reassoc_of% h₁, hσ₀', reassoc_of% hσ₀', hτρ])
  -- conclusion
  have hD : (y₃.affineEtaleNbhdPullbackDiagram fT).map u ≫ pullback.snd k₃.nbhd.hom fT =
      pullback.snd k₄.nbhd.hom fT := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  let σ₄ : pullback k₄.nbhd.hom fT ⟶ V'.left := (y₃.affineEtaleNbhdPullbackDiagram fT).map u ≫ σ₀
  have hσ₄ : σ₄ ≫ V'.hom = pullback.snd k₄.nbhd.hom fT ≫ t₂ ≫ a' := by
    rw [Category.assoc, hσ₀, reassoc_of% hD]
  have hσ₄ρ (c : C) : ρk k₄ c ≫ σ₄ = σ₄ ≫ (act' c).left := by
    have h₁ : ρk k₄ c ≫ (y₃.affineEtaleNbhdPullbackDiagram fT).map u =
        (y₃.affineEtaleNbhdPullbackDiagram fT).map u ≫ ρk k₃ c := by
      have h₂ (k k' : y₃.AffineEtaleNbhd) (u : k ⟶ k') : (y₃.affineEtaleNbhdPullbackDiagram fT).map u ≫
          pullback.fst k'.nbhd.hom fT = pullback.fst k.nbhd.hom fT ≫ y₃.affineEtaleNbhdDiagram.map u :=
        pullback.lift_fst _ _ _
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, h₂, hρk₁, reassoc_of% hρk₁, h₂]
      · rw [Category.assoc, Category.assoc, hD, hρk₂, hρk₂, reassoc_of% hD]
    have h₃ := hu c
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ₀) h₁).trans ((Category.assoc _ _ _).trans
      (h₃.trans (Category.assoc _ _ _).symm)))
  -- the scheme `X' ×_{Y'} N`
  let N := k₄.nbhd.left
  let n₃ : N ⟶ pullback g e := k₄.nbhd.hom
  have hn₃ : Etale n₃ := k₄.nbhd.prop
  let M := pullback f₃ n₃
  let m₃ : M ⟶ X₃ := pullback.fst f₃ n₃
  let m₁ : M ⟶ N := pullback.snd f₃ n₃
  have hm : m₃ ≫ f₃ = m₁ ≫ n₃ := pullback.condition
  let θ : pullback V.hom (m₃ ≫ b') ⟶ pullback n₃ fT := pullback.lift (pullback.snd _ _ ≫ m₁)
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ m₃) (by rw [pullback.condition, Category.assoc])) (by
      rw [Category.assoc, ← hm]
      change _ = pullback.lift _ _ _ ≫ t₂ ≫ f₃
      rw [pullback.lift_snd_assoc, Category.assoc])
  have hθ₁ : θ ≫ pullback.fst n₃ fT = pullback.snd _ _ ≫ m₁ := pullback.lift_fst _ _ _
  have hθ₂ : θ ≫ pullback.snd n₃ fT ≫ t₁ = pullback.fst _ _ := by
    rw [pullback.lift_snd_assoc, pullback.lift_fst]
  have hθ₃ : θ ≫ pullback.snd n₃ fT ≫ t₂ = pullback.snd _ _ ≫ m₃ := by
    rw [pullback.lift_snd_assoc, pullback.lift_snd]
  refine ⟨N, n₃ ≫ a₀, inferInstance, n₃ ≫ b₀, ?_, M, m₃ ≫ a', inferInstance, m₁,
    (IsPullback.of_hasPullback f₃ n₃).paste_horiz (IsPullback.of_hasPullback f' a₀), m₃ ≫ b', ?_, ?_, θ ≫ σ₄, ?_, ?_,
    fun c ↦ ?_⟩
  · rw [Category.assoc, Category.assoc, hab₀]
  · rw [Category.assoc, hb'₁, reassoc_of% hm]
  · rw [Category.assoc, hb'₂, Category.assoc]
  · refine ⟨k₄.point.left, ?_⟩
    have h₁ : k₄.point.left ≫ n₃ = y₃ := Over.w k₄.point
    rw [reassoc_of% h₁, hy₃]
  · rw [Category.assoc, hσ₄, reassoc_of% hθ₃]
  · let R : pullback V.hom (m₃ ≫ b') ⟶ pullback V.hom (m₃ ≫ b') :=
      pullback.map V.hom (m₃ ≫ b') V.hom (m₃ ≫ b') (act c).left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (MorphismProperty.Over.w (act c)).symm) (by simp)
    have hR₁ : R ≫ pullback.fst V.hom (m₃ ≫ b') = pullback.fst V.hom (m₃ ≫ b') ≫ (act c).left :=
      pullback.lift_fst _ _ _
    have hR₂ : R ≫ pullback.snd V.hom (m₃ ≫ b') = pullback.snd V.hom (m₃ ≫ b') :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have k₁ : (R ≫ θ) ≫ pullback.fst n₃ fT = (θ ≫ ρk k₄ c) ≫ pullback.fst n₃ fT := by
      refine (Category.assoc _ _ _).trans ((congrArg (R ≫ ·) hθ₁).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) (hρk₁ k₄ c)).trans hθ₁)).symm
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m₁) hR₂)
    have k₂ : ((R ≫ θ) ≫ pullback.snd n₃ fT) ≫ t₁ = ((θ ≫ ρk k₄ c) ≫ pullback.snd n₃ fT) ≫ t₁ := by
      have h₂ : ρk k₄ c ≫ pullback.snd n₃ fT ≫ t₁ = (pullback.snd n₃ fT ≫ t₁) ≫ (act c).left :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t₁) (hρk₂ k₄ c)).trans ((Category.assoc _ _ _).trans
          ((congrArg (pullback.snd n₃ fT ≫ ·) (hρ₁ c)).trans (Category.assoc _ _ _).symm)))
      refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (R ≫ ·) hθ₂).trans ?_))
      refine hR₁.trans ?_
      exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) h₂).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (act c).left) hθ₂))))).symm
    have k₃ : ((R ≫ θ) ≫ pullback.snd n₃ fT) ≫ t₂ = ((θ ≫ ρk k₄ c) ≫ pullback.snd n₃ fT) ≫ t₂ := by
      have h₂ : ρk k₄ c ≫ pullback.snd n₃ fT ≫ t₂ = pullback.snd n₃ fT ≫ t₂ :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t₂) (hρk₂ k₄ c)).trans ((Category.assoc _ _ _).trans
          (congrArg (pullback.snd n₃ fT ≫ ·) (hρ₂ c))))
      refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (R ≫ ·) hθ₃).trans ?_))
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m₃) hR₂)).trans ?_
      exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) h₂).trans hθ₃))).symm
    have k₄' : R ≫ θ = θ ≫ ρk k₄ c := pullback.hom_ext k₁ (pullback.hom_ext k₂ k₃)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ₄) k₄').trans ((Category.assoc _ _ _).trans
      ((congrArg (θ ≫ ·) (hσ₄ρ c)).trans (Category.assoc _ _ _).symm)))

end Spread

end SGA.SGA1.ExposeXIII
