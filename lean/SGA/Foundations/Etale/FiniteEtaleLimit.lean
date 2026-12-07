/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleOverLimit
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.RestrictionToClosedSubscheme

/-!
# Restriction of finite étale covers along a limit of morphisms

Let `D₁, D₂ : J ⥤ Scheme` be cofiltered diagrams of quasi-compact quasi-separated schemes with
affine transition morphisms, with limits `X₁ = lim D₁` and `X₂ = lim D₂`, and let
`ι : D₂ ⟶ D₁` be a natural transformation inducing `φ : X₂ ⟶ X₁`. Since finite étale covers of a
limit are the colimit of the finite étale covers of the stages ([Stacks, Tag 0BTV]), base change
along `φ` inherits properties of base change along the `ιⱼ`:

* `AlgebraicGeometry.essSurj_finiteEtaleBaseChange_of_isLimit`: if every `FÉt(D₁ j) ⥤ FÉt(D₂ j)`
  is essentially surjective, so is `FÉt(X₁) ⥤ FÉt(X₂)`;
* `AlgebraicGeometry.nonempty_fullyFaithful_finiteEtaleBaseChange_of_isLimit`: the same for full
  faithfulness (through sections, with the spreading out of morphisms to schemes of finite
  presentation, [Stacks, Tag 01ZC]).

The typical application is `X₁ = Spec 𝒪_{X,x}`, the limit of the affine open neighbourhoods of
`x`, and `X₂` the preimage in `Spec 𝒪_{X,x}` of an open `U` of `X`, the limit of their
intersections with `U` (`AlgebraicGeometry.isLimitOpensSpecStalkCone`).
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

section Sections

/-- The morphism into a base-changed finite étale cover given by its two components. -/
noncomputable def finiteEtalePullbackLift {X S Y : Scheme.{u}} (g : X ⟶ S)
    (A : FiniteEtaleOver S) (t : Y ⟶ A.left) (k : Y ⟶ X) (h : t ≫ A.hom = k ≫ g) :
    Y ⟶ ((finiteEtaleBaseChange g).obj A).left :=
  pullback.lift t k h

@[reassoc (attr := simp)]
lemma finiteEtalePullbackLift_proj {X S Y : Scheme.{u}} (g : X ⟶ S) (A : FiniteEtaleOver S)
    (t : Y ⟶ A.left) (k : Y ⟶ X) (h : t ≫ A.hom = k ≫ g) :
    finiteEtalePullbackLift g A t k h ≫ finiteEtaleBaseChangeProj g A = t :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma finiteEtalePullbackLift_hom {X S Y : Scheme.{u}} (g : X ⟶ S) (A : FiniteEtaleOver S)
    (t : Y ⟶ A.left) (k : Y ⟶ X) (h : t ≫ A.hom = k ≫ g) :
    finiteEtalePullbackLift g A t k h ≫ ((finiteEtaleBaseChange g).obj A).hom = k :=
  pullback.lift_snd _ _ _

/-- Sections of a base-changed finite étale cover: for `e : W ≅ g^* A`, the morphisms `Y ⟶ W`
over `k : Y ⟶ X` are the morphisms `Y ⟶ A` over `k ≫ g`. -/
noncomputable def finiteEtaleSectionEquiv {X S Y : Scheme.{u}} {g : X ⟶ S} {W : FiniteEtaleOver X}
    {A : FiniteEtaleOver S} (e : W ≅ (finiteEtaleBaseChange g).obj A) (k : Y ⟶ X) :
    {s : Y ⟶ W.left // s ≫ W.hom = k} ≃ {t : Y ⟶ A.left // t ≫ A.hom = k ≫ g} where
  toFun s := ⟨s.1 ≫ e.hom.left ≫ finiteEtaleBaseChangeProj g A, by
    have hw : e.hom.left ≫ ((finiteEtaleBaseChange g).obj A).hom = W.hom :=
      MorphismProperty.Over.w e.hom
    rw [Category.assoc, Category.assoc, finiteEtaleBaseChangeProj_comp_hom,
      ← Category.assoc e.hom.left, hw, ← Category.assoc, s.2]⟩
  invFun t := ⟨finiteEtalePullbackLift g A t.1 k t.2 ≫ e.inv.left, by
    have hw : e.inv.left ≫ W.hom = ((finiteEtaleBaseChange g).obj A).hom :=
      MorphismProperty.Over.w e.inv
    rw [Category.assoc, hw, finiteEtalePullbackLift_hom]⟩
  left_inv s := by
    have hw : e.hom.left ≫ ((finiteEtaleBaseChange g).obj A).hom = W.hom :=
      MorphismProperty.Over.w e.hom
    apply Subtype.ext
    change finiteEtalePullbackLift g A _ k _ ≫ e.inv.left = s.1
    have h : finiteEtalePullbackLift g A (s.1 ≫ e.hom.left ≫ finiteEtaleBaseChangeProj g A) k
        (by rw [Category.assoc, Category.assoc, finiteEtaleBaseChangeProj_comp_hom,
          ← Category.assoc e.hom.left, hw, ← Category.assoc, s.2]) = s.1 ≫ e.hom.left := by
      apply finiteEtaleBaseChangeProj_hom_ext
      · rw [finiteEtalePullbackLift_proj, Category.assoc]
      · rw [finiteEtalePullbackLift_hom, Category.assoc, hw, s.2]
    rw [h, Category.assoc, ← MorphismProperty.Comma.comp_left, e.hom_inv_id]
    exact Category.comp_id _
  right_inv t := by
    apply Subtype.ext
    change (finiteEtalePullbackLift g A t.1 k t.2 ≫ e.inv.left) ≫ e.hom.left ≫
      finiteEtaleBaseChangeProj g A = t.1
    rw [Category.assoc, ← Category.assoc e.inv.left, ← MorphismProperty.Comma.comp_left,
      e.inv_hom_id]
    exact finiteEtalePullbackLift_proj _ _ _ _ _

lemma finiteEtaleSectionEquiv_comp {X S Y Y' : Scheme.{u}} {g : X ⟶ S} {W : FiniteEtaleOver X}
    {A : FiniteEtaleOver S} (e : W ≅ (finiteEtaleBaseChange g).obj A) (k : Y ⟶ X) (j : Y' ⟶ Y)
    (s : {s : Y ⟶ W.left // s ≫ W.hom = k}) :
    (finiteEtaleSectionEquiv e (j ≫ k) ⟨j ≫ s.1, by rw [Category.assoc, s.2]⟩).1 =
      j ≫ (finiteEtaleSectionEquiv e k s).1 :=
  Category.assoc _ _ _

end Sections

variable {J : Type u} [Category.{u} J] [IsCofiltered J] {D₁ D₂ : J ⥤ Scheme.{u}}
  [∀ {i j : J} (f : i ⟶ j), IsAffineHom (D₁.map f)]
  [∀ {i j : J} (f : i ⟶ j), IsAffineHom (D₂.map f)]
  [∀ j, CompactSpace (D₁.obj j)] [∀ j, QuasiSeparatedSpace (D₁.obj j)]
  [∀ j, CompactSpace (D₂.obj j)] [∀ j, QuasiSeparatedSpace (D₂.obj j)]
  {c₁ : Cone D₁} (hc₁ : IsLimit c₁) {c₂ : Cone D₂} (hc₂ : IsLimit c₂)
  (ι : D₂ ⟶ D₁) (φ : c₂.pt ⟶ c₁.pt) (hφ : ∀ j, c₂.π.app j ≫ ι.app j = φ ≫ c₁.π.app j)

omit [∀ {i j : J} (f : i ⟶ j), IsAffineHom (D₁.map f)] [∀ j, CompactSpace (D₁.obj j)]
  [∀ j, QuasiSeparatedSpace (D₁.obj j)] in
include hc₂ hφ in
/-- **Essential surjectivity passes to the limit.** If base change of finite étale covers along
every `ιⱼ : D₂ j ⟶ D₁ j` is essentially surjective, so is base change along the induced
`φ : lim D₂ ⟶ lim D₁` ([Stacks, Tag 0BTV]). -/
theorem essSurj_finiteEtaleBaseChange_of_isLimit
    (h : ∀ j, (finiteEtaleBaseChange (ι.app j)).EssSurj) :
    (finiteEtaleBaseChange φ).EssSurj := by
  refine ⟨fun Y ↦ ?_⟩
  obtain ⟨j, B, ⟨eY⟩⟩ := exists_finiteEtale_model D₂ c₂ hc₂ Y
  let B' := (finiteEtaleBaseChange (ι.app j)).objPreimage B
  let eB : (finiteEtaleBaseChange (ι.app j)).obj B' ≅ B :=
    (finiteEtaleBaseChange (ι.app j)).objObjPreimageIso B
  let e₁ := finiteEtaleBaseChangeComp (c₂.π.app j) (ι.app j) (c₂.π.app j ≫ ι.app j) rfl
  let e₂ := finiteEtaleBaseChangeComp φ (c₁.π.app j) (c₂.π.app j ≫ ι.app j) (hφ j)
  exact ⟨(finiteEtaleBaseChange (c₁.π.app j)).obj B',
    ⟨(e₂.app B').symm ≪≫ e₁.app B' ≪≫ (finiteEtaleBaseChange (c₂.π.app j)).mapIso eB ≪≫ eY.symm⟩⟩

omit [∀ j, CompactSpace (D₁.obj j)] [∀ j, QuasiSeparatedSpace (D₁.obj j)] in
include hc₁ hc₂ hφ in
/-- **Sections over a stage, in the limit.** If base change along every `ιⱼ` is fully faithful,
then for every finite étale cover `A` of a stage `D₁ j`, the sections of `A` over
`X₁ ⟶ D₁ j` are the sections over `X₂ ⟶ X₁ ⟶ D₁ j` (both spread out to a stage, [Stacks,
Tag 01ZC], where `ι` is bijective on sections). -/
theorem bijective_comp_of_isLimit [∀ j, CompactSpace (D₁.obj j)]
    [∀ j, QuasiSeparatedSpace (D₁.obj j)]
    (h : ∀ j, Nonempty (finiteEtaleBaseChange (ι.app j)).FullyFaithful) (j : J)
    (A : FiniteEtaleOver (D₁.obj j)) :
    Function.Bijective (fun s : {s : c₁.pt ⟶ A.left // s ≫ A.hom = c₁.π.app j} ↦
      (⟨φ ≫ s.1, by rw [Category.assoc, s.2]⟩ :
        {t : c₂.pt ⟶ A.left // t ≫ A.hom = φ ≫ c₁.π.app j})) := by
  have : IsFinite A.hom := A.prop.1
  have : Etale A.hom := A.prop.2
  -- the diagrams over `j`
  let E₁ := Over.forget j ⋙ D₁
  let E₂ := Over.forget j ⋙ D₂
  let hc₁' : IsLimit (c₁.whisker (Over.forget j)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget j) c₁).symm hc₁
  let hc₂' : IsLimit (c₂.whisker (Over.forget j)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget j) c₂).symm hc₂
  have : ∀ k : Over j, CompactSpace (E₁.obj k) := fun k ↦
    inferInstanceAs (CompactSpace (D₁.obj k.left))
  have : ∀ k : Over j, QuasiSeparatedSpace (E₁.obj k) := fun k ↦
    inferInstanceAs (QuasiSeparatedSpace (D₁.obj k.left))
  have : ∀ k : Over j, CompactSpace (E₂.obj k) := fun k ↦
    inferInstanceAs (CompactSpace (D₂.obj k.left))
  have : ∀ k : Over j, QuasiSeparatedSpace (E₂.obj k) := fun k ↦
    inferInstanceAs (QuasiSeparatedSpace (D₂.obj k.left))
  have : ∀ {k k' : Over j} (u : k ⟶ k'), IsAffineHom (E₁.map u) := fun u ↦
    inferInstanceAs (IsAffineHom (D₁.map u.left))
  have : ∀ {k k' : Over j} (u : k ⟶ k'), IsAffineHom (E₂.map u) := fun u ↦
    inferInstanceAs (IsAffineHom (D₂.map u.left))
  let t₁ : E₁ ⟶ (Functor.const (Over j)).obj (D₁.obj j) :=
    { app := fun k ↦ D₁.map k.hom
      naturality := fun k k' u ↦ by
        change D₁.map u.left ≫ D₁.map k'.hom = D₁.map k.hom ≫ 𝟙 _
        rw [Category.comp_id, ← D₁.map_comp, Over.w u] }
  let t₂ : E₂ ⟶ (Functor.const (Over j)).obj (D₁.obj j) :=
    { app := fun k ↦ D₂.map k.hom ≫ ι.app j
      naturality := fun k k' u ↦ by
        change D₂.map u.left ≫ D₂.map k'.hom ≫ ι.app j = (D₂.map k.hom ≫ ι.app j) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, ← D₂.map_comp, Over.w u] }
  have ht₂ : ∀ k : Over j, t₂.app k = ι.app k.left ≫ D₁.map k.hom := fun k ↦ ι.naturality k.hom
  -- sections at a stage
  have hstage : ∀ k : Over j, Function.Bijective
      (fun s : {s : D₁.obj k.left ⟶ A.left // s ≫ A.hom = D₁.map k.hom} ↦
        (⟨ι.app k.left ≫ s.1, by rw [Category.assoc, s.2]⟩ :
          {t : D₂.obj k.left ⟶ A.left // t ≫ A.hom = ι.app k.left ≫ D₁.map k.hom})) :=
    fun k ↦ Stacks.FundamentalGroup.bijective_restrictSection_of_fullyFaithful (D₁.map k.hom)
      (ι.app k.left) _ rfl
      (Classical.choice (h k.left)) A
  constructor
  · rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hs
    have hs' : φ ≫ s₁ = φ ≫ s₂ := congrArg Subtype.val hs
    have hspread : ∀ s : c₁.pt ⟶ A.left, s ≫ A.hom = c₁.π.app j →
        ∃ (k : Over j) (g : D₁.obj k.left ⟶ A.left),
          c₁.π.app k.left ≫ g = s ∧ g ≫ A.hom = D₁.map k.hom := by
      intro s hs
      obtain ⟨k, g, hg, hg'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation E₁ t₁
        A.hom (c₁.whisker (Over.forget j)) hc₁' s (by
          ext k
          change c₁.π.app k.left ≫ D₁.map k.hom = s ≫ A.hom
          rw [hs, c₁.w])
      exact ⟨k, g, hg, hg'⟩
    obtain ⟨k₁, g₁, hg₁, hg₁'⟩ := hspread s₁ hs₁
    obtain ⟨k₂, g₂, hg₂, hg₂'⟩ := hspread s₂ hs₂
    let m := IsCofiltered.min k₁ k₂
    let u₁ := IsCofiltered.minToLeft k₁ k₂
    let u₂ := IsCofiltered.minToRight k₁ k₂
    let g₁' := D₁.map u₁.left ≫ g₁
    let g₂' := D₁.map u₂.left ≫ g₂
    have hgi' : ∀ (k : Over j) (u : m ⟶ k) (g : D₁.obj k.left ⟶ A.left),
        g ≫ A.hom = D₁.map k.hom → (D₁.map u.left ≫ g) ≫ A.hom = D₁.map m.hom := by
      intro k u g hg
      rw [Category.assoc, hg, ← D₁.map_comp, Over.w u]
    have hπ : ∀ (k : Over j) (u : m ⟶ k) (g : D₁.obj k.left ⟶ A.left),
        c₁.π.app m.left ≫ D₁.map u.left ≫ g = c₁.π.app k.left ≫ g := by
      intro k u g
      rw [← Category.assoc, c₁.w]
    obtain ⟨n, v, hv⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType E₂ t₂ A.hom
      (c₂.whisker (Over.forget j)) hc₂' (i := m) (ι.app m.left ≫ g₁') (ι.app m.left ≫ g₂')
      (by rw [ht₂, Category.assoc, hgi' k₁ u₁ g₁ hg₁'])
      (by rw [ht₂, Category.assoc, hgi' k₂ u₂ g₂ hg₂'])
      (by
        change c₂.π.app m.left ≫ ι.app m.left ≫ D₁.map u₁.left ≫ g₁ =
          c₂.π.app m.left ≫ ι.app m.left ≫ D₁.map u₂.left ≫ g₂
        calc c₂.π.app m.left ≫ ι.app m.left ≫ D₁.map u₁.left ≫ g₁
            = φ ≫ c₁.π.app m.left ≫ D₁.map u₁.left ≫ g₁ := by
              rw [← Category.assoc, hφ, Category.assoc]
          _ = φ ≫ s₁ := by rw [hπ k₁ u₁ g₁, hg₁]
          _ = φ ≫ s₂ := hs'
          _ = φ ≫ c₁.π.app m.left ≫ D₁.map u₂.left ≫ g₂ := by rw [hπ k₂ u₂ g₂, hg₂]
          _ = c₂.π.app m.left ≫ ι.app m.left ≫ D₁.map u₂.left ≫ g₂ := by
              rw [← Category.assoc (c₂.π.app m.left), hφ, Category.assoc])
    -- at the stage `n`, the two sections agree after restriction, hence agree
    have hn : D₁.map v.left ≫ g₁' = D₁.map v.left ≫ g₂' := by
      have hinj := (hstage n).1 (a₁ := ⟨D₁.map v.left ≫ g₁', by
          rw [Category.assoc, hgi' k₁ u₁ g₁ hg₁', ← D₁.map_comp, Over.w v]⟩)
        (a₂ := ⟨D₁.map v.left ≫ g₂', by
          rw [Category.assoc, hgi' k₂ u₂ g₂ hg₂', ← D₁.map_comp, Over.w v]⟩) (Subtype.ext ?_)
      · exact congrArg Subtype.val hinj
      · change ι.app n.left ≫ D₁.map v.left ≫ g₁' = ι.app n.left ≫ D₁.map v.left ≫ g₂'
        have e : ∀ g : D₁.obj m.left ⟶ A.left,
            ι.app n.left ≫ D₁.map v.left ≫ g = E₂.map v ≫ ι.app m.left ≫ g := fun g ↦ by
          rw [← Category.assoc, ← ι.naturality, Category.assoc]
          rfl
        rw [e, e]
        exact hv
    apply Subtype.ext
    change s₁ = s₂
    rw [← hg₁, ← hg₂, ← hπ k₁ u₁ g₁, ← hπ k₂ u₂ g₂, ← c₁.w v.left, Category.assoc,
      Category.assoc]
    change c₁.π.app n.left ≫ D₁.map v.left ≫ g₁' = c₁.π.app n.left ≫ D₁.map v.left ≫ g₂'
    rw [hn]
  · rintro ⟨t, ht⟩
    obtain ⟨k, g, hg, hg'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation E₂ t₂
      A.hom (c₂.whisker (Over.forget j)) hc₂' t (by
        ext k
        change c₂.π.app k.left ≫ D₂.map k.hom ≫ ι.app j = t ≫ A.hom
        rw [ht, ← Category.assoc, c₂.w k.hom, hφ])
    obtain ⟨⟨s₀, hs₀⟩, hs₀'⟩ := (hstage k).2 ⟨g, hg'.trans (ht₂ k)⟩
    have hs₀'' : ι.app k.left ≫ s₀ = g := congrArg Subtype.val hs₀'
    refine ⟨⟨c₁.π.app k.left ≫ s₀, by rw [Category.assoc, hs₀, c₁.w k.hom]⟩, Subtype.ext ?_⟩
    change φ ≫ c₁.π.app k.left ≫ s₀ = t
    rw [← Category.assoc, ← hφ, Category.assoc, hs₀'']
    exact hg

include hc₁ hc₂ hφ in
/-- **Full faithfulness passes to the limit.** If base change of finite étale covers along every
`ιⱼ : D₂ j ⟶ D₁ j` is fully faithful, so is base change along the induced
`φ : lim D₂ ⟶ lim D₁` ([Stacks, Tags 0BTV, 01ZC]). -/
theorem nonempty_fullyFaithful_finiteEtaleBaseChange_of_isLimit
    (h : ∀ j, Nonempty (finiteEtaleBaseChange (ι.app j)).FullyFaithful) :
    Nonempty (finiteEtaleBaseChange φ).FullyFaithful := by
  refine Stacks.FundamentalGroup.fullyFaithful_finiteEtaleBaseChange_of_bijective_restrictSection φ
    fun W ↦ ?_
  obtain ⟨j, A, ⟨e⟩⟩ := exists_finiteEtale_model D₁ c₁ hc₁ W
  have hb := bijective_comp_of_isLimit hc₁ hc₂ ι φ hφ h j A
  let E₁ := finiteEtaleSectionEquiv e (𝟙 c₁.pt)
  let E₂ := finiteEtaleSectionEquiv e φ
  have hcomm : (fun s : {s : c₁.pt ⟶ W.left // s ≫ W.hom = 𝟙 c₁.pt} ↦
      (⟨φ ≫ s.1, by rw [Category.assoc, s.2, Category.comp_id]⟩ :
        {t : c₂.pt ⟶ W.left // t ≫ W.hom = φ})) =
      E₂.symm ∘ (fun s : {s : c₁.pt ⟶ A.left // s ≫ A.hom = c₁.π.app j} ↦
        (⟨φ ≫ s.1, by rw [Category.assoc, s.2]⟩ :
          {t : c₂.pt ⟶ A.left // t ≫ A.hom = φ ≫ c₁.π.app j})) ∘
        (fun s ↦ ⟨(E₁ s).1, by rw [(E₁ s).2, Category.id_comp]⟩) := by
    funext s
    apply E₂.injective
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
    apply Subtype.ext
    exact Category.assoc _ _ _
  rw [hcomm]
  refine E₂.symm.bijective.comp (hb.comp ?_)
  refine ⟨fun s s' hss' ↦ E₁.injective (Subtype.ext (congrArg Subtype.val hss')), fun t ↦ ?_⟩
  obtain ⟨s, hs⟩ := E₁.surjective ⟨t.1, by rw [t.2, Category.id_comp]⟩
  exact ⟨s, Subtype.ext (congrArg Subtype.val hs)⟩

end AlgebraicGeometry
