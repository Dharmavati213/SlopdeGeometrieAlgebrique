/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAMorphismLocal
import SGA.SGA1.ExposeXII.MorphismExt
import SGA.SGA1.ExposeXII.AnalyticFaithful
import SGA.SGA1.ExposeXII.MorphismComparisonOpenImmersion

/-!
# SGA 1, Exposé XII, 4.5: `X ↦ X^an` is fully faithful on proper schemes

* `exists_toScheme_comp_eq`: for `X` proper over `ℂ` and `Y` a noetherian scheme, every morphism of locally
  ringed spaces `X^an → Y` is the composite of `φ : X^an → X` and a morphism of schemes `X → Y`.
* `analyticFullyFaithfulStatement`: XII.4.5.

SGA deduces 4.5 from 4.4 with the graph of `g : X^an → Y^an`, a closed analytic subspace of
`X^an × Y^an = (X × Y)^an`. Here there are no products. A morphism `h : X^an → Y` pulls functions on an
affine open `V ⊆ Y` back to algebraic functions on an open `U ⊆ X` (`GAGAMorphismLocal`, from 4.4); this
gives morphisms `U → V`, which glue because `φ^an` is an epimorphism on morphisms to schemes
(`eq_of_toScheme_comp_eq`). Finally a morphism to `Y^an` is determined by its composite with `Y^an → Y`
(`MorphismExt.eq_of_isComparison`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpaceComparison

section Uniqueness

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

omit [IsSeparated (X ↘ Spec (.of ℂ))] in
/-- Every point of an open `U` specializes to a closed point of `X` in `U`. -/
lemma exists_closedPoint_mem (q : X) (U : X.Opens) (hq : q ∈ U) :
    ∃ p ∈ closedPoints X, p ∈ U ∧ q ⤳ p := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  obtain ⟨p, hp, hpcl⟩ := nonempty_inter_closedPoints (Z := closure {q} ∩ U)
    ⟨q, subset_closure rfl, hq⟩
    (isClosed_closure.isLocallyClosed.inter U.isOpen.isLocallyClosed)
  exact ⟨p, hpcl, hp.2, specializes_iff_mem_closure.mpr hp.1⟩

/-- A function on an open of `X` is determined by its germs at the points of `X^an`. -/
lemma eq_of_anGerm_eq {W : X.Opens} {a b : Γ(X, W)}
    (h : ∀ (x : analyticSpace X) (hx : (toScheme X).base x ∈ W), anGerm a x hx = anGerm b x hx) :
    a = b := by
  refine TopCat.Presheaf.section_ext X.sheaf W _ _ fun q hq ↦ ?_
  obtain ⟨p, hp, hpW, hqp⟩ := exists_closedPoint_mem q W hq
  have hspec (t : Γ(X, W)) : X.presheaf.germ W q hq t =
      X.presheaf.stalkSpecializes hqp (X.presheaf.germ W p hpW t) :=
    (congrArg (fun φ ↦ φ.hom t) (X.presheaf.germ_stalkSpecializes hpW hqp)).symm
  change X.presheaf.germ W q hq _ = X.presheaf.germ W q hq _
  rw [hspec, hspec]
  congr 1
  rw [← range_toScheme_base] at hp
  obtain ⟨x, rfl⟩ := hp
  exact (isComparison_toScheme.isComparisonHom x).faithfullyFlat.injective (h x hpW)

/-- An open subset of a `ℂ`-scheme, as a `ℂ`-scheme. -/
abbrev opensOver (U : X.Opens) : U.toScheme.Over (Spec (.of ℂ)) :=
  .ofHom (U.ι ≫ X ↘ Spec (.of ℂ))

attribute [local instance] opensOver

instance isOver_ι (U : X.Opens) : U.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩

instance locallyOfFiniteType_opens (U : X.Opens) :
    LocallyOfFiniteType (U.toScheme ↘ Spec (.of ℂ)) :=
  inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X ↘ Spec (.of ℂ)))

instance isSeparated_opens (U : X.Opens) : IsSeparated (U.toScheme ↘ Spec (.of ℂ)) :=
  inferInstanceAs (IsSeparated (U.ι ≫ X ↘ Spec (.of ℂ)))

/-- **Gluing.** If `h : X^an → Y` is algebraic near every point of `X^an`, it is algebraic. -/
theorem exists_toScheme_comp_eq_of_local {Y : Scheme.{0}}
    (h : analyticSpace X ⟶ Y.toLocallyRingedSpace)
    (H : ∀ x : analyticSpace X, ∃ (U : X.Opens) (_ : (toScheme X).base x ∈ U) (f : U.toScheme ⟶ Y),
      toScheme U.toScheme ≫ f.toLRSHom = analyticMap U.ι ≫ h) :
    ∃ f : X ⟶ Y, toScheme X ≫ f.toLRSHom = h := by
  choose U hxU f hf using H
  have hcov : IsOpenCover U := by
    refine eq_top_iff.mpr fun q _ ↦ ?_
    obtain ⟨p, hp, -, hqp⟩ := exists_closedPoint_mem q ⊤ trivial
    rw [← range_toScheme_base] at hp
    obtain ⟨x, rfl⟩ := hp
    exact Opens.mem_iSup.mpr ⟨x, hqp.mem_open (U x).2 (hxU x)⟩
  let 𝒰 := X.openCoverOfIsOpenCover U hcov
  have hglue : ∀ x y, pullback.fst (𝒰.f x) (𝒰.f y) ≫ f x = pullback.snd (𝒰.f x) (𝒰.f y) ≫ f y := by
    intro x y
    let P : Scheme.{0} := pullback (U x).ι (U y).ι
    let a : P ⟶ (U x).toScheme := pullback.fst (U x).ι (U y).ι
    let b : P ⟶ (U y).toScheme := pullback.snd (U x).ι (U y).ι
    have hab : a ≫ (U x).ι = b ≫ (U y).ι := pullback.condition
    let : P.Over (Spec (.of ℂ)) := .ofHom (a ≫ (U x).toScheme ↘ Spec (.of ℂ))
    have ha : a.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    have hb : b.IsOver (Spec (.of ℂ)) := ⟨by
      change b ≫ (U y).ι ≫ X ↘ Spec (.of ℂ) = a ≫ (U x).ι ≫ X ↘ Spec (.of ℂ)
      rw [← Category.assoc, ← hab, Category.assoc]⟩
    have : LocallyOfFiniteType (P ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (a ≫ (U x).toScheme ↘ Spec (.of ℂ)))
    have : IsSeparated (P ↘ Spec (.of ℂ)) :=
      inferInstanceAs (IsSeparated (a ≫ (U x).toScheme ↘ Spec (.of ℂ)))
    have hc₁ : (a ≫ (U x).ι).IsOver (Spec (.of ℂ)) := inferInstance
    have hc₂ : (b ≫ (U y).ι).IsOver (Spec (.of ℂ)) := inferInstance
    refine eq_of_toScheme_comp_eq (X := P) (f := a ≫ f x) (g := b ≫ f y) ?_
    have e₁ : toScheme P ≫ (a ≫ f x).toLRSHom = analyticMap (a ≫ (U x).ι) ≫ h := by
      rw [Scheme.Hom.comp_toLRSHom, ← analyticMap_toScheme_assoc, hf, analyticMap_comp,
        Category.assoc]
    have e₂ : toScheme P ≫ (b ≫ f y).toLRSHom = analyticMap (b ≫ (U y).ι) ≫ h := by
      rw [Scheme.Hom.comp_toLRSHom, ← analyticMap_toScheme_assoc, hf, analyticMap_comp,
        Category.assoc]
    rw [e₁, e₂, analyticMap_congr hab]
  refine ⟨𝒰.glueMorphisms f hglue, ?_⟩
  have hres : ∀ x, (U x).ι ≫ 𝒰.glueMorphisms f hglue = f x := fun x ↦
    𝒰.ι_glueMorphisms f hglue x
  refine MorphismExt.eq_of_openImmersion fun x ↦ ?_
  have hmem : x ∈ Set.range (analyticMap (U x).ι).base := by
    have hr : (toScheme X).base x ∈ closedPoints X := by
      rw [← range_toScheme_base]
      exact ⟨x, rfl⟩
    let u : (U x).toScheme := ⟨(toScheme X).base x, hxU x⟩
    have hu : u ∈ closedPoints (U x).toScheme :=
      preimage_closedPoints_subset (U x).ι.isOpenEmbedding.injective (U x).ι.continuous
        (show (U x).ι u ∈ closedPoints X from hr)
    rw [← range_toScheme_base] at hu
    obtain ⟨w, hw⟩ := hu
    refine ⟨w, injective_toScheme_base ?_⟩
    have := congrArg (fun k : analyticSpace (U x).toScheme ⟶ X.toLocallyRingedSpace ↦ k.base w)
      (analyticMap_toScheme (U x).ι)
    refine this.trans ?_
    exact congrArg (U x).ι hw
  obtain ⟨w, hw⟩ := hmem
  refine ⟨_, analyticMap (U x).ι, isOpenImmersion_analyticMap _, w, hw, ?_⟩
  rw [analyticMap_toScheme_assoc, ← Scheme.Hom.comp_toLRSHom, hres, hf]

/-- A morphism `h : X^an → Y` which, over an open `U ⊆ X`, takes values in an affine open `V` and pulls
functions on `V` back to algebraic functions on `U`, comes from a morphism `U → Y` over `U`. -/
theorem exists_toScheme_comp_eq_of_ringHom {Y : Scheme.{0}}
    (h : analyticSpace X ⟶ Y.toLocallyRingedSpace) (U : X.Opens) {V : Y.Opens}
    (hV : IsAffineOpen V)
    (hU : ∀ x : analyticSpace X, (toScheme X).base x ∈ U → h.base x ∈ V)
    (ρ : Γ(Y, V) →+* Γ(X, U))
    (hρ : ∀ (a : Γ(Y, V)) (x : analyticSpace X) (hx : (toScheme X).base x ∈ U),
      anGerm (ρ a) x hx = (h.stalkMap x).hom (Y.presheaf.germ V _ (hU x hx) a)) :
    ∃ f : U.toScheme ⟶ Y, toScheme U.toScheme ≫ f.toLRSHom = analyticMap U.ι ≫ h := by
  let ρ' : Γ(Y, V) ⟶ Γ(U.toScheme, ⊤) := CommRingCat.ofHom ρ ≫ U.topIso.inv
  let g : U.toScheme ⟶ Spec Γ(Y, V) := U.toScheme.toSpecΓ ≫ Spec.map ρ'
  let f : U.toScheme ⟶ Y := g ≫ hV.fromSpec
  have hgtop : g.appTop = (Scheme.ΓSpecIso Γ(Y, V)).hom ≫ ρ' := by
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality]
  have hfV : ∀ u : U.toScheme, f u ∈ V := fun u ↦ by
    have : f u ∈ Set.range hV.fromSpec := ⟨g u, rfl⟩
    rwa [hV.range_fromSpec] at this
  have hfa : f.appLE V ⊤ (fun u _ ↦ hfV u) = ρ' := by
    have e₁ : (⊤ : (Spec Γ(Y, V)).Opens) ≤ hV.fromSpec ⁻¹ᵁ V := by
      rw [hV.fromSpec_preimage_self]
    have e₂ : hV.fromSpec.appLE V ⊤ e₁ = (Scheme.ΓSpecIso Γ(Y, V)).inv := by
      rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
      exact (congrArg ((Scheme.ΓSpecIso Γ(Y, V)).inv ≫ ·)
        ((Spec Γ(Y, V)).presheaf.map_id (op ⊤))).trans (Category.comp_id _)
    have e₃ : g.appLE ⊤ ⊤ le_top = g.appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    have e₄ := Scheme.Hom.appLE_comp_appLE g hV.fromSpec V ⊤ ⊤ e₁ le_top
    rw [e₂, e₃, hgtop, Iso.inv_hom_id_assoc] at e₄
    exact e₄.symm
  refine ⟨f, MorphismExt.eq_of_affine fun x ↦ ?_⟩
  let x' : analyticSpace X := (analyticMap U.ι).base x
  have hbase : (toScheme X).base x' = U.ι ((toScheme U.toScheme).base x) :=
    congrArg (fun k : analyticSpace U.toScheme ⟶ X.toLocallyRingedSpace ↦ k.base x)
      (analyticMap_toScheme U.ι)
  have hx' : (toScheme X).base x' ∈ U := by
    rw [hbase]
    exact ((toScheme U.toScheme).base x).2
  refine ⟨V, hV, hfV _, hU x' hx', fun a ↦ ?_⟩
  -- the first side
  have h₁ : (toScheme U.toScheme ≫ f.toLRSHom).stalkMap x (Y.presheaf.germ V _ (hfV _) a) =
      (toScheme U.toScheme).stalkMap x (U.toScheme.presheaf.germ ⊤ _ trivial (ρ' a)) := by
    rw [LocallyRingedSpace.stalkMap_comp]
    refine congrArg ((toScheme U.toScheme).stalkMap x).hom ?_
    refine (Scheme.Hom.germ_stalkMap_apply f V _ (hfV _) a).trans ?_
    rw [← hfa, Scheme.Hom.appLE, CommRingCat.comp_apply]
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  -- the second side
  have h₂ : (analyticMap U.ι ≫ h).stalkMap x (Y.presheaf.germ V _ (hU x' hx') a) =
      (analyticMap U.ι).stalkMap x (anGerm (ρ a) x' hx') := by
    rw [LocallyRingedSpace.stalkMap_comp, hρ a x' hx']
    rfl
  have h₃ : (analyticMap U.ι).stalkMap x (anGerm (ρ a) x' hx') =
      (analyticMap U.ι ≫ toScheme X).stalkMap x (X.presheaf.germ U _ hx' (ρ a)) := by
    rw [LocallyRingedSpace.stalkMap_comp]
    rfl
  have hxU : U.ι ((toScheme U.toScheme).base x) ∈ U := ((toScheme U.toScheme).base x).2
  have h₄ : (analyticMap U.ι ≫ toScheme X).stalkMap x (X.presheaf.germ U _ hx' (ρ a)) =
      (toScheme U.toScheme ≫ U.ι.toLRSHom).stalkMap x (X.presheaf.germ U _ hxU (ρ a)) := by
    refine (LocallyRingedSpace.stalkMap_germ_apply _ U x hx' (ρ a)).trans (Eq.trans ?_
      (LocallyRingedSpace.stalkMap_germ_apply _ U x hxU (ρ a)).symm)
    exact MorphismExt.germ_congr (analyticMap_toScheme U.ι) (x := x) (V := U) hx' hxU (ρ a)
  have h₅ : (toScheme U.toScheme ≫ U.ι.toLRSHom).stalkMap x (X.presheaf.germ U _ hxU (ρ a)) =
      (toScheme U.toScheme).stalkMap x (U.toScheme.presheaf.germ ⊤ _ trivial (ρ' a)) := by
    rw [LocallyRingedSpace.stalkMap_comp]
    refine congrArg ((toScheme U.toScheme).stalkMap x).hom ?_
    refine (Scheme.Hom.germ_stalkMap_apply U.ι U _ hxU (ρ a)).trans ?_
    have e : U.ι.appLE U ⊤ (by rw [Scheme.Opens.ι_preimage_self]) (ρ a) = ρ' a := by
      have : U.ι.appLE U ⊤ (by rw [Scheme.Opens.ι_preimage_self]) = U.topIso.inv := by
        simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
        exact congrArg X.presheaf.map (Subsingleton.elim _ _)
      rw [this]
      rfl
    rw [← e, Scheme.Hom.appLE, CommRingCat.comp_apply]
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  exact h₁.trans ((h₂.trans (h₃.trans (h₄.trans h₅))).symm)

end Uniqueness

section Proper

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
  {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y]

/-- Functions on `V ⊆ Y` pull back to algebraic functions on `U ⊆ X`, if `h` maps `U^an` to `V`. -/
lemma exists_ringHom (h : analyticSpace X ⟶ Y.toLocallyRingedSpace) (U : X.Opens) (V : Y.Opens)
    (hU : ∀ x : analyticSpace X, (toScheme X).base x ∈ U → h.base x ∈ V) :
    ∃ ρ : Γ(Y, V) →+* Γ(X, U), ∀ (a : Γ(Y, V)) (x : analyticSpace X)
      (hx : (toScheme X).base x ∈ U),
        anGerm (ρ a) x hx = (h.stalkMap x).hom (Y.presheaf.germ V _ (hU x hx) a) := by
  have key : ∀ a : Γ(Y, V), ∃ a' : Γ(X, U), ∀ (x : analyticSpace X)
      (hx : (toScheme X).base x ∈ U),
        anGerm a' x hx = (h.stalkMap x).hom (Y.presheaf.germ V _ (hU x hx) a) := by
    intro a
    let J : Type := {x : analyticSpace X // (toScheme X).base x ∈ U}
    choose W hW s hs using fun j : J ↦ exists_section h V a j.1 (hU j.1 j.2)
    let O : J → X.Opens := fun j ↦ U ⊓ W j
    have hOU : ∀ j, O j ≤ U := fun j ↦ inf_le_left
    have hOW : ∀ j, O j ≤ W j := fun j ↦ inf_le_right
    let t : ∀ j, Γ(X, O j) := fun j ↦ X.presheaf.map (homOfLE (hOW j)).op (s j)
    have ht : ∀ (j : J) (x : analyticSpace X) (hx : (toScheme X).base x ∈ O j),
        anGerm (t j) x hx = (h.stalkMap x).hom (Y.presheaf.germ V _ (hU x (hOU j hx)) a) :=
      fun j x hx ↦ (anGerm_map (hOW j) (s j) x hx).trans (hs j x (hOW j hx) (hU x (hOU j hx)))
    have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 O t := by
      intro i j
      refine eq_of_anGerm_eq (W := O i ⊓ O j) fun x hx ↦ ?_
      exact (anGerm_map inf_le_left (t i) x hx).trans (((ht i x hx.1).trans
        (ht j x hx.2).symm).trans (anGerm_map inf_le_right (t j) x hx).symm)
    have hcov : U ≤ iSup O := fun q hq ↦ by
      obtain ⟨p, hp, hpU, hqp⟩ := exists_closedPoint_mem q U hq
      rw [← range_toScheme_base] at hp
      obtain ⟨x, rfl⟩ := hp
      exact Opens.mem_iSup.mpr ⟨⟨x, hpU⟩, hqp.mem_open (O ⟨x, hpU⟩).2 ⟨hpU, hW ⟨x, hpU⟩⟩⟩
    obtain ⟨a', ha', -⟩ := X.sheaf.existsUnique_gluing' O U (fun j ↦ homOfLE (hOU j)) hcov t hcomp
    refine ⟨a', fun x hx ↦ ?_⟩
    have hxO : (toScheme X).base x ∈ O ⟨x, hx⟩ := ⟨hx, hW ⟨x, hx⟩⟩
    refine (anGerm_map (hOU ⟨x, hx⟩) a' x hxO).symm.trans ?_
    have : X.presheaf.map (homOfLE (hOU ⟨x, hx⟩)).op a' = t ⟨x, hx⟩ := ha' ⟨x, hx⟩
    rw [this]
    exact ht ⟨x, hx⟩ x hxO
  choose ρ hρ using key
  refine ⟨{ toFun := ρ, map_one' := ?_, map_mul' := fun a b ↦ ?_, map_zero' := ?_,
            map_add' := fun a b ↦ ?_ }, hρ⟩
  all_goals
    refine eq_of_anGerm_eq fun x hx ↦ ?_
    rw [hρ]
    simp only [anGerm, map_one, map_zero, map_mul, map_add]
    try
      have h₁ := hρ a x hx
      have h₂ := hρ b x hx
      rw [anGerm] at h₁ h₂
      rw [h₁, h₂]

/-- **Every morphism from `X^an` to a noetherian scheme `Y` is algebraic**, for `X` proper over `ℂ`: it is
the composite of `φ : X^an → X` and a (unique) morphism of schemes `X → Y`. -/
theorem exists_toScheme_comp_eq (h : analyticSpace X ⟶ Y.toLocallyRingedSpace) :
    ∃ f : X ⟶ Y, toScheme X ≫ f.toLRSHom = h := by
  refine exists_toScheme_comp_eq_of_local h fun x ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (h.base x)) isOpen_univ
  obtain ⟨U, hxU, hU⟩ := exists_opens_of_base_mem h V x hxV
  obtain ⟨ρ, hρ⟩ := exists_ringHom h U V hU
  obtain ⟨f, hf⟩ := exists_toScheme_comp_eq_of_ringHom h U hV hU ρ hρ
  exact ⟨U, hxU, f, hf⟩

end Proper

/-- XII.4.5, surjectivity: for `X`, `Y` proper over `ℂ`, every `ℂ`-linear morphism `X^an → Y^an` is `f^an`
for a `ℂ`-morphism `f : X → Y`. -/
theorem surjective_analyticMapCLinear {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [Y.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] [IsProper (Y ↘ Spec (.of ℂ))] :
    Function.Surjective (analyticMapCLinear (X := X) (Y := Y)) := by
  have : AlgebraicGeometry.IsNoetherian Y := isNoetherian_of_isProper
  rintro ⟨g, hg⟩
  obtain ⟨f, hf⟩ := exists_toScheme_comp_eq (g ≫ toScheme Y)
  have hover : f ≫ (Y ↘ Spec (.of ℂ)) = X ↘ Spec (.of ℂ) := by
    refine eq_of_toScheme_comp_eq ?_
    rw [Scheme.Hom.comp_toLRSHom, ← Category.assoc, hf, Category.assoc]
    exact hg
  have : f.IsOver (Spec (.of ℂ)) := ⟨hover⟩
  refine ⟨⟨f, hover⟩, Subtype.ext ?_⟩
  have hn : ∀ x : analyticSpace X, IsNoetherianRing ((analyticSpace X).presheaf.stalk x) :=
    (isComparison_toScheme (X := X)).isNoetherianRing_stalk
  refine MorphismExt.eq_of_isComparison (isComparison_toScheme (X := Y)) injective_toScheme_base ?_
  change analyticMap f ≫ toScheme Y = g ≫ toScheme Y
  rw [analyticMap_toScheme, hf]

end AnalyticGluing

open AnalyticGluing

/-- **XII.4.5**: `X ↦ X^an` is fully faithful on proper `ℂ`-schemes. This proves
`AnalyticFullyFaithfulStatement`. It differs from SGA only in this: it is stated in universe `0`, and
"morphism of analytic spaces" is written as "morphism of locally ringed spaces compatible with the maps
to `Spec ℂ`". -/
theorem analyticFullyFaithfulStatement : AnalyticFullyFaithfulStatement := fun _ _ _ _ _ _ ↦
  ⟨injective_analyticMapCLinear, surjective_analyticMapCLinear⟩

end SGA.SGA1.ExposeXII
