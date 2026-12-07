/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.ClosedSubtopoi
import SGA.SGA4.ExposeIV.GluingSheaf

/-!
# SGA 4 IV 9.2.4, 9.3.3 b), 9.4.4: open subtopoi and their complements

`(C, J)` is a small site, `E` is its topos, and `U` is an open of `E`.

* `openTopology U`: the topology of the open subtopos. A sieve on `V` is covering if it is covering
  for `J` on every `W → V` such that `U` has a section on `W`.
* `essImage_open_iff`: its sheaves are the objects in the image of `j_* : E/U → E`.
* `isSubtopos_open`, `openSubtopos`: the open subtopos as a subtopos.
* `isGLB_open_closed`, `isLUB_open_closed`: 9.4.4 a).
* `le_openSubtopos_iff`, `le_closedSubtopos_iff`: 9.4.4 b).
* `forget_full_faithful`, `preservesLimits_forget`, `mono_counit_forget`: 9.2.4.
* `isPullback_unitMap_iff`, `isPullback_closedReflection_iff`: 9.3.3 b).
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

/-! ### 9.2.4 -/

section Forget

variable {E : Type u} [Category.{v} E] (U : E)

/-- IV.9.2.4 a): `j_!` (the functor that forgets the map to `U`) is fully faithful, if `U` is an
open. That `j_*` is fully faithful too is in `exists_localization_isEmbedding_iff`. -/
theorem forget_full_faithful [HasTerminal E] [Mono (terminal.from U)] :
    (Over.forget U).Full ∧ (Over.forget U).Faithful :=
  ⟨⟨fun {X Y} g ↦ ⟨Over.homMk g (by
    rw [← cancel_mono (terminal.from U)]
    exact Subsingleton.elim _ _), rfl⟩⟩, inferInstance⟩

/-- IV.9.2.4 b): `j_!` commutes with the limits over any connected category (this contains fibre
products and cofiltered limits). Here `U` may be any object. -/
theorem preservesLimitsOfShape_forget (K : Type v) [SmallCategory K] [IsConnected K]
    [HasLimitsOfShape K E] : PreservesLimitsOfShape K (Over.forget U) :=
  inferInstance

end Forget

/-! ### 9.3.3 b) -/

section Cartesian

variable {E : Type u} [Category.{v} E] {U : Type u} [Category.{v} U] {Z : Type u}
  [Category.{v} Z] [HasFiniteLimits E] {j : MorphismOfTopoi U E} {i : MorphismOfTopoi Z E}

/-- IV.9.3.3 b), for an open part `j` and its closed complement `i`: the square of `m : X → X'` and
`i_* i^* m` is cartesian if and only if `j^* m` is an isomorphism. -/
theorem isPullback_unitMap_iff (h : IsGluing j i) {X X' : E} (m : X ⟶ X') :
    IsPullback m (unitMap i X) (unitMap i X') (i.pushforward.map (i.inverseImage.map m)) ↔
      IsIso (j.inverseImage.map m) := by
  have := i.preservesFiniteLimits
  have := j.preservesFiniteLimits
  constructor
  · intro hp
    have hp' := hp.map j.inverseImage
    have := h.isIso_map (i.inverseImage.map m)
    exact hp'.isIso_fst_of_isIso
  · intro hj
    let P := pullback (unitMap i X') (i.pushforward.map (i.inverseImage.map m))
    let t : X ⟶ P := pullback.lift m (unitMap i X) (unitMap_naturality i m).symm
    have ht : t ≫ pullback.fst _ _ = m := pullback.lift_fst _ _ _
    have ht' : t ≫ pullback.snd _ _ = unitMap i X := pullback.lift_snd _ _ _
    have hP := IsPullback.of_hasPullback (unitMap i X') (i.pushforward.map (i.inverseImage.map m))
    -- the map to the fibre product is an isomorphism on the open part
    have h₁ : IsIso (j.inverseImage.map t) := by
      have := h.isIso_map (i.inverseImage.map m)
      have : IsIso (j.inverseImage.map (pullback.fst (unitMap i X')
        (i.pushforward.map (i.inverseImage.map m)))) :=
        (hP.map j.inverseImage).isIso_fst_of_isIso
      have : IsIso (j.inverseImage.map t ≫ j.inverseImage.map (pullback.fst (unitMap i X')
        (i.pushforward.map (i.inverseImage.map m)))) := by
        rw [← Functor.map_comp, ht]
        exact hj
      exact IsIso.of_isIso_comp_right _ (j.inverseImage.map (pullback.fst (unitMap i X')
        (i.pushforward.map (i.inverseImage.map m))))
    -- and on the closed part
    have hη (Y : E) : IsIso (i.inverseImage.map (unitMap i Y)) := by
      have : IsIso (counitMap i (i.inverseImage.obj Y)) := h.isIso_counit_i _
      exact ⟨counitMap i (i.inverseImage.obj Y), map_unitMap_counitMap i Y, by
        rw [← cancel_mono (counitMap i (i.inverseImage.obj Y)), Category.assoc,
          map_unitMap_counitMap, Category.comp_id, Category.id_comp]⟩
    have h₂ : IsIso (i.inverseImage.map t) := by
      have := hη X'
      have := hη X
      have : IsIso (i.inverseImage.map (pullback.snd (unitMap i X')
        (i.pushforward.map (i.inverseImage.map m)))) := (hP.map i.inverseImage).isIso_snd_of_isIso
      have : IsIso (i.inverseImage.map t ≫ i.inverseImage.map (pullback.snd (unitMap i X')
        (i.pushforward.map (i.inverseImage.map m)))) := by
        rw [← Functor.map_comp, ht']
        infer_instance
      exact IsIso.of_isIso_comp_right _ (i.inverseImage.map (pullback.snd (unitMap i X')
        (i.pushforward.map (i.inverseImage.map m))))
    have := h.isIso_of_isIso t h₂ h₁
    exact IsPullback.of_iso_pullback ⟨(unitMap_naturality i m).symm⟩ (asIso t) ht ht'

end Cartesian

/-! ### 9.4.1 d): the gluing functor is accessible -/

section Accessible

variable {E : Type u} [Category.{w} E] {U : Type u} [Category.{w} U]
  [hU : IsTopos U] {Z : Type u} [Category.{w} Z] [hZ : IsTopos Z]

/-- IV.9.4.1 d): the gluing functor `i^* j_*` is left exact and accessible, and it admits a
pro-adjoint. This is true for all morphisms of topoi `j : U → E` and `i : Z → E`. -/
theorem gluing_leftExact_accessible (j : MorphismOfTopoi U E) (i : MorphismOfTopoi Z E)
    [E' : IsTopos E] :
    PreservesFiniteLimits (j.pushforward ⋙ i.inverseImage) ∧
      (j.pushforward ⋙ i.inverseImage).IsAccessible.{w} ∧
      (j.pushforward ⋙ i.inverseImage).HasProAdjoint := by
  have : j.pushforward.IsRightAdjoint := j.adj.isRightAdjoint
  have h₁ := ((hasProAdjoint_iff_gluing j.pushforward).1
    (Functor.hasProAdjoint_of_isRightAdjoint (f := j.pushforward))).2
  have : PreservesColimitsOfSize.{w, w} i.inverseImage := i.adj.leftAdjoint_preservesColimits
  have h₂ : i.inverseImage.IsAccessible.{w} :=
    have : Fact (Cardinal.aleph0.{w}).IsRegular := Cardinal.fact_isRegular_aleph0
    ⟨Cardinal.aleph0.{w}, inferInstance, ⟨fun J _ _ ↦ inferInstance⟩⟩
  have := i.preservesFiniteLimits
  have : PreservesLimitsOfSize.{0, 0} j.pushforward := j.adj.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits j.pushforward := PreservesLimits.preservesFiniteLimits _
  have h₃ : PreservesFiniteLimits (j.pushforward ⋙ i.inverseImage) := comp_preservesFiniteLimits _ _
  have h₄ : (j.pushforward ⋙ i.inverseImage).IsAccessible.{w} := inferInstance
  exact ⟨h₃, h₄, (hasProAdjoint_iff_gluing _).2 ⟨h₃, h₄⟩⟩

end Accessible

/-! ### The topology of an open subtopos -/

section Sheaves

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} (U : Sheaf J (Type w))

/-- The topology of the sieves that are covering for `T` on each `W → V` such that `U` has a section
on `W`. -/
def restrictTopology (T : GrothendieckTopology C) : GrothendieckTopology C where
  sieves V := {S | ∀ ⦃W : C⦄ (g : W ⟶ V), supportSieve U V g → S.pullback g ∈ T W}
  top_mem' V W g _ := by simp
  pullback_stable' V W S g hS X f hf := by
    rw [← Sieve.pullback_comp]
    exact hS (f ≫ g) hf
  transitive' V S hS R hR W g hg := by
    refine T.transitive (hS g hg) _ fun X f hf ↦ ?_
    rw [← Sieve.pullback_comp]
    have := hR hf (𝟙 X) ⟨U.obj.map f.op hg.some⟩
    rwa [Sieve.pullback_id] at this

/-- The topology of the sieves that are covering for `T` once we add all `W → V` such that `U` has a
section on `W`. -/
def extendTopology (T : GrothendieckTopology C) : GrothendieckTopology C where
  sieves V := {S | S ⊔ supportSieve U V ∈ T V}
  top_mem' V := T.superset_covering le_sup_left (T.top_mem V)
  pullback_stable' V W S g hS := by
    refine T.superset_covering ?_ (T.pullback_stable g hS)
    rintro X f (hf | hf)
    · exact Or.inl hf
    · exact Or.inr hf
  transitive' V S hS R hR := by
    refine T.transitive hS _ fun W f hf ↦ ?_
    obtain hf | hf := hf
    · refine T.superset_covering ?_ (hR hf)
      rintro X g (hg | hg)
      · exact Or.inl hg
      · exact Or.inr hg
    · refine T.superset_covering (fun X g _ ↦ Or.inr ?_) (T.top_mem W)
      exact ⟨U.obj.map g.op hf.some⟩

/-- The topology of the open part defined by `U`: a sieve on `V` is covering if its inverse image is
covering for `J` along each `W → V` such that `U` has a section on `W`. -/
abbrev openTopology : GrothendieckTopology C := restrictTopology U J

theorem le_openTopology : J ≤ openTopology U := fun _ _ hS _ g _ ↦ J.pullback_stable g hS

theorem supportSieve_mem_openTopology (V : C) : supportSieve U V ∈ openTopology U V := by
  intro W g hg
  refine J.superset_covering (fun X f _ ↦ ?_) (J.top_mem W)
  exact ⟨U.obj.map f.op hg.some⟩

/-- A sheaf for `J` is a sheaf for the topology of the open part if it satisfies the sheaf condition
for the sieves of the arrows `W → V` such that `U` has a section on `W`. -/
theorem isSheaf_openTopology_of_support {G : Cᵒᵖ ⥤ Type w} (hG : Presieve.IsSheaf J G)
    (hU : ∀ V : C, Presieve.IsSheafFor G (supportSieve U V).arrows) :
    Presieve.IsSheaf (openTopology U) G := by
  intro V S hS
  refine Presieve.isSheafFor_trans G (supportSieve U V) S (hU V) (fun W f _ ↦ ?_) fun W f hf ↦ ?_
  · have h : (supportSieve U V).pullback f = supportSieve U W := rfl
    rw [h]
    exact (hU W).isSeparatedFor
  · exact hG _ (hS f hf)

variable {U}

/-- The map from the sheaf of the sieve of all `W → V` with a section of `U` to the sheaf of `V`. -/
noncomputable def supportInclusion (U : Sheaf J (Type w)) (V : C) :
    (presheafToSheaf J (Type w)).obj (supportSieve U V).functor ⟶
      (presheafToSheaf J (Type w)).obj (yoneda.obj V) :=
  (presheafToSheaf J (Type w)).map (supportSieve U V).functorInclusion

/-- This map becomes an isomorphism when we take the product with `U`. -/
theorem isIso_prodMap_supportInclusion (V : C) :
    IsIso (prod.map (𝟙 U) (supportInclusion U V)) := by
  let a := presheafToSheaf J (Type w)
  let κ := (supportSieve U V).functorInclusion
  -- for presheaves this is clear
  have h₁ : IsIso (prod.map (𝟙 U.obj) κ) := by
    let q : U.obj ⨯ yoneda.obj V ⟶ (supportSieve U V).functor :=
      { app := fun W ↦ ↾fun x ↦
          ⟨(prod.snd : U.obj ⨯ yoneda.obj V ⟶ _).app W x,
            ⟨(prod.fst : U.obj ⨯ yoneda.obj V ⟶ _).app W x⟩⟩
        naturality := fun W W' f ↦ by
          ext x
          refine Subtype.ext ?_
          exact congr_arg (fun t : (U.obj ⨯ yoneda.obj V).obj W ⟶ (yoneda.obj V).obj W' ↦ t x)
            ((prod.snd : U.obj ⨯ yoneda.obj V ⟶ _).naturality f) }
    have hq : q ≫ κ = prod.snd := rfl
    have : Mono κ := inferInstanceAs (Mono (supportSieve U V).functorInclusion)
    refine ⟨prod.lift prod.fst q, ?_, ?_⟩
    · refine Limits.prod.hom_ext (by simp) ?_
      rw [← cancel_mono κ]
      simp [hq]
    · refine Limits.prod.hom_ext (by simp) ?_
      simp [hq]
  -- and the associated sheaf functor commutes with products
  have h₂ : IsIso (prod.map (𝟙 (a.obj U.obj)) (a.map κ)) := by
    have e : a.map (prod.map (𝟙 U.obj) κ) ≫ prodComparison a U.obj (yoneda.obj V) =
        prodComparison a U.obj (supportSieve U V).functor ≫ prod.map (a.map (𝟙 U.obj)) (a.map κ) :=
      prodComparison_natural a (𝟙 U.obj) κ
    rw [← a.map_id]
    have : IsIso (prodComparison a U.obj (supportSieve U V).functor ≫
        prod.map (a.map (𝟙 U.obj)) (a.map κ)) := by
      rw [← e]
      infer_instance
    exact IsIso.of_isIso_comp_left (prodComparison a U.obj (supportSieve U V).functor) _
  -- `U` is the associated sheaf of `U`
  let c : a.obj U.obj ≅ U := (asIso (sheafificationAdjunction J (Type w)).counit).app U
  have e : prod.map (𝟙 (a.obj U.obj)) (a.map κ) ≫ prod.map c.hom (𝟙 _) =
      prod.map c.hom (𝟙 _) ≫ prod.map (𝟙 U) (a.map κ) := by
    rw [prod.map_map, prod.map_map]
    simp
  have h₃ : IsIso (prod.map c.hom (𝟙 (a.obj (supportSieve U V).functor)) ≫
      prod.map (𝟙 U) (a.map κ)) := by
    rw [← e]
    infer_instance
  change IsIso (prod.map (𝟙 U) (a.map κ))
  exact IsIso.of_isIso_comp_left (prod.map c.hom (𝟙 (a.obj (supportSieve U V).functor))) _

variable (j : MorphismOfTopoi (Over U) (Sheaf J (Type w))) (adj : Over.forget U ⊣ j.inverseImage)

include adj

/-- The restriction to the open part sends a map `f` to an isomorphism if `U × f` is one. -/
theorem isIso_inverseImage_map_of_prod {F G : Sheaf J (Type w)} (f : F ⟶ G)
    [IsIso (prod.map (𝟙 U) f)] : IsIso (j.inverseImage.map f) := by
  -- two adjoints of the same functor
  let e : j.inverseImage ≅ Over.star U := adj.rightAdjointUniq (Over.forgetAdjStar U)
  have h : IsIso ((Over.star U).map f) := by
    have : IsIso ((Over.forget U).map ((Over.star U).map f)) :=
      inferInstanceAs (IsIso (prod.map (𝟙 U) f))
    exact isIso_of_reflects_iso _ (Over.forget U)
  exact (NatIso.isIso_map_iff e f).2 h

omit adj j in
/-- Let `g` be a morphism of topoi. If `g^*` makes the maps `supportInclusion` invertible, then the
objects `g_* B` are sheaves for the topology of the open part. -/
theorem isSheaf_openTopology_of_isIso {E' : Type (w + 1)} [Category.{w} E']
    (g : MorphismOfTopoi E' (Sheaf J (Type w)))
    (h : ∀ V : C, IsIso (g.inverseImage.map (supportInclusion U V))) (B : E') :
    Presieve.IsSheaf (openTopology U) (g.pushforward.obj B).obj := by
  refine isSheaf_openTopology_of_support U
    ((isSheaf_iff_isSheaf_of_type _ _).1 (g.pushforward.obj B).property) fun V ↦ ?_
  rw [Presieve.isSheafFor_iff_yonedaSheafCondition]
  let adj₂ := (sheafificationAdjunction J (Type w)).comp g.adj
  let κ := (supportSieve U V).functorInclusion
  have h : IsIso ((presheafToSheaf J (Type w) ⋙ g.inverseImage).map κ) := h V
  intro f
  refine ⟨adj₂.homEquiv _ _ (inv ((presheafToSheaf J (Type w) ⋙ g.inverseImage).map κ) ≫
    (adj₂.homEquiv _ _).symm f), ?_, fun t ht ↦ ?_⟩
  · change κ ≫ _ = f
    rw [← adj₂.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  · have ht' : f = κ ≫ t := Eq.symm ht
    rw [ht', adj₂.homEquiv_naturality_left_symm, IsIso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- The objects `j_* B` are sheaves for the topology of the open part. -/
theorem isSheaf_openTopology_pushforward (B : Over U) :
    Presieve.IsSheaf (openTopology U) (j.pushforward.obj B).obj :=
  isSheaf_openTopology_of_isIso j (fun V ↦
    have := isIso_prodMap_supportInclusion (U := U) V
    isIso_inverseImage_map_of_prod j adj (supportInclusion U V)) B

/-- The restriction to the open part sends a map `f` to an isomorphism if and only if `U × f` is
one. -/
theorem isIso_inverseImage_map_iff {F G : Sheaf J (Type w)} (f : F ⟶ G) :
    IsIso (j.inverseImage.map f) ↔ IsIso (prod.map (𝟙 U) f) := by
  refine ⟨fun h ↦ ?_, fun h ↦ isIso_inverseImage_map_of_prod j adj f⟩
  let e : j.inverseImage ≅ Over.star U := adj.rightAdjointUniq (Over.forgetAdjStar U)
  have := (NatIso.isIso_map_iff e f).1 h
  exact inferInstanceAs (IsIso ((Over.forget U).map ((Over.star U).map f)))

omit adj in
/-- The functor `X ↦ X_{∁U}` of IV.9.3.2 on maps. -/
noncomputable abbrev closedReflectionMap {X X' : Sheaf J (Type w)} (m : X ⟶ X') :
    closedReflection U X ⟶ closedReflection U X' :=
  pushout.map _ _ _ _ (𝟙 U) m (prod.map (𝟙 U) m) (by simp) (by simp)

omit adj in
/-- IV.9.3.4: `X_{∁U}` is `i_* i^* X`, where `i` is the inclusion of the closed complement. The two
maps from `X` are the same. -/
theorem exists_iso_closedReflection [Mono (terminal.from U)] (X : Sheaf J (Type w)) :
    ∃ θ : closedReflection U X ≅
        (closedInclusion U).pushforward.obj ((closedInclusion U).inverseImage.obj X),
      toClosedReflection U X ≫ θ.hom = unitMap (closedInclusion U) X := by
  let i := closedInclusion U
  have hfull := (isEmbedding_closedInclusion U).full
  have hfaithful := (isEmbedding_closedInclusion U).faithful
  have hmem (A) : closedComplement U (i.pushforward.obj A) := by
    rw [← essImage_closedInclusion U]
    exact i.pushforward.obj_mem_essImage A
  let R := closedReflection U X
  let r := toClosedReflection U X
  have hR : closedComplement U R := closedComplement_closedReflection U X
  have hη : IsIso (unitMap i R) := by
    have hR' : i.pushforward.essImage R := by
      rw [essImage_closedInclusion U]
      exact hR
    exact (i.adj.isIso_unit_app_iff_mem_essImage).2 hR'
  let t : R ⟶ i.pushforward.obj (i.inverseImage.obj X) :=
    (closedReflectionHomEquiv U X (hmem _)).symm (unitMap i X)
  have ht : r ≫ t = unitMap i X := (closedReflectionHomEquiv U X (hmem _)).apply_symm_apply _
  let t' : i.pushforward.obj (i.inverseImage.obj X) ⟶ R :=
    i.pushforward.map (i.inverseImage.map r) ≫ inv (unitMap i R)
  have ht' : unitMap i X ≫ t' = r := by
    simp only [t']
    rw [← Category.assoc, unitMap_naturality i r, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine ⟨⟨t, t', ?_, ?_⟩, ht⟩
  · refine (closedReflectionHomEquiv U X hR).injective ?_
    change r ≫ t ≫ t' = r ≫ 𝟙 R
    rw [reassoc_of% ht, ht', Category.comp_id]
  · obtain ⟨a, ha⟩ := i.pushforward.map_surjective (t' ≫ t)
    have : a = 𝟙 _ := hom_ext_unitMap i (by
      rw [ha, ← Category.assoc, ht', ht, i.pushforward.map_id, Category.comp_id])
    rw [← ha, this, i.pushforward.map_id]

omit adj j in
/-- IV.9.3.3 b): the square of `m : X → X'` and `X_{∁U} → X'_{∁U}` is cartesian if and only if
`U × m` is an isomorphism. -/
theorem isPullback_closedReflection_iff [hU : Mono (terminal.from U)] {X X' : Sheaf J (Type w)}
    (m : X ⟶ X') :
    IsPullback m (toClosedReflection U X) (toClosedReflection U X') (closedReflectionMap m) ↔
      IsIso (prod.map (𝟙 U) m) := by
  obtain ⟨j, ⟨adj⟩, -⟩ := exists_localization_morphismOfTopoi U
  let i := closedInclusion U
  have hg : IsGluing j i := isGluing hU j adj i (isEmbedding_closedInclusion U)
    (essImage_closedInclusion U)
  have hmem (A) : closedComplement U (i.pushforward.obj A) := by
    rw [← essImage_closedInclusion U]
    exact i.pushforward.obj_mem_essImage A
  obtain ⟨θ, hθ⟩ := exists_iso_closedReflection (U := U) X
  obtain ⟨θ', hθ'⟩ := exists_iso_closedReflection (U := U) X'
  have hr : toClosedReflection U X ≫ closedReflectionMap m = m ≫ toClosedReflection U X' :=
    pushout.inr_desc _ _ _
  have hw : closedReflectionMap m ≫ θ'.hom =
      θ.hom ≫ i.pushforward.map (i.inverseImage.map m) := by
    refine (closedReflectionHomEquiv U X (hmem _)).injective ?_
    change toClosedReflection U X ≫ _ = toClosedReflection U X ≫ _
    rw [← Category.assoc, hr, Category.assoc, hθ', ← Category.assoc, hθ, unitMap_naturality]
  rw [← isIso_inverseImage_map_iff j adj m, ← isPullback_unitMap_iff hg m]
  constructor
  · intro h
    exact h.of_iso (Iso.refl _) (Iso.refl _) θ θ' (by simp) (by simpa using hθ) (by simpa using hθ')
      hw
  · intro h
    exact h.of_iso (Iso.refl _) (Iso.refl _) θ.symm θ'.symm (by simp)
      ((Iso.comp_inv_eq θ).2 hθ.symm |>.trans (Category.id_comp _).symm)
      ((Iso.comp_inv_eq θ').2 hθ'.symm |>.trans (Category.id_comp _).symm)
      ((Iso.comp_inv_eq θ').2 (by rw [Category.assoc, hw]; exact (Iso.inv_hom_id_assoc θ _).symm))

omit adj in
/-- A map between two sheaves for the topology of the open part is an isomorphism if it is bijective
on the sections over each `V` such that `U` has a section on `V`. -/
theorem isIso_of_bijective_support {F G : Sheaf J (Type w)} (f : F ⟶ G)
    (hF : Presheaf.IsSheaf (openTopology U) F.obj) (hG : Presheaf.IsSheaf (openTopology U) G.obj)
    (hf : ∀ V : C, Nonempty (U.obj.obj (op V)) → Function.Bijective (f.hom.app (op V))) :
    IsIso f := by
  let F' : Sheaf (openTopology U) (Type w) := ⟨F.obj, hF⟩
  let G' : Sheaf (openTopology U) (Type w) := ⟨G.obj, hG⟩
  let φ : F' ⟶ G' := ⟨f.hom⟩
  have h₁ : Sheaf.IsLocallyInjective φ :=
    { equalizerSieve_mem := fun {V} x y hxy ↦ by
        refine (openTopology U).superset_covering ?_ (supportSieve_mem_openTopology U V.unop)
        intro W g hg
        refine (hf W hg).injective ?_
        have hx := congrArg (fun s ↦ s x) (f.hom.naturality g.op)
        have hy := congrArg (fun s ↦ s y) (f.hom.naturality g.op)
        exact hx.trans ((congrArg (G.obj.map g.op) hxy).trans hy.symm) }
  have h₂ : Sheaf.IsLocallySurjective φ :=
    { imageSieve_mem := fun {V} t ↦ by
        refine (openTopology U).superset_covering ?_ (supportSieve_mem_openTopology U V)
        intro W g hg
        exact (hf W hg).surjective _ }
  have h₃ : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).1 ⟨h₁, h₂⟩
  have h₄ : IsIso ((sheafToPresheaf _ _).map f) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map φ))
  exact isIso_of_reflects_iso f (sheafToPresheaf J (Type w))

/-- IV.9.2.3: the open subtopos of `U`, the image of `j_*`, consists of the sheaves for the topology
of the open part. -/
theorem essImage_open_iff (hj : j.IsEmbedding) (G : Sheaf J (Type w)) :
    j.pushforward.essImage G ↔ Presheaf.IsSheaf (openTopology U) G.obj := by
  have hs (B : Over U) : Presheaf.IsSheaf (openTopology U) (j.pushforward.obj B).obj :=
    (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_openTopology_pushforward j adj B)
  constructor
  · rintro ⟨B, ⟨e⟩⟩
    exact (Presheaf.isSheaf_of_iso_iff ((sheafToPresheaf J (Type w)).mapIso e)).1 (hs B)
  · intro hG
    have : IsIso (j.adj.counit.app (j.inverseImage.obj G)) :=
      (MorphismOfTopoi.isEmbedding_iff_isIso_counit_app j).1 hj _
    have hη : IsIso (j.inverseImage.map (j.adj.unit.app G)) := by
      have h : j.inverseImage.map (j.adj.unit.app G) ≫ j.adj.counit.app (j.inverseImage.obj G) =
          𝟙 _ := j.adj.left_triangle_components G
      have : IsIso (j.inverseImage.map (j.adj.unit.app G) ≫
          j.adj.counit.app (j.inverseImage.obj G)) := by
        rw [h]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (j.adj.counit.app (j.inverseImage.obj G))
    have : IsIso (j.adj.unit.app G) := isIso_of_bijective_support _ hG (hs _) fun V hV ↦
      bijective_app_of_open j adj (j.adj.unit.app G) V hV
    exact ⟨j.inverseImage.obj G, ⟨(asIso (j.adj.unit.app G)).symm⟩⟩

omit adj j in
/-- IV.9.2.4 c): the map `j_! j^* X → X` is a monomorphism, if `U` is an open. -/
theorem mono_counit_forget [Mono (terminal.from U)] {R : Sheaf J (Type w) ⥤ Over U}
    (adj : Over.forget U ⊣ R) (X : Sheaf J (Type w)) : Mono (adj.counit.app X) := by
  refine ⟨fun {T} a b hab ↦ ?_⟩
  let T' : Over U := Over.mk (a ≫ (R.obj X).hom)
  let a' : T' ⟶ R.obj X := Over.homMk a
  let b' : T' ⟶ R.obj X := Over.homMk b (by
    rw [← cancel_mono (terminal.from U)]
    exact Subsingleton.elim _ _)
  have h : a' = b' := (adj.homEquiv T' X).symm.injective (by
    rw [adj.homEquiv_counit, adj.homEquiv_counit]
    exact hab)
  exact congrArg CommaMorphism.left h

omit adj j in
/-- The inclusion of the open subtopos of `U`, as a morphism of topoi. -/
noncomputable abbrev openInclusion (U : Sheaf J (Type w)) :
    MorphismOfTopoi (Sheaf (openTopology U) (Type w)) (Sheaf J (Type w)) :=
  GrothendieckTopology.morphismOfTopoiOfLE (le_openTopology U)

omit adj j in
theorem isEmbedding_openInclusion : (openInclusion U).IsEmbedding :=
  GrothendieckTopology.isEmbedding_morphismOfTopoiOfLE _

omit adj j in
theorem essImage_openInclusion_iff (G : Sheaf J (Type w)) :
    (openInclusion U).pushforward.essImage G ↔ Presheaf.IsSheaf (openTopology U) G.obj := by
  refine ⟨?_, fun hG ↦ ⟨⟨G.obj, hG⟩, ⟨ObjectProperty.isoMk _ (Iso.refl G.obj)⟩⟩⟩
  rintro ⟨H, ⟨e⟩⟩
  exact (Presheaf.isSheaf_of_iso_iff ((sheafToPresheaf J (Type w)).mapIso e)).1 H.property

omit adj in
/-- If `j^* f` is an isomorphism, then maps to `j_* B` extend uniquely along `f`. -/
theorem bijective_comp_pushforward {F G : Sheaf J (Type w)} (f : F ⟶ G)
    [IsIso (j.inverseImage.map f)] (B : Over U) :
    Function.Bijective fun t : G ⟶ j.pushforward.obj B ↦ f ≫ t := by
  have h : (fun t : G ⟶ j.pushforward.obj B ↦ f ≫ t) =
      j.adj.homEquiv F B ∘ (fun t ↦ j.inverseImage.map f ≫ t) ∘ (j.adj.homEquiv G B).symm := by
    funext t
    change _ = j.adj.homEquiv F B (j.inverseImage.map f ≫ (j.adj.homEquiv G B).symm t)
    rw [j.adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
  rw [h]
  refine (j.adj.homEquiv F B).bijective.comp (Function.Bijective.comp ⟨fun a b hab ↦ ?_,
    fun a ↦ ⟨inv (j.inverseImage.map f) ≫ a, by simp⟩⟩ (j.adj.homEquiv G B).symm.bijective)
  exact (cancel_epi (j.inverseImage.map f)).1 hab

omit adj j in
/-- IV.9.2.5, second part: a morphism of topoi `g : E' → E` factors through the open subtopos of `U`
if and only if `g^*(U)` is a final object. -/
theorem exists_factorization_open_iff [hU : Mono (terminal.from U)] {E' : Type (w + 1)}
    [Category.{w} E'] [IsTopos E'] (g : MorphismOfTopoi E' (Sheaf J (Type w))) :
    (∃ f : MorphismOfTopoi E' (Sheaf (openTopology U) (Type w)),
      Nonempty (f.pushforward ⋙ (openInclusion U).pushforward ≅ g.pushforward)) ↔
      Nonempty (IsTerminal (g.inverseImage.obj U)) := by
  have := g.preservesFiniteLimits
  rw [exists_factorization_iff _ isEmbedding_openInclusion]
  constructor
  · intro h
    obtain ⟨j, ⟨adj⟩, -⟩ := exists_localization_morphismOfTopoi U
    have hj : j.IsEmbedding :=
      (MorphismOfTopoi.isEmbedding_iff_isIso_counit_app j).2
        (isGluing hU j adj (closedInclusion U) (isEmbedding_closedInclusion U)
          (essImage_closedInclusion U)).isIso_counit_j
    let t : U ⟶ ⊤_ (Sheaf J (Type w)) := terminal.from U
    have ht : IsIso (j.inverseImage.map t) := by
      rw [isIso_inverseImage_map_iff j adj]
      refine ⟨prod.lift prod.fst prod.fst, Limits.prod.hom_ext (by simp) ?_,
        Limits.prod.hom_ext (by simp) (Subsingleton.elim _ _)⟩
      rw [← cancel_mono (terminal.from U)]
      exact Subsingleton.elim _ _
    have hg : IsIso (g.inverseImage.map t) := by
      rw [isIso_iff_coyoneda_map_bijective]
      intro X'
      obtain ⟨B, ⟨e⟩⟩ : j.pushforward.essImage (g.pushforward.obj X') :=
        (essImage_open_iff j adj hj _).2
          ((essImage_openInclusion_iff _).1 (h _ (g.pushforward.obj_mem_essImage X')))
      have hb : Function.Bijective
          fun s : ⊤_ (Sheaf J (Type w)) ⟶ g.pushforward.obj X' ↦ t ≫ s := by
        have hs : (fun s : ⊤_ (Sheaf J (Type w)) ⟶ g.pushforward.obj X' ↦ t ≫ s) =
            (Iso.homToEquiv e (Z := U)) ∘ (fun s ↦ t ≫ s) ∘
              (Iso.homToEquiv e (Z := ⊤_ (Sheaf J (Type w)))).symm := by
          funext s
          simp
        rw [hs]
        exact (Iso.homToEquiv e).bijective.comp
          ((bijective_comp_pushforward j t B).comp (Iso.homToEquiv e).symm.bijective)
      have hs : (fun s : g.inverseImage.obj (⊤_ (Sheaf J (Type w))) ⟶ X' ↦
          g.inverseImage.map t ≫ s) = (g.adj.homEquiv U X').symm ∘ (fun s ↦ t ≫ s) ∘
            g.adj.homEquiv (⊤_ (Sheaf J (Type w))) X' := by
        funext s
        change _ = (g.adj.homEquiv U X').symm (t ≫ g.adj.homEquiv _ X' s)
        rw [g.adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
      exact hs ▸ (g.adj.homEquiv U X').symm.bijective.comp
        (hb.comp (g.adj.homEquiv (⊤_ (Sheaf J (Type w))) X').bijective)
    exact ⟨IsTerminal.ofIso (IsTerminal.isTerminalObj g.inverseImage _ terminalIsTerminal)
      (asIso (g.inverseImage.map t)).symm⟩
  · rintro ⟨hT⟩ X ⟨B, ⟨e⟩⟩
    refine (essImage_openInclusion_iff X).2 ?_
    refine (Presheaf.isSheaf_of_iso_iff ((sheafToPresheaf J (Type w)).mapIso e)).1 ?_
    refine (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_openTopology_of_isIso g (fun V ↦ ?_) B)
    let κ := supportInclusion U V
    have h₁ : IsIso (prod.map (𝟙 U) κ) := isIso_prodMap_supportInclusion V
    have h₂ : IsIso (prod.map (𝟙 (g.inverseImage.obj U)) (g.inverseImage.map κ)) := by
      have e' := prodComparison_natural g.inverseImage (𝟙 U) κ
      rw [← g.inverseImage.map_id]
      have : IsIso (prodComparison g.inverseImage U _ ≫
          prod.map (g.inverseImage.map (𝟙 U)) (g.inverseImage.map κ)) := by
        rw [← e']
        infer_instance
      exact IsIso.of_isIso_comp_left (prodComparison g.inverseImage U _) _
    have hsnd (A : E') : IsIso (prod.snd : g.inverseImage.obj U ⨯ A ⟶ A) :=
      ⟨prod.lift (hT.from A) (𝟙 A), Limits.prod.hom_ext (hT.hom_ext _ _) (by simp), by simp⟩
    have := hsnd
    have h₃ : IsIso ((prod.snd : g.inverseImage.obj U ⨯ _ ⟶ _) ≫ g.inverseImage.map κ) := by
      rw [← prod.map_snd (𝟙 (g.inverseImage.obj U)) (g.inverseImage.map κ)]
      infer_instance
    exact IsIso.of_isIso_comp_left (prod.snd : g.inverseImage.obj U ⨯ _ ⟶ _) _

omit adj

/-! ### 9.4.4: the open subtopos and the closed subtopos -/

variable (U)

/-- IV.9.2.1: the open subtopos of `U`, as a subtopos. Its objects are described by
`essImage_open_iff`. -/
noncomputable def openSubtopos : Subtopoi J :=
  subtopoiOrderIso (OrderDual.toDual ⟨openTopology U, le_openTopology U⟩)

theorem openSubtopos_iff (j : MorphismOfTopoi (Over U) (Sheaf J (Type w)))
    (adj : Over.forget U ⊣ j.inverseImage) (hj : j.IsEmbedding) (G : Sheaf J (Type w)) :
    (openSubtopos U).1 G ↔ j.pushforward.essImage G :=
  (essImage_open_iff j adj hj G).symm

variable (T : GrothendieckTopology C)

/-- The open part of `U` contains the subtopos of `T` if and only if the latter does not meet the
closed part, in terms of topologies. -/
theorem sup_complementTopology_eq_top_iff (hT : J ≤ T) :
    T ⊔ complementTopology U = ⊤ ↔ openTopology U ≤ T := by
  have hJ : complementTopology U ≤ extendTopology U T := fun V S hS ↦ hT V hS
  have hT' : T ≤ extendTopology U T := fun V S hS ↦ T.superset_covering le_sup_left hS
  have hbot (V : C) (T' : GrothendieckTopology C) (h : T' = ⊤) : (⊥ : Sieve V) ∈ T' V := by
    rw [h]
    trivial
  constructor
  · intro h V S hS
    have htop : extendTopology U T = ⊤ := top_le_iff.1 (h ▸ sup_le hT' hJ)
    have hV : (⊥ : Sieve V) ⊔ supportSieve U V ∈ T V := hbot V _ htop
    rw [bot_sup_eq] at hV
    exact T.transitive hV _ fun W g hg ↦ hT W (hS g hg)
  · intro h
    refine top_le_iff.1 fun V S _ ↦ ?_
    have h₁ : supportSieve U V ∈ (T ⊔ complementTopology U) V :=
      (le_sup_left : T ≤ _) V (h V (supportSieve_mem_openTopology U V))
    refine (T ⊔ complementTopology U).transitive h₁ _ fun W g hg ↦ ?_
    refine (le_sup_right : complementTopology U ≤ _) W ?_
    exact J.superset_covering (fun X f _ ↦ Or.inr ⟨U.obj.map f.op hg.some⟩) (J.top_mem W)

/-- The closed part of `U` contains the subtopos of `T` if and only if the latter does not meet the
open part, in terms of topologies. -/
theorem sup_openTopology_eq_top_iff (hT : J ≤ T) :
    T ⊔ openTopology U = ⊤ ↔ complementTopology U ≤ T := by
  have hJ : openTopology U ≤ restrictTopology U T := fun V S hS W g hg ↦ hT W (hS g hg)
  have hT' : T ≤ restrictTopology U T := fun V S hS W g _ ↦ T.pullback_stable g hS
  have hbot (V : C) (T' : GrothendieckTopology C) (h : T' = ⊤) : (⊥ : Sieve V) ∈ T' V := by
    rw [h]
    trivial
  constructor
  · intro h V S hS
    have htop : restrictTopology U T = ⊤ := top_le_iff.1 (h ▸ sup_le hT' hJ)
    refine T.transitive (hT V hS) _ fun W g hg ↦ ?_
    obtain hg | hg := hg
    · rw [Sieve.pullback_eq_top_of_mem S hg]
      exact T.top_mem W
    · have hW := hbot W _ htop (𝟙 W) hg
      rw [Sieve.pullback_id] at hW
      exact T.superset_covering bot_le hW
  · intro h
    refine top_le_iff.1 fun V S _ ↦ ?_
    have h₁ : supportSieve U V ∈ (T ⊔ openTopology U) V :=
      (le_sup_right : openTopology U ≤ _) V (supportSieve_mem_openTopology U V)
    refine (T ⊔ openTopology U).transitive h₁ _ fun W g hg ↦ ?_
    refine (le_sup_left : T ≤ _) W (h W ?_)
    exact J.superset_covering (fun X f _ ↦ Or.inr ⟨U.obj.map f.op hg.some⟩) (J.top_mem W)

theorem openTopology_inf_complementTopology : openTopology U ⊓ complementTopology U = J := by
  refine le_antisymm (fun V S hS ↦ ?_) (le_inf (le_openTopology U) (le_complementTopology U))
  have h₁ : S ∈ openTopology U V := (inf_le_left : openTopology U ⊓ complementTopology U ≤ _) V hS
  have h₂ : S ∈ complementTopology U V :=
    (inf_le_right : openTopology U ⊓ complementTopology U ≤ _) V hS
  refine J.transitive h₂ _ fun W g hg ↦ ?_
  obtain hg | hg := hg
  · rw [Sieve.pullback_eq_top_of_mem S hg]
    exact J.top_mem W
  · exact h₁ g hg

variable {T}

/-- The subtopos of a topology finer than `J`. -/
noncomputable def subtoposOf (hT : J ≤ T) : Subtopoi J :=
  subtopoiOrderIso (OrderDual.toDual ⟨T, Set.mem_Ici.2 hT⟩)

theorem subtoposOf_iff (hT : J ≤ T) (G : Sheaf J (Type w)) :
    (subtoposOf hT).1 G ↔ Presheaf.IsSheaf T G.obj := Iff.rfl

theorem exists_eq_subtoposOf (E' : Subtopoi J) :
    ∃ (T : GrothendieckTopology C) (hT : J ≤ T), E' = subtoposOf hT := by
  obtain ⟨T, rfl⟩ := subtopoiOrderIso.surjective E'
  exact ⟨T.ofDual.1, T.ofDual.2, rfl⟩

theorem subtoposOf_le_iff {T₁ T₂ : GrothendieckTopology C} (h₁ : J ≤ T₁) (h₂ : J ≤ T₂) :
    subtoposOf h₁ ≤ subtoposOf h₂ ↔ T₂ ≤ T₁ :=
  subtopoiOrderIso.le_iff_le

theorem isGLB_pair_iff {T₁ T₂ T₃ : GrothendieckTopology C} (h₁ : J ≤ T₁) (h₂ : J ≤ T₂)
    (h₃ : J ≤ T₃) : IsGLB {subtoposOf h₁, subtoposOf h₂} (subtoposOf h₃) ↔ T₁ ⊔ T₂ = T₃ := by
  constructor
  · intro h
    refine le_antisymm (sup_le ?_ ?_) ?_
    · exact (subtoposOf_le_iff _ _).1 (h.1 (Set.mem_insert _ _))
    · exact (subtoposOf_le_iff _ _).1 (h.1 (Set.mem_insert_of_mem _ rfl))
    · refine (subtoposOf_le_iff (h₁.trans le_sup_left) h₃).1 (h.2 ?_)
      rintro _ (rfl | rfl)
      · exact (subtoposOf_le_iff _ _).2 le_sup_left
      · exact (subtoposOf_le_iff _ _).2 le_sup_right
  · rintro rfl
    constructor
    · rintro _ (rfl | rfl)
      · exact (subtoposOf_le_iff _ _).2 le_sup_left
      · exact (subtoposOf_le_iff _ _).2 le_sup_right
    · intro Q hQ
      obtain ⟨T, hT, rfl⟩ := exists_eq_subtoposOf Q
      exact (subtoposOf_le_iff _ _).2 (sup_le ((subtoposOf_le_iff _ _).1 (hQ (Set.mem_insert _ _)))
        ((subtoposOf_le_iff _ _).1 (hQ (Set.mem_insert_of_mem _ rfl))))

theorem isLUB_pair {T₁ T₂ : GrothendieckTopology C} (h₁ : J ≤ T₁) (h₂ : J ≤ T₂)
    (h : T₁ ⊓ T₂ = J) : IsLUB {subtoposOf h₁, subtoposOf h₂} (subtoposOf (le_refl J)) := by
  constructor
  · rintro _ (rfl | rfl)
    · exact (subtoposOf_le_iff _ _).2 h₁
    · exact (subtoposOf_le_iff _ _).2 h₂
  · intro Q hQ
    obtain ⟨T, hT, rfl⟩ := exists_eq_subtoposOf Q
    refine (subtoposOf_le_iff _ _).2 (h ▸ le_inf ?_ ?_)
    · exact (subtoposOf_le_iff _ _).1 (hQ (Set.mem_insert _ _))
    · exact (subtoposOf_le_iff _ _).1 (hQ (Set.mem_insert_of_mem _ rfl))

/-- The subtopos `Top(∅)`. Its objects are the final objects, see `emptySubtopos_iff`. -/
noncomputable def emptySubtopos : Subtopoi J := subtoposOf (T := ⊤) le_top

theorem emptySubtopos_iff (G : Sheaf J (Type w)) :
    (emptySubtopos : Subtopoi J).1 G ↔ Nonempty (IsTerminal G) := by
  change Presheaf.IsSheaf ⊤ G.obj ↔ _
  rw [isSheaf_iff_isSheaf_of_type]
  constructor
  · intro h
    have hone (V : Cᵒᵖ) : Nonempty (Unique (G.obj.obj V)) := by
      obtain ⟨y, -, hy⟩ := h (⊥ : Sieve V.unop) trivial (fun _ _ hf ↦ hf.elim)
        (fun _ _ _ _ _ _ _ hf ↦ hf.elim)
      exact ⟨⟨⟨y⟩, fun z ↦ hy z fun _ _ hf ↦ hf.elim⟩⟩
    let t (F : Sheaf J (Type w)) : F.obj ⟶ G.obj :=
      { app := fun V ↦ ↾fun _ ↦ (hone V).some.default
        naturality := fun V W f ↦ by
          ext x
          exact ((hone W).some.uniq _).symm }
    refine ⟨IsTerminal.ofUniqueHom (fun F ↦ ⟨t F⟩) fun F m ↦ ?_⟩
    ext V x
    exact (hone V).some.uniq _
  · rintro ⟨hG⟩
    have hone (V : C) : Nonempty (Unique (G.obj.obj (op V))) := by
      let e : ((presheafToSheaf J (Type w)).obj (yoneda.obj V) ⟶ G) ≃ G.obj.obj (op V) :=
        ((sheafificationAdjunction J (Type w)).homEquiv _ G).trans yonedaEquiv
      let _ : Unique ((presheafToSheaf J (Type w)).obj (yoneda.obj V) ⟶ G) :=
        ⟨⟨hG.from _⟩, fun m ↦ hG.hom_ext _ _⟩
      exact ⟨e.symm.unique⟩
    intro V S _ x _
    obtain ⟨u⟩ := hone V
    refine ⟨u.default, fun W g _ ↦ ?_, fun _ _ ↦ u.uniq _⟩
    obtain ⟨u'⟩ := hone W
    exact (u'.uniq _).trans (u'.uniq _).symm

theorem openSubtopos_eq : openSubtopos U = subtoposOf (le_openTopology U) := rfl

theorem closedSubtopos_eq_subtoposOf : closedSubtopos U = subtoposOf (le_complementTopology U) :=
  closedSubtopos_eq U

/-- IV.9.4.4 a): the open subtopos and the closed subtopos of `U` meet in `Top(∅)`. -/
theorem isGLB_open_closed : IsGLB {openSubtopos U, closedSubtopos U} emptySubtopos := by
  rw [closedSubtopos_eq_subtoposOf, openSubtopos_eq]
  refine (isGLB_pair_iff _ _ _).2 ?_
  exact (sup_complementTopology_eq_top_iff U _ (le_openTopology U)).2 le_rfl

/-- IV.9.4.4 a): the least upper bound of the open subtopos and the closed subtopos of `U` is the
whole topos. -/
theorem isLUB_open_closed : IsLUB {openSubtopos U, closedSubtopos U} (subtoposOf (le_refl J)) := by
  rw [closedSubtopos_eq_subtoposOf, openSubtopos_eq]
  exact isLUB_pair _ _ (openTopology_inf_complementTopology U)

/-- IV.9.4.4 b): the open subtopos of `U` is the largest subtopos that meets the closed one in
`Top(∅)`. -/
theorem le_openSubtopos_iff (E' : Subtopoi J) :
    E' ≤ openSubtopos U ↔ IsGLB {E', closedSubtopos U} emptySubtopos := by
  obtain ⟨T, hT, rfl⟩ := exists_eq_subtoposOf E'
  rw [closedSubtopos_eq_subtoposOf, openSubtopos_eq]
  exact (subtoposOf_le_iff _ _).trans
    ((sup_complementTopology_eq_top_iff U T hT).symm.trans (isGLB_pair_iff hT _ _).symm)

/-- IV.9.4.4 b): the closed subtopos of `U` is the largest subtopos that meets the open one in
`Top(∅)`. -/
theorem le_closedSubtopos_iff (E' : Subtopoi J) :
    E' ≤ closedSubtopos U ↔ IsGLB {E', openSubtopos U} emptySubtopos := by
  obtain ⟨T, hT, rfl⟩ := exists_eq_subtoposOf E'
  rw [closedSubtopos_eq_subtoposOf, openSubtopos_eq]
  exact (subtoposOf_le_iff _ _).trans
    ((sup_openTopology_eq_top_iff U T hT).symm.trans (isGLB_pair_iff hT _ _).symm)

end Sheaves

end SGA.SGA4.ExposeIV
