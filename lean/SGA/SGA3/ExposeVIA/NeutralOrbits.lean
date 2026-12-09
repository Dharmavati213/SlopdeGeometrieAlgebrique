/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.HomogeneousSpaces
import SGA.SGA3.ExposeVIA.NeutralSaturation
import SGA.SGA3.ExposeVIA.ConnectedComponents

/-!
# SGA 3, Exposé VI_A, 2.6.4 and 2.6.6 (iii) over any field

Let `G` be a group locally of finite type over a field `k`, acting on `X` locally of finite type
with `(g, x) ↦ (g x, x)` surjective.

* `image_orbitMap_neutralSet`: **2.6.6 (iii)**, if the connected component `C` of `X` contains a
  rational point `x`, the morphism `G⁰ → C`, `g ↦ g x`, is surjective. (2.6.6 (i), that `C` is
  irreducible, is 2.5.4 (i), `isIrreducible_connectedComponent_of_action`.)
* `orbitMap_pullback_comp_fst`: orbit maps commute with base change.
* `exists_neutral_smul_eq_iff`: **2.6.4 (i)** over any field, for `U` open: `p ∈ C⁰ U` (`p = g u`
  with `g ∈ G⁰`, `u ∈ U`) iff the connected component of `p` meets `U`. Over an algebraically closed
  field this is `mem_neutralSaturation_iff`; the direction `⇒` lifts `(g, u)` to `G_K × X_K`
  (`surjective_pairFst`), with `G⁰_K` the inverse image of `G⁰` (2.1.1,
  `preimage_connectedComponent`).
* `exists_neutral_smul_eq_iff_mem_closure`: **2.6.4 (ii)**, `C⁰ U = Ū` for every open `U` (SGA:
  for `U` retrocompact), since the components are open and irreducible.

SGA assumes `X` quasi-separated instead of locally of finite type. Over an algebraically closed
field the statement is `orbit_eq_connectedComponent`; here by base change to an algebraic closure,
where the component of `x` maps onto `C` (`image_connectedComponent_pullback_fst`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIA

variable {S S' : Scheme.{u}} (f : S' ⟶ S) {G X : Over S} [GrpObj G] [ModObj G X]

/-- The base change of a section of `X`. -/
noncomputable def pullbackSection (x : 𝟙_ (Over S) ⟶ X) : 𝟙_ (Over S') ⟶ (Over.pullback f).obj X :=
  Over.homMk (pullback.lift (f ≫ x.left) (𝟙 S') (by
    rw [Category.assoc, Over.w x]
    change f ≫ 𝟙 S = 𝟙 S' ≫ f
    simp))
    (by simp)

lemma pullbackSection_left_fst (x : 𝟙_ (Over S) ⟶ X) :
    (pullbackSection f x).left ≫ pullback.fst X.hom f = f ≫ x.left :=
  pullback.lift_fst _ _ _

/-- Orbit maps commute with base change. -/
lemma orbitMap_pullback_comp_fst (x : 𝟙_ (Over S) ⟶ X) :
    letI := modObjPullback f G X
    (orbitMap ((Over.pullback f).obj G) (pullbackSection f x)).left ≫ pullback.fst X.hom f =
      pullback.fst G.hom f ≫ (orbitMap G x).left := by
  let _ := modObjPullback f G X
  let G' := (Over.pullback f).obj G
  let X' := (Over.pullback f).obj X
  have e : (lift (𝟙 G') (toUnit G' ≫ pullbackSection f x)).left ≫ pairFst f G X =
      pullback.fst G.hom f ≫ (lift (𝟙 G) (toUnit G ≫ x)).left := by
    apply pullback.hom_ext
    · change _ ≫ pairFst f G X ≫ (fst G X).left =
        _ ≫ (lift (𝟙 G) (toUnit G ≫ x)).left ≫ (fst G X).left
      rw [pairFst_fst, ← Category.assoc, ← Over.comp_left, ← Over.comp_left, lift_fst, lift_fst]
      rfl
    · change _ ≫ pairFst f G X ≫ (snd G X).left =
        _ ≫ (lift (𝟙 G) (toUnit G ≫ x)).left ≫ (snd G X).left
      rw [pairFst_snd, ← Category.assoc, ← Over.comp_left, ← Over.comp_left, lift_snd, lift_snd,
        Over.comp_left, Over.comp_left, Category.assoc, pullbackSection_left_fst]
      have h1 : (toUnit G').left = pullback.snd G.hom f := by simp [G']
      have h2 : (toUnit G).left = G.hom := by simp
      rw [h1, h2, ← Category.assoc (pullback.snd G.hom f), ← pullback.condition, Category.assoc]
  change ((lift (𝟙 G') (toUnit G' ≫ pullbackSection f x)) ≫ γ[G', X']).left ≫ _ =
    _ ≫ (lift (𝟙 G) (toUnit G ≫ x) ≫ γ[G, X]).left
  rw [Over.comp_left, Over.comp_left, Category.assoc, ← pairFst_smul, ← Category.assoc, e,
    Category.assoc]

section Field

variable {k : Type u} [Field k] {G X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]

/-- The orbit map of `x` sends the identity point to `x`. -/
lemma orbitMap_identityPoint (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (t : (𝟙_ (Over (Spec (.of k)))).left) :
    (orbitMap G x).left (identityPoint k (Grp.mk G)) = x.left t := by
  have hsub : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have e : η[G] ≫ orbitMap G x = x := by
    rw [comp_orbitMap, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    exact one_smul _ x
  change (orbitMap G x).left (η[G].left _) = _
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e]
  exact congrArg _ (hsub.elim _ _)

variable [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom]
  [Surjective (ModObj.leftSMul G X).left]

/-- **VI_A 2.6.6 (iii)**, for `X` locally of finite type (SGA: quasi-separated): if the connected
component `C` of `X` contains a rational point `x`, then the morphism `G⁰ → C`, `g ↦ g x`, is
surjective: `C = G⁰ · x`. Over an algebraically closed field this is `orbit_eq_connectedComponent`;
here by base change to an algebraic closure. -/
theorem image_orbitMap_neutralSet (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (t : (𝟙_ (Over (Spec (.of k)))).left) :
    (orbitMap G x).left '' neutralSet G = connectedComponent (x.left t) := by
  apply subset_antisymm
  · exact (isPreconnected_connectedComponent.image _
      (orbitMap G x).left.continuous.continuousOn).subset_connectedComponent
      ⟨_, mem_connectedComponent, orbitMap_identityPoint x t⟩
  intro p hp
  let K := AlgebraicClosure k
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let _ := modObjPullback f G X
  have : LocallyOfFiniteType ((Over.pullback f).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom f))
  have : LocallyOfFiniteType ((Over.pullback f).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom f))
  have : Surjective (ModObj.leftSMul ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left :=
    surjective_leftSMul_pullback f G X
  have hsub : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let x' := pullbackSection f x
  obtain ⟨t'⟩ : Nonempty (𝟙_ (Over (Spec (.of K)))).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum K))
  have hx' : pullback.fst X.hom f (x'.left t') = x.left t := by
    rw [← Scheme.Hom.comp_apply, pullbackSection_left_fst, Scheme.Hom.comp_apply]
    exact congrArg _ (hsub.elim _ _)
  have hcc := image_connectedComponent_pullback_fst X K (x'.left t')
  rw [hx'] at hcc
  rw [← hcc] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  have hmem : x'.left t' ∈ orbit ((Over.pullback f).obj G) x' :=
    ⟨_, mem_connectedComponent, orbitMap_identityPoint x' t'⟩
  rw [← orbit_eq_connectedComponent _ hmem] at hp'
  obtain ⟨g', hg', rfl⟩ := hp'
  refine ⟨pullback.fst G.hom f g', ?_, ?_⟩
  · have hid : pullback.fst G.hom f
        (identityPoint K (Grp.mk ((Over.pullback f).obj G))) = identityPoint k (Grp.mk G) :=
      identityPoint_baseChange_fst k K (Grp.mk G)
    have := (pullback.fst G.hom f).continuous.image_connectedComponent_subset
      (identityPoint K (Grp.mk ((Over.pullback f).obj G)))
    rw [hid] at this
    exact this ⟨_, hg', rfl⟩
  · rw [← Scheme.Hom.comp_apply, ← orbitMap_pullback_comp_fst, Scheme.Hom.comp_apply]

end Field

section Saturation

variable {k : Type u} [Field k] {G X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] [Surjective (ModObj.leftSMul G X).left]

omit [GrpObj G] [ModObj G X] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom]
  [Surjective (ModObj.leftSMul G X).left] in
/-- The map `G_K × X_K → G × X` is surjective, for a field extension `K` of `k`. -/
lemma surjective_pairFst (K : Type u) [Field K] [Algebra k K] :
    Function.Surjective (pairFst (Spec.map (CommRingCat.ofHom (algebraMap k K))) G X) := by
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hf : Surjective f := ⟨fun _ ↦ ⟨Classical.arbitrary _,
    Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have : IsIso (Functor.LaxMonoidal.μ (Over.pullback f) G X).left :=
    (Over.forget _).map_isIso (Functor.LaxMonoidal.μ (Over.pullback f) G X)
  have h1 : Function.Surjective (Functor.LaxMonoidal.μ (Over.pullback f) G X).left :=
    (Scheme.Hom.homeomorph (Functor.LaxMonoidal.μ (Over.pullback f) G X).left).surjective
  have h2 : Function.Surjective (pullback.fst (G ⊗ X).hom f) :=
    (MorphismProperty.pullback_fst (P := @Surjective) _ _ hf).surj
  exact h2.comp h1

/-- **VI_A 2.6.4 (i)** over any field: let `U` be open in `X`. A point `p` is `g u` with `g ∈ G⁰`
and `u ∈ U` iff its connected component meets `U`. (So `C⁰ U` is the union of the components meeting
`U`, which are the irreducible components whose generic point is in `U`, 2.5.4.) -/
theorem exists_neutral_smul_eq_iff {U : Set X.left} (hU : IsOpen U) (p : X.left) :
    (∃ q : (G ⊗ X).left, (fst G X).left q ∈ neutralSet G ∧ (snd G X).left q ∈ U ∧
      (γ[G, X]).left q = p) ↔ (connectedComponent p ∩ U).Nonempty := by
  let K := AlgebraicClosure k
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let _ := modObjPullback f G X
  have : LocallyOfFiniteType ((Over.pullback f).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom f))
  have : LocallyOfFiniteType ((Over.pullback f).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom f))
  have : Surjective (ModObj.leftSMul ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left :=
    surjective_leftSMul_pullback f G X
  have hpre : pullback.fst G.hom f ⁻¹' neutralSet G = neutralSet ((Over.pullback f).obj G) :=
    preimage_connectedComponent (Grp.mk G) K
  have hsmul (q' : ((Over.pullback f).obj G ⊗ (Over.pullback f).obj X).left) :
      pullback.fst X.hom f (γ[(Over.pullback f).obj G, (Over.pullback f).obj X].left q') =
        (γ[G, X]).left (pairFst f G X q') := by
    rw [← Scheme.Hom.comp_apply, ← pairFst_smul, Scheme.Hom.comp_apply]
  constructor
  · rintro ⟨q, hq₁, hq₂, rfl⟩
    obtain ⟨q', rfl⟩ := surjective_pairFst K q
    have h1 : (fst ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left q' ∈
        neutralSet ((Over.pullback f).obj G) := by
      rw [← hpre]
      change ((fst ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left ≫
        pullback.fst G.hom f) q' ∈ neutralSet G
      rw [← pairFst_fst]
      exact hq₁
    have h2 := mem_connectedComponent_smul h1
    have h3 := (pullback.fst X.hom f).continuous.image_connectedComponent_subset _ ⟨_, h2, rfl⟩
    have e₁ : pullback.fst X.hom f ((fst ((Over.pullback f).obj G) ((Over.pullback f).obj X) •
        snd ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left q') =
        (γ[G, X]).left (pairFst f G X q') := by
      rw [← hsmul]
      congr 2
      rw [CategoryTheory.Hom.smul_def, lift_fst_snd, Category.id_comp]
    have e₂ : pullback.fst X.hom f ((snd ((Over.pullback f).obj G)
        ((Over.pullback f).obj X)).left q') = (snd G X).left (pairFst f G X q') := by
      rw [← Scheme.Hom.comp_apply, ← pairFst_snd, Scheme.Hom.comp_apply]
    rw [e₁, e₂] at h3
    exact ⟨_, (connectedComponent_eq h3).symm ▸ mem_connectedComponent, hq₂⟩
  · rintro ⟨v, hv, hvU⟩
    obtain ⟨p', rfl⟩ := (pullback.fst X.hom f).surjective p
    have hcc := image_connectedComponent_pullback_fst X K p'
    obtain ⟨y, hy, rfl⟩ : v ∈ pullback.fst X.hom f '' connectedComponent p' := hcc ▸ hv
    obtain ⟨q', ⟨hq₁, hq₂⟩, hq₃⟩ := (mem_neutralSaturation_iff
      (G := (Over.pullback f).obj G) (X := (Over.pullback f).obj X)
      (hU.preimage (pullback.fst X.hom f).continuous) p').mpr ⟨y, hy, hvU⟩
    refine ⟨pairFst f G X q', ?_, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, pairFst_fst, Scheme.Hom.comp_apply]
      have : (fst ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left q' ∈
          pullback.fst G.hom f ⁻¹' neutralSet G := hpre ▸ hq₁
      exact this
    · rw [← Scheme.Hom.comp_apply, pairFst_snd, Scheme.Hom.comp_apply]
      exact hq₂
    · rw [← hsmul, ← hq₃]
      congr 2
      rw [CategoryTheory.Hom.smul_def, lift_fst_snd, Category.id_comp]

/-- **VI_A 2.6.4 (ii)**, for `X` locally of finite type: for `U` open, `C⁰ U = Ū`, so it is open
and closed. (SGA assumes `U` retrocompact; here the connected components of `X` are open and
irreducible, 2.5.4, which makes this unnecessary.) -/
theorem exists_neutral_smul_eq_iff_mem_closure {U : Set X.left} (hU : IsOpen U) (p : X.left) :
    (∃ q : (G ⊗ X).left, (fst G X).left q ∈ neutralSet G ∧ (snd G X).left q ∈ U ∧
      (γ[G, X]).left q = p) ↔ p ∈ closure U := by
  rw [exists_neutral_smul_eq_iff hU]
  constructor
  · intro h
    have := subset_closure_inter_of_isPreirreducible_of_isOpen
      (isIrreducible_connectedComponent_of_action G p).isPreirreducible hU h mem_connectedComponent
    exact closure_mono Set.inter_subset_right this
  · intro hp
    exact mem_closure_iff.mp hp _ (isOpen_connectedComponent X p) mem_connectedComponent

end Saturation

end SGA.SGA3.ExposeVIA
