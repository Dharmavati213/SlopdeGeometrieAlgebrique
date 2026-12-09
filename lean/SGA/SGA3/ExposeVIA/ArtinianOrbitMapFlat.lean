/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.OrbitMapFlat
import SGA.SGA3.ExposeVIA.HomogeneousSpaces
import SGA.SGA3.ExposeVIA.ArtinianGroups
import StacksFrontier.AlgebraicGeometry.Flatness.ThickeningBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.PointwiseBaseChange

/-!
# SGA 3, Exposé VI_A, 2.5.3 over an artinian local ring

* `orbitMap_pullback_comp`: the orbit map of the base change of an action, at the base change of
  a section (`sectionPullback`), lies over the orbit map.
* `flat_orbitMap_of_isFlatAt_of_isArtinianRing`: **2.5.3**, over an artinian local ring `A`, for
  `G` flat: if the orbit map `g ↦ g x` is flat at one point, it is flat. `G` and `X` are assumed
  locally of finite type, for the critère de platitude par fibres (Stacks 0CF3); SGA has no
  finiteness hypothesis. The case of a field is `OrbitMapFlat`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj IsLocalRing

namespace SGA.SGA3.ExposeVIA

section BaseChange

variable {S S' : Scheme.{u}} (f : S' ⟶ S) {G X : Over S} [GrpObj G] [ModObj G X]

/-- The base change of a section. -/
noncomputable def sectionPullback (x : 𝟙_ (Over S) ⟶ X) : 𝟙_ (Over S') ⟶ (Over.pullback f).obj X :=
  Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map x

/-- The orbit map of the base change of an action lies over the orbit map. -/
lemma orbitMap_pullback_comp (x : 𝟙_ (Over S) ⟶ X) :
    letI := modObjPullback f G X
    (orbitMap ((Over.pullback f).obj G) (sectionPullback f x)).left ≫ pullback.fst X.hom f =
      pullback.fst G.hom f ≫ (orbitMap G x).left := by
  let _ := modObjPullback f G X
  let Gf := (Over.pullback f).obj G
  let Xf := (Over.pullback f).obj X
  let l : Gf ⟶ Gf ⊗ Xf := lift (𝟙 Gf) (toUnit Gf ≫ sectionPullback f x)
  let l₀ : G ⟶ G ⊗ X := lift (𝟙 G) (toUnit G ≫ x)
  have h1 : (orbitMap Gf (sectionPullback f x)).left = l.left ≫ (γ[Gf, Xf]).left := by
    rw [orbitMap, CategoryTheory.Hom.smul_def]
    rfl
  have h2 : (orbitMap G x).left = l₀.left ≫ (γ[G, X]).left := by
    rw [orbitMap, CategoryTheory.Hom.smul_def]
    rfl
  rw [h1, h2, Category.assoc, ← pairFst_smul, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · have e1 := pairFst_fst f G X
    have e2 : (fst G X).left = pullback.fst G.hom X.hom := rfl
    rw [← e2, Category.assoc, e1, ← Category.assoc, ← Over.comp_left, lift_fst, Category.assoc,
      ← Over.comp_left, lift_fst]
    rfl
  · have e1 := pairFst_snd f G X
    have e2 : (snd G X).left = pullback.snd G.hom X.hom := rfl
    rw [← e2, Category.assoc, e1, ← Category.assoc, ← Over.comp_left, lift_snd, Category.assoc,
      ← Over.comp_left, lift_snd]
    have hx := (isPullback_pullback_map_left f x).w
    have hε : (toUnit Gf ≫ Functor.LaxMonoidal.ε (Over.pullback f)).left ≫
        pullback.fst (𝟙_ (Over S)).hom f = pullback.fst G.hom f ≫ (toUnit G).left := by
      have h1 : pullback.fst (𝟙_ (Over S)).hom f = pullback.snd (𝟙_ (Over S)).hom f ≫ f :=
        (Category.comp_id _).symm.trans pullback.condition
      have h2 : (toUnit Gf ≫ Functor.LaxMonoidal.ε (Over.pullback f)).left ≫
          pullback.snd (𝟙_ (Over S)).hom f = pullback.snd G.hom f :=
        Over.w (toUnit Gf ≫ Functor.LaxMonoidal.ε (Over.pullback f))
      have h3 : (toUnit G).left = G.hom := by simpa using Over.w (toUnit G)
      rw [h1, ← Category.assoc, h2, h3, pullback.condition]
    simp only [sectionPullback, Over.comp_left, Category.assoc] at hx ⊢
    rw [← hx, ← Category.assoc, ← Over.comp_left, ← Category.assoc, hε, Category.assoc]

end BaseChange


variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsLocalRing A]

/-- **VI_A 2.5.3** over an artinian local ring `A`: let `G` be a flat group scheme over `A`
acting on `X`, and `x` a section of `X`. If the orbit map `g ↦ g x` is flat at one point, it is
flat. Here `G` and `X` are assumed locally of finite type (SGA makes no finiteness hypothesis). The
orbit map of `G ⊗_A k` lies over that of `G`, by a cartesian square, so it is flat at a point, hence
flat (the case of a field); the critère de platitude par fibres (Stacks 0CF3, for the thickenings
`G ⊗_A k ⟶ G` and `X ⊗_A k ⟶ X`) brings flatness back. -/
theorem flat_orbitMap_of_isFlatAt_of_isArtinianRing {G X : Over (Spec (.of A))} [GrpObj G]
    [ModObj G X] [Flat G.hom] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom]
    (x : 𝟙_ (Over (Spec (.of A))) ⟶ X) {g : G.left}
    (hg : ((orbitMap G x).left.stalkMap g).hom.Flat) : Flat (orbitMap G x).left := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let _ := modObjPullback q G X
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : LocallyOfFinitePresentation G.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let φk := orbitMap ((Over.pullback q).obj G) (sectionPullback q x)
  have hcomm : φk.left ≫ pullback.fst X.hom q = pullback.fst G.hom q ≫ (orbitMap G x).left :=
    orbitMap_pullback_comp q x
  have hover : φk.left ≫ pullback.snd X.hom q = pullback.snd G.hom q := Over.w φk
  have hover' : (orbitMap G x).left ≫ X.hom = G.hom := Over.w _
  have hX := IsPullback.of_hasPullback G.hom q
  have hY := IsPullback.of_hasPullback X.hom q
  have hsq : IsPullback (pullback.fst G.hom q) φk.left (orbitMap G x).left
      (pullback.fst X.hom q) :=
    IsPullback.of_bot (by rw [hover, hover']; exact hX) hcomm.symm hY
  let eG : ((Over.pullback q).obj G).left ≃ₜ G.left :=
    (isHomeomorph_pullback_fst_residue G.hom).homeomorph
  obtain ⟨gk, rfl⟩ := eG.surjective g
  have hk : Flat φk.left :=
    flat_orbitMap_of_isFlatAt (sectionPullback q x) (isFlatAt_of_isPullback hsq.flip gk hg)
  have hth (Y : Scheme.{u}) (p : Y ⟶ Spec (.of A)) :
      Stacks.Thickenings.IsThickening (pullback.fst p q) :=
    ⟨inferInstance, (isHomeomorph_pullback_fst_residue p).surjective⟩
  have hq : Stacks.Thickenings.IsThickening q := by
    refine ⟨inferInstance, fun _ ↦ ?_⟩
    have := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
    obtain ⟨y⟩ : Nonempty (Spec (.of (ResidueField A))) := inferInstance
    exact ⟨y, Subsingleton.elim _ _⟩
  exact Stacks.Flatness.flat_of_flat_baseChange_thickening (pullback.fst G.hom q)
    (pullback.fst X.hom q) q φk.left (orbitMap G x).left (pullback.snd G.hom q) G.hom
    (pullback.snd X.hom q) X.hom (hth _ _) (hth _ _) hq hcomm hover hover' hX hY hk

end SGA.SGA3.ExposeVIA
