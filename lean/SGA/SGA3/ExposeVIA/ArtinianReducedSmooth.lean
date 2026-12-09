/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.ReducedSmooth
import SGA.SGA3.ExposeVIB.ArtinianMorphisms
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-!
# SGA 3, Exposé VI_A, 1.3.1 (2), (i) ⇔ (ii), over an artinian local ring

Let `A` be an artinian local ring with residue field `k`, `K` a perfect extension of `k`, and `G` a
flat group scheme locally of finite type over `A`. If `G ⊗_A K` is reduced, `G` is smooth over `A`
(`smooth_of_isReduced_baseChange_of_isArtinianRing`): `G ⊗_A k` is smooth by the case of a field
(`ReducedSmooth`), and a flat morphism of finite presentation with smooth fibres is smooth
(mathlib's `Smooth.of_smooth_fiberToSpecResidueField`); the fibres of `G ⟶ Spec A` are those of
`G ⊗_A k` (`ExposeVIB.fiber_of_pullback_map_residue`). The converse holds over any ring
(`isReduced_baseChange_of_smooth`); `smooth_iff_isReduced_baseChange_of_isArtinianRing` is
(i) ⇔ (ii).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme IsLocalRing
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIA

variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsLocalRing A]

/-- **VI_A 1.3.1 (2), (i) ⇒ (ii)**, over an artinian local ring `A` with residue field `k`: a flat
group scheme `G` locally of finite type over `A` is smooth if `G ⊗_A K` is reduced for a perfect
extension `K` of `k` (for example the perfect closure). `(G ⊗_A k) ⊗_k K = G ⊗_A K` is reduced, so
`G ⊗_A k` is smooth (the case of a field); `G` is flat with smooth fibres. -/
theorem smooth_of_isReduced_baseChange_of_isArtinianRing (G : Grp (Over (Spec (.of A))))
    {K : Type u} [Field K] [Algebra A K] [Algebra (ResidueField A) K]
    [IsScalarTower A (ResidueField A) K] [PerfectField K] [LocallyOfFiniteType G.X.hom]
    [Flat G.X.hom]
    [IsReduced ((baseChange (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj G).X.left] :
    Smooth G.X.hom := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  let φ : Spec (.of K) ⟶ Spec (.of (ResidueField A)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (ResidueField A) K))
  let Gk := (baseChange q).obj G
  have e : Spec.map (CommRingCat.ofHom (algebraMap A K)) = φ ≫ q := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq A (ResidueField A) K,
      ResidueField.algebraMap_eq]
  have h1 : IsReduced ((baseChange (φ ≫ q)).obj G).X.left := by
    rw [← e]
    infer_instance
  let eI := (Grp.forget (Over (Spec (.of K))) ⋙ Over.forget (Spec (.of K))).mapIso
    (baseChangeComp (f := q) (g := φ) G)
  have : IsReduced ((Grp.forget (Over (Spec (.of K))) ⋙ Over.forget (Spec (.of K))).obj
      ((baseChange (φ ≫ q)).obj G)) := h1
  have : IsReduced ((baseChange φ).obj Gk).X.left := isReduced_of_isOpenImmersion eI.inv
  have : LocallyOfFiniteType Gk.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom q))
  have hk : Smooth Gk.X.hom := smooth_of_isReduced_baseChange Gk (K := K)
  let uk := (Over.pullback q).map (toUnit G.X)
  have hu : Smooth uk.left := by
    have hw : uk.left ≫ pullback.snd (𝟙_ (Over (Spec (.of A)))).hom q = Gk.X.hom := Over.w uk
    have : IsIso (pullback.snd (𝟙_ (Over (Spec (.of A)))).hom q) :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 _) q))
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @Smooth) _
      (pullback.snd (𝟙_ (Over (Spec (.of A)))).hom q), hw]
    exact hk
  have hfib := ExposeVIB.fiber_of_pullback_map_residue @Smooth (toUnit G.X) hu
  have h : (toUnit G.X).left = G.X.hom := (Category.comp_id _).symm.trans (Over.w (toUnit G.X))
  rw [h] at hfib
  have : LocallyOfFinitePresentation G.X.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact Smooth.of_smooth_fiberToSpecResidueField G.X.hom hfib

/-- **VI_A 1.3.1 (2), (ii) ⇒ (i)**, over any ring `A`: if `G` is smooth over `A`, then `G ⊗_A K` is
reduced for every field `K` over `A` (it is smooth over `K`; Stacks 033B). -/
theorem isReduced_baseChange_of_smooth {A : Type u} [CommRing A] (G : Grp (Over (Spec (.of A))))
    (K : Type u) [Field K] [Algebra A K] [Smooth G.X.hom] :
    IsReduced ((baseChange (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj G).X.left := by
  have hs : Smooth (pullback.snd G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap A K)))) :=
    MorphismProperty.pullback_snd (P := @Smooth) _ _ inferInstance
  exact @isReduced_of_smooth_of_isAffine _ _ _ hs _ _

/-- **VI_A 1.3.1 (2), (i) ⇔ (ii)**, over an artinian local ring: a flat group scheme locally of
finite type over `A` is smooth iff `G ⊗_A K` is reduced, `K` a perfect extension of the residue
field. -/
theorem smooth_iff_isReduced_baseChange_of_isArtinianRing (G : Grp (Over (Spec (.of A))))
    (K : Type u) [Field K] [Algebra A K] [Algebra (ResidueField A) K]
    [IsScalarTower A (ResidueField A) K] [PerfectField K] [LocallyOfFiniteType G.X.hom]
    [Flat G.X.hom] :
    Smooth G.X.hom ↔
      IsReduced ((baseChange (Spec.map (CommRingCat.ofHom (algebraMap A K)))).obj G).X.left :=
  ⟨fun _ ↦ isReduced_baseChange_of_smooth G K,
    fun _ ↦ smooth_of_isReduced_baseChange_of_isArtinianRing G (K := K)⟩

end SGA.SGA3.ExposeVIA
