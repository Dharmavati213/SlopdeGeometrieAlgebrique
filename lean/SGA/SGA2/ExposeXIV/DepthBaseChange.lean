/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthComplexesPointwise
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteDescent.PullbackConservative

/-!
# SGA 2, XIV.1: étale depth and change of base

Let `f : W ⟶ X` be a morphism, `U` an open subset of `X`, and `K` a complex of abelian étale sheaves on `X`.

* `CommutesWithOpenDirectImage U K f`: direct images from `U` commute with the change of base `f`, at the complex `ι^* K`.
* `exists_iso_openUnit_of_isIso`: then the inverse image on `W` of `K → Rι_* ι^* K` is `f^* K → Rι'_* ι'^* f^* K`, where
  `ι'` is the inclusion of `f⁻¹(U)`.
* `CommutesWithOpenDirectImage.hasEtaleDepthComplex`: so the depth of `f^* K` is at least the depth of `K`.
* `CommutesWithOpenDirectImage.hasEtaleDepthComplex_iff`: the two depths are equal if `f` is surjective.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-- An open immersion is quasi-separated. (With more files imported, the search for this instance takes too long.) -/
theorem quasiSeparated_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] : QuasiSeparated f :=
  inferInstance

/-- Let `W' = X' ×_X W`. If the base change map `o^* Rb_* → Rb'_* o'^*` is an isomorphism at `b^* K`, then the inverse
image on `W` of `K → Rb_* b^* K` is, up to an isomorphism, the morphism `K' → Rb'_* b'^* K'` for `K' = o^* K`. -/
theorem exists_iso_unit_of_isIso {X W X' W' : Scheme.{u}} (K : EtaleDerived X) (b : X' ⟶ X) (o : W ⟶ X) (o' : W' ⟶ X')
    (b' : W' ⟶ W) (w : o' ≫ b = b' ≫ o)
    (hβ : IsIso ((etaleAbelianDerivedBaseChange.{u, 0} b o o' b' w).app
      ((etaleAbelianDerivedInverseImage.{u, 0} b).obj K))) :
    ∃ e : (etaleAbelianDerivedInverseImage.{u, 0} o).obj ((etaleAbelianDerivedDirectImage.{u, 0} b).obj
        ((etaleAbelianDerivedInverseImage.{u, 0} b).obj K)) ≅
      (etaleAbelianDerivedDirectImage.{u, 0} b').obj ((etaleAbelianDerivedInverseImage.{u, 0} b').obj
        ((etaleAbelianDerivedInverseImage.{u, 0} o).obj K)),
      (etaleAbelianDerivedInverseImage.{u, 0} o).map
          ((etaleAbelianDerivedAdjunction.{u, 0} b).unit.app K) ≫ e.hom =
        (etaleAbelianDerivedAdjunction.{u, 0} b').unit.app
          ((etaleAbelianDerivedInverseImage.{u, 0} o).obj K) := by
  let α := etaleAbelianDerivedSquare.{u, 0} b o o' b' (o' ≫ b) rfl w
  have hα : IsIso α.natTrans := by
    dsimp only [α, etaleAbelianDerivedSquare]
    infer_instance
  rw [etaleAbelianDerivedBaseChange_eq_mateEquiv.{u, 0} b o o' b' (o' ≫ b) rfl w] at hβ
  have h := unit_mateEquiv (etaleAbelianDerivedAdjunction.{u, 0} b)
    (etaleAbelianDerivedAdjunction.{u, 0} b') α K
  have h₁ : IsIso ((mateEquiv (etaleAbelianDerivedAdjunction.{u, 0} b)
      (etaleAbelianDerivedAdjunction.{u, 0} b') α).natTrans.app
        ((etaleAbelianDerivedInverseImage.{u, 0} b).obj K)) := hβ
  have h₂ : IsIso (α.natTrans.app K) := inferInstance
  dsimp only [Functor.id_obj, Functor.comp_obj] at h
  refine ⟨asIso ((mateEquiv (etaleAbelianDerivedAdjunction.{u, 0} b)
      (etaleAbelianDerivedAdjunction.{u, 0} b') α).natTrans.app
        ((etaleAbelianDerivedInverseImage.{u, 0} b).obj K)) ≪≫
    (asIso ((etaleAbelianDerivedDirectImage.{u, 0} b').map (α.natTrans.app K))).symm, ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, ← Category.assoc]
  rw [IsIso.comp_inv_eq]
  exact h

variable {X W : Scheme.{u}} (U : X.Opens) (K : EtaleDerived X) (f : W ⟶ X)

/-- Direct images from the open subset `U` commute with the change of base `f`, at the complex `ι^* K`. -/
def CommutesWithOpenDirectImage : Prop :=
  IsIso ((etaleAbelianDerivedBaseChange.{u, 0} U.ι f (f ∣_ U) (f ⁻¹ᵁ U).ι
    (isPullback_morphismRestrict f U).w).app ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj K))

variable {U K f}

/-- If direct images from `U` commute with the change of base `f`, the inverse image of `K → Rι_* ι^* K` is, up to an
isomorphism, the morphism `K' → Rι'_* ι'^* K'` for `K' = f^* K`. -/
theorem exists_iso_openUnit_of_isIso (h : CommutesWithOpenDirectImage U K f) :
    ∃ e : (etaleAbelianDerivedInverseImage.{u, 0} f).obj ((openDerived U).obj K) ≅
      (openDerived (f ⁻¹ᵁ U)).obj ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K),
      (etaleAbelianDerivedInverseImage.{u, 0} f).map (openUnit U K) ≫ e.hom =
        openUnit (f ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) :=
  exists_iso_unit_of_isIso K U.ι f (f ∣_ U) (f ⁻¹ᵁ U).ι (isPullback_morphismRestrict f U).w h

/-- If direct images from `U` commute with the change of base `f`, the depth of `f^* K` is at least that of `K`. -/
theorem CommutesWithOpenDirectImage.hasEtaleDepthComplex (h : CommutesWithOpenDirectImage U K f) {n : ℤ}
    (hK : HasEtaleDepthComplex U K n) :
    HasEtaleDepthComplex (f ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) n := by
  obtain ⟨e, he⟩ := exists_iso_openUnit_of_isIso h
  exact IsCoconnected.of_iso (Iso.refl _) e (by rw [he, Iso.refl_hom, Category.id_comp])
    (isCoconnected_derivedInverseImage f hK)

/-- The inverse image by a surjective morphism detects the degrees of a complex. -/
theorem isGE_of_isGE_inverseImage [Surjective f] {C : EtaleDerived X} {m : ℤ}
    (h : ((etaleAbelianDerivedInverseImage.{u, 0} f).obj C).IsGE m) : C.IsGE m := by
  rw [DerivedCategory.isGE_iff] at h ⊢
  intro i hi
  have h₁ : IsZero ((etaleAbelianInverseImage.{u, 0} f).obj ((DerivedCategory.homologyFunctor _ i).obj C)) :=
    (h i hi).of_iso ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} f) i).symm.app C)
  exact isZero_of_isZero_smallEtalePullbackAb f
    (h₁.of_iso ((Scheme.etalePullbackAbIsoSmallEtalePullbackAb f).symm.app _))

/-- If direct images from `U` commute with the surjective change of base `f`, the depth does not change. -/
theorem CommutesWithOpenDirectImage.hasEtaleDepthComplex_iff [Surjective f] (h : CommutesWithOpenDirectImage U K f)
    {n : ℤ} : HasEtaleDepthComplex (f ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) n ↔
      HasEtaleDepthComplex U K n := by
  refine ⟨fun hf ↦ ?_, h.hasEtaleDepthComplex⟩
  obtain ⟨e, he⟩ := exists_iso_openUnit_of_isIso h
  obtain ⟨C, g, k, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  refine isCoconnected_of_distTriang hT (isGE_of_isGE_inverseImage (f := f) ?_)
  have h₁ : IsCoconnected DerivedCategory.TStructure.t
      ((etaleAbelianDerivedInverseImage.{u, 0} f).map (openUnit U K)) (n - 1) :=
    IsCoconnected.of_iso (Iso.refl _) e.symm (by
      rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]) hf
  exact h₁ _ _ ((etaleAbelianDerivedInverseImage.{u, 0} f).map_distinguished _ hT)

end SGA.SGA2.ExposeXIV
