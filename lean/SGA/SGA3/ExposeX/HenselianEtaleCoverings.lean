/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.EtaleCoveringsClosedFibreProper
import SGA.Foundations.Etale.FiniteEtaleSpecialization
import SGA.SGA3.ExposeX.StrictlyHenselian
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamental.BaseChangeEquivalence

/-!
# SGA 3, Exposé X, 4.0: étale coverings over a henselian local ring

* `isEquivalence_finiteEtaleBaseChange_residue`: over a henselian local ring `A` with residue field
  `k`, `X ↦ X ×_A k` is an equivalence between the étale coverings of `Spec A` and of `Spec k` (SGA
  1 IX 1.10 for `X = Spec A`, from Stacks 0A48).
* `isEquivalence_finiteEtaleBaseChange_of_bijective_residueField_map`: a local homomorphism of
  henselian local rings bijective on residue fields, such as `A ⟶ Â` for `A` noetherian (`Â` is
  complete, hence henselian), induces an equivalence of the categories of étale coverings: SGA's
  triangle, by two out of three.

* `etaleFundamentalGroupEquivResidue`, `etaleFundamentalGroupEquivOfBijective`: hence
  `π₁(Spec k, ξ) = π₁(Spec A, ξ)` and `π₁(Spec Â, ξ) = π₁(Spec A, ξ)`, as topological groups (Stacks
  0BQA).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA3.ExposeX

/-- **X 4.0**: over a henselian local ring `A` with residue field `k`, base change to `Spec k` is an
equivalence between the étale coverings of `Spec A` and those of `Spec k`. -/
theorem isEquivalence_finiteEtaleBaseChange_residue (A : Type u) [CommRing A]
    [HenselianLocalRing A] :
    (finiteEtaleBaseChange (Spec.map (CommRingCat.ofHom (residue A)))).IsEquivalence := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have h := SGA.SGA1.ExposeIX.isEquivalence_pullback_closedFibre_of_henselianLocalRing A
    (Spec (.of A)) (𝟙 _)
  have hq : q = inv (pullback.snd (𝟙 _) q) ≫ pullback.fst (𝟙 _) q := by
    rw [IsIso.eq_inv_comp]
    exact pullback.condition.symm.trans (Category.comp_id _)
  change (finiteEtaleBaseChange q).IsEquivalence
  rw [hq]
  exact isEquivalence_finiteEtaleBaseChange_isIso_comp _ _ h

/-- **X 4.0**, the second half: a local homomorphism `φ : A ⟶ A'` of henselian local rings which
is bijective on residue fields (for example `A ⟶ Â`, the completion of a noetherian local ring,
complete hence henselian) induces an equivalence between the étale coverings of `Spec A` and of
`Spec A'`. -/
theorem isEquivalence_finiteEtaleBaseChange_of_bijective_residueField_map {A A' : Type u}
    [CommRing A] [CommRing A'] [HenselianLocalRing A] [HenselianLocalRing A'] (φ : A →+* A')
    [IsLocalHom φ] (hφ : Function.Bijective (ResidueField.map φ)) :
    (finiteEtaleBaseChange (Spec.map (CommRingCat.ofHom φ))).IsEquivalence := by
  let c := Spec.map (CommRingCat.ofHom (residue A'))
  refine isEquivalence_finiteEtaleBaseChange_of_comp c _
    (isEquivalence_finiteEtaleBaseChange_residue A') ?_
  have e : c ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (ResidueField.map φ)) ≫
        Spec.map (CommRingCat.ofHom (residue A)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ResidueField.map_comp_residue]
  rw [e]
  have : IsIso (CommRingCat.ofHom (ResidueField.map φ)) :=
    (RingEquiv.ofBijective _ hφ).toCommRingCatIso.isIso_hom
  exact isEquivalence_finiteEtaleBaseChange_isIso_comp _ _
    (isEquivalence_finiteEtaleBaseChange_residue A)

attribute [local instance] connectedSpace_spec_of_isLocalRing

/-- **X 4.0**: over a henselian local ring `A` with residue field `k`,
`π₁(Spec k, ξ) = π₁(Spec A, ξ)` for every geometric point `ξ` of `Spec k`, as topological
groups. -/
noncomputable def etaleFundamentalGroupEquivResidue (A : Type u) [CommRing A]
    [HenselianLocalRing A] (ξ : GeometricPoint (Spec (.of (ResidueField A)))) :
    EtaleFundamentalGroup (Spec (.of (ResidueField A))) ξ ≃ₜ*
      EtaleFundamentalGroup (Spec (.of A)) (ξ.map (Spec.map (CommRingCat.ofHom (residue A)))) :=
  have := isEquivalence_finiteEtaleBaseChange_residue A
  etaleFundamentalGroupContinuousMulEquivOfIsEquivalence _ ξ

/-- **X 4.0**: a local homomorphism `A ⟶ A'` of henselian local rings bijective on residue fields
(such as `A ⟶ Â`) induces `π₁(Spec A', ξ) = π₁(Spec A, ξ)`, as topological groups. -/
noncomputable def etaleFundamentalGroupEquivOfBijective {A A' : Type u} [CommRing A]
    [CommRing A'] [HenselianLocalRing A] [HenselianLocalRing A'] (φ : A →+* A') [IsLocalHom φ]
    (hφ : Function.Bijective (ResidueField.map φ)) (ξ : GeometricPoint (Spec (.of A'))) :
    EtaleFundamentalGroup (Spec (.of A')) ξ ≃ₜ*
      EtaleFundamentalGroup (Spec (.of A)) (ξ.map (Spec.map (CommRingCat.ofHom φ))) :=
  have := isEquivalence_finiteEtaleBaseChange_of_bijective_residueField_map φ hφ
  etaleFundamentalGroupContinuousMulEquivOfIsEquivalence _ ξ

end SGA.SGA3.ExposeX
