/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProjectiveSpace
import SGA.SGA1.ExposeXII.GAGAClosedImmersionStalk
import SGA.SGA1.ExposeXII.AnalyticGluingPoints
import SGA.Foundations.Analytic.ModulesBaseChangeStalk
import SGA.Foundations.Analytic.ModulesBaseChangeCohomology
import SGA.Foundations.Cohomology.Devissage
import SGA.Foundations.Cohomology.HProjective

/-!
# SGA 1, Exposé XII, 4.3 for projective schemes, from the case of `ℙⁿ`

Serre's reduction (GAGA, no. 13, and SGA 1 XII.4.2–4.3 for projective morphisms) of the comparison
theorem `Hᵖ(X, F) ≅ Hᵖ(X^an, F^an)` from a closed subscheme `X` of `ℙⁿ` to `ℙⁿ` itself.

For a closed immersion `i : X ⟶ P` of separated `ℂ`-schemes locally of finite type:

* `i^an = analyticMap i` is a closed embedding of the underlying spaces
  (`isClosedEmbedding_analyticMap_base`; through `X^an ≃ X(ℂ)`, SGA 1 XII.3.2 (iii)), and the square
  formed by `i`, `i^an` and the canonical morphisms `φ : X^an → X`, `φ : P^an → P` is cartesian on
  points (`mem_range_analyticMap_base`);
* the base change morphism `(i_* F)^an ⟶ i^an_* F^an` is an isomorphism for every `𝒪_X`-module
  `F` (`isIso_baseChangeMap_analyticMap`; Serre, GAGA, §3, prop. 10 for coherent `F`), from
  `LocallyRingedSpace.Modules.isIso_baseChangeMap_of_isClosedEmbedding` (stalks), the
  surjectivity of the stalk maps of `i^an` (`surjective_stalkMap_analyticMap_of_isClosedImmersion`)
  and the comparison properties of `φ` (XII.2.1, `isComparison_toScheme`);
* hence `Hᵖ(X, F) → Hᵖ(X^an, F^an)` is bijective as soon as `Hᵖ(P, i_* F) → Hᵖ(P^an, (i_* F)^an)`
  is (`bijective_pullbackCohomologyMap_of_isClosedImmersion`), by
  `LocallyRingedSpace.Modules.bijective_pullbackCohomologyMap_of_square` (cohomology along closed
  embeddings on both sides).

Finally `projectiveCohomologyComparison_of_projectiveSpace` deduces
`ProjectiveCohomologyComparisonStatement` (XII.4.3 for H-projective `X`) from the case of coherent
sheaves on `ℙⁿ_ℂ = Proj ℂ[x₀, …, xₙ]`, transporting along `ℙ(σ; Spec ℂ) ≅ Proj ℂ[xᵢ : i ∈ σ]`
(`IndexedProjectiveSpace.isoProj`) and a renumbering `σ ≃ Fin (n + 1)`
(`IndexedProjectiveSpace.projRenameIso`, compatible with the structure morphisms by
`projRenameIso_hom_projToSpec`); for `σ = ∅` the scheme `X` is empty and both sides vanish.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology AlgebraicGeometry

namespace SGA.SGA1.ExposeXII

open AnalyticGluing LocallyRingedSpace.Modules LocallyRingedSpaceComparison

section ClosedImmersion

variable {X P : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [P.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (P ↘ Spec (.of ℂ))] [IsSeparated (P ↘ Spec (.of ℂ))]
  (i : X ⟶ P) [i.IsOver (Spec (.of ℂ))] [IsClosedImmersion i]

/-- XII.3.2 (iii): the analytification of a closed immersion is a closed embedding of the
underlying spaces (through `X^an ≃ X(ℂ)`, `pointsHomeomorph`). -/
theorem isClosedEmbedding_analyticMap_base : IsClosedEmbedding (analyticMap i).base := by
  have h : ⇑(analyticMap i).base =
      (pointsHomeomorph P).symm ∘ SchemePoints.map i ∘ pointsHomeomorph X := by
    funext x
    simp only [Function.comp_apply, ← pointsHomeomorph_analyticMap, Homeomorph.symm_apply_apply]
  rw [h]
  exact (pointsHomeomorph P).symm.isClosedEmbedding.comp
    ((SchemePoints.isClosedEmbedding_map i).comp (pointsHomeomorph X).isClosedEmbedding)

/-- The square formed by `i`, `i^an` and the canonical morphisms `φ` is cartesian on points: a
point of `P^an` lying over `i(X)` comes from `X^an`. -/
theorem mem_range_analyticMap_base (x' : analyticSpace P)
    (hx' : (toScheme P).base x' ∈ Set.range i.base) :
    x' ∈ Set.range (analyticMap i).base := by
  obtain ⟨q, hq⟩ := hx'
  have hcl : (toScheme P).base x' ∈ closedPoints P := by
    rw [← range_toScheme_base]
    exact ⟨x', rfl⟩
  have hq' : q ∈ closedPoints X := by
    rw [mem_closedPoints_iff] at hcl ⊢
    have : {q} = i.base ⁻¹' {(toScheme P).base x'} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage, ← hq]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ i.isClosedEmbedding.injective h⟩
    rw [this]
    exact hcl.preimage i.base.hom.continuous
  rw [← range_toScheme_base] at hq'
  obtain ⟨y, rfl⟩ := hq'
  refine ⟨y, injective_toScheme_base ?_⟩
  rw [← comp_base_apply', analyticMap_toScheme, comp_base_apply']
  exact hq


/-- Serre, GAGA, §3, prop. 10 (`(i_* F)^an ≅ i^an_* F^an`): for a closed immersion `i` of separated
`ℂ`-schemes locally of finite type, the base change morphism `φ^* (i_* F) ⟶ i^an_* (φ^* F)` of the
square `i^an ≫ φ = φ ≫ i` is an isomorphism for every `𝒪_X`-module `F` (no coherence is
needed). -/
theorem isIso_baseChangeMap_analyticMap (F : X.Modules) :
    IsIso (baseChangeMap (analyticMap_toScheme i) F) :=
  isIso_baseChangeMap_of_isClosedEmbedding (analyticMap_toScheme i) i.isClosedEmbedding
    (isClosedEmbedding_analyticMap_base i) (mem_range_analyticMap_base i)
    (fun x ↦ i.stalkMap_surjective x)
    (surjective_stalkMap_analyticMap_of_isClosedImmersion i)
    (fun x ↦ ((isComparison_toScheme (X := X)).isComparisonHom x).flat)
    (fun x ↦ ((isComparison_toScheme (X := P)).isComparisonHom x).map_maximalIdeal)
    (fun x ↦ (isComparison_toScheme (X := P)).isNoetherianRing_stalk x) F

/-- **XII.4.3 along a closed immersion** (Serre, GAGA, no. 13): for a closed immersion
`i : X ⟶ P` of separated `ℂ`-schemes locally of finite type and an `𝒪_X`-module `F`, if
`Hᵖ(P, i_* F) → Hᵖ(P^an, (i_* F)^an)` is bijective, then so is `Hᵖ(X, F) → Hᵖ(X^an, F^an)`. -/
theorem bijective_pullbackCohomologyMap_of_isClosedImmersion (F : X.Modules) (p : ℕ)
    (h : Function.Bijective (pullbackCohomologyMap (X := analyticSpace P)
      (Y := P.toLocallyRingedSpace) (toScheme P) ((Scheme.Modules.pushforward i).obj F) p)) :
    Function.Bijective (pullbackCohomologyMap (X := analyticSpace X)
      (Y := X.toLocallyRingedSpace) (toScheme X) F p) := by
  have := isIso_baseChangeMap_analyticMap i F
  exact bijective_pullbackCohomologyMap_of_square (analyticMap_toScheme i) i.isClosedEmbedding
    (isClosedEmbedding_analyticMap_base i) F p h

end ClosedImmersion

section Projective

open IndexedProjectiveSpace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- Renumbering the homogeneous coordinates commutes with the structure morphisms
`Proj R[σ] ⟶ Spec R`. -/
lemma projRenameIso_hom_projToSpec {σ σ' R : Type} [CommRing R] (e : σ ≃ σ') :
    (projRenameIso (R := R) e).hom ≫ projToSpec σ' R = projToSpec σ R := by
  apply (Proj.mapAffineOpenCover (gradingRename (R := R) e.symm)
    (irrelevant_le_map_rename e.symm)).openCover.hom_ext
  intro s
  simp only [projRenameIso, projToSpec, Proj.mapAffineOpenCover_f,
    AlgebraicGeometry.Scheme.AffineOpenCover.openCover_f]
  rw [Proj.awayι_comp_map_assoc, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  · congr 1
    ext r
    simp [HomogeneousLocalization.Away.map, HomogeneousLocalization.fromZeroRingHom,
      HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
  · exact s.2.2

/-- XII.4.3 for an empty `X`: both sides vanish. -/
lemma bijective_pullbackCohomologyMap_of_isEmpty (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))] [IsEmpty X]
    (F : X.Modules) (p : ℕ) :
    Function.Bijective (pullbackCohomologyMap (X := analyticSpace X)
      (Y := X.toLocallyRingedSpace) (toScheme X) F p) := by
  have : IsEmpty (analyticSpace X) := ⟨fun x ↦ isEmptyElim ((toScheme X).base x)⟩
  have : IsEmpty X.toTopCat := inferInstanceAs (IsEmpty X)
  have h₁ : Subsingleton (LocallyRingedSpace.Modules.H (X := X.toLocallyRingedSpace) F p) :=
    TopCat.Sheaf.subsingleton_H_of_isEmpty (Z := X.toLocallyRingedSpace.toTopCat) _ p
  have h₂ : Subsingleton (LocallyRingedSpace.Modules.H (X := analyticSpace X)
      ((LocallyRingedSpace.Modules.pullback (toScheme X)).obj F) p) :=
    TopCat.Sheaf.subsingleton_H_of_isEmpty (Z := (analyticSpace X).toTopCat) _ p
  exact ⟨fun a b _ ↦ h₁.elim a b, fun y ↦ ⟨0, h₂.elim _ _⟩⟩

/-- **XII.4.3 for projective `X`, from the case of `ℙⁿ`** (Serre, GAGA, no. 13): if
`Hᵖ(ℙⁿ, F) → Hᵖ((ℙⁿ)^an, F^an)` is bijective for every `n`, every coherent `F` on
`ℙⁿ_ℂ = Proj ℂ[x₀, …, xₙ]` and every `p`, then `ProjectiveCohomologyComparisonStatement` holds.
An H-projective `X` is a closed subscheme of some `ℙ(σ; Spec ℂ) ≅ Proj ℂ[xᵢ : i ∈ σ]`
(`IndexedProjectiveSpace.isoProj`); renumber `σ ≃ Fin (n + 1)`
(`IndexedProjectiveSpace.projRenameIso`), push `F` forward (coherent, EGA I 9.2.2) and apply
`bijective_pullbackCohomologyMap_of_isClosedImmersion`; for `σ = ∅`, `X` is empty. -/
theorem projectiveCohomologyComparison_of_projectiveSpace
    (h : ∀ (n : ℕ) (F : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).Modules),
      F.IsCoherent → ∀ p, Function.Bijective (pullbackCohomologyMap
        (X := AnalyticGluing.analyticSpace
          (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)))
        (Y := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).toLocallyRingedSpace)
        (AnalyticGluing.toScheme _) F p)) :
    ProjectiveCohomologyComparisonStatement := by
  intro X _ hX F _ p
  obtain ⟨σ, hσ, j, hj, hjo⟩ := hX.exists_isClosedImmersion
  rcases isEmpty_or_nonempty σ with hσe | hσn
  · have : IsEmpty (Proj (grading σ ℂ)) := isEmpty_proj_of_isEmpty
    have : IsEmpty X := ⟨fun x ↦ isEmptyElim ((isoProj σ ℂ).inv.base (j.base x))⟩
    exact bijective_pullbackCohomologyMap_of_isEmpty X F p
  · obtain ⟨n, hn⟩ : ∃ n, Nat.card σ = n + 1 :=
      ⟨Nat.card σ - 1, by have := Nat.card_pos (α := σ); omega⟩
    let e : Fin (n + 1) ≃ σ := ((Finite.equivFin σ).trans (finCongr hn)).symm
    let k : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
      j ≫ (isoProj σ ℂ).inv ≫ (projRenameIso e).inv
    have : IsClosedImmersion k := by
      have h₁ : IsClosedImmersion ((isoProj σ ℂ).inv ≫ (projRenameIso (R := ℂ) e).inv) :=
        IsClosedImmersion.comp _ _
      exact @IsClosedImmersion.comp _ _ _ j _ hj h₁
    have : k.IsOver (Spec (.of ℂ)) := by
      constructor
      change k ≫ projToSpec (Fin (n + 1)) ℂ = X ↘ Spec (.of ℂ)
      have e1 : (projRenameIso (R := ℂ) e).inv ≫ projToSpec (Fin (n + 1)) ℂ =
          projToSpec σ ℂ := by
        rw [Iso.inv_comp_eq, projRenameIso_hom_projToSpec]
      have e2 : (isoProj σ ℂ).inv ≫ projToSpec σ ℂ = ℙ(σ; Spec (.of ℂ)) ↘ Spec (.of ℂ) := by
        rw [Iso.inv_comp_eq, isoProj_hom_over]
      change (j ≫ (isoProj σ ℂ).inv ≫ (projRenameIso e).inv) ≫ projToSpec (Fin (n + 1)) ℂ = _
      rw [Category.assoc, Category.assoc, e1, e2, hjo]
    exact bijective_pullbackCohomologyMap_of_isClosedImmersion k F p
      (h n _ (CohomologyAux.isCoherent_pushforward_of_isClosedImmersion k F) p)

end Projective

end SGA.SGA1.ExposeXII
