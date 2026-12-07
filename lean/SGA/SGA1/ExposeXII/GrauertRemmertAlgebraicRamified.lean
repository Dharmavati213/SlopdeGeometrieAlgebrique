/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.NormalExtensionLarger

/-!
# SGA 1, XII.5.4 on the analytic space of a scheme: ramified coverings

Let `S` be a normal scheme, separated and locally of finite type over `ℂ`, and `V ⊆ U` open subschemes, with `V` dense. A normal finite
covering of `U^an` that is étale over `V^an` extends to a normal finite covering of `S^an`
(`nonempty_normalExtension_of_scheme_of_etale`). In `nonempty_normalExtension_of_scheme` the covering is étale over all of `U^an`.

* `isAnalyticSubset_of_isClosed`: a closed subset of a locally noetherian scheme is an analytic subset.
* `isAnalyticSubset_analyticCompl`: so the points of `S^an` that are not in an open subscheme are an analytic subset.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

/-- A closed subset of a locally noetherian scheme is, locally, the set of common zeros of finitely many sections. -/
lemma isAnalyticSubset_of_isClosed (S : Scheme.{0}) [IsLocallyNoetherian S] {Z : Set S} (hZ : IsClosed Z) :
    IsAnalyticSubset (X := S.toLocallyRingedSpace) Z := by
  intro x
  obtain ⟨W, hW, hxW, -⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (X := S) (x := x) (U := ⊤) trivial
  have hN : IsNoetherianRing Γ(S, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let I : Ideal Γ(S, W) := PrimeSpectrum.vanishingIdeal (hW.fromSpec ⁻¹' Z)
  obtain ⟨k, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  refine ⟨W, hxW, k, a, fun y hy ↦ ?_⟩
  obtain ⟨p, rfl⟩ : y ∈ Set.range hW.fromSpec := by rwa [hW.range_fromSpec]
  have h1 : hW.fromSpec p ∈ Z ↔ I ≤ p.asIdeal := by
    have hcl : IsClosed (hW.fromSpec ⁻¹' Z) := hZ.preimage hW.fromSpec.continuous
    have h2 : PrimeSpectrum.zeroLocus (I : Set Γ(S, W)) = hW.fromSpec ⁻¹' Z := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      exact hcl.closure_eq
    rw [← SetLike.coe_subset_coe]
    change p ∈ hW.fromSpec ⁻¹' Z ↔ p ∈ PrimeSpectrum.zeroLocus (I : Set Γ(S, W))
    rw [h2]
    exact Iff.rfl
  have h3 (f : Γ(S, W)) : IsUnit (S.presheaf.germ W (hW.fromSpec p) hy f) ↔ f ∉ p.asIdeal := by
    rw [← S.mem_basicOpen f (hW.fromSpec p) hy]
    have h4 : hW.fromSpec ⁻¹ᵁ S.basicOpen f = PrimeSpectrum.basicOpen f := hW.fromSpec_preimage_basicOpen f
    change p ∈ hW.fromSpec ⁻¹ᵁ S.basicOpen f ↔ _
    rw [h4]
    exact PrimeSpectrum.mem_basicOpen f p
  rw [h1]
  constructor
  · intro h i hu
    refine (h3 (a i)).mp hu (h ?_)
    change a i ∈ I
    rw [← ha]
    exact Submodule.subset_span ⟨i, rfl⟩
  · intro h
    rw [← ha, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_contra hcon
    exact h i ((h3 (a i)).mpr hcon)

section Analytic

open AnalyticGluing

variable (S : Scheme.{0}) [S.Over (Spec (.of ℂ))] [LocallyOfFiniteType (S ↘ Spec (.of ℂ))]
  [IsSeparated (S ↘ Spec (.of ℂ))]

/-- The points of `S^an` that are not in an open subscheme are an analytic subset. -/
lemma isAnalyticSubset_analyticCompl (U : S.Opens) : IsAnalyticSubset (analyticCompl S U) := by
  have hN : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of ℂ))
  exact isAnalyticSubset_preimage (toScheme S) (isAnalyticSubset_of_isClosed S U.isOpen.isClosed_compl)

/-- If the open subscheme is dense, the points that are not in it have no interior points. -/
lemma interior_analyticCompl (V : S.Opens) (hV : Dense (V : Set S)) : interior (analyticCompl S V) = ∅ := by
  have hN : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of ℂ))
  let _ : V.toScheme.Over (Spec (.of ℂ)) := ⟨V.ι ≫ S ↘ Spec (.of ℂ)⟩
  have hVt : LocallyOfFiniteType (V.toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ S ↘ Spec (.of ℂ)))
  have hVs : IsSeparated (V.toScheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsSeparated (V.ι ≫ S ↘ Spec (.of ℂ)))
  have hVo : V.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hq : QuasiCompact V.ι := inferInstance
  have h1 : DenseRange V.ι := by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact hV
  have h2 : DenseRange (analyticMap V.ι).base := (denseRange_analyticMap_iff (f := V.ι)).mpr h1
  rw [interior_eq_empty_iff_dense_compl]
  refine Dense.mono ?_ h2
  rw [range_analyticMap_of_isOpenImmersion, Scheme.Opens.range_ι]
  intro x hx hx'
  exact hx' hx

/-- **XII.5.4 for the analytic space of a scheme.** Let `S` be a normal scheme, separated and locally of finite type over `ℂ`, and `V ≤ U`
open subschemes, with `V` dense in `S`. Let `U'` be a normal finite covering of the part of `S^an` over `U` that is étale over `V`. Then
`U'` extends to a normal finite covering of `S^an`.

Differences from SGA: the space is `S^an`, and the subsets `Y` and `S` of SGA are the sets of points that are not in an open
subscheme. -/
theorem nonempty_normalExtension_of_scheme_of_etale [IsNormal S] (U V : S.Opens) (hVU : V ≤ U) (hV : Dense (V : Set S))
    {U' : LocallyRingedSpace.{0}} [T2Space U'.toPresheafedSpace]
    (r : U' ⟶ (analyticSpace S).restrict (partOver (𝟙 (analyticSpace S)) (isClosed_analyticCompl S U)).isOpenEmbedding)
    (hU' : IsAnalyticSpaceOver ℂ U' ((r ≫ partOverι (𝟙 (analyticSpace S)) (isClosed_analyticCompl S U)) ≫ structureMorphism S))
    (hn : IsNormalSpace U') (hr : IsFiniteCovering r)
    (het : ∀ z : U', (r ≫ partOverι (𝟙 (analyticSpace S)) (isClosed_analyticCompl S U)).base z ∉ analyticCompl S V →
      ∃ (W : Opens U') (_ : z ∈ W), LocallyRingedSpace.IsOpenImmersion (U'.ofRestrict W.isOpenEmbedding ≫ r)) :
    Nonempty (NormalExtension (structureMorphism S)
      (r ≫ partOverι (𝟙 (analyticSpace S)) (isClosed_analyticCompl S U)) (isClosed_analyticCompl S U)) := by
  have hle : analyticCompl S U ⊆ analyticCompl S V := fun x hx hx' ↦ hx (hVU hx')
  obtain ⟨r₁, hr₁, hfin, hl⟩ := exists_restrict_etale (isClosed_analyticCompl S U) (isClosed_analyticCompl S V) r hr.isFiniteMap
    hle het
  have hT2' := t2Space_restrict (partOver (r ≫ partOverι (𝟙 (analyticSpace S)) (isClosed_analyticCompl S U))
    (isClosed_analyticCompl S V))
  have hE := nonempty_normalExtension_of_scheme S V r₁ hfin hl
  rw [hr₁] at hE
  exact nonempty_normalExtension_of_larger isAnalyticSpaceOver_analyticSpace (isAnalyticSubset_analyticCompl S U)
    (isAnalyticSubset_analyticCompl S V) (interior_analyticCompl S V hV) r hU' hn hr hE

end Analytic

end SGA.SGA1.ExposeXII
