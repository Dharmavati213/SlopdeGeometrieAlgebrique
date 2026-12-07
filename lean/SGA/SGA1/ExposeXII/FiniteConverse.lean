/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import SGA.SGA1.ExposeXII.ProperConverse
import SGA.SGA1.ExposeXII.MorphismComparisonGlobal
import SGA.SGA1.ExposeXII.GAGAClosedImmersion
import SGA.SGA1.ExposeXII.GAGAClosedImmersionStalk

/-!
# SGA 1, Exposé XII, 3.2 (iii) and (vi): closed immersions and finite morphisms

Let `f : X → Y` be a morphism of finite type between separated schemes locally of finite type over `ℂ`. Then `f`
is finite if and only if `f^an : X^an → Y^an` is finite, that is, proper with finite fibres
(`AnalyticGluing.isFinite_iff_isFiniteMap_analyticMap`).

The direct implication was known here (`isFiniteMap_analyticMap`). Conversely, `f` is proper by XII.3.2 (v). A
closed point `x` of `X` is isolated in its fibre, because the fibre has finitely many closed points. So the open
set where `f` is quasi-finite contains all closed points of `X`, hence is `X`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Topology Set

namespace SGA.SGA1.ExposeXII

/-- A Jacobson space with finitely many closed points is discrete. -/
lemma discreteTopology_of_finite_closedPoints {S : Type*} [TopologicalSpace S] [JacobsonSpace S]
    (h : (closedPoints S).Finite) : DiscreteTopology S := by
  have hcl : IsClosed (closedPoints S) := by
    rw [← biUnion_of_singleton (closedPoints S)]
    exact h.isClosed_biUnion fun x hx ↦ hx
  have huniv : closedPoints S = univ := by
    have h₁ := JacobsonSpace.closure_inter_closedPoints (X := S) (isClosed_univ)
    rw [univ_inter, hcl.closure_eq] at h₁
    exact h₁
  have : T1Space S := ⟨fun x ↦ by
    have : x ∈ closedPoints S := huniv ▸ mem_univ x
    exact this⟩
  have : Finite S := by
    rw [huniv] at h
    exact finite_univ_iff.mp h
  infer_instance

namespace AnalyticGluing

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))] (f : X ⟶ Y)
  [f.IsOver (Spec (.of ℂ))]

/-- If the fibres of `f^an` are finite, `f` is quasi-finite. -/
theorem locallyQuasiFinite_of_finite_fibres
    (hfin : ∀ y, ((analyticMap f).base ⁻¹' {y}).Finite) : LocallyQuasiFinite f := by
  have : LocallyOfFiniteType (f ≫ Y ↘ Spec (.of ℂ)) := by rw [comp_over]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (Y ↘ Spec (.of ℂ))
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  have hφ : ∀ z : analyticSpace X, (toScheme Y).base ((analyticMap f).base z) =
      f ((toScheme X).base z) := fun z ↦
    congrArg (fun k : analyticSpace X ⟶ Y.toLocallyRingedSpace ↦ k.base z) (analyticMap_toScheme f)
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  refine eq_top_iff.mpr fun q _ ↦ ?_
  by_contra hq
  -- a closed point outside the quasi-finite locus
  obtain ⟨p, hpc, hpq⟩ := nonempty_inter_closedPoints (Z := ((f.quasiFiniteLocus : Set X)ᶜ))
    ⟨q, hq⟩ f.quasiFiniteLocus.2.isClosed_compl.isLocallyClosed
  have hp : p ∉ f.quasiFiniteLocus := hpc
  have hpq' : p ∈ closedPoints X := hpq
  rw [← range_toScheme_base] at hpq'
  obtain ⟨z₀, rfl⟩ := hpq'
  refine hp ?_
  rw [Scheme.Hom.mem_quasiFiniteLocus, Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  -- its fibre is discrete
  set y := f ((toScheme X).base z₀) with hy
  have hycl : y ∈ closedPoints Y := by
    rw [← range_toScheme_base, hy, ← hφ]
    exact ⟨_, rfl⟩
  have hScl : IsClosed (f ⁻¹' {y}) := IsClosed.preimage f.continuous hycl
  have hj : IsClosedEmbedding (Subtype.val : (f ⁻¹' {y} : Set X) → X) := hScl.isClosedEmbedding_subtypeVal
  have hJ : JacobsonSpace (f ⁻¹' {y} : Set X) := JacobsonSpace.of_isClosedEmbedding hj
  have hfinS : (closedPoints (f ⁻¹' {y} : Set X)).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) (((hfin ((analyticMap f).base z₀)).image
      (toScheme X).base).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨s, hs, rfl⟩
    have hs' : (s : X) ∈ closedPoints X := by
      have h₁ := hj.isClosedMap _ (show IsClosed {s} from hs)
      rw [image_singleton] at h₁
      exact h₁
    rw [← range_toScheme_base] at hs'
    obtain ⟨z, hz⟩ := hs'
    refine ⟨z, injective_toScheme_base ?_, hz⟩
    rw [hφ, hφ, hz]
    exact s.2
  have hdisc := discreteTopology_of_finite_closedPoints hfinS
  have hdisc' : DiscreteTopology (f.fiber y) := (f.fiberHomeo y).isEmbedding.discreteTopology
  exact isOpen_discrete _

/-- **XII.3.2 (vi)**: for `X`, `Y` separated and locally of finite type over `ℂ` and `f : X → Y` of finite type,
`f` is finite if and only if `f^an` is finite, that is, proper with finite fibres. SGA does not ask `X` and `Y`
to be separated; here `X^an` is built for separated `X` only. -/
theorem isFinite_iff_isFiniteMap_analyticMap [QuasiCompact f] :
    IsFinite f ↔ AnalyticGeometry.IsFiniteMap (analyticMap f) := by
  refine ⟨fun _ ↦ isFiniteMap_analyticMap f, fun h ↦ ?_⟩
  exact (IsFinite.iff_isProper_and_locallyQuasiFinite f).mpr
    ⟨(isProper_iff_isProperMap_analyticMap f).mpr h.1, locallyQuasiFinite_of_finite_fibres f h.2⟩

/-- **XII.3.2 (iii)**, converse: for `f` of finite type, if `f^an` is a closed embedding of spaces and its maps
on local rings are surjective, then `f` is a closed immersion. SGA does not ask `X` and `Y` to be separated. -/
theorem isClosedImmersion_of_analyticMap [QuasiCompact f]
    (hf : IsClosedEmbedding (analyticMap f).base)
    (hs : ∀ z, Function.Surjective ((analyticMap f).stalkMap z).hom) : IsClosedImmersion f := by
  have hproper : IsProper f := (isProper_iff_isProperMap_analyticMap f).mpr hf.isProperMap
  have hunr : FormallyUnramified f :=
    (formallyUnramified_iff_forall_map_maximalIdeal_analyticMap f).mpr fun z ↦
      IsLocalRing.map_maximalIdeal_of_surjective _ (hs z)
  -- the diagonal is an isomorphism, because `f` is unramified and injective on points
  let P := pullback f f
  let : P.Over (Spec (.of ℂ)) := SchemePoints.pullbackOver f f
  have : LocallyOfFiniteType (P ↘ Spec (.of ℂ)) :=
    show LocallyOfFiniteType (pullback.fst f f ≫ X ↘ Spec (.of ℂ)) from inferInstance
  have hJ : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace (P ↘ Spec (.of ℂ))
  let Δ := pullback.diagonal f
  have hΔo : IsOpenImmersion Δ := inferInstance
  have hinj : Function.Injective (SchemePoints.map (K := ℂ) f) := by
    have hm : SchemePoints.map (K := ℂ) f =
        pointsHomeomorph Y ∘ (analyticMap f).base ∘ (pointsHomeomorph X).symm := by
      funext p
      simp only [Function.comp_apply]
      rw [pointsHomeomorph_analyticMap, Homeomorph.apply_symm_apply]
    rw [hm]
    exact (pointsHomeomorph Y).injective.comp (hf.injective.comp (pointsHomeomorph X).symm.injective)
  have hsurj : Function.Surjective Δ := by
    by_contra hns
    have hne : ((range Δ)ᶜ).Nonempty := by
      rw [Function.Surjective] at hns
      push Not at hns
      obtain ⟨q, hq⟩ := hns
      exact ⟨q, fun ⟨x, hx⟩ ↦ hq x hx⟩
    obtain ⟨r, hr, hrc⟩ := nonempty_inter_closedPoints (Z := (range Δ)ᶜ) hne
      (hΔo.base_open.isOpen_range.isClosed_compl).isLocallyClosed
    obtain ⟨ρ, hρ⟩ := SchemePoints.exists_pt_eq hrc
    let h := SchemePoints.pullbackHomeomorph (K := ℂ) f f
    have hΔo' : Δ.IsOver (Spec (.of ℂ)) := SchemePoints.isOver_diagonal f
    have hΔ : ∀ p : SchemePoints ℂ X, (h (SchemePoints.map Δ p)).1 = (p, p) := fun p ↦ by
      refine Prod.ext (SchemePoints.ext ?_) (SchemePoints.ext ?_)
      · change (p.1 ≫ pullback.diagonal f) ≫ pullback.fst _ _ = p.1
        rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · change (p.1 ≫ pullback.diagonal f) ≫ pullback.snd _ _ = p.1
        rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
    have heq : (h ρ).1.1 = (h ρ).1.2 := hinj (h ρ).2
    have h₁ : h (SchemePoints.map Δ (h ρ).1.1) = h ρ :=
      Subtype.ext ((hΔ _).trans (Prod.ext rfl heq))
    have h₂ : SchemePoints.map Δ (h ρ).1.1 = ρ := h.injective h₁
    refine hr ⟨((h ρ).1.1).pt, ?_⟩
    rw [← SchemePoints.pt_map, h₂]
    exact hρ
  have : IsIso Δ := by
    have : Epi Δ.base := (TopCat.epi_iff_surjective _).mpr hsurj
    exact IsOpenImmersion.isIso Δ
  have hmono : Mono f := (pullback.isIso_diagonal_iff f).mp this
  exact (IsClosedImmersion.iff_isProper_and_mono f).mpr ⟨hproper, hmono⟩

/-- **XII.3.2 (iii)**: for `X`, `Y` separated and locally of finite type over `ℂ` and `f : X → Y` of finite type,
`f` is a closed immersion if and only if `f^an` is one, that is, a closed embedding of spaces which is surjective
on local rings. SGA does not ask `X` and `Y` to be separated. -/
theorem isClosedImmersion_iff_analyticMap [QuasiCompact f] :
    IsClosedImmersion f ↔ IsClosedEmbedding (analyticMap f).base ∧
      ∀ z, Function.Surjective ((analyticMap f).stalkMap z).hom :=
  ⟨fun _ ↦ ⟨isClosedEmbedding_analyticMap_base f,
      surjective_stalkMap_analyticMap_of_isClosedImmersion f⟩,
    fun ⟨h₁, h₂⟩ ↦ isClosedImmersion_of_analyticMap f h₁ h₂⟩

end AnalyticGluing

end SGA.SGA1.ExposeXII
