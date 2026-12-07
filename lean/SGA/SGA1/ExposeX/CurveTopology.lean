/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SurfaceBranchedPresentation
import SGA.SGA1.ExposeIII.CurveLiftCurve
import SGA.SGA1.ExposeX.CurveBranchedCovering
import SGA.SGA1.ExposeX.CurveProjectiveLineOpens
import SGA.SGA1.ExposeX.NormalCompleteLocalBase
import SGA.SGA1.ExposeXI.RationalVarieties
import SGA.SGA1.ExposeXII.Connected
import SGA.SGA1.ExposeXII.LocalTopologyLPC
import SGA.SGA1.ExposeXII.Proper
import SGA.SGA1.ExposeXIII.SemistableReductionSmooth

/-!
# The topology of a smooth proper complex curve

Let `X` be a smooth proper connected curve over `ℂ`. There is a number `g` such that `π₁(X(ℂ))` is
the surface group with `2g` generators `sᵢ, tᵢ` and the relation `∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1`
(`exists_presentation_fundamentalGroup_curve`). This is the topological fact that SGA 1 uses before
X.2.6. Here `g` is not yet compared with the genus `dim H¹(X, 𝒪_X)`.

Proof: a finite morphism `X → ℙ¹` makes `X(ℂ)` a branched covering of the Riemann sphere
(`exists_branchedCoveringOfSphere_curve`), and the fundamental group of such a covering is known
(`Complex.BranchedCoveringOfSphere.exists_presentation`).

* `hasConnectedPuncturedNhds_of_smooth`: points of a smooth curve have connected punctured
  neighbourhoods.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Set
open AlgebraicGeometry.IndexedProjectiveSpace AlgebraicGeometry.AmpleLift MvPolynomial
  HomogeneousLocalization OnePoint Complex

noncomputable section

namespace SGA.SGA1.ExposeX

open ExposeXII ExposeXII.SchemePoints

attribute [local instance] SchemePoints.sectionsAlgebra

section Curve

variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℂ))]

variable {X} in
/-- A point of a smooth complex curve has connected punctured neighbourhoods in `X(ℂ)`. -/
theorem hasConnectedPuncturedNhds_of_smooth (x : SchemePoints ℂ X) :
    HasConnectedPuncturedNhds x := by
  have : Smooth (X ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨U, hU, hxU⟩ := exists_isAffineOpen_mem x
  obtain ⟨φ, rfl⟩ := exists_chart_eq hU x hxU
  have hft : Algebra.FiniteType ℂ Γ(X, U) := finiteType_sections hU
  -- the local ring
  have hclosed : IsClosed ({(chart hU φ).pt} : Set X) := by
    have h1 : (chart hU φ).pt ∈ closedPoints X := by
      rw [← range_pt (K := ℂ)]
      exact mem_range_self _
    exact h1
  obtain ⟨hdom, hdvr⟩ := ExposeXIII.isDiscreteValuationRing_stalk_of_smooth
    (X ↘ Spec (.of ℂ)) (chart hU φ).pt hclosed
  have hprime : Points.ker φ = (hU.primeIdealOf ⟨(chart hU φ).pt, hxU⟩).asIdeal := by
    have h1 : hU.primeIdealOf ⟨(chart hU φ).pt, hxU⟩ =
        Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint ℂ) := by
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [hU.fromSpec_primeIdealOf]
      rfl
    rw [h1]
    ext a
    change φ a = 0 ↔ φ a ∈ IsLocalRing.maximalIdeal ℂ
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  have key : ∀ (P : Ideal Γ(X, U)) [P.IsPrime],
      P = (hU.primeIdealOf ⟨(chart hU φ).pt, hxU⟩).asIdeal →
      ∃ _ : IsDomain (Localization.AtPrime P), IsDiscreteValuationRing (Localization.AtPrime P) := by
    rintro P _ rfl
    let _ : Algebra Γ(X, U) (X.presheaf.stalk (chart hU φ).pt) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, hxU⟩
    have hloc := hU.isLocalization_stalk ⟨(chart hU φ).pt, hxU⟩
    let e : Localization.AtPrime (hU.primeIdealOf ⟨(chart hU φ).pt, hxU⟩).asIdeal ≃+*
        X.presheaf.stalk (chart hU φ).pt :=
      (IsLocalization.algEquiv
        (hU.primeIdealOf ⟨(chart hU φ).pt, hxU⟩).asIdeal.primeCompl _ _).toRingEquiv
    have hd : IsDomain (Localization.AtPrime
        (hU.primeIdealOf ⟨(chart hU φ).pt, hxU⟩).asIdeal) := e.toMulEquiv.isDomain
    exact ⟨hd, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm⟩
  obtain ⟨_, _⟩ := key (Points.ker φ) hprime
  have h := Points.hasConnectedPuncturedNhds_of_isDiscreteValuationRing φ
  have hemb := isOpenEmbedding_chart (K := ℂ) hU
  intro W hW
  obtain ⟨N, hNW, hNo, hφN, hNc, hNne⟩ := h _ (hemb.continuous.continuousAt.preimage_mem_nhds hW)
  have himg : chart hU '' N \ {chart hU φ} = chart hU '' (N \ {φ}) := by
    rw [image_sdiff hemb.injective, image_singleton]
  refine ⟨chart hU '' N, image_subset_iff.mpr hNW, hemb.isOpenMap _ hNo, mem_image_of_mem _ hφN,
    ?_, ?_⟩
  · rw [himg]
    exact hNc.image _ hemb.continuous.continuousOn
  · rw [himg]
    exact hNne.image _

/-- **A finite morphism to `ℙ¹` makes a smooth proper complex curve a branched covering of the
sphere.** The branch locus may be chosen with at least two points. -/
theorem exists_branchedCoveringOfSphere_curve [IsProper (X ↘ Spec (.of ℂ))] [ConnectedSpace X] :
    CompactSpace (SchemePoints ℂ X) ∧ T2Space (SchemePoints ℂ X) ∧
      ConnectedSpace (SchemePoints ℂ X) ∧
      ∃ (p : SchemePoints ℂ X → OnePoint ℂ) (D : BranchedCoveringOfSphere (SchemePoints ℂ X) p),
        2 ≤ D.B.card := by
  classical
  have hcompact : CompactSpace (SchemePoints ℂ X) := compactSpace_of_isProper
  have ht2 : T2Space (SchemePoints ℂ X) := SchemePoints.t2Space ℂ X
  have hconn : ConnectedSpace (SchemePoints ℂ X) := SchemePoints.connectedComparison X inferInstance
  have : LocallyPathConnectedSpace (SchemePoints ℂ X) := locallyPathConnectedStatement X
  refine ⟨hcompact, ht2, hconn, ?_⟩
  -- `X` is integral
  have hsm : Smooth (X ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have : IsIntegral X := isIntegral_of_isRegularScheme
    fun x ↦ ExposeII.isRegularLocalRing_stalk_of_smooth_field ℂ (X ↘ Spec (.of ℂ)) x
  -- a finite morphism to `ℙ¹`
  obtain ⟨g, hgf, hgfl, hg⟩ := smoothProperCurveFiniteFlatStatement ℂ X (X ↘ Spec (.of ℂ))
  let _ : P1.Over (Spec (.of ℂ)) := ProjectivePoints.projOver ℂ Two.{0}
  have : g.IsOver (Spec (.of ℂ)) := ⟨hg⟩
  let p : SchemePoints ℂ X → OnePoint ℂ := fun x ↦ projectiveLineHomeomorph.symm (map (K := ℂ) g x)
  have hp : Continuous p :=
    projectiveLineHomeomorph.symm.continuous.comp (continuous_map (K := ℂ) g)
  have hfin (z : OnePoint ℂ) : (p ⁻¹' {z}).Finite := by
    refine (finite_map_preimage_of_isFinite (K := ℂ) g (projectiveLineHomeomorph z)).subset
      fun x hx ↦ ?_
    have hx' : projectiveLineHomeomorph.symm (map (K := ℂ) g x) = z := hx
    rw [mem_preimage, mem_singleton_iff, ← hx', Homeomorph.apply_symm_apply]
  have hdom : IsDominant g := by
    have hP1 : LocallyOfFiniteType (P1 ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (projToSpec Two.{0} ℂ))
    have hlnP : IsLocallyNoetherian P1 := LocallyOfFiniteType.isLocallyNoetherian (P1 ↘ Spec (.of ℂ))
    have hfp : LocallyOfFinitePresentation g := inferInstance
    have hclopen : IsClopen (range g) :=
      ⟨g.isClosedMap.isClosed_range, g.isOpenMap.isOpen_range⟩
    have huniv : range g = univ := hclopen.eq_univ (range_nonempty _)
    exact ⟨Set.range_eq_univ.mp huniv |>.denseRange⟩
  have hnoeth : IsNoetherianRing Γ(P1, chartOpen Two.zero) := by
    have hP1 : LocallyOfFiniteType (P1 ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (projToSpec Two.{0} ℂ))
    have hlnP : IsLocallyNoetherian P1 := LocallyOfFiniteType.isLocallyNoetherian (P1 ↘ Spec (.of ℂ))
    have hU : IsAffineOpen (chartOpen Two.zero) := by
      rw [chartOpen, ← Proj.opensRange_awayι _ _ (X_mem_grading Two.zero) one_pos]
      exact isAffineOpen_opensRange _
    exact IsLocallyNoetherian.component_noetherian ⟨_, hU⟩
  have hne : Nonempty (chartOpen Two.zero) := ⟨⟨_, line_pt_mem Two.zero 0⟩⟩
  have hchar : CharZero Γ(P1, chartOpen Two.zero) :=
    charZero_of_injective_ringHom (structureMap ℂ (chartOpen Two.zero)).hom.injective
  obtain ⟨Z, hZ, B, hinf, hB2, hB⟩ := exists_etale_open g
  have hcov := isCoveringMap_of_etale g Z B hB p rfl
  have := preconnectedSpace_compl B hinf
  obtain ⟨d, hd'⟩ := exists_card_fibre hcov
  have hd : ∀ z ∉ B, (p ⁻¹' {z}).ncard = d := by
    intro z hz
    rw [← hd' ⟨z, hz⟩]
    have himg : p ⁻¹' {z} = Subtype.val '' ((fun y : p ⁻¹' (↑B : Set (OnePoint ℂ))ᶜ ↦
        (⟨p y, y.2⟩ : ((↑B : Set (OnePoint ℂ))ᶜ : Set (OnePoint ℂ)))) ⁻¹' {⟨z, hz⟩}) := by
      ext x
      constructor
      · intro hx
        have hx' : p x = z := hx
        refine ⟨⟨x, ?_⟩, Subtype.ext hx', rfl⟩
        rw [mem_preimage, hx']
        exact hz
      · rintro ⟨y, hy, rfl⟩
        exact congrArg Subtype.val hy
    rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  obtain ⟨D, hDB, -⟩ := exists_branchedCoveringOfSphere hp B d hcov hd hfin
    fun y _ ↦ hasConnectedPuncturedNhds_of_smooth y
  exact ⟨p, D, hDB ▸ hB2⟩

/-- **The fundamental group of a smooth proper connected complex curve**, the topological fact that
SGA 1 uses before X.2.6: there is `g` such that, at every base point, `π₁(X(ℂ))` is generated by
elements `sᵢ, tᵢ` (`i < g`) with the single relation `∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1`. The equality of `g`
with the genus `dim H¹(X, 𝒪_X)` is not proved here. -/
theorem exists_presentation_fundamentalGroup_curve [IsProper (X ↘ Spec (.of ℂ))]
    [ConnectedSpace X] :
    ∃ g : ℕ, ∀ x : SchemePoints ℂ X, ∃ s t : Fin g → FundamentalGroup (SchemePoints ℂ X) x,
      ∃ h : ∀ r ∈ ({surfaceRelator g 0} : Set (FreeGroup _)),
        FreeGroup.lift (Sum.elim (Sum.elim s t) Fin.elim0) r = 1,
        Function.Bijective (PresentedGroup.toGroup h) := by
  obtain ⟨_, _, _, p, D, hB⟩ := exists_branchedCoveringOfSphere_curve X
  obtain ⟨g, -, -, hpres⟩ := D.exists_presentation hB
  refine ⟨g, fun x ↦ ?_⟩
  obtain ⟨-, a, b, c, -, h, hbij⟩ := hpres ∅ (by simp) ⟨x, by simp⟩
  -- the complement of the empty set is the whole space
  let e : ((↑(∅ : Finset (SchemePoints ℂ X)) : Set (SchemePoints ℂ X))ᶜ : Set _) ≃ₜ
      SchemePoints ℂ X :=
    (Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _)
  let ψ := FundamentalGroup.mapHomeomorph e ⟨x, by simp⟩
  obtain ⟨h', hbij'⟩ := PresentedGroup.exists_bijective_toGroup_mulEquiv hbij ψ
  refine ⟨fun i ↦ ψ (a i), fun i ↦ ψ (b i), ?_⟩
  have hfun : (fun i ↦ ψ (Sum.elim (Sum.elim a b) c i)) =
      Sum.elim (Sum.elim (fun i ↦ ψ (a i)) fun i ↦ ψ (b i)) Fin.elim0 := by
    funext i
    rcases i with (i | i) | i
    · rfl
    · rfl
    · exact i.elim0
  have key : ∀ f, f = (fun i ↦ ψ (Sum.elim (Sum.elim a b) c i)) →
      ∃ h : ∀ r ∈ ({surfaceRelator g 0} : Set (FreeGroup _)), FreeGroup.lift f r = 1,
        Function.Bijective (PresentedGroup.toGroup h) := by
    rintro f rfl
    exact ⟨h', hbij'⟩
  exact key _ hfun.symm

end Curve

end SGA.SGA1.ExposeX
