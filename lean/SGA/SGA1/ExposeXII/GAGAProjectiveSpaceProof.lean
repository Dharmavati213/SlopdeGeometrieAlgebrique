/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProjectiveSpace
import SGA.Foundations.Cohomology.CechProjector
import SGA.Foundations.Analytic.CechLaurent
import SGA.Foundations.Analytic.LaurentEval
import SGA.SGA1.ExposeXII.GAGAProjectiveTwist
import SGA.SGA1.ExposeXII.GAGARegularAffine

/-!
# SGA 1, Exposé XII, 4.3 for the twisting sheaves on `ℙⁿ`: the Čech–Laurent comparison

For `ℙⁿ = Proj ℂ[x₀, …, xₙ]` and `d ∈ ℤ`, the comparison maps
`Hᵖ(ℙⁿ, 𝒪(d)) → Hᵖ((ℙⁿ)^an, 𝒪(d)^an)` are computed by the Čech complexes of the standard cover
`D₊(xᵢ)` and of its inverse image (`bijective_pullbackCohomologyMap_iff_cech`). The terms of both
complexes embed into the functions on the torus `(ℂ*)^{n+1}`: the algebraic ones as the Laurent
polynomials of degree `d` with exponents `≥ 0` outside `I` (`laurentSections`), the analytic ones
as the holomorphic functions on the cones `{zᵢ ≠ 0, i ∈ I}` homogeneous of degree `d`
(`homogeneousAnalytic`). The Laurent projectors `Pⱼ` (nonnegative part in `zⱼ`, `torusProj`) act
on both, and `TopCat.Presheaf.bijective_homologyMap_cechPullbackComplexMap_of_projectors` shows that
the map of Čech complexes is a quasi-isomorphism: the part with all exponents negative is a Laurent
polynomial, the homogeneous entire functions are polynomials, and the other parts are contracted by
cones (Serre, GAGA, no. 12, the computation of `Hᵠ(ℙⁿ, 𝒪(d))` analytically).

The analytic side enters first through hypotheses
(`bijective_pullbackCohomologyMap_twist_of_embedding`): an embedding of the analytic Čech groups
into the torus functions with the expected range, compatible with restrictions and with the
canonical map `𝒪(d) → φ_* 𝒪(d)^an`, and Leray acyclicity
of `𝒪(d)^an`. They are supplied by the chart data of `(ℙⁿ)^an` (`ProjectiveSpaceChartData`) in
`SGA.SGA1.ExposeXII.GAGAProjectiveTwist`. With Theorem B for the analytifications of all coherent
sheaves on the charts (`SGA.SGA1.ExposeXII.GAGARegularAffine`), Serre's descending induction
(`bijective_pullbackCohomologyMap_projectiveSpace`) then gives XII.4.3 for every coherent sheaf on
`ℙⁿ`.

## Main results

* `isLerayAcyclic_twist_stdCover`: `𝒪(d)` is Leray-acyclic for the standard cover (affine opens).
* `bijective_pullbackCohomologyMap_twist_of_embedding`: XII.4.3 for `𝒪(d)` on `ℙⁿ`, given the
  analytic Čech embeddings.
* `projectiveSpaceTwistComparison_of_chartData`, `projectiveSpaceAnalyticLeray_of_chartData'`,
  `bijective_pullbackCohomologyMap_projectiveSpace_of_chartData`:
  `ProjectiveSpaceTwistComparisonStatement`, `ProjectiveSpaceAnalyticLerayStatement` and XII.4.3
  for coherent sheaves on `ℙⁿ`, given the chart data `ProjectiveSpaceChartData n` for every `n`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

open AnalyticGluing LocallyRingedSpace.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

local notation "ℙ" => Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

/-- `𝒪(d)` is Leray-acyclic for the standard cover `D₊(xᵢ)` of `ℙⁿ`: the finite intersections
`D₊(x_I)` are affine. -/
lemma isLerayAcyclic_twist_stdCover (d : ℤ) :
    TopCat.Sheaf.IsLerayAcyclic (projectiveSpace.stdCover (Fin (n + 1)) ℂ)
      (projectiveSpace.twist (Fin (n + 1)) ℂ d).toAbSheaf :=
  ⟨fun x q ↦ (projectiveSpace.twist _ ℂ d).H'_subsingleton_of_isAffineOpen (by
      rw [projectiveSpace.cechOpen_stdCover]
      exact Proj.isAffineOpen_basicOpen _ _ (projectiveSpace.prodX_mem _)
        (projectiveSpace.image_nonempty x).card_pos) q⟩

section Embeddings

variable (d : ℤ)

lemma laurentEval_twistToLaurent_mem {m : ℕ} (x : Fin (m + 1) → Fin (n + 1))
    (s : (projectiveSpace.twist (Fin (n + 1)) ℂ d).toAbSheaf.obj.obj
      (op (TopCat.Presheaf.cechOpen (projectiveSpace.stdCover (Fin (n + 1)) ℂ) x))) :
    laurentEval (Fin (n + 1)) (projectiveSpace.twistToLaurent d _
      (projectiveSpace.torus_le_cechOpen x) s) ∈
        laurentSections (Fin (n + 1)) d (Finset.univ.image x) := by
  have h := projectiveSpace.range_twistToLaurent_of_eq (A := ℂ) d
    (projectiveSpace.image_nonempty x) (projectiveSpace.cechOpen_stdCover x)
    (projectiveSpace.torus_le_cechOpen x)
  exact ⟨_, (h.le ⟨s, rfl⟩ : _), rfl⟩

/-- The algebraic Čech embedding into the torus functions: `s ↦ (xᵢ^d sᵢ)(z)`. -/
def algTwistEmbedding {m : ℕ} (x : Fin (m + 1) → Fin (n + 1)) :
    (projectiveSpace.twist (Fin (n + 1)) ℂ d).toAbSheaf.obj.obj
      (op (TopCat.Presheaf.cechOpen (projectiveSpace.stdCover (Fin (n + 1)) ℂ) x)) →+
        homogeneousAnalytic (Fin (n + 1)) d Finset.univ :=
  AddMonoidHom.codRestrict ((laurentEval (Fin (n + 1))).toAddMonoidHom.comp
    (projectiveSpace.twistToLaurent d _ (projectiveSpace.torus_le_cechOpen x))) _ fun s ↦
      homogeneousAnalytic_mono (Finset.subset_univ _)
        (laurentSections_le_homogeneousAnalytic _ (laurentEval_twistToLaurent_mem d x s))

lemma coe_algTwistEmbedding {m : ℕ} (x : Fin (m + 1) → Fin (n + 1))
    (s : (projectiveSpace.twist (Fin (n + 1)) ℂ d).toAbSheaf.obj.obj
      (op (TopCat.Presheaf.cechOpen (projectiveSpace.stdCover (Fin (n + 1)) ℂ) x))) :
    (algTwistEmbedding d x s : coordTorus (Fin (n + 1)) → ℂ) =
      laurentEval (Fin (n + 1)) (projectiveSpace.twistToLaurent d _
        (projectiveSpace.torus_le_cechOpen x) s) :=
  rfl

lemma range_algTwistEmbedding {m : ℕ} (x : Fin (m + 1) → Fin (n + 1)) :
    Set.range (algTwistEmbedding d x) =
      ((laurentSections (Fin (n + 1)) d (Finset.univ.image x)).comap
        (homogeneousAnalytic (Fin (n + 1)) d Finset.univ).subtype : Set _) := by
  have h := projectiveSpace.range_twistToLaurent_of_eq (A := ℂ) d
    (projectiveSpace.image_nonempty x) (projectiveSpace.cechOpen_stdCover x)
    (projectiveSpace.torus_le_cechOpen x)
  ext t
  refine ⟨?_, fun ht ↦ ?_⟩
  · rintro ⟨s, rfl⟩
    exact laurentEval_twistToLaurent_mem d x s
  · obtain ⟨ℓ, hℓ, hℓt⟩ := AddSubgroup.mem_comap.mp ht
    obtain ⟨s, hs⟩ : ℓ ∈ Set.range (projectiveSpace.twistToLaurent d _
        (projectiveSpace.torus_le_cechOpen (A := ℂ) x)) := by
      rw [h]
      exact hℓ
    exact ⟨s, Subtype.ext ((congrArg (laurentEval (Fin (n + 1))) hs).trans hℓt)⟩

lemma injective_algTwistEmbedding {m : ℕ} (x : Fin (m + 1) → Fin (n + 1)) :
    Function.Injective (algTwistEmbedding d x) := fun _ _ h ↦
  projectiveSpace.injective_twistToLaurent_of_eq d (projectiveSpace.cechOpen_stdCover x)
    (projectiveSpace.torus_le_cechOpen x) (laurentEval_injective (congrArg Subtype.val h))

lemma algTwistEmbedding_map {m m' : ℕ} (x : Fin (m + 1) → Fin (n + 1))
    (y : Fin (m' + 1) → Fin (n + 1))
    (h : TopCat.Presheaf.cechOpen (projectiveSpace.stdCover (Fin (n + 1)) ℂ) x ≤
      TopCat.Presheaf.cechOpen (projectiveSpace.stdCover (Fin (n + 1)) ℂ) y)
    (s : (projectiveSpace.twist (Fin (n + 1)) ℂ d).toAbSheaf.obj.obj
      (op (TopCat.Presheaf.cechOpen (projectiveSpace.stdCover (Fin (n + 1)) ℂ) y))) :
    algTwistEmbedding d x ((projectiveSpace.twist (Fin (n + 1)) ℂ d).toAbSheaf.obj.map
      (homOfLE h).op s) = algTwistEmbedding d y s :=
  Subtype.ext (congrArg (laurentEval (Fin (n + 1)))
    (projectiveSpace.twistToLaurent_resHom d (projectiveSpace.torus_le_cechOpen y)
      (projectiveSpace.torus_le_cechOpen x) h s))

end Embeddings

/-- **XII.4.3 for `𝒪(d)` on `ℙⁿ`, from the analytic Čech embeddings** (Serre, GAGA, no. 12):
let `Ψ` embed the sections of `𝒪(d)^an` over the finite intersections of the `φ⁻¹(D₊(xᵢ))` into
the functions on the torus `(ℂ*)^{n+1}`, compatibly with restrictions and with the canonical map
`𝒪(d) → φ_* 𝒪(d)^an` (which becomes `s ↦ (xᵢ^d sᵢ)(z)`), with image over `φ⁻¹(D₊(x_I))` the
holomorphic functions on the cone `{zᵢ ≠ 0, i ∈ I}` homogeneous of degree `d`; and let `𝒪(d)^an` be
Leray-acyclic for this cover. Then `Hᵖ(ℙⁿ, 𝒪(d)) → Hᵖ((ℙⁿ)^an, 𝒪(d)^an)` is bijective for every
`p`. -/
theorem bijective_pullbackCohomologyMap_twist_of_embedding (d : ℤ)
    (hL : TopCat.Sheaf.IsLerayAcyclic
      (fun i ↦ (Opens.map (toScheme ℙ).base).obj (projectiveSpace.stdCover (Fin (n + 1)) ℂ i))
      ((analytification ℙ).obj (projectiveSpace.twist (Fin (n + 1)) ℂ d)).toAbSheaf)
    (Ψ : ∀ {m : ℕ} (x : Fin (m + 1) → Fin (n + 1)),
      ((analytification ℙ).obj (projectiveSpace.twist (Fin (n + 1)) ℂ d)).toAbSheaf.obj.obj
        (op (TopCat.Presheaf.cechOpen (fun i ↦ (Opens.map (toScheme ℙ).base).obj
          (projectiveSpace.stdCover (Fin (n + 1)) ℂ i)) x)) →+ (coordTorus (Fin (n + 1)) → ℂ))
    (hΨ : ∀ {m m' : ℕ} (x : Fin (m + 1) → Fin (n + 1)) (y : Fin (m' + 1) → Fin (n + 1))
      (h : TopCat.Presheaf.cechOpen (fun i ↦ (Opens.map (toScheme ℙ).base).obj
          (projectiveSpace.stdCover (Fin (n + 1)) ℂ i)) x ≤
        TopCat.Presheaf.cechOpen (fun i ↦ (Opens.map (toScheme ℙ).base).obj
          (projectiveSpace.stdCover (Fin (n + 1)) ℂ i)) y) (s),
      Ψ x (((analytification ℙ).obj (projectiveSpace.twist (Fin (n + 1)) ℂ d)).toAbSheaf.obj.map
        (homOfLE h).op s) = Ψ y s)
    (hΨinj : ∀ {m : ℕ} (x : Fin (m + 1) → Fin (n + 1)), Function.Injective (Ψ x))
    (hΨrange : ∀ {m : ℕ} (x : Fin (m + 1) → Fin (n + 1)),
      Set.range (Ψ x) = homogeneousAnalytic (Fin (n + 1)) d (Finset.univ.image x))
    (hΨunit : ∀ {m : ℕ} (x : Fin (m + 1) → Fin (n + 1))
      (s : (projectiveSpace.twist (Fin (n + 1)) ℂ d).toAbSheaf.obj.obj
        (op (TopCat.Presheaf.cechOpen (projectiveSpace.stdCover (Fin (n + 1)) ℂ) x))),
      Ψ x (((analytification ℙ).obj (projectiveSpace.twist (Fin (n + 1)) ℂ d)).toAbSheaf.obj.map
        (homOfLE (TopCat.Presheaf.cechOpen_map (toScheme ℙ).base _ x).le).op
        ((TopCat.Sheaf.pullbackAdjoint (f := (toScheme ℙ).base)
          (abPullbackToPullback (toScheme ℙ) (projectiveSpace.twist (Fin (n + 1)) ℂ d))).app
            (op (TopCat.Presheaf.cechOpen (projectiveSpace.stdCover (Fin (n + 1)) ℂ) x)) s)) =
        laurentEval (Fin (n + 1))
          (projectiveSpace.twistToLaurent d _ (projectiveSpace.torus_le_cechOpen x) s))
    (p : ℕ) :
    Function.Bijective (pullbackCohomologyMap (X := analyticSpace ℙ)
      (Y := (ℙ).toLocallyRingedSpace) (toScheme ℙ) (projectiveSpace.twist (Fin (n + 1)) ℂ d)
        p) := by
  set T := homogeneousAnalytic (Fin (n + 1)) d Finset.univ
  have hmem {m : ℕ} (x : Fin (m + 1) → Fin (n + 1)) (s) : Ψ x s ∈ T := by
    have : Ψ x s ∈ Set.range (Ψ x) := ⟨s, rfl⟩
    rw [hΨrange] at this
    exact homogeneousAnalytic_mono (Finset.subset_univ _) this
  let Ψ' : ∀ {m : ℕ} (x : Fin (m + 1) → Fin (n + 1)), _ →+ T := fun x ↦
    AddMonoidHom.codRestrict (Ψ x) T (hmem x)
  let A : Finset (Fin (n + 1)) → AddSubgroup T := fun I ↦
    (laurentSections (Fin (n + 1)) d I).comap T.subtype
  let B : Finset (Fin (n + 1)) → AddSubgroup T := fun I ↦
    (homogeneousAnalytic (Fin (n + 1)) d I).comap T.subtype
  rw [bijective_pullbackCohomologyMap_iff_cech (toScheme ℙ)
    (projectiveSpace.stdCover (Fin (n + 1)) ℂ) (projectiveSpace.iSup_stdCover (Fin (n + 1)) ℂ)
    _ (isLerayAcyclic_twist_stdCover d) hL p]
  refine TopCat.Presheaf.bijective_homologyMap_cechPullbackComplexMap_of_projectors _ _ _
    (fun x ↦ algTwistEmbedding d x) Ψ' (fun x y h s ↦ algTwistEmbedding_map d x y h s)
    (fun x y h s ↦ Subtype.ext (hΨ x y h s)) (fun x ↦ injective_algTwistEmbedding d x)
    (fun x s s' h ↦ hΨinj x (congrArg Subtype.val h))
    (fun x s ↦ Subtype.ext (hΨunit x s)) A B (fun x ↦ range_algTwistEmbedding d x)
    (fun x ↦ ?_) (fun j ↦ torusProj (Fin (n + 1)) d j)
    (fun j t _ ↦ torusProj_torusProj j t) (fun i j t _ ↦ torusProj_comm i j t)
    (fun I J h ↦ AddSubgroup.comap_mono (laurentSections_mono h))
    (fun I J h ↦ AddSubgroup.comap_mono (homogeneousAnalytic_mono h))
    (fun j I t ht ↦ torusProj_mem_laurentSections j ht)
    (fun j I t ht ↦ torusProj_mem_homogeneousAnalytic j ht)
    (fun j I hj t ht ↦ torusProj_eq_self hj ht)
    (fun t _ ht ↦ mem_laurentSections_of_torusProj_eq_zero ht)
    (fun t ht ↦ homogeneousAnalytic_empty_le ht) p
  ext t
  refine ⟨?_, fun ht ↦ ?_⟩
  · rintro ⟨s, rfl⟩
    have : Ψ x s ∈ Set.range (Ψ x) := ⟨s, rfl⟩
    rwa [hΨrange] at this
  · have : (t : coordTorus (Fin (n + 1)) → ℂ) ∈ Set.range (Ψ x) := by
      rw [hΨrange]
      exact ht
    obtain ⟨s, hs⟩ := this
    exact ⟨s, Subtype.ext hs⟩

/-- XII.4.3 for `𝒪(d)` on `ℙⁿ` (Serre, GAGA, no. 12), given the analytic chart data of `(ℙⁿ)^an`
(values of analytic functions on the torus, their range on `φ⁻¹(D₊(x_I))`, Theorem B for `𝒪`). -/
theorem bijective_pullbackCohomologyMap_twist_of_chartData (D : ProjectiveSpaceChartData n)
    (d : ℤ) (p : ℕ) :
    Function.Bijective (pullbackCohomologyMap (X := analyticSpace ℙ)
      (Y := (ℙ).toLocallyRingedSpace) (toScheme ℙ) (projectiveSpace.twist (Fin (n + 1)) ℂ d)
        p) :=
  bijective_pullbackCohomologyMap_twist_of_embedding d (isLerayAcyclic_analytification_twist D d)
    (fun x ↦ twistAnalyticEmbedding D d x)
    (fun x y h s ↦ twistAnalyticEmbedding_map D d x y h s)
    (fun x ↦ injective_twistAnalyticEmbedding D d x)
    (fun x ↦ range_twistAnalyticEmbedding D d x)
    (fun x s ↦ twistAnalyticEmbedding_unit D d x s) p

/-- `ProjectiveSpaceTwistComparisonStatement` (XII.4.3 for `𝒪(d)` on `ℙⁿ`), given the analytic
chart data of every `(ℙⁿ)^an`. -/
theorem projectiveSpaceTwistComparison_of_chartData (D : ∀ n, ProjectiveSpaceChartData n) :
    ProjectiveSpaceTwistComparisonStatement :=
  fun n d p ↦ bijective_pullbackCohomologyMap_twist_of_chartData (D n) d p

/-- `ProjectiveSpaceAnalyticLerayStatement` (Theorem B for the analytifications of coherent
sheaves on the standard charts of `ℙⁿ`), given the analytic chart data of every `(ℙⁿ)^an`. -/
theorem projectiveSpaceAnalyticLeray_of_chartData' (D : ∀ n, ProjectiveSpaceChartData n) :
    ProjectiveSpaceAnalyticLerayStatement :=
  projectiveSpaceAnalyticLeray_of_twist fun n d ↦ isLerayAcyclic_analytification_twist (D n) d

/-- XII.4.3 for every coherent sheaf on `ℙⁿ` (Serre, GAGA, no. 12, théorème 1 for `ℙⁿ`), given
the analytic chart data of every `(ℙⁿ)^an`. -/
theorem bijective_pullbackCohomologyMap_projectiveSpace_of_chartData
    (D : ∀ n, ProjectiveSpaceChartData n) (F : (ℙ).Modules) [F.IsCoherent] (p : ℕ) :
    Function.Bijective (pullbackCohomologyMap (X := analyticSpace ℙ)
      (Y := (ℙ).toLocallyRingedSpace) (toScheme ℙ) F p) :=
  bijective_pullbackCohomologyMap_projectiveSpace (projectiveSpaceTwistComparison_of_chartData D)
    (projectiveSpaceAnalyticLeray_of_chartData' D) F p

end SGA.SGA1.ExposeXII
