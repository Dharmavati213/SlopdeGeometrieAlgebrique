/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProjectiveChartData
import SGA.Foundations.Analytic.ModulesRetractCohomology
import SGA.Foundations.QuasiCoherent.AffineSplitting
import SGA.Foundations.Projective.AwayGlobalDimension
import SGA.Foundations.Cohomology.CartanInfinite
import SGA.Foundations.Cohomology.CechPullback

/-!
# SGA 1, Exposé XII, 4.3 on `ℙⁿ`: Theorem B for `F^an` on the standard charts

For a coherent `𝒪`-module `F` on `ℙⁿ_ℂ = Proj ℂ[x₀, …, xₙ]`, the analytification `F^an` has no
higher cohomology on the inverse images `W = φ⁻¹(D₊(x_I))` of the finite intersections of the
standard affine opens, i.e. `ProjectiveSpaceAnalyticLerayStatement` holds, as soon as the twisting
sheaves `𝒪(d)^an` do (`projectiveSpaceAnalyticLeray_of_twist`). Cartan's Theorem B for coherent
analytic sheaves is not used: only the acyclicity of the `𝒪(d)^an`, which comes from Theorem B for
`𝒪` on `ℂᵃ × (ℂ*)ᵇ`.

## The argument

Serre, GAGA, no. 12; an-cohom's proposal
`notes/log/2026-10-04-an-cohom-proposal-leray-shortcut.md`.

Fix `I ≠ ∅`, `V = D₊(x_I) ≅ Spec R` with `R = ℂ[xᵢ]_{(x_I)}` (`awayChart`) and `W = φ⁻¹(V)`.
`R` has global dimension `≤ n` (`projectiveSpace.hasProjectiveDimensionLE_away_prodX`). We prove,
by induction on `j`, that `F^an` is acyclic on `W` for every coherent `F` whose `R`-module of
sections `Γ(V, F)` has projective dimension `≤ j`
(`subsingleton_H'_analytification_of_hasProjectiveDimensionLE`).
Write `F` as a quotient `π : E = 𝒪(-m)ᵏ ↠ F` (`projectiveSpace.exists_epi_twist`) with coherent
kernel `K`; `Γ(V, E) ≅ Rᵏ` is free (`projective_chartSections_twist_unitBiproduct`) and
`E^an` is acyclic on `W` (from the `𝒪(-m)^an`,
`subsingleton_H'_analytification_twist_unitBiproduct`).

* `j = 0`: `Γ(V, F)` is projective, so `π` splits over `V`
  (`Scheme.Modules.exists_restrict_comp_eq_id_of_projective`, via `M ↦ M^~`); then `F^an|_W` is a
  retract of `E^an|_W` (`LocallyRingedSpace.Modules.subsingleton_H'_pullback_of_retract`).
* `j + 1`: `0 → Γ(V, K) → Γ(V, E) → Γ(V, F) → 0` is exact (Serre's vanishing on the affine `V`),
  so `Γ(V, K)` has projective dimension `≤ j`; `0 → K^an → E^an → F^an → 0` is exact
  (XII.1.3.1) and `K^an`, `E^an` are acyclic on `W`, hence so is `F^an`
  (`TopCat.Sheaf.subsingleton_H'_of_shortExact_of_acyclic`).

## Main results

* `projectiveSpaceAnalyticLeray_of_twist`: `ProjectiveSpaceAnalyticLerayStatement` from the Leray
  acyclicity of the `𝒪(d)^an` for the cover `φ⁻¹(D₊(xᵢ))`.
* `projectiveSpaceAnalyticLeray_of_chartData`: the same statement with the chart data
  `ProjectiveSpaceChartData` as an extra (unused) hypothesis, in the form requested by the
  assembly of XII.4.3 on `ℙⁿ`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry HomogeneousLocalization

namespace SGA.SGA1.ExposeXII

open AnalyticGluing

attribute [local instance] MvPolynomial.gradedAlgebra

section Chart

variable {n : ℕ}

local notation "ℙ" => Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

/-- The ring `ℂ[xᵢ]_{(x_I)}` of the standard affine open `D₊(x_I)` of `ℙⁿ`. -/
def awayChartRing (I : Finset (Fin (n + 1))) : CommRingCat :=
  .of (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
    (projectiveSpace.prodX (Fin (n + 1)) ℂ I))

/-- The identification `D₊(x_I) ≅ Spec ℂ[xᵢ]_{(x_I)}`, `I ≠ ∅` (`Proj.basicOpenIsoSpec`). -/
abbrev awayChartIso (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      (projectiveSpace.prodX (Fin (n + 1)) ℂ I)).toScheme ≅ Spec (awayChartRing I) :=
  Proj.basicOpenIsoSpec _ _ (projectiveSpace.prodX_mem I) (Finset.card_pos.mpr hI)

/-- The standard affine chart `Spec ℂ[xᵢ]_{(x_I)} ≅ D₊(x_I) ⊆ ℙⁿ`, `I ≠ ∅` (this is
`Proj.awayι`). -/
abbrev awayChart (I : Finset (Fin (n + 1))) (hI : I.Nonempty) : Spec (awayChartRing I) ⟶ ℙ :=
  (awayChartIso I hI).inv ≫ (Proj.basicOpen _ (projectiveSpace.prodX (Fin (n + 1)) ℂ I)).ι

lemma range_awayChart (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    Set.range (awayChart I hI).base = (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
      (Fin (n + 1)) ℂ) (projectiveSpace.prodX (Fin (n + 1)) ℂ I) : Set ℙ) := by
  rw [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

lemma basicOpen_prodX_le_stdCover {I : Finset (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ∈ I) :
    Proj.basicOpen _ (projectiveSpace.prodX (Fin (n + 1)) ℂ I) ≤
      projectiveSpace.stdCover (Fin (n + 1)) ℂ i := by
  rw [projectiveSpace.basicOpen_prodX]
  exact iInf₂_le i hi

/-- `M(d)` and `M` agree on a chart `Spec ℂ[xᵢ]_{(x_I)}`: the twisting sheaf is trivial on
`D₊(x_I) ⊆ D₊(xᵢ)`, `i ∈ I`. -/
def restrictAwayChartTwistIso (I : Finset (Fin (n + 1))) (hI : I.Nonempty) {i : Fin (n + 1)}
    (hi : i ∈ I) (M : (ℙ).Modules) (d : ℤ) :
    ((projectiveSpace.twistingBundle (Fin (n + 1)) ℂ).twist M d).restrict (awayChart I hI) ≅
      M.restrict (awayChart I hI) :=
  (Scheme.Modules.restrictFunctorComp (awayChartIso I hI).inv _).app _ ≪≫
    (Scheme.Modules.restrictFunctor (awayChartIso I hI).inv).mapIso
      ((projectiveSpace.twistingBundle (Fin (n + 1)) ℂ).twistRestrictIso
        (projectiveSpace.idx (Fin (n + 1)) ℂ i) (basicOpen_prodX_le_stdCover hi)) ≪≫
    ((Scheme.Modules.restrictFunctorComp (awayChartIso I hI).inv _).app M).symm

/-- The sections of `𝒪(d)ᵏ` over `D₊(x_I)` form a free, hence projective, `ℂ[xᵢ]_{(x_I)}`-module. -/
lemma projective_chartSections_twist_unitBiproduct (I : Finset (Fin (n + 1)))
    (hI : I.Nonempty) (k : ℕ) (d : ℤ) :
    Projective ((Scheme.Modules.chartSections (awayChart I hI)).obj
      ((projectiveSpace.twistingBundle (Fin (n + 1)) ℂ).twist
        (CohomologyAux.unitBiproduct ℙ k) d)) := by
  obtain ⟨i, hi⟩ := hI
  refine Projective.of_iso
    (((Scheme.Modules.chartSections (awayChart I ⟨i, hi⟩)).mapBiproduct
      (fun _ : Fin k ↦ CohomologyAux.unitModule ℙ)).symm ≪≫
      (moduleSpecΓFunctor.mapIso (restrictAwayChartTwistIso I ⟨i, hi⟩ hi _ d)).symm) ?_
  have hU : Projective ((Scheme.Modules.chartSections (awayChart I ⟨i, hi⟩)).obj
      (CohomologyAux.unitModule ℙ)) :=
    Scheme.Modules.projective_chartSections_unit _
  have : ∀ b : Fin k, Projective (((Scheme.Modules.chartSections (awayChart I ⟨i, hi⟩)).obj ∘
      fun _ : Fin k ↦ CohomologyAux.unitModule ℙ) b) := fun _ ↦ hU
  infer_instance

end Chart

section Leray

variable {n : ℕ}

local notation "ℙ" => Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

/-- The finite intersections of the cover `φ⁻¹(D₊(xᵢ))` of `(ℙⁿ)^an` are the `φ⁻¹(D₊(x_I))`. -/
lemma cechOpen_map_stdCover {m : ℕ} (x : Fin (m + 1) → Fin (n + 1)) :
    TopCat.Presheaf.cechOpen
        (fun i ↦ (Opens.map (toScheme ℙ).base).obj (projectiveSpace.stdCover (Fin (n + 1)) ℂ i))
        x =
      (Opens.map (toScheme ℙ).base).obj
        (Proj.basicOpen _ (projectiveSpace.prodX (Fin (n + 1)) ℂ (Finset.univ.image x))) := by
  rw [TopCat.Presheaf.cechOpen_map, projectiveSpace.cechOpen_stdCover]

/-- The analytifications of the `𝒪(d)ᵏ` are acyclic on the `φ⁻¹(D₊(x_I))`, given the Leray
acyclicity of the `𝒪(d)^an`. -/
lemma subsingleton_H'_analytification_twist_unitBiproduct
    (hT : ∀ d : ℤ, TopCat.Sheaf.IsLerayAcyclic
      (fun i ↦ (Opens.map (toScheme ℙ).base).obj (projectiveSpace.stdCover (Fin (n + 1)) ℂ i))
      ((analytification ℙ).obj (projectiveSpace.twist (Fin (n + 1)) ℂ d)).toAbSheaf)
    {m : ℕ} (x : Fin (m + 1) → Fin (n + 1)) (k : ℕ) (d : ℤ) (q : ℕ) :
    Subsingleton (((analytification ℙ).obj ((projectiveSpace.twistingBundle (Fin (n + 1)) ℂ).twist
      (CohomologyAux.unitBiproduct ℙ k) d)).toAbSheaf.H' (q + 1)
        ((Opens.map (toScheme ℙ).base).obj
          (Proj.basicOpen _ (projectiveSpace.prodX (Fin (n + 1)) ℂ (Finset.univ.image x))))) := by
  let L := projectiveSpace.twistingBundle (Fin (n + 1)) ℂ
  let G : Fin k → (ℙ).Modules := fun _ ↦ L.twist (CohomologyAux.unitModule ℙ) d
  let e := L.twistBiproductIso d (fun _ : Fin k ↦ CohomologyAux.unitModule ℙ)
  let A := analytification ℙ ⋙ LocallyRingedSpace.Modules.toAbFunctor (analyticSpace ℙ)
  have h₀ : ∑ j, (e.hom ≫ biproduct.π G j) ≫ (biproduct.ι G j ≫ e.inv) = 𝟙 _ := by
    calc ∑ j, (e.hom ≫ biproduct.π G j) ≫ (biproduct.ι G j ≫ e.inv)
        = e.hom ≫ (∑ j, biproduct.π G j ≫ biproduct.ι G j) ≫ e.inv := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 _ := by rw [biproduct.total, Category.id_comp, Iso.hom_inv_id]
  have htot : ∑ j, A.map (e.hom ≫ biproduct.π G j) ≫ A.map (biproduct.ι G j ≫ e.inv) = 𝟙 _ := by
    simp only [← Functor.map_comp, ← Functor.map_sum, h₀, CategoryTheory.Functor.map_id]
  refine TopCat.Sheaf.subsingleton_H'_of_sum_comp_eq_id _ _ htot fun j ↦ ?_
  have h := (hT d).subsingleton_H' x q
  rwa [cechOpen_map_stdCover] at h

/-- **Theorem B on a chart, by induction on the projective dimension**: if `F` is coherent and
the `ℂ[xᵢ]_{(x_I)}`-module `Γ(D₊(x_I), F)` has projective dimension `≤ j`, then `F^an` is acyclic
on `φ⁻¹(D₊(x_I))`. -/
theorem subsingleton_H'_analytification_of_hasProjectiveDimensionLE
    (hT : ∀ d : ℤ, TopCat.Sheaf.IsLerayAcyclic
      (fun i ↦ (Opens.map (toScheme ℙ).base).obj (projectiveSpace.stdCover (Fin (n + 1)) ℂ i))
      ((analytification ℙ).obj (projectiveSpace.twist (Fin (n + 1)) ℂ d)).toAbSheaf)
    {m : ℕ} (x : Fin (m + 1) → Fin (n + 1)) (j : ℕ) :
    ∀ (F : (ℙ).Modules), F.IsCoherent →
      HasProjectiveDimensionLE ((Scheme.Modules.chartSections
        (awayChart _ (projectiveSpace.image_nonempty x))).obj F) j →
      ∀ q : ℕ, Subsingleton (((analytification ℙ).obj F).toAbSheaf.H' (q + 1)
        ((Opens.map (toScheme ℙ).base).obj
          (Proj.basicOpen _ (projectiveSpace.prodX (Fin (n + 1)) ℂ (Finset.univ.image x))))) := by
  set I := Finset.univ.image x
  have hI : I.Nonempty := projectiveSpace.image_nonempty x
  set W := (Opens.map (toScheme ℙ).base).obj
    (Proj.basicOpen _ (projectiveSpace.prodX (Fin (n + 1)) ℂ I))
  induction j with
  | zero =>
    intro F hF hpd q
    obtain ⟨m', k, π, hπ⟩ := projectiveSpace.exists_epi_twist (σ := Fin (n + 1)) (A := ℂ)
      (projectiveSpace.IsStdFinite.of_isCoherent F)
    have : F.IsQuasicoherent := hF.isQuasicoherent
    have : Projective ((Scheme.Modules.chartSections (awayChart I hI)).obj F) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr hpd
    obtain ⟨s, hs⟩ := Scheme.Modules.exists_restrict_comp_eq_id_of_projective (awayChart I hI) π
    let eF := (Scheme.Modules.restrictFunctorIsoPullback (awayChart I hI)).app F
    let eE := (Scheme.Modules.restrictFunctorIsoPullback (awayChart I hI)).app
      ((projectiveSpace.twistingBundle (Fin (n + 1)) ℂ).twist
        (CohomologyAux.unitBiproduct ℙ k) (-(m' : ℤ)))
    have hret : (eF.inv ≫ s ≫ eE.hom) ≫
        (eE.inv ≫ (Scheme.Modules.restrictFunctor (awayChart I hI)).map π ≫ eF.hom) = 𝟙 _ := by
      simp [reassoc_of% hs]
    exact LocallyRingedSpace.Modules.subsingleton_H'_pullback_of_retract (toScheme ℙ)
      (awayChart I hI).toLRSHom (range_awayChart I hI) _ _ hret (q + 1)
      (subsingleton_H'_analytification_twist_unitBiproduct hT x k _ q)
  | succ j ih =>
    intro F hF hpd q
    obtain ⟨m', k, π, hπ⟩ := projectiveSpace.exists_epi_twist (σ := Fin (n + 1)) (A := ℂ)
      (projectiveSpace.IsStdFinite.of_isCoherent F)
    let S := ShortComplex.kernelSequence π
    have hS : S.ShortExact := CohomologyAux.shortExact_kernelSequence π
    have hX₂ : S.X₂.IsCoherent :=
      ((projectiveSpace.IsStdFinite.unitBiproduct k).twist (-(m' : ℤ))).isCoherent
    have hX₃ : S.X₃.IsCoherent := hF
    have hX₁ : S.X₁.IsCoherent := projectiveSpace.isCoherent_X₁_of_shortExact hS
    have : S.X₁.IsQuasicoherent := hX₁.isQuasicoherent
    have hΨ := Scheme.Modules.shortExact_map_chartSections (awayChart I hI) hS
    have hP : Projective ((S.map (Scheme.Modules.chartSections (awayChart I hI))).X₂) :=
      projective_chartSections_twist_unitBiproduct I hI k _
    have hK : HasProjectiveDimensionLE
        ((S.map (Scheme.Modules.chartSections (awayChart I hI))).X₁) j :=
      hΨ.hasProjectiveDimensionLT_X₁ (j + 1)
        (hasProjectiveDimensionLT_of_ge _ 1 (j + 1) (by omega)) hpd
    have han := LocallyRingedSpace.Modules.shortExact_map_toAbFunctor
      (shortExact_analytification S hS)
    exact TopCat.Sheaf.subsingleton_H'_of_shortExact_of_acyclic han W
      (fun q' ↦ subsingleton_H'_analytification_twist_unitBiproduct hT x k _ q')
      (ih S.X₁ hX₁ hK) q

/-- **Theorem B for `F^an` on the standard charts of `ℙⁿ`**
(`ProjectiveSpaceAnalyticLerayStatement`), given the Leray acyclicity of the analytifications of
the twisting sheaves `𝒪(d)` for the cover `φ⁻¹(D₊(xᵢ))` of `(ℙⁿ)^an`. -/
theorem projectiveSpaceAnalyticLeray_of_twist
    (hT : ∀ (n : ℕ) (d : ℤ), TopCat.Sheaf.IsLerayAcyclic
      (fun i ↦ (Opens.map
        (toScheme (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))).base).obj
          (projectiveSpace.stdCover (Fin (n + 1)) ℂ i))
      ((analytification (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))).obj
        (projectiveSpace.twist (Fin (n + 1)) ℂ d)).toAbSheaf) :
    ProjectiveSpaceAnalyticLerayStatement := by
  intro n F hF
  refine ⟨fun {m} x q ↦ ?_⟩
  rw [cechOpen_map_stdCover]
  have hpd := projectiveSpace.hasProjectiveDimensionLE_away_prodX ℂ (Finset.univ.image x)
    (projectiveSpace.image_nonempty x)
    ((Scheme.Modules.chartSections (awayChart _ (projectiveSpace.image_nonempty x))).obj F)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_sub_cancel] at hpd
  exact subsingleton_H'_analytification_of_hasProjectiveDimensionLE (hT n) x n F hF hpd q

/-- **Theorem B for `F^an` on the standard charts of `ℙⁿ`**, in the form used by the assembly of
XII.4.3 on `ℙⁿ`: from the analytic chart data and the Leray acyclicity of the `𝒪(d)^an`. The
chart data `D` is not needed (the acyclicity of `𝒪^an` is the case `d = 0` of `hT`). -/
theorem projectiveSpaceAnalyticLeray_of_chartData (_D : ∀ n, ProjectiveSpaceChartData n)
    (hT : ∀ (n : ℕ) (d : ℤ), TopCat.Sheaf.IsLerayAcyclic
      (fun i ↦ (Opens.map
        (toScheme (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))).base).obj
          (projectiveSpace.stdCover (Fin (n + 1)) ℂ i))
      ((analytification (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))).obj
        (projectiveSpace.twist (Fin (n + 1)) ℂ d)).toAbSheaf) :
    ProjectiveSpaceAnalyticLerayStatement :=
  projectiveSpaceAnalyticLeray_of_twist hT

end Leray

end SGA.SGA1.ExposeXII
