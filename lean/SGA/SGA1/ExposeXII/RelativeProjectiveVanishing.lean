/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.Devissage
import SGA.Foundations.Cohomology.ModulesRightDerived
import SGA.SGA1.ExposeXII.RelativeBoxes
import SGA.SGA1.ExposeXII.RelativeComparisonBasic
import SGA.SGA1.ExposeXII.RelativeProjectiveSpace
import StacksFrontier.AlgebraicGeometry.HigherDirectImageQcqs.Qcqs
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.Basic

/-!
# SGA 1, XII.4.2 for `𝒪(d)` on `ℙʳ × 𝔸^τ`, `-r ≤ d < 0`

Let `f : ℙʳ × 𝔸^τ ⟶ 𝔸^τ` be the projection. For `-r ≤ d < 0` we prove that `Rᵖ f_* 𝒪(d) = 0` and
`Rᵖ f^an_* (𝒪(d)^an) = 0` for all `p`. So XII.4.2 holds for `f` and `𝒪(d)` (`isRelativelyComparable_relTwist`).
-/

noncomputable section

open CategoryTheory Limits Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

open AnalyticGluing SchemePoints AffineAnalytification LocallyRingedSpace.Modules projectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra specOver sectionsAlgebra finitePresentation_sections

section Algebraic

variable {X S : Scheme.{0}}

/-- A quasi-coherent module on an affine scheme without nonzero global sections is `0`. -/
lemma isZero_of_subsingleton_globalSections [IsAffine S] (M : S.Modules) [M.IsQuasicoherent]
    (h : Subsingleton Γ(M, ⊤)) : IsZero (show S.toLocallyRingedSpace.Modules from M) := by
  have hv : CohomologyAux.VanishesOff M ((⊤ : S.Opens) : Set S)ᶜ :=
    CohomologyAux.vanishesOff_of_isAffineOpen M (isAffineOpen_top S) fun s ↦ Subsingleton.elim s 0
  have hep : Epi (0 : (show S.toLocallyRingedSpace.Modules from M) ⟶ (show S.toLocallyRingedSpace.Modules from M)) := by
    refine epi_of_surjective_of_basis _ (𝓑 := Set.univ)
      (Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ⟨U, trivial, hx, le_rfl⟩) fun V _ m ↦ ⟨0, ?_⟩
    exact (hv V (by simp) m).symm
  exact IsZero.of_epi_zero (show S.toLocallyRingedSpace.Modules from M) _

/-- If `Hⁿ(X, F) = 0`, then `Rⁿ f_* F = 0`, for `f : X ⟶ S` with `S` affine. -/
theorem isZero_rightDerived_pushforward_of_subsingleton_H [IsAffine S] (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) (h : Subsingleton (F.H n)) :
    IsZero (((LocallyRingedSpace.Modules.pushforward f.toLRSHom).rightDerived n).obj
      (show X.toLocallyRingedSpace.Modules from F)) := by
  have hqc : (((Scheme.Modules.pushforward f).rightDerived n).obj F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived f F n
  refine isZero_of_subsingleton_globalSections (((Scheme.Modules.pushforward f).rightDerived n).obj F) ?_
  have h₁ : Subsingleton (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived n).obj F) :=
    (Scheme.Modules.H.linearEquivRightDerived F n).symm.injective.subsingleton
  exact @Function.Injective.subsingleton _ _ _
    (Stacks.AlgebraicGeometry.ProperCohomologyFinite.cohomologyIsoSectionsRightDerived f F
      n).toLinearEquiv.symm.injective h₁

end Algebraic

namespace RelativeProjective

variable {r : ℕ} {τ : Type} [Fintype τ]

omit [Fintype τ] in
/-- `Rᵖ f_* 𝒪(d) = 0` for all `p`, if `-r ≤ d < 0`. -/
theorem isZero_rightDerived_relTwist (d : ℤ) (hd : -((r : ℤ) + 1) < d) (hd₀ : d < 0) (p : ℕ) :
    IsZero (((LocallyRingedSpace.Modules.pushforward (relProjection r τ).toLRSHom).rightDerived p).obj
      (relTwist r τ d)) := by
  have := isProper_relProjection r τ
  refine isZero_rightDerived_pushforward_of_subsingleton_H (relProjection r τ)
    (projectiveSpace.twist (Fin (r + 1)) (MvPolynomial τ ℂ) d) p ?_
  cases p with
  | zero => exact H_zero_twist_subsingleton_of_neg (MvPolynomial τ ℂ) r (by omega) hd₀
  | succ p => exact H_twist_subsingleton (MvPolynomial τ ℂ) r p d (Or.inr hd)

omit [Fintype τ] in
/-- The coordinate `y_t` in the chart `D₊(xᵢ)`. -/
lemma pulledCoord_relProjection (i : Fin (r + 1)) (t : τ) :
    pulledCoord (relProjection r τ) (relStdChart r τ i : (relProj r τ).Opens) t =
      relChartEquiv' i (MvPolynomial.X (Sum.inr t)) := by
  have h₁ : relChartEquiv' (τ := τ) i (MvPolynomial.X (Sum.inr t)) = _ := relChartEquiv_inr i t
  have h₂ := congrArg (fun f ↦ f (MvPolynomial.X t)) (awayToSection_comp_awayC (σ := Fin (r + 1))
    (A := MvPolynomial τ ℂ) (IndexedProjectiveSpace.X_mem_grading i) one_pos)
  have h₃ : baseCoord t = (Scheme.ΓSpecIso (.of (MvPolynomial τ ℂ))).inv.hom (MvPolynomial.X t) := by
    refine (AlgEquiv.symm_apply_eq _).mpr ?_
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (MvPolynomial τ ℂ))).inv_hom_id (MvPolynomial.X t)).symm
  rw [h₁, chartRingEquiv_C]
  refine Eq.trans ?_ h₂.symm
  rw [pulledCoord, h₃]
  rfl

/-- The part of `ℙʳ × 𝔸^τ` over a box, in the charts. -/
lemma isPreimage_overBox (κ : τ → FactorKind) :
    (relCharts r τ).IsPreimage (Set.univ.pi fun t ↦ (κ t).domain) (overBox (relProjection r τ) κ) := by
  intro i w
  have hx : (pointsHomeomorph (relProj r τ) (((relCharts r τ).chart i).base w)).pt ∈
      (relStdChart r τ i : (relProj r τ).Opens) := by
    rw [pt_pointsHomeomorph]
    exact toScheme_affineChart_base_mem (relStdChart r τ i) (relChartEquiv' i) w
  refine (mem_baseBox_iff (relProjection r τ) κ _ (relStdChart r τ i : (relProj r τ).Opens) hx).trans ?_
  have h (t : τ) : SchemePoints.value (pulledCoord (relProjection r τ) (relStdChart r τ i : (relProj r τ).Opens) t)
      (pointsHomeomorph (relProj r τ) (((relCharts r τ).chart i).base w)) hx = w (Sum.inr t) := by
    rw [pulledCoord_relProjection]
    exact value_affineChart (relStdChart r τ i) (relChartEquiv' i) w (Sum.inr t) hx
  constructor
  · intro H t _
    have := H t
    rwa [h t] at this
  · intro H t
    rw [h t]
    exact H t (Set.mem_univ t)

omit [Fintype τ] in
/-- The finite intersections of the standard charts are affine. -/
lemma isAffineOpen_cechOpen_stdCover {m : ℕ} (x : Fin (m + 1) → Fin (r + 1)) :
    IsAffineOpen (TopCat.Presheaf.cechOpen
      (fun i ↦ ((relStdChart r τ i : (relProj r τ).affineOpens) : (relProj r τ).Opens)) x) := by
  change IsAffineOpen (TopCat.Presheaf.cechOpen (stdCover (Fin (r + 1)) (MvPolynomial τ ℂ)) x)
  rw [cechOpen_stdCover]
  exact Proj.isAffineOpen_basicOpen _ _ (prodX_mem _) (image_nonempty x).card_pos

omit [Fintype τ] in
lemma iSup_relStdChart :
    ⨆ i, ((relStdChart r τ i : (relProj r τ).affineOpens) : (relProj r τ).Opens) = ⊤ :=
  iSup_stdCover (Fin (r + 1)) (MvPolynomial τ ℂ)

/-- The sheaf `𝒪(d)` is coherent. -/
lemma isCoherent_relTwist (d : ℤ) : (projectiveSpace.twist (Fin (r + 1)) (MvPolynomial τ ℂ) d).IsCoherent :=
  have : IsLocallyNoetherian (relProj r τ) := LocallyOfFiniteType.isLocallyNoetherian (relProj r τ ↘ Spec (.of ℂ))
  Scheme.LineBundle.isCoherent_twist (projectiveSpace.twistingBundle (Fin (r + 1)) (MvPolynomial τ ℂ))
    (CohomologyAux.unitModule (relProj r τ)) d

/-- `Rᵖ f^an_* (𝒪(d)^an) = 0` for all `p`, if `-r ≤ d < 0`. -/
theorem isZero_rightDerived_relTwist_an (d : ℤ) (hd : -((r : ℤ) + 1) < d) (hd₀ : d < 0) (p : ℕ) :
    IsZero (((LocallyRingedSpace.Modules.pushforward (analyticMap (relProjection r τ))).rightDerived p).obj
      ((modulesAn (relProj r τ)).obj (relTwist r τ d))) := by
  have hcoh := isCoherent_relTwist (r := r) (τ := τ) d
  have hH (κ : τ → FactorKind) (q : ℕ) :
      Subsingleton (((modulesAn (relProj r τ)).obj (relTwist r τ d)).toAbSheaf.H' q (overBox (relProjection r τ) κ)) := by
    refine (relTwistData r τ d).subsingleton_H' (isOpen_set_pi Set.finite_univ fun t _ ↦ (κ t).isOpen_domain)
      (isPreimage_overBox κ) hd hd₀ (fun x q ↦ ?_) ?_ q
    · exact subsingleton_H'_cechOpen_overBox (relProjection r τ)
        (fun i ↦ ((relStdChart r τ i : (relProj r τ).affineOpens) : (relProj r τ).Opens))
        (fun x ↦ isAffineOpen_cechOpen_stdCover x) κ (projectiveSpace.twist (Fin (r + 1)) (MvPolynomial τ ℂ) d) x q
    · exact TopCat.Sheaf.iSup_map_eq_top (toScheme (relProj r τ)).base iSup_relStdChart
  cases p with
  | zero =>
    refine isZero_rightDerived_zero_pushforward_of_basis _ (isBasis_baseBoxes τ) _ ?_
    rintro _ ⟨ab, rfl⟩
    exact hH _ 0
  | succ p =>
    refine isZero_rightDerived_pushforward_of_basis _ (isBasis_baseBoxes τ) p _ ?_
    rintro _ ⟨ab, rfl⟩ q _
    exact hH _ (q + 1)

/-- XII.4.2 for the projection `ℙʳ × 𝔸^τ ⟶ 𝔸^τ` and `𝒪(d)`, `-r ≤ d < 0`. -/
theorem isRelativelyComparable_relTwist (d : ℤ) (hd : -((r : ℤ) + 1) < d) (hd₀ : d < 0) :
    IsRelativelyComparable (relProjection r τ) (relTwist r τ d) :=
  IsRelativelyComparable.of_isZero _ (isZero_rightDerived_relTwist d hd hd₀)
    (isZero_rightDerived_relTwist_an d hd hd₀)

omit [Fintype τ] in
/-- `Rᵖ f_* F = 0` for `p > r` and `F` coherent. -/
theorem isZero_rightDerived_relProjection_of_lt (F : (relProj r τ).Modules) [F.IsCoherent] (p : ℕ) (hp : r ≤ p) :
    IsZero (((LocallyRingedSpace.Modules.pushforward (relProjection r τ).toLRSHom).rightDerived (p + 1)).obj
      (show (relProj r τ).toLocallyRingedSpace.Modules from F)) := by
  have := isProper_relProjection r τ
  have hF : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  refine isZero_rightDerived_pushforward_of_subsingleton_H (relProjection r τ) F (p + 1) ?_
  exact @projectiveSpace.H_subsingleton_of_lt (CommRingCat.of (MvPolynomial τ ℂ)) r F hF p hp

/-- `Rᵖ f^an_* (F^an) = 0` for `p > r` and `F` coherent. -/
theorem isZero_rightDerived_relProjection_an_of_lt (F : (relProj r τ).Modules) [F.IsCoherent] (p : ℕ) (hp : r ≤ p) :
    IsZero (((LocallyRingedSpace.Modules.pushforward (analyticMap (relProjection r τ))).rightDerived (p + 1)).obj
      ((modulesAn (relProj r τ)).obj (show (relProj r τ).toLocallyRingedSpace.Modules from F))) :=
  isZero_rightDerived_analyticMap_of_cover (relProjection r τ)
    (fun i ↦ ((relStdChart r τ i : (relProj r τ).affineOpens) : (relProj r τ).Opens)) iSup_relStdChart
    (fun x ↦ isAffineOpen_cechOpen_stdCover x) F p (by omega)

end RelativeProjective

end SGA.SGA1.ExposeXII
