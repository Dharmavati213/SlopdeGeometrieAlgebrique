/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.PlaneModelFamily
import SGA.Foundations.Projective.RelativeProj
import SGA.SGA1.ExposeX.CurveGenus
import SGA.SGA1.ExposeXI.Geometry
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurveDimension
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SmoothEquidimensionalOverField
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-!
# Smooth plane curves of degree at least 3 are not simply connected (for SGA 1, X.2.5)

Let `k` be an algebraically closed field and `F` an irreducible homogeneous polynomial of degree `d` in
three variables, such that the curve `F = 0` in the projective plane is smooth.

* `smoothOfRelativeDimension_toSpec`: the curve has dimension `1`.
* `genus_toSpec`: its genus is `(d - 1) (d - 2) / 2`.
* `natCard_monoidHom`: if `n` is not zero in `k`, then `π₁` of the curve has exactly
  `n ^ (2 * ((d - 1) (d - 2) / 2))` continuous homomorphisms to a cyclic group of order `n`.
* `not_isSimplyConnected`: if `d ≥ 3`, the curve is not simply connected.

The genus comes from the Stacks library (Tag 0BYD), and the count of homomorphisms from Kummer theory
(`natCard_monoidHom_curve`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj (idealOfClosedSubscheme PlaneCurveData
  mem_idealOfClosedSubscheme)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open Stacks.ProjQuotientChartIdeal (projQuotientHom)
open Stacks.ProjectiveChart (dehomCoeff subschemeChart chartQuotientEquiv
  isAffineOpen_subschemeChart)

noncomputable section

namespace SGA.SGA1.ExposeX.PlaneCurve

attribute [local instance] MvPolynomial.gradedAlgebra

section Plane

variable {k : Type u} [Field k] {F : MvPolynomial (Fin 3) k} {d : ℕ} (hF : F.IsHomogeneous d)

/-- The homogeneous ideal `(F)`. -/
def planeIdeal : HomogeneousIdeal (homogeneousSubmodule (Fin 3) k) :=
  ⟨Ideal.span {F}, Ideal.homogeneous_span _ _ fun _ hx ↦
    ⟨d, (Set.mem_singleton_iff.mp hx) ▸ (mem_homogeneousSubmodule d _).2 hF⟩⟩

/-- The plane curve `F = 0`, with the grading of the Stacks library. -/
abbrev curve : Scheme.{u} := AlgebraicGeometry.Proj
  (Stacks.RingTheory.HomogeneousQuotient.quotientGrading (homogeneousSubmodule (Fin 3) k)
    (planeIdeal hF))

/-- The curve in the plane. -/
abbrev inPlane : curve hF ⟶ AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 3) k) :=
  projQuotientHom (homogeneousSubmodule (Fin 3) k) (planeIdeal hF)

/-- The equations of the curve are the multiples of `F`. -/
theorem idealOfClosedSubscheme_inPlane :
    idealOfClosedSubscheme (homogeneousSubmodule (Fin 3) k) (inPlane hF) = Ideal.span {F} := by
  have hgen := MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 3) k
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rintro - ⟨n, b, rfl, hzero⟩
    have hb : (b : MvPolynomial (Fin 3) k) ∈
        idealOfClosedSubscheme (homogeneousSubmodule (Fin 3) k) (inPlane hF) :=
      mem_idealOfClosedSubscheme _ _ n b hzero
    have hdvd := fun j : Fin 3 ↦
      (Stacks.ProjQuotientChartIdeal.exists_pow_mul_mem_of_mem_idealOfClosedSubscheme_projQuotientHom
        _ (planeIdeal hF) hgen (isHomogeneous_X k j) b hb).imp fun _ ↦ Ideal.mem_span_singleton.mp
    obtain ⟨p, hp⟩ := hdvd 0
    obtain ⟨q, hq⟩ := hdvd 1
    exact Ideal.mem_span_singleton.mpr
      (Stacks.Curves.InseparableGenus.dvd_of_dvd_X_zero_pow_mul_of_dvd_X_one_pow_mul k hp hq)
  · exact Stacks.ProjQuotientChartIdeal.mem_idealOfClosedSubscheme_projQuotientHom _ (planeIdeal hF)
      hgen (⟨F, (mem_homogeneousSubmodule d _).2 hF⟩ : homogeneousSubmodule (Fin 3) k d)
      (Ideal.mem_span_singleton_self _)

/-- A chart `T_j ≠ 0` of the curve that is not empty has dimension `1`. -/
theorem topologicalKrullDim_chart (hF0 : F ≠ 0) {j : Fin 3} {x : curve hF}
    (hx : x ∈ subschemeChart (inPlane hF) j) :
    topologicalKrullDim ((subschemeChart (inPlane hF) j : Set (curve hF))) = 1 := by
  have hmem : F ∈ homogeneousSubmodule (Fin 3) k (d • 1) := by
    simpa using (mem_homogeneousSubmodule d _).2 hF
  let e := chartQuotientEquiv (inPlane hF) j F hmem (idealOfClosedSubscheme_inPlane hF)
  have hne : dehomCoeff k j F ≠ 0 := by
    intro h
    have hmk := Stacks.ProjectiveChart.chartRingEquiv_dehomCoeff k j d F hmem
    rw [h, map_zero] at hmk
    have hval := congrArg HomogeneousLocalization.val hmk
    rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.Away.val_mk] at hval
    rw [show (0 : Localization.Away (X j : MvPolynomial (Fin (2 + 1)) k)) = Localization.mk 0 1 from
      (Localization.mk_zero 1).symm, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
    obtain ⟨c, hc⟩ := hval
    have hcne : (c : MvPolynomial (Fin 3) k) ≠ 0 := by
      obtain ⟨t, ht⟩ := c.2
      rw [← ht]
      exact pow_ne_zero t (X_ne_zero j)
    have hcF : (c : MvPolynomial (Fin 3) k) * F = 0 := by simpa using hc.symm
    exact hF0 ((mul_eq_zero.mp hcF).resolve_left hcne)
  have hnt : Nontrivial Γ(curve hF, subschemeChart (inPlane hF) j) := by
    have : Nonempty (subschemeChart (inPlane hF) j) := ⟨⟨x, hx⟩⟩
    infer_instance
  have hnu : ¬ IsUnit (dehomCoeff k j F) := by
    intro h
    have : Subsingleton (MvPolynomial (Fin 2) k ⧸ Ideal.span {dehomCoeff k j F}) :=
      Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr h)
    exact not_subsingleton _ e.symm.toEquiv.subsingleton
  rw [AlgebraicGeometry.topologicalKrullDim_coe_eq_ringKrullDim_of_isAffineOpen _
      (isAffineOpen_subschemeChart (inPlane hF) j), ← ringKrullDim_eq_of_ringEquiv e,
    Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton k (Fin 2) (n := 1)
      (by simp) _ hne hnu]
  rfl

/-- Every point of the curve lies on a chart. -/
lemma exists_mem_chart (x : curve hF) : ∃ j : Fin 3, x ∈ subschemeChart (inPlane hF) j := by
  have h : (inPlane hF) x ∈ (⨆ j : Fin 3, Proj.basicOpen (homogeneousSubmodule (Fin 3) k) (X j)) := by
    rw [Stacks.ProjectiveSpace.iSup_basicOpen_X_eq_top k (Fin 3)]
    trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 h
  exact ⟨j, hj⟩

/-- The curve has dimension `1`. -/
theorem topologicalKrullDim_curve (hF0 : F ≠ 0) [Nonempty (curve hF)] :
    topologicalKrullDim (curve hF) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
    refine iSup_le fun x ↦ ?_
    obtain ⟨j, hx⟩ := exists_mem_chart hF x
    refine le_trans ?_ (topologicalKrullDim_chart hF hF0 hx).le
    exact iInf_le_of_le ((subschemeChart (inPlane hF) j : Set (curve hF)))
      (iInf_le_of_le (subschemeChart (inPlane hF) j).2 (iInf_le _ hx))
  · obtain ⟨x⟩ := ‹Nonempty (curve hF)›
    obtain ⟨j, hx⟩ := exists_mem_chart hF x
    rw [← topologicalKrullDim_chart hF hF0 hx]
    exact topologicalKrullDim_subspace_le (curve hF) _

end Plane

section Hypersurface

open IndexedProjectiveSpace (grading mem_grading)
open ProjHypersurface (ideal toSpec)

variable {k : Type u} [Field k] {σ : Type u} (ε : σ ≃ Fin 3) {G : MvPolynomial σ k} {d : ℕ}
  (hG : G.IsHomogeneous d)

include hG in
/-- The equation with the variables numbered `0, 1, 2`. -/
lemma isHomogeneous_rename : (rename ε G).IsHomogeneous d := hG.rename_isHomogeneous

/-- Numbering the variables, on the homogeneous coordinate rings. -/
def numberHom : MvPolynomial σ k ⧸ (ideal G hG).toIdeal →+*
    MvPolynomial (Fin 3) k ⧸ (planeIdeal (isHomogeneous_rename ε hG)).toIdeal :=
  Ideal.quotientMap _ (renameEquiv k ε : MvPolynomial σ k →+* MvPolynomial (Fin 3) k) (by
    rw [ProjHypersurface.toIdeal_ideal, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton_self (rename ε G))

lemma numberHom_mk (P : MvPolynomial σ k) :
    numberHom ε hG (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (rename ε P) := rfl

lemma numberHom_bijective : Function.Bijective (numberHom ε hG) := by
  refine ⟨Ideal.quotientMap_injective' ?_, Ideal.quotientMap_surjective (renameEquiv k ε).surjective⟩
  intro P hP
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp (show rename ε P ∈ Ideal.span {rename ε G} from hP)
  refine Ideal.mem_span_singleton.mpr ⟨(renameEquiv k ε).symm Q, ?_⟩
  apply (renameEquiv k ε).injective
  rw [map_mul, AlgEquiv.apply_symm_apply]
  exact hQ

/-- Numbering the variables, as a graded homomorphism. -/
def numberGraded : (ideal G hG).quotientGrading →+*ᵍ
    Stacks.RingTheory.HomogeneousQuotient.quotientGrading (homogeneousSubmodule (Fin 3) k)
      (planeIdeal (isHomogeneous_rename ε hG)) where
  toRingHom := numberHom ε hG
  map_mem := by
    rintro i _ ⟨P, hP, rfl⟩
    exact Stacks.RingTheory.HomogeneousQuotient.quotientGrading_mk_mem _ _
      ((mem_homogeneousSubmodule i _).2 (mem_grading.mp hP).rename_isHomogeneous)

/-- The plane curve is the projective hypersurface. -/
def numberIso : curve (isHomogeneous_rename ε hG) ≅ projHypersurface G hG :=
  have := Proj.isIso_map_of_bijective (numberGraded ε hG) (numberHom_bijective ε hG)
    (Proj.irrelevant_le_map_of_surjective' _ (numberHom_bijective ε hG))
  asIso (Proj.map (numberGraded ε hG)
    (Proj.irrelevant_le_map_of_surjective' _ (numberHom_bijective ε hG)))

lemma inPlane_toSpec :
    inPlane (isHomogeneous_rename ε hG) ≫ projToSpecCoeff k 2 =
      (numberIso ε hG).hom ≫ toSpec G hG := by
  have h1 : projToSpecCoeff k 2 = Proj.toSpecBase (homogeneousSubmodule (Fin 3) k) := by
    rw [projToSpecCoeff, Proj.toSpecBase]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext ?_)
    exact DirectSum.decompose_of_mem_same _ ((mem_homogeneousSubmodule 0 _).2 (isHomogeneous_C _ r))
  rw [h1, inPlane, projQuotientHom, numberIso, asIso_hom,
    Proj.map_toSpecBase (RingHom.id k) _ (fun r ↦ rfl),
    Proj.map_toSpecBase (RingHom.id k) _ (fun r ↦ ?_)]
  change numberHom ε hG (Ideal.Quotient.mk _ (C r)) = _
  rw [numberHom_mk, rename_C]
  rfl

variable (hirr : Irreducible G) (hd : 2 ≤ d)

include hG hirr hd in
/-- A coordinate does not vanish on the curve. -/
lemma mk_X_ne_zero (i : σ) : Ideal.Quotient.mk (ideal G hG).toIdeal (X i) ≠ 0 := by
  intro h
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact X_ne_zero i hQ
  have h2 : (X i : MvPolynomial σ k).totalDegree = 1 := totalDegree_X i
  rw [hQ, totalDegree_mul_of_isDomain hirr.ne_zero hQ0, hG.totalDegree hirr.ne_zero] at h2
  omega

include hirr hd ε in
/-- The curve is integral. -/
theorem isIntegral_hypersurface : IsIntegral (projHypersurface G hG) := by
  have hp : (ideal G hG).toIdeal.IsPrime :=
    (Ideal.span_singleton_prime hirr.ne_zero).2 hirr.prime
  have : IsDomain (MvPolynomial σ k ⧸ (ideal G hG).toIdeal) := Ideal.Quotient.isDomain _
  exact Proj.isIntegral_of_isDomain (HomogeneousIdeal.mk_mem_quotientGrading
    (IndexedProjectiveSpace.X_mem_grading (ε.symm 0))) one_pos (mk_X_ne_zero hG hirr hd _)

include hirr hd ε in
/-- The curve has dimension `1`. -/
theorem topologicalKrullDim_hypersurface : topologicalKrullDim (projHypersurface G hG) = 1 := by
  have := isIntegral_hypersurface ε hG hirr hd
  let e := numberIso ε hG
  have hne : Nonempty (curve (isHomogeneous_rename ε hG)) := by
    obtain ⟨x⟩ : Nonempty (projHypersurface G hG) := inferInstance
    exact ⟨e.inv x⟩
  have hF0 : rename ε G ≠ 0 := fun h ↦
    hirr.ne_zero (rename_injective _ ε.injective (h.trans (map_zero _).symm))
  rw [← topologicalKrullDim_curve (isHomogeneous_rename ε hG) hF0]
  exact (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).symm

include hirr hd ε in
/-- A smooth plane curve is smooth of relative dimension `1`. -/
theorem smoothOfRelativeDimension_toSpec [Smooth (toSpec G hG)] :
    SmoothOfRelativeDimension 1 (toSpec G hG) := by
  have := isIntegral_hypersurface ε hG hirr hd
  refine smoothOfRelativeDimension_of_equidimensional k (toSpec G hG) ?_ 1
    (topologicalKrullDim_hypersurface ε hG hirr hd)
  intro A hA B hB
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hA hB
  rw [hA, hB]

include hirr hd ε in
/-- The genus of a smooth plane curve of degree `d` is `(d - 1) (d - 2) / 2`. -/
theorem genus_toSpec [Smooth (toSpec G hG)] :
    AlgebraicGeometry.genus (toSpec G hG) = (d - 1) * (d - 2) / 2 := by
  have := isIntegral_hypersurface ε hG hirr hd
  have : Finite σ := Finite.of_equiv _ ε.symm
  let e := numberIso ε hG
  have hF := isHomogeneous_rename ε hG
  have hne : Nonempty (curve hF) := by
    obtain ⟨x⟩ : Nonempty (projHypersurface G hG) := inferInstance
    exact ⟨e.inv x⟩
  have hint : IsIntegral (curve hF) := isIntegral_of_isOpenImmersion e.hom
  have hF0 : rename ε G ≠ 0 := fun h ↦
    hirr.ne_zero (rename_injective _ ε.injective (h.trans (map_zero _).symm))
  have hdim : ∀ W ∈ irreducibleComponents (curve hF), topologicalKrullDim W = 1 := by
    intro W hW
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hW
    subst hW
    rw [topologicalKrullDim_univ]
    exact topologicalKrullDim_curve hF hF0
  have hreg : IsRegular (curve hF) := isRegular_of_smooth_over_field (e.hom ≫ toSpec G hG)
  have hno : HasNoEmbeddedPoints (curve hF) :=
    (AlgebraicGeometry.ProjectiveSpectrum.Proj.projectivePlane_isCohenMacaulay_iff_hasNoEmbeddedPoints
      k (inPlane hF) hdim).mp (isCohenMacaulay_of_isRegular hreg)
  let D : PlaneCurveData k :=
    { Z := curve hF, i := inPlane hF, hasNoEmbeddedPoints := hno, equidimensional := hdim
      deg := d, F := rename ε G, isHomogeneous := (mem_homogeneousSubmodule d _).2 hF
      span_eq := idealOfClosedSubscheme_inPlane hF }
  have h1 : AlgebraicGeometry.genus (inPlane hF ≫ projToSpecCoeff k 2) = (d - 1) * (d - 2) / 2 :=
    AlgebraicGeometry.ProjectiveSpectrum.Proj.genus_planeCurve D
  rw [← h1, inPlane_toSpec ε hG]
  refine (genus_baseChange k k e.hom (e.hom ≫ toSpec G hG) (toSpec G hG) ?_).symm
  rw [show Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) by simp]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

variable [IsAlgClosed k]

include hirr hd ε in
/-- Let `n` be a number that is not zero in `k`. The fundamental group of a smooth plane curve of degree
`d` has exactly `n ^ (2 * ((d - 1) (d - 2) / 2))` continuous homomorphisms to a cyclic group of order
`n`. -/
theorem natCard_monoidHom [Smooth (toSpec G hG)] (n : ℕ) (hn : (n : k) ≠ 0) (A : Type u) [CommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] (eA : A ≃* Multiplicative (ZMod n)) (Ω : Type u)
    [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ projHypersurface G hG) :
    Nat.card {ρ : ExposeV.etaleFundamentalGroup Ω s →* A // Continuous ρ} =
      n ^ (2 * ((d - 1) * (d - 2) / 2)) := by
  have := isIntegral_hypersurface ε hG hirr hd
  have : Finite σ := Finite.of_equiv _ ε.symm
  have := smoothOfRelativeDimension_toSpec ε hG hirr hd
  rw [natCard_monoidHom_curve (toSpec G hG) n hn A eA Ω s, genus_toSpec ε hG hirr hd]

include hirr ε in
/-- A smooth plane curve of degree at least `3` is not simply connected. -/
theorem not_isSimplyConnected [Smooth (toSpec G hG)] (h3 : 3 ≤ d) :
    ¬ ExposeXI.IsSimplyConnected (projHypersurface G hG) := by
  intro hsc
  have hd : 2 ≤ d := by omega
  have := isIntegral_hypersurface ε hG hirr hd
  obtain ⟨ℓ, hℓ, hℓk⟩ : ∃ ℓ : ℕ, 2 ≤ ℓ ∧ (ℓ : k) ≠ 0 := by
    by_cases h2 : ((2 : ℕ) : k) = 0
    · refine ⟨3, by omega, fun h ↦ ?_⟩
      have h4 : (1 : k) = ((3 : ℕ) : k) - ((2 : ℕ) : k) := by norm_num
      rw [h, h2, sub_zero] at h4
      exact one_ne_zero h4
    · exact ⟨2, le_rfl, h2⟩
  have : NeZero ℓ := ⟨by omega⟩
  let A := ULift.{u} (Multiplicative (ZMod ℓ))
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨p⟩ : Nonempty (projHypersurface G hG) := inferInstance
  let Ω := AlgebraicClosure ((projHypersurface G hG).residueField p)
  let s : Spec (.of Ω) ⟶ projHypersurface G hG :=
    Spec.map (CommRingCat.ofHom (algebraMap ((projHypersurface G hG).residueField p) Ω)) ≫
      (projHypersurface G hG).fromSpecResidueField p
  have h1 := natCard_monoidHom ε hG hirr hd ℓ hℓk A MulEquiv.ulift Ω s
  have hsub := (ExposeXI.isSimplyConnected_iff_subsingleton Ω s).1 hsc
  have h2 : Nat.card {ρ : ExposeV.etaleFundamentalGroup Ω s →* A // Continuous ρ} ≤ 1 := by
    have : Subsingleton {ρ : ExposeV.etaleFundamentalGroup Ω s →* A // Continuous ρ} :=
      ⟨fun a b ↦ Subtype.ext (MonoidHom.ext fun x ↦ by
        rw [Subsingleton.elim x 1, map_one, map_one])⟩
    exact Finite.card_le_one_iff_subsingleton.2 this
  have h3' : 2 * 1 ≤ (d - 1) * (d - 2) := Nat.mul_le_mul (show 2 ≤ d - 1 by omega) (show 1 ≤ d - 2 by omega)
  have h4 : 1 ≤ (d - 1) * (d - 2) / 2 := by omega
  have h5 : ℓ ^ 1 ≤ ℓ ^ (2 * ((d - 1) * (d - 2) / 2)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [h1] at h2
  rw [pow_one] at h5
  omega

end Hypersurface

end SGA.SGA1.ExposeX.PlaneCurve
