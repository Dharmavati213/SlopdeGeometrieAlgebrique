/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProjectiveChartData
import SGA.SGA1.ExposeXII.GAGAAffineSpace
import SGA.Foundations.Projective.CurveProjectiveChart

/-!
# SGA 1, Exposé XII, 4.3 on `ℙⁿ`: the algebraic side of the charts

On `ℙ(σ)_ℂ = Proj ℂ[xᵢ : i ∈ σ]` with its `ℂ`-structure `Proj ℂ[x] → Spec ℂ`
(`projectiveSpaceOverC'`), we record:

* the structure map `ℂ → Γ(D₊(t), 𝒪)` is `c ↦ c / 1` (`ProjectiveChart.awayToSection_awayC`);
* the standard chart `D₊(xᵢ)` is affine space: `chartEquiv i : ℂ[yⱼ, j ≠ i] ≃ₐ[ℂ] Γ(D₊(xᵢ), 𝒪)`,
  `yⱼ ↦ xⱼ / xᵢ` (EGA II 2.3.1, through the dehomogenization `awayEquiv`), and
  `D₊(xᵢ) ∩ D₊(xⱼ)` is the basic open of `xⱼ / xᵢ` (`basicOpen_chartEquiv_X`);
* a point `p` of the torus `(ℂ*)^σ` is a `ℂ`-point of `D₊(x₀ ⋯ xₙ)` (`torusPoint p`: evaluate the
  Laurent polynomial of a section at `p`), whose restriction to `D₊(xᵢ)` has coordinates
  `pⱼ / pᵢ` (`map_torusPoint`).

These are the algebraic inputs of `GAGAProjectiveChart.lean`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry MvPolynomial
  HomogeneousLocalization

namespace SGA.SGA1.ExposeXII

namespace ProjectiveChart

open IndexedProjectiveSpace SchemePoints projectiveSpace AnalyticGeometry

attribute [local instance] MvPolynomial.gradedAlgebra sectionsAlgebra

variable {σ : Type}

/-! ### The structure map on basic opens -/

@[reassoc]
lemma awayι_projToSpec {t : MvPolynomial σ ℂ} {m : ℕ} (ht : t ∈ grading σ ℂ m) (hm : 0 < m) :
    Proj.awayι _ t ht hm ≫ projToSpec σ ℂ = Spec.map (CommRingCat.ofHom (awayC t)) := by
  rw [projToSpec, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

/-- On `D₊(t)` (`t` homogeneous of positive degree), the structure map `ℂ → Γ(D₊(t), 𝒪)` is
`c ↦ c / 1`. -/
lemma awayToSection_comp_awayC {t : MvPolynomial σ ℂ} {m : ℕ} (ht : t ∈ grading σ ℂ m)
    (hm : 0 < m) :
    (Proj.awayToSection (grading σ ℂ) t).hom.comp (awayC t) =
      ((projToSpec σ ℂ).appLE ⊤ (Proj.basicOpen (grading σ ℂ) t)
        (le_top.trans_eq (projToSpec σ ℂ).preimage_top.symm)).hom.comp
          (Scheme.ΓSpecIso (.of ℂ)).inv.hom := by
  have e : Proj.basicOpen (grading σ ℂ) t ≤ projToSpec σ ℂ ⁻¹ᵁ ⊤ :=
    le_top.trans_eq (projToSpec σ ℂ).preimage_top.symm
  have h1 : (Proj.basicOpen (grading σ ℂ) t).ι ≫ projToSpec σ ℂ =
      (Proj.basicOpen (grading σ ℂ) t).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (awayC t) ≫ Proj.awayToSection (grading σ ℂ) t) := by
    calc (Proj.basicOpen (grading σ ℂ) t).ι ≫ projToSpec σ ℂ
        = ((Proj.basicOpenIsoSpec _ t ht hm).hom ≫ Proj.awayι _ t ht hm) ≫
            projToSpec σ ℂ := by
          rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
      _ = (Proj.basicOpenIsoSpec _ t ht hm).hom ≫ Spec.map (CommRingCat.ofHom (awayC t)) := by
          rw [Category.assoc, awayι_projToSpec]
      _ = _ := by
          rw [Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec, Category.assoc, ← Spec.map_comp]
  have h2 : (Proj.basicOpen (grading σ ℂ) t).toSpecΓ ≫
      Spec.map ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (projToSpec σ ℂ).appLE ⊤ _ e) =
      (Proj.basicOpen (grading σ ℂ) t).ι ≫ projToSpec σ ℂ := by
    rw [Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE,
      Scheme.Opens.toSpecΓ_top, Category.assoc, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id, Scheme.Hom.resLE_comp_ι]
  have := AmpleLift.eq_of_toSpecΓ_SpecMap_eq _ (h2.trans h1).symm
  exact congrArg CommRingCat.Hom.hom this

/-- The structure map `ℂ → Γ(D₊(t), 𝒪)` of `ℙ(σ)` is `c ↦ c / 1`. -/
lemma algebraMap_basicOpen {t : MvPolynomial σ ℂ} {m : ℕ} (ht : t ∈ grading σ ℂ m) (hm : 0 < m)
    (c : ℂ) :
    algebraMap ℂ Γ(Proj (homogeneousSubmodule σ ℂ), Proj.basicOpen _ t) c =
      Proj.awayToSection (grading σ ℂ) t (awayC t c) :=
  (congrArg (fun f ↦ f c) (awayToSection_comp_awayC ht hm)).symm

/-! ### The standard charts `D₊(xᵢ)` -/

lemma X_mem_homogeneousSubmodule (i : σ) : (X i : MvPolynomial σ ℂ) ∈ homogeneousSubmodule σ ℂ 1 :=
  X_mem_grading i

/-- The standard chart `D₊(xᵢ)` of `ℙ(σ)`, as an affine open. -/
def stdChart (i : σ) : (Proj (homogeneousSubmodule σ ℂ)).affineOpens :=
  ⟨stdCover σ ℂ i, Proj.isAffineOpen_basicOpen _ _ (X_mem_homogeneousSubmodule i) one_pos⟩

/-- EGA II 2.3.1: the standard chart `D₊(xᵢ)` is the affine space with coordinates `xⱼ / xᵢ`
(`j ≠ i`): `ℂ[yⱼ, j ≠ i] ≃ₐ[ℂ] Γ(D₊(xᵢ), 𝒪)`, `yⱼ ↦ xⱼ / xᵢ`. -/
def chartEquiv (i : σ) :
    MvPolynomial {j // j ≠ i} ℂ ≃ₐ[ℂ] Γ(Proj (homogeneousSubmodule σ ℂ), stdCover σ ℂ i) :=
  { (awayEquiv i (rfl : (X i : MvPolynomial σ ℂ) = X i)).symm.trans
      (Proj.basicOpenIsoAway (grading σ ℂ) (X i) (X_mem_grading i)
        one_pos).commRingCatIsoToRingEquiv
    with
    commutes' := fun c ↦ by
      change Proj.awayToSection (grading σ ℂ) (X i)
        ((awayEquiv i (rfl : (X i : MvPolynomial σ ℂ) = X i)).symm (algebraMap ℂ _ c)) = _
      rw [algebraMap_basicOpen (X_mem_grading i) one_pos, MvPolynomial.algebraMap_eq]
      exact congrArg _ ((RingEquiv.symm_apply_eq _).mpr (awayEquiv_awayC i rfl c).symm) }

lemma chartEquiv_apply (i : σ) (q : MvPolynomial {j // j ≠ i} ℂ) :
    chartEquiv i q = Proj.awayToSection (grading σ ℂ) (X i)
      ((awayEquiv i (rfl : (X i : MvPolynomial σ ℂ) = X i)).symm q) := rfl

lemma chartEquiv_X (i : σ) (j : {j // j ≠ i}) :
    chartEquiv i (X j) = Proj.awayToSection (grading σ ℂ) (X i) (awayX i rfl j.1) := by
  rw [chartEquiv_apply, awayEquiv_symm_apply]
  simp [awayHomogenize]
  rfl

/-- `xⱼ / xᵢ` is `Proj.fracSection`. -/
lemma chartEquiv_X_eq_fracSection (i : σ) (j : {j // j ≠ i}) :
    chartEquiv i (X j) = Proj.fracSection (grading σ ℂ) (X_mem_grading j.1) (X_mem_grading i) _
      le_rfl := by
  rw [chartEquiv_X]
  refine Proj.section_ext _ fun x ↦ ?_
  rw [Proj.val_fracSection_apply]
  erw [ProjectiveSpectrum.Proj.awayToSection_apply]
  rw [awayX, Away.val_mk, Localization.mk_eq_mk', Localization.mk_eq_mk', IsLocalization.map_mk']
  simp only [RingHom.id_apply, pow_one]

/-- `D₊(xᵢ) ∩ D₊(xⱼ)` is the basic open of the coordinate `xⱼ / xᵢ` of `D₊(xᵢ)`. -/
lemma basicOpen_chartEquiv_X (i : σ) (j : {j // j ≠ i}) :
    (Proj (homogeneousSubmodule σ ℂ)).basicOpen (chartEquiv i (X j)) =
      stdCover σ ℂ i ⊓ stdCover σ ℂ j.1 := by
  rw [chartEquiv_X_eq_fracSection]
  exact Proj.basicOpen_fracSection _ _ _ _

/-! ### Points of the torus -/

variable [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- The torus `D₊(∏ᵢ xᵢ)`, as an affine open. -/
def torusChart : (Proj (homogeneousSubmodule σ ℂ)).affineOpens :=
  ⟨torus σ ℂ, Proj.isAffineOpen_basicOpen _ _ (prodX_mem Finset.univ) card_univ_pos⟩

/-- A section over the torus is `c / 1` for `c ∈ ℂ` iff its Laurent polynomial is `c`. -/
lemma sectionToLaurent_algebraMap (c : ℂ) :
    sectionToLaurent σ ℂ (torus σ ℂ) le_rfl (algebraMap ℂ _ c) = AddMonoidAlgebra.single 0 c := by
  rw [algebraMap_basicOpen (prodX_mem (σ := σ) (A := ℂ) Finset.univ) card_univ_pos]
  erw [sectionToLaurent_awayToSection]
  change awayToLaurent σ ℂ Finset.univ (fromZeroRingHom _ _ (algebraMap ℂ _ c)) = _
  rw [awayToLaurent_fromZeroRingHom]
  change toLaurent σ ℂ (C c) = _
  rw [C_apply, toLaurent_monomial, map_zero]

/-- The `ℂ`-point of the torus `D₊(∏ᵢ xᵢ)` at `p ∈ (ℂ*)^σ`: the value at `p` of the Laurent
polynomial of a section. -/
def torusPoint (p : coordTorus σ) : Points ℂ Γ(Proj (homogeneousSubmodule σ ℂ), torus σ ℂ) :=
  Points.ofAlgHom
    { ((Pi.evalRingHom _ p).comp ((laurentEval σ).comp (sectionToLaurent σ ℂ _ le_rfl))) with
      commutes' := fun c ↦ by
        change laurentEval σ (sectionToLaurent σ ℂ _ le_rfl (algebraMap ℂ _ c)) p = c
        rw [sectionToLaurent_algebraMap, laurentEval_single]
        simp }

lemma torusPoint_apply (p : coordTorus σ) (a : Γ(Proj (homogeneousSubmodule σ ℂ), torus σ ℂ)) :
    torusPoint p a = laurentEval σ (sectionToLaurent σ ℂ _ le_rfl a) p := rfl

omit [DecidableEq σ] [Nonempty σ] in
lemma laurentEval_toLaurent_X (p : coordTorus σ) (k : σ) :
    laurentEval σ (toLaurent σ ℂ (X k)) p = (p : σ → ℂ) k := by
  classical
  rw [toLaurent_X, laurentEval_single, one_mul]
  rw [Finset.prod_eq_single k (fun l _ hl ↦ by simp [hl]) (by simp)]
  simp

omit [DecidableEq σ] [Nonempty σ] in
lemma laurentEval_toLaurent_prodX (p : coordTorus σ) (I : Finset σ) :
    laurentEval σ (toLaurent σ ℂ (prodX σ ℂ I)) p = ∏ k ∈ I, (p : σ → ℂ) k := by
  rw [prodX, map_prod, map_prod, Finset.prod_apply]
  exact Finset.prod_congr rfl fun k _ ↦ laurentEval_toLaurent_X p k

omit [Nonempty σ] in
lemma laurentEval_invX_univ (p : coordTorus σ) :
    laurentEval σ (invX σ ℂ Finset.univ) p = (∏ k, (p : σ → ℂ) k)⁻¹ := by
  have h := congrArg (fun ℓ ↦ laurentEval σ ℓ p) (toLaurent_prodX_mul_invX (A := ℂ) Finset.univ)
  simp only [map_mul, Pi.mul_apply, map_one, Pi.one_apply, laurentEval_toLaurent_prodX] at h
  exact (eq_inv_of_mul_eq_one_right h)

/-- The value at a point of the torus of the coordinate `xⱼ / xᵢ` is `pⱼ / pᵢ`. -/
lemma torusPoint_chartEquiv_X (p : coordTorus σ) (i : σ) (j : {j // j ≠ i}) :
    torusPoint p ((Proj (homogeneousSubmodule σ ℂ)).presheaf.map
      (homOfLE (torus_le_stdCover i)).op (chartEquiv i (X j))) =
        (p : σ → ℂ) j.1 / (p : σ → ℂ) i := by
  have hx : prodX σ ℂ Finset.univ = X i * prodX σ ℂ (Finset.univ.erase i) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hg : prodX σ ℂ (Finset.univ.erase i) ∈ grading σ ℂ (Finset.univ.erase i).card :=
    prodX_mem _
  have h := congrArg (fun f ↦ f (awayX i (rfl : (X i : MvPolynomial σ ℂ) = X i) j.1))
    (Proj.awayMap_awayToSection (grading σ ℂ) (f := X i) hg hx)
  rw [torusPoint_apply, chartEquiv_X]
  erw [← h]
  erw [sectionToLaurent_awayToSection]
  rw [awayX]
  erw [awayMap_mk (grading σ ℂ) (hg := hg) (hx := hx), awayToLaurent_mk]
  simp only [pow_one, map_mul, Pi.mul_apply, laurentEval_toLaurent_X, laurentEval_toLaurent_prodX,
    laurentEval_invX_univ]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi : (p : σ → ℂ) i ≠ 0 := p.2 i
  have hne : ∏ k ∈ Finset.univ.erase i, (p : σ → ℂ) k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ p.2 k
  field_simp

/-- The coordinates `(pⱼ / pᵢ)_{j ≠ i}` of a point `p` of the torus in the chart `D₊(xᵢ)`. -/
def chartCoords (i : σ) (p : coordTorus σ) : {j // j ≠ i} → ℂ :=
  fun j ↦ (p : σ → ℂ) j.1 / (p : σ → ℂ) i

/-- The restriction to `D₊(xᵢ)` of the `ℂ`-point `p` of the torus is the point with coordinates
`(pⱼ / pᵢ)_{j ≠ i}`. -/
lemma map_torusPoint (i : σ) (p : coordTorus σ) :
    Points.map (resAlgHom (torus_le_stdCover i)) (torusPoint p) =
      AffineAnalytification.affineSpacePoint (chartEquiv i) (chartCoords i p) := by
  have h : (Points.map (resAlgHom (torus_le_stdCover i)) (torusPoint p)).toAlgHom.comp
      (chartEquiv i).toAlgHom = (AffineAnalytification.affineSpacePoint (chartEquiv i)
        (chartCoords i p)).toAlgHom.comp (chartEquiv i).toAlgHom := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    change torusPoint p ((Proj (homogeneousSubmodule σ ℂ)).presheaf.map
      (homOfLE (torus_le_stdCover i)).op (chartEquiv i (X j))) =
        MvPolynomial.eval (chartCoords i p) ((chartEquiv i).symm (chartEquiv i (X j)))
    rw [AlgEquiv.symm_apply_apply, eval_X]
    exact torusPoint_chartEquiv_X p i j
  refine DFunLike.ext _ _ fun a ↦ ?_
  obtain ⟨q, rfl⟩ := (chartEquiv i).surjective a
  exact congrArg (fun f ↦ f q) h

end ProjectiveChart

end SGA.SGA1.ExposeXII
