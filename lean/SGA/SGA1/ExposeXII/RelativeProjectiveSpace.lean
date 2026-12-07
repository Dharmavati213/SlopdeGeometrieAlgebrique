/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperBoxes
import SGA.SGA1.ExposeXII.RelativeChartsVanishing

/-!
# SGA 1, XII.4.2: projective space over affine space

Let `A = ℂ[y_t, t ∈ τ]` and `ℙ = Proj A[x₀, …, x_r]`, the projective space over `𝔸^τ`. We construct its charts
(`relCharts : RelativeCharts`) and the generators of the sheaves `𝒪(d)` (`relTwistData`).
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry MvPolynomial HomogeneousLocalization AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace RelativeProjective

open IndexedProjectiveSpace SchemePoints projectiveSpace AnalyticGluing

attribute [local instance] MvPolynomial.gradedAlgebra sectionsAlgebra specOver finitePresentation_sections

section General

variable {σ A : Type} [CommRing A]

/-- The structure map `Proj A[x] ⟶ Spec A`. -/
abbrev toBase (σ A : Type) [CommRing A] : Proj (homogeneousSubmodule σ A) ⟶ Spec (.of A) := projToSpec σ A

@[reassoc]
lemma awayι_projToSpec {t : MvPolynomial σ A} {m : ℕ} (ht : t ∈ grading σ A m) (hm : 0 < m) :
    Proj.awayι _ t ht hm ≫ projToSpec σ A = Spec.map (CommRingCat.ofHom (awayC t)) := by
  rw [projToSpec, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

/-- On `D₊(t)` (`t` homogeneous of positive degree), the structure map `A → Γ(D₊(t), 𝒪)` is `a ↦ a / 1`. -/
lemma awayToSection_comp_awayC {t : MvPolynomial σ A} {m : ℕ} (ht : t ∈ grading σ A m) (hm : 0 < m) :
    (Proj.awayToSection (grading σ A) t).hom.comp (awayC t) =
      ((projToSpec σ A).appLE ⊤ (Proj.basicOpen (grading σ A) t)
        (le_top.trans_eq (projToSpec σ A).preimage_top.symm)).hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom := by
  have e : Proj.basicOpen (grading σ A) t ≤ projToSpec σ A ⁻¹ᵁ ⊤ :=
    le_top.trans_eq (projToSpec σ A).preimage_top.symm
  have h1 : (Proj.basicOpen (grading σ A) t).ι ≫ projToSpec σ A =
      (Proj.basicOpen (grading σ A) t).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (awayC t) ≫ Proj.awayToSection (grading σ A) t) := by
    calc (Proj.basicOpen (grading σ A) t).ι ≫ projToSpec σ A
        = ((Proj.basicOpenIsoSpec _ t ht hm).hom ≫ Proj.awayι _ t ht hm) ≫ projToSpec σ A := by
          rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
      _ = (Proj.basicOpenIsoSpec _ t ht hm).hom ≫ Spec.map (CommRingCat.ofHom (awayC t)) := by
          rw [Category.assoc, awayι_projToSpec]
      _ = _ := by
          rw [Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec, Category.assoc, ← Spec.map_comp]
  have h2 : (Proj.basicOpen (grading σ A) t).toSpecΓ ≫
      Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫ (projToSpec σ A).appLE ⊤ _ e) =
      (Proj.basicOpen (grading σ A) t).ι ≫ projToSpec σ A := by
    rw [Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE,
      Scheme.Opens.toSpecΓ_top, Category.assoc, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id, Scheme.Hom.resLE_comp_ι]
  have := AmpleLift.eq_of_toSpecΓ_SpecMap_eq _ (h2.trans h1).symm
  exact congrArg CommRingCat.Hom.hom this

/-- The chart `D₊(xᵢ)` is affine space over `A` with coordinates `xⱼ / xᵢ` (`j ≠ i`). -/
def chartRingEquiv (i : σ) : MvPolynomial {j // j ≠ i} A ≃+* Γ(Proj (homogeneousSubmodule σ A), stdCover σ A i) :=
  (awayEquiv i (rfl : (X i : MvPolynomial σ A) = X i)).symm.trans
    (Proj.basicOpenIsoAway (grading σ A) (X i) (X_mem_grading i) one_pos).commRingCatIsoToRingEquiv

lemma chartRingEquiv_apply (i : σ) (q : MvPolynomial {j // j ≠ i} A) :
    chartRingEquiv i q = Proj.awayToSection (grading σ A) (X i)
      ((awayEquiv i (rfl : (X i : MvPolynomial σ A) = X i)).symm q) :=
  rfl

lemma chartRingEquiv_X (i : σ) (j : {j // j ≠ i}) :
    chartRingEquiv (A := A) i (X j) = Proj.awayToSection (grading σ A) (X i) (awayX i rfl j.1) := by
  rw [chartRingEquiv_apply, awayEquiv_symm_apply]
  simp [awayHomogenize]
  rfl

lemma chartRingEquiv_C (i : σ) (a : A) :
    chartRingEquiv i (C a) = Proj.awayToSection (grading σ A) (X i) (awayC (X i) a) := by
  rw [chartRingEquiv_apply]
  exact congrArg _ ((RingEquiv.symm_apply_eq _).mpr (awayEquiv_awayC i rfl a).symm)

lemma chartRingEquiv_X_eq_fracSection (i : σ) (j : {j // j ≠ i}) :
    chartRingEquiv (A := A) i (X j) = Proj.fracSection (grading σ A) (X_mem_grading j.1) (X_mem_grading i) _
      le_rfl := by
  rw [chartRingEquiv_X]
  refine Proj.section_ext _ fun x ↦ ?_
  rw [Proj.val_fracSection_apply]
  erw [ProjectiveSpectrum.Proj.awayToSection_apply]
  rw [awayX, Away.val_mk, Localization.mk_eq_mk', Localization.mk_eq_mk', IsLocalization.map_mk']
  simp only [RingHom.id_apply, pow_one]

/-- `D₊(xᵢ) ∩ D₊(xⱼ)` is the basic open set of the coordinate `xⱼ / xᵢ` of `D₊(xᵢ)`. -/
lemma basicOpen_chartRingEquiv_X (i : σ) (j : {j // j ≠ i}) :
    (Proj (homogeneousSubmodule σ A)).basicOpen (chartRingEquiv (A := A) i (X j)) =
      stdCover σ A i ⊓ stdCover σ A j.1 := by
  rw [chartRingEquiv_X_eq_fracSection]
  exact Proj.basicOpen_fracSection _ _ _ _

end General

/-! ### The base `𝔸^τ` -/

section Param

variable (r : ℕ) (τ : Type) [Fintype τ]

/-- Projective space over `𝔸^τ`: `Proj A[x₀, …, x_r]` with `A = ℂ[y_t, t ∈ τ]`. -/
abbrev relProj : Scheme.{0} := Proj (homogeneousSubmodule (Fin (r + 1)) (MvPolynomial τ ℂ))

/-- The projection `ℙʳ × 𝔸^τ ⟶ 𝔸^τ`. -/
abbrev relProjection : relProj r τ ⟶ Spec (polyRing τ) := toBase (Fin (r + 1)) (MvPolynomial τ ℂ)

omit [Fintype τ] in
instance isProper_relProjection : IsProper (relProjection r τ) := by
  rw [relProjection, toBase, ← isoProj_hom_over]
  have h : IsHProjective ((isoProj (Fin (r + 1)) (MvPolynomial τ ℂ)).hom ≫
      ℙ(Fin (r + 1); Spec (.of (MvPolynomial τ ℂ))) ↘ Spec (.of (MvPolynomial τ ℂ))) :=
    ⟨Fin (r + 1), inferInstance, (isoProj (Fin (r + 1)) (MvPolynomial τ ℂ)).hom, inferInstance, rfl⟩
  exact @IsHProjective.isProper _ _ _ h

instance relProjOver : (relProj r τ).Over (Spec (.of ℂ)) :=
  ⟨relProjection r τ ≫ (Spec (polyRing τ) ↘ Spec (.of ℂ))⟩

instance locallyOfFiniteType_relProj : LocallyOfFiniteType (relProj r τ ↘ Spec (.of ℂ)) :=
  inferInstanceAs (LocallyOfFiniteType (relProjection r τ ≫ (Spec (polyRing τ) ↘ Spec (.of ℂ))))

instance isSeparated_relProj : IsSeparated (relProj r τ ↘ Spec (.of ℂ)) :=
  inferInstanceAs (IsSeparated (relProjection r τ ≫ (Spec (polyRing τ) ↘ Spec (.of ℂ))))

instance isOver_relProjection : (relProjection r τ).IsOver (Spec (.of ℂ)) := ⟨rfl⟩

variable {r τ}

omit [Fintype τ] in
/-- The structure map `ℂ → Γ(D₊(t), 𝒪)` is `c ↦ c / 1`. -/
lemma algebraMap_basicOpen {t : MvPolynomial (Fin (r + 1)) (MvPolynomial τ ℂ)} {m : ℕ}
    (ht : t ∈ grading (Fin (r + 1)) (MvPolynomial τ ℂ) m) (hm : 0 < m) (c : ℂ) :
    algebraMap ℂ Γ(relProj r τ, Proj.basicOpen (homogeneousSubmodule (Fin (r + 1)) (MvPolynomial τ ℂ)) t) c =
      Proj.awayToSection (grading (Fin (r + 1)) (MvPolynomial τ ℂ)) t (awayC t (C c)) := by
  have h₁ := congrArg (fun f ↦ f (C c : MvPolynomial τ ℂ)) (awayToSection_comp_awayC (A := MvPolynomial τ ℂ) ht hm)
  refine Eq.trans ?_ h₁.symm
  have h₂ := congrArg (fun f ↦ f.hom c) (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial τ ℂ))))
  have h₃ : structureMap ℂ (X := relProj r τ) (Proj.basicOpen (homogeneousSubmodule (Fin (r + 1)) (MvPolynomial τ ℂ)) t) =
      (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial τ ℂ)))).appTop ≫
        (relProjection r τ).appLE ⊤ _ (le_top.trans_eq (relProjection r τ).preimage_top.symm) := by
    refine congrArg ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ ·) ?_
    exact (Scheme.Hom.comp_appLE (relProjection r τ) (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial τ ℂ))))
      ⊤ _ _)
  change (structureMap ℂ (X := relProj r τ) (Proj.basicOpen (homogeneousSubmodule (Fin (r + 1)) (MvPolynomial τ ℂ)) t)).hom c = _
  rw [h₃]
  exact congrArg ((relProjection r τ).appLE ⊤ _ (le_top.trans_eq (relProjection r τ).preimage_top.symm)).hom h₂.symm

omit [Fintype τ] in
lemma algebraMap_stdCover (i : Fin (r + 1)) (c : ℂ) :
    algebraMap ℂ Γ(relProj r τ, stdCover (Fin (r + 1)) (MvPolynomial τ ℂ) i) c =
      chartRingEquiv (A := MvPolynomial τ ℂ) i (C (C c)) := by
  rw [chartRingEquiv_C]
  exact algebraMap_basicOpen (X_mem_grading i) one_pos c

/-- The chart `D₊(xᵢ)` is affine space with coordinates `xⱼ / xᵢ` (`j ≠ i`) and `y_t`. -/
def relChartEquiv (i : Fin (r + 1)) :
    MvPolynomial ({j // j ≠ i} ⊕ τ) ℂ ≃ₐ[ℂ] Γ(relProj r τ, stdCover (Fin (r + 1)) (MvPolynomial τ ℂ) i) :=
  { (sumAlgEquiv ℂ {j // j ≠ i} τ).toRingEquiv.trans (chartRingEquiv (A := MvPolynomial τ ℂ) i) with
    commutes' := fun c ↦ by
      change chartRingEquiv (A := MvPolynomial τ ℂ) i (sumAlgEquiv ℂ {j // j ≠ i} τ (algebraMap ℂ _ c)) = _
      rw [AlgEquiv.commutes, algebraMap_stdCover]
      rfl }

omit [Fintype τ] in
lemma relChartEquiv_inl (i : Fin (r + 1)) (j : {j // j ≠ i}) :
    relChartEquiv (τ := τ) i (X (Sum.inl j)) = chartRingEquiv (A := MvPolynomial τ ℂ) i (X j) := by
  change chartRingEquiv (A := MvPolynomial τ ℂ) i (sumAlgEquiv ℂ {j // j ≠ i} τ (X (Sum.inl j))) = _
  congr 1
  exact sumAlgEquiv_X_inl _ _ _ j

omit [Fintype τ] in
lemma relChartEquiv_inr (i : Fin (r + 1)) (t : τ) :
    relChartEquiv (τ := τ) i (X (Sum.inr t)) = chartRingEquiv (A := MvPolynomial τ ℂ) i (C (X t)) := by
  change chartRingEquiv (A := MvPolynomial τ ℂ) i (sumAlgEquiv ℂ {j // j ≠ i} τ (X (Sum.inr t))) = _
  congr 1
  exact sumAlgEquiv_X_inr _ _ _ t

/-! ### Points with nonzero homogeneous coordinates -/

/-- Evaluation of a Laurent polynomial with coefficients in `ℂ[y]` at `p ∈ (ℂ*)^σ` and `y ∈ ℂ^τ`. -/
def laurentEvalAt (p : coordTorus (Fin (r + 1))) (y : τ → ℂ) :
    Laurent (Fin (r + 1)) (MvPolynomial τ ℂ) →+* ℂ :=
  (Pi.evalRingHom _ p).comp ((laurentEval (Fin (r + 1))).comp
    (AddMonoidAlgebra.mapRingHom (Fin (r + 1) → ℤ) (MvPolynomial.eval y)))

omit [Fintype τ] in
lemma laurentEvalAt_single (p : coordTorus (Fin (r + 1))) (y : τ → ℂ) (μ : Fin (r + 1) → ℤ) (a : MvPolynomial τ ℂ) :
    laurentEvalAt p y (AddMonoidAlgebra.single μ a) = eval y a * ∏ i, p.1 i ^ μ i := by
  change laurentEval _ (AddMonoidAlgebra.mapRingHom _ _ (AddMonoidAlgebra.single μ a)) p = _
  rw [AddMonoidAlgebra.mapRingHom_single, laurentEval_single]

omit [Fintype τ] in
lemma laurentEvalAt_xPow (p : coordTorus (Fin (r + 1))) (y : τ → ℂ) (k : Fin (r + 1)) (b : ℤ) :
    laurentEvalAt p y (xPow (MvPolynomial τ ℂ) k b) = p.1 k ^ b := by
  rw [xPow, laurentEvalAt_single, map_one, one_mul, Finset.prod_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · simp

omit [Fintype τ] in
lemma sectionToLaurent_awayC (a : MvPolynomial τ ℂ) :
    sectionToLaurent (Fin (r + 1)) (MvPolynomial τ ℂ) (torus (Fin (r + 1)) (MvPolynomial τ ℂ)) le_rfl
      (Proj.awayToSection (grading (Fin (r + 1)) (MvPolynomial τ ℂ)) (prodX _ _ Finset.univ)
        (awayC (prodX _ _ Finset.univ) a)) = AddMonoidAlgebra.single 0 a := by
  erw [sectionToLaurent_awayToSection]
  change awayToLaurent (Fin (r + 1)) (MvPolynomial τ ℂ) Finset.univ (fromZeroRingHom _ _ (algebraMap _ _ a)) = _
  rw [awayToLaurent_fromZeroRingHom]
  change toLaurent (Fin (r + 1)) (MvPolynomial τ ℂ) (C a) = _
  rw [C_apply, toLaurent_monomial, map_zero]

/-- The torus `D₊(∏ᵢ xᵢ)`, as an affine open set. -/
def relTorusChart (r : ℕ) (τ : Type) [Fintype τ] : (relProj r τ).affineOpens :=
  ⟨torus (Fin (r + 1)) (MvPolynomial τ ℂ), Proj.isAffineOpen_basicOpen _ _ (prodX_mem Finset.univ) card_univ_pos⟩

/-- The `ℂ`-point of the torus with coordinates `p ∈ (ℂ*)^σ` and `y ∈ ℂ^τ`. -/
def relTorusPoint (p : coordTorus (Fin (r + 1))) (y : τ → ℂ) :
    Points ℂ Γ(relProj r τ, torus (Fin (r + 1)) (MvPolynomial τ ℂ)) :=
  Points.ofAlgHom
    { ((laurentEvalAt p y).comp (sectionToLaurent (Fin (r + 1)) (MvPolynomial τ ℂ) _ le_rfl)) with
      commutes' := fun c ↦ by
        change laurentEvalAt p y (sectionToLaurent (Fin (r + 1)) (MvPolynomial τ ℂ) _ le_rfl (algebraMap ℂ _ c)) = c
        rw [algebraMap_basicOpen (prodX_mem Finset.univ) card_univ_pos, sectionToLaurent_awayC, laurentEvalAt_single]
        simp }

omit [Fintype τ] in
lemma relTorusPoint_apply (p : coordTorus (Fin (r + 1))) (y : τ → ℂ)
    (a : Γ(relProj r τ, torus (Fin (r + 1)) (MvPolynomial τ ℂ))) :
    relTorusPoint p y a = laurentEvalAt p y (sectionToLaurent (Fin (r + 1)) (MvPolynomial τ ℂ) _ le_rfl a) :=
  rfl

omit [Fintype τ] in
/-- Restriction of `a / 1` from `D₊(xᵢ)` to the torus. -/
lemma map_awayC (i : Fin (r + 1)) (a : MvPolynomial τ ℂ) :
    (relProj r τ).presheaf.map (homOfLE (torus_le_stdCover i)).op (chartRingEquiv (A := MvPolynomial τ ℂ) i (C a)) =
      Proj.awayToSection (grading (Fin (r + 1)) (MvPolynomial τ ℂ)) (prodX _ _ Finset.univ)
        (awayC (prodX _ _ Finset.univ) a) := by
  rw [chartRingEquiv_C]
  have h₁ := congrArg (fun f ↦ f a) (awayToSection_comp_awayC (σ := Fin (r + 1)) (A := MvPolynomial τ ℂ)
    (X_mem_grading i) one_pos)
  have h₂ := congrArg (fun f ↦ f a) (awayToSection_comp_awayC (σ := Fin (r + 1)) (A := MvPolynomial τ ℂ)
    (prodX_mem Finset.univ) card_univ_pos)
  refine (congrArg ((relProj r τ).presheaf.map (homOfLE (torus_le_stdCover i)).op) h₁).trans (Eq.trans ?_ h₂.symm)
  have h₃ := Scheme.Hom.appLE_map (relProjection r τ) (U := ⊤)
    (le_top.trans_eq (relProjection r τ).preimage_top.symm)
    (homOfLE (torus_le_stdCover (A := MvPolynomial τ ℂ) i)).op
  exact congrArg (fun f ↦ f.hom ((Scheme.ΓSpecIso (.of (MvPolynomial τ ℂ))).inv.hom a)) h₃

omit [Fintype τ] in
/-- The value of the coordinate `xⱼ / xᵢ` at a point of the torus is `pⱼ / pᵢ`. -/
lemma relTorusPoint_X (p : coordTorus (Fin (r + 1))) (y : τ → ℂ) (i : Fin (r + 1)) (j : {j // j ≠ i}) :
    relTorusPoint p y ((relProj r τ).presheaf.map (homOfLE (torus_le_stdCover i)).op
      (chartRingEquiv (A := MvPolynomial τ ℂ) i (X j))) = p.1 j.1 / p.1 i := by
  have hx : prodX (Fin (r + 1)) (MvPolynomial τ ℂ) Finset.univ =
      X i * prodX (Fin (r + 1)) (MvPolynomial τ ℂ) (Finset.univ.erase i) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hg : prodX (Fin (r + 1)) (MvPolynomial τ ℂ) (Finset.univ.erase i) ∈
      grading (Fin (r + 1)) (MvPolynomial τ ℂ) (Finset.univ.erase i).card := prodX_mem _
  have h := congrArg (fun f ↦ f (awayX i (rfl : (X i : MvPolynomial (Fin (r + 1)) (MvPolynomial τ ℂ)) = X i) j.1))
    (Proj.awayMap_awayToSection (grading (Fin (r + 1)) (MvPolynomial τ ℂ)) (f := X i) hg hx)
  have hX (k : Fin (r + 1)) : laurentEvalAt p y (toLaurent (Fin (r + 1)) (MvPolynomial τ ℂ) (X k)) = p.1 k := by
    rw [toLaurent_X_eq, laurentEvalAt_xPow, zpow_one]
  have hprod (I : Finset (Fin (r + 1))) :
      laurentEvalAt p y (toLaurent (Fin (r + 1)) (MvPolynomial τ ℂ) (prodX _ _ I)) = ∏ k ∈ I, p.1 k := by
    rw [prodX, map_prod, map_prod]
    exact Finset.prod_congr rfl fun k _ ↦ hX k
  have hinv : laurentEvalAt p y (invX (Fin (r + 1)) (MvPolynomial τ ℂ) Finset.univ) = (∏ k, p.1 k)⁻¹ := by
    have h := congrArg (laurentEvalAt p y) (toLaurent_prodX_mul_invX (σ := Fin (r + 1)) (A := MvPolynomial τ ℂ)
      Finset.univ)
    rw [map_mul, map_one, hprod] at h
    exact eq_inv_of_mul_eq_one_right h
  rw [relTorusPoint_apply, chartRingEquiv_X]
  erw [← h]
  erw [sectionToLaurent_awayToSection]
  rw [awayX]
  erw [awayMap_mk (grading (Fin (r + 1)) (MvPolynomial τ ℂ)) (hg := hg) (hx := hx), awayToLaurent_mk]
  simp only [pow_one, map_mul, hX, hprod, hinv]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi : p.1 i ≠ 0 := p.2 i
  have hne : ∏ k ∈ Finset.univ.erase i, p.1 k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ p.2 k
  field_simp

omit [Fintype τ] in
/-- The value of the coordinate `y_t` at a point of the torus. -/
lemma relTorusPoint_C (p : coordTorus (Fin (r + 1))) (y : τ → ℂ) (i : Fin (r + 1)) (a : MvPolynomial τ ℂ) :
    relTorusPoint p y ((relProj r τ).presheaf.map (homOfLE (torus_le_stdCover i)).op
      (chartRingEquiv (A := MvPolynomial τ ℂ) i (C a))) = eval y a := by
  rw [relTorusPoint_apply, map_awayC, sectionToLaurent_awayC, laurentEvalAt_single]
  simp

/-- The restriction to `D₊(xᵢ)` of a point of the torus, in coordinates. -/
lemma map_relTorusPoint (i : Fin (r + 1)) (p : coordTorus (Fin (r + 1))) (y : τ → ℂ) :
    Points.map (resAlgHom (torus_le_stdCover i)) (relTorusPoint p y) =
      AffineAnalytification.affineSpacePoint (relChartEquiv i) (RelativeCharts.coords i p.1 y) := by
  have h : (Points.map (resAlgHom (torus_le_stdCover i)) (relTorusPoint p y)).toAlgHom.comp
      (relChartEquiv (τ := τ) i).toAlgHom = (AffineAnalytification.affineSpacePoint (relChartEquiv i)
        (RelativeCharts.coords i p.1 y)).toAlgHom.comp (relChartEquiv (τ := τ) i).toAlgHom := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    change relTorusPoint p y ((relProj r τ).presheaf.map (homOfLE (torus_le_stdCover i)).op
      (relChartEquiv (τ := τ) i (X j))) = MvPolynomial.eval (RelativeCharts.coords i p.1 y)
        ((relChartEquiv (τ := τ) i).symm (relChartEquiv (τ := τ) i (X j)))
    rw [AlgEquiv.symm_apply_apply, eval_X]
    rcases j with j | t
    · rw [relChartEquiv_inl]
      exact relTorusPoint_X p y i j
    · rw [relChartEquiv_inr]
      exact (relTorusPoint_C p y i (X t)).trans (eval_X t)
  refine DFunLike.ext _ _ fun a ↦ ?_
  obtain ⟨q, rfl⟩ := (relChartEquiv (τ := τ) i).surjective a
  exact congrArg (fun f ↦ f q) h

/-! ### The charts and the generators of `𝒪(d)` -/

/-- The chart `D₊(xᵢ)`, as an affine open set. -/
def relStdChart (r : ℕ) (τ : Type) (i : Fin (r + 1)) : (relProj r τ).affineOpens :=
  ⟨stdCover (Fin (r + 1)) (MvPolynomial τ ℂ) i, Proj.isAffineOpen_basicOpen _ _ (X_mem_grading i) one_pos⟩

/-- `relChartEquiv i`, with target the sections over `relStdChart r τ i`. -/
abbrev relChartEquiv' (i : Fin (r + 1)) :
    MvPolynomial ({j // j ≠ i} ⊕ τ) ℂ ≃ₐ[ℂ] Γ(relProj r τ, (relStdChart r τ i : (relProj r τ).Opens)) :=
  relChartEquiv i

/-- `relTorusPoint p y`, as a point of the sections over `relTorusChart r τ`. -/
abbrev relTorusPoint' (p : coordTorus (Fin (r + 1))) (y : τ → ℂ) :
    Points ℂ Γ(relProj r τ, (relTorusChart r τ : (relProj r τ).Opens)) :=
  relTorusPoint p y

/-- The charts of `ℙʳ × 𝔸^τ`. -/
def relCharts (r : ℕ) (τ : Type) [Fintype τ] : RelativeCharts (relProj r τ) r τ where
  U := relStdChart r τ
  E i := relChartEquiv' i
  pt p y := chartPoint (relTorusChart r τ) (relTorusPoint' p y)
  chart_pt i p y := by
    refine (affineChart_base_eq_chartPoint_iff _ _ _ _).mpr ?_
    have h : Points.map (resAlgHom (show ((relTorusChart r τ : (relProj r τ).affineOpens) : (relProj r τ).Opens) ≤
        (relStdChart r τ i : (relProj r τ).Opens) from torus_le_stdCover i)) (relTorusPoint' p y) =
        AffineAnalytification.affineSpacePoint (relChartEquiv' i) (RelativeCharts.coords i p.1 y) :=
      map_relTorusPoint i p y
    refine (congrArg (SchemePoints.chart (isAffineOpen (relStdChart r τ i))) h).symm.trans ?_
    exact SchemePoints.chart_map (isAffineOpen (relStdChart r τ i)) (isAffineOpen (relTorusChart r τ)) _ _
  basicOpen_eq i k := by
    refine (congrArg (relProj r τ).basicOpen (relChartEquiv_inl i k)).trans ?_
    exact basicOpen_chartRingEquiv_X i k

/-- `𝒪(d)` on `ℙʳ × 𝔸^τ`. -/
abbrev relTwist (r : ℕ) (τ : Type) (d : ℤ) : (relProj r τ).toLocallyRingedSpace.Modules :=
  projectiveSpace.twist (Fin (r + 1)) (MvPolynomial τ ℂ) d

local notation "𝓛" => projectiveSpace.twistingBundle (Fin (r + 1)) (MvPolynomial τ ℂ)

local notation "𝔇" => projectiveSpace.stdCover (Fin (r + 1)) (MvPolynomial τ ℂ)

/-- The generator of `𝒪(d)` on `D₊(xᵢ)`. -/
def relTwistGen (d : ℤ) (i : Fin (r + 1)) : (𝓛).sectionsAddSubgroup d (𝔇 i) :=
  (𝓛).ofUnit d (projectiveSpace.idx _ (MvPolynomial τ ℂ) i) (V := 𝔇 i) le_rfl 1

/-- The generator of `𝒪(d)` on `D₊(xᵢ)`, as a section of the module. -/
def relTwistGenerator (d : ℤ) (i : Fin (r + 1)) : (relTwist r τ d).presheaf.obj (op (𝔇 i)) :=
  relTwistGen d i

omit [Fintype τ] in
lemma smul_relTwistGenerator (d : ℤ) (i : Fin (r + 1)) (V : Opens (relProj r τ).toPresheafedSpace)
    (hV : V ≤ 𝔇 i) (a : (relProj r τ).presheaf.obj (op V)) :
    a • (relTwist r τ d).presheaf.map (homOfLE hV).op (relTwistGenerator d i) =
      (𝓛).ofUnit d (projectiveSpace.idx _ (MvPolynomial τ ℂ) i) hV a := by
  change a • (𝓛).resHom d hV (relTwistGenerator d i) = _
  refine (congrArg (a • ·) (lineBundle_resHom_ofUnit (𝓛) d
    (projectiveSpace.idx _ (MvPolynomial τ ℂ) i) (V := 𝔇 i) le_rfl hV 1)).trans ?_
  rw [map_one, ← LinearMap.map_smul, smul_eq_mul, mul_one]

omit [Fintype τ] in
lemma bijective_smul_relTwistGenerator (d : ℤ) (i : Fin (r + 1)) (V : Opens (relProj r τ).toPresheafedSpace)
    (hV : V ≤ projectiveSpace.stdCover (Fin (r + 1)) (MvPolynomial τ ℂ) i) :
    Function.Bijective fun a : (relProj r τ).presheaf.obj (op V) ↦
      a • (relTwist r τ d).presheaf.map (homOfLE hV).op (relTwistGenerator d i) := by
  rw [funext (smul_relTwistGenerator d i V hV)]
  exact ((projectiveSpace.twistingBundle (Fin (r + 1)) (MvPolynomial τ ℂ)).unitEquiv
    (n := d) (projectiveSpace.idx _ (MvPolynomial τ ℂ) i) hV).symm.bijective

omit [Fintype τ] in
lemma relTwistGenerator_res_eq (d : ℤ) (k l : Fin (r + 1)) :
    (relTwist r τ d).presheaf.map (homOfLE (inf_le_right : 𝔇 k ⊓ 𝔇 l ≤ 𝔇 l)).op (relTwistGenerator d l) =
      projectiveSpace.transStd (Fin (r + 1)) (MvPolynomial τ ℂ) d k l •
        (relTwist r τ d).presheaf.map (homOfLE inf_le_left).op (relTwistGenerator d k) := by
  rw [smul_relTwistGenerator]
  exact lineBundle_resHom_ofUnit_one (𝓛) d (projectiveSpace.idx _ (MvPolynomial τ ℂ) k)
    (projectiveSpace.idx _ (MvPolynomial τ ℂ) l)

/-- The generators and transition functions of `𝒪(d)`. -/
def relTwistData (r : ℕ) (τ : Type) [Fintype τ] (d : ℤ) : (relCharts r τ).TwistData (relTwist r τ d) d where
  gen i := relTwistGenerator d i
  bij i V hV := bijective_smul_relTwistGenerator d i V hV
  trans k l := projectiveSpace.transStd (Fin (r + 1)) (MvPolynomial τ ℂ) d k l
  gen_res k l := relTwistGenerator_res_eq d k l
  value_trans k l z y h := by
    have hle : ((relTorusChart r τ : (relProj r τ).affineOpens) : (relProj r τ).Opens) ≤
        (relStdChart r τ k : (relProj r τ).Opens) ⊓ (relStdChart r τ l : (relProj r τ).Opens) :=
      le_inf (torus_le_stdCover k) (torus_le_stdCover l)
    refine (value_toScheme_chartPoint (relTorusChart r τ) hle _ (relTorusPoint' z y) h).trans ?_
    change laurentEvalAt z y (sectionToLaurent (Fin (r + 1)) (MvPolynomial τ ℂ) _ le_rfl _) = _
    have h₁ := sectionToLaurent_map (σ := Fin (r + 1)) (A := MvPolynomial τ ℂ) hle le_rfl hle
      (projectiveSpace.transStd (Fin (r + 1)) (MvPolynomial τ ℂ) d k l)
    refine (congrArg (laurentEvalAt z y) (h₁.trans (sectionToLaurent_trans d k l))).trans ?_
    rw [map_mul, laurentEvalAt_xPow, laurentEvalAt_xPow, zpow_neg, div_zpow, div_eq_mul_inv]

end Param

end RelativeProjective

end SGA.SGA1.ExposeXII
