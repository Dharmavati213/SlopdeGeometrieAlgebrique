/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.LocalModelHom

/-!
# Changes of coordinates and of equations of local models

A local model `Z(D) ⊆ U ⊆ E` depends on its ambient coordinates and on the chosen equations only
up to isomorphism. This file provides the isomorphisms needed to compare local models written in
different coordinates (e.g. `𝕜^{Fin (n+1)}`, used by `AnalyticGeometry.polynomialModel`, and
`𝕜^{Option (Fin n)}`, used by Weierstrass models):

* `LocalModelData.AnalyticMap.ext_toFun`, `LocalModelData.AnalyticMap.comp_eq_id`: analytic maps
  are determined by their underlying maps;
* `LocalModelData.AnalyticMap.ofEquations`: an analytic map pulling back each equation of the
  target to an equation of the source; `LocalModelData.AnalyticMap.ofIdealLE`: the identity of
  the ambient space, when the ideals of the target are contained in those of the source;
* `LocalModelData.isoOfInverse`: mutually inverse analytic maps give an isomorphism of locally
  ringed spaces;
* `LocalModelData.reindex`, `LocalModelData.reindexIso`: a local model in `𝕜^σ` and its copy in
  `𝕜^τ` along a bijection `σ ≃ τ` of the coordinates are isomorphic;
* `LocalModelData.isoOfIdealEq`: two local models in the same open set whose equations generate the
  same ideals at every point (e.g. the same equations listed differently) are isomorphic.

Reference: Grauert–Remmert, *Coherent analytic sheaves*, §1.1 (local models and their morphisms).
-/

universe u

noncomputable section

open CategoryTheory Topology TopologicalSpace Opposite Filter

namespace AnalyticGeometry

namespace LocalModelData

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E E' : Type u}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {D : LocalModelData 𝕜 E} {D' : LocalModelData 𝕜 E'}

namespace AnalyticMap

/-- Analytic maps of local models are determined by their underlying maps. -/
lemma ext_toFun {Φ Ψ : AnalyticMap D' D} (h : Φ.toFun = Ψ.toFun) : Φ = Ψ := by
  cases Φ
  cases Ψ
  subst h
  rfl

/-- A composite of analytic maps whose underlying map is the identity is the identity. -/
lemma comp_eq_id (Ψ : AnalyticMap D' D) (Φ : AnalyticMap D D') (h : ∀ x, Ψ.toFun (Φ.toFun x) = x) :
    Ψ.comp Φ = AnalyticMap.id D :=
  ext_toFun (funext h)

/-- An analytic map `Φ : E' → E` sending `Z(D')` into the ambient open set of `D` and pulling back
each equation of `D` to an equation of `D'` (`D.f i ∘ Φ = D'.f (ι i)`). -/
def ofEquations (Φ : E' → E) (hΦ : ∀ y ∈ D'.zeroSet, AnalyticAt 𝕜 Φ y)
    (hU : ∀ y ∈ D'.zeroSet, Φ y ∈ D.U) (ι : Fin D.k → Fin D'.k)
    (hf : ∀ i z, D.f i (Φ z) = D'.f (ι i) z) : AnalyticMap D' D where
  toFun := Φ
  analyticAt := hΦ
  mapsTo := hU
  mem_ideal y i := by
    rw [stalkPullback_germOf, germOf_congr _ (Eventually.of_forall (hf i))]
    exact Ideal.subset_span ⟨ι i, rfl⟩

@[simp] lemma ofEquations_toFun (Φ : E' → E) (hΦ : ∀ y ∈ D'.zeroSet, AnalyticAt 𝕜 Φ y)
    (hU : ∀ y ∈ D'.zeroSet, Φ y ∈ D.U) (ι : Fin D.k → Fin D'.k)
    (hf : ∀ i z, D.f i (Φ z) = D'.f (ι i) z) : (ofEquations Φ hΦ hU ι hf).toFun = Φ :=
  rfl

/-- The identity of the ambient space `E` is an analytic map `Z(D') → Z(D)` when `Z(D')` lies in
the ambient open set of `D` and the ideal of `D` is contained in that of `D'` at every point of
`Z(D')`. -/
def ofIdealLE {D D' : LocalModelData 𝕜 E} (hU : ∀ y ∈ D'.zeroSet, y ∈ D.U)
    (h : ∀ (y : D'.zeroSet) (hy : (y : E) ∈ D.U), D.ideal y hy ≤ D'.ideal y (D'.mem_U y)) :
    AnalyticMap D' D where
  toFun := _root_.id
  analyticAt _ _ := analyticAt_id
  mapsTo := hU
  mem_ideal y i := by
    rw [stalkPullback_germOf]
    exact h y (hU y y.2) (Ideal.subset_span ⟨i, rfl⟩)

end AnalyticMap

/-- Mutually inverse analytic maps of local models give an isomorphism of locally ringed
spaces. -/
def isoOfInverse (Φ : AnalyticMap D' D) (Ψ : AnalyticMap D D')
    (h₁ : ∀ x, Φ.toFun (Ψ.toFun x) = x) (h₂ : ∀ y, Ψ.toFun (Φ.toFun y) = y) :
    D'.toLocallyRingedSpace ≅ D.toLocallyRingedSpace where
  hom := Φ.toHom
  inv := Ψ.toHom
  hom_inv_id := by
    rw [← AnalyticMap.toHom_comp, AnalyticMap.comp_eq_id Ψ Φ h₂, AnalyticMap.toHom_id]
  inv_hom_id := by
    rw [← AnalyticMap.toHom_comp, AnalyticMap.comp_eq_id Φ Ψ h₁, AnalyticMap.toHom_id]

@[simp] lemma isoOfInverse_hom (Φ : AnalyticMap D' D) (Ψ : AnalyticMap D D')
    (h₁ : ∀ x, Φ.toFun (Ψ.toFun x) = x) (h₂ : ∀ y, Ψ.toFun (Φ.toFun y) = y) :
    (isoOfInverse Φ Ψ h₁ h₂).hom = Φ.toHom :=
  rfl

@[simp] lemma isoOfInverse_inv (Φ : AnalyticMap D' D) (Ψ : AnalyticMap D D')
    (h₁ : ∀ x, Φ.toFun (Ψ.toFun x) = x) (h₂ : ∀ y, Ψ.toFun (Φ.toFun y) = y) :
    (isoOfInverse Φ Ψ h₁ h₂).inv = Ψ.toHom :=
  rfl

/-- Two local models in the same ambient space, with the same zero set, whose equations generate
the same ideal at every point of the zero set, are isomorphic, by the identity of the ambient
space. -/
def isoOfIdealEq {D D' : LocalModelData 𝕜 E} (hZ : D'.zeroSet = D.zeroSet)
    (h : ∀ (y : E) (hy : y ∈ D.U) (hy' : y ∈ D'.U), y ∈ D.zeroSet →
      D.ideal y hy = D'.ideal y hy') :
    D'.toLocallyRingedSpace ≅ D.toLocallyRingedSpace :=
  isoOfInverse
    (AnalyticMap.ofIdealLE (fun y hy ↦ (hZ ▸ hy : y ∈ D.zeroSet).1)
      fun y hy ↦ (h y hy (D'.mem_U y) (hZ ▸ y.2)).le)
    (AnalyticMap.ofIdealLE (fun y hy ↦ (hZ.symm ▸ hy : y ∈ D'.zeroSet).1)
      fun y hy ↦ (h y (D.mem_U y) hy y.2).ge)
    (fun _ ↦ rfl) fun _ ↦ rfl

/-! ### Reindexing the coordinates -/

section Reindex

variable {σ τ : Type u} [Fintype σ] [Fintype τ] (D : LocalModelData 𝕜 (σ → 𝕜)) (e : σ ≃ τ)

omit [CompleteSpace 𝕜] in
lemma analyticAt_reindexCoordinates (y : τ → 𝕜) :
    AnalyticAt 𝕜 (fun z : τ → 𝕜 ↦ (z ∘ e : σ → 𝕜)) y :=
  AnalyticAt.pi fun i ↦ (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : τ ↦ 𝕜) (e i)).analyticAt y

omit [CompleteSpace 𝕜] [Fintype σ] [Fintype τ] in
lemma continuous_reindexCoordinates : Continuous fun z : τ → 𝕜 ↦ (z ∘ e : σ → 𝕜) :=
  continuous_pi fun i ↦ continuous_apply (e i)

/-- The local model `D` written in the coordinates `τ ≃ σ`: the ambient open set and the equations
are composed with `𝕜^τ → 𝕜^σ`, `y ↦ y ∘ e`. -/
def reindex : LocalModelData 𝕜 (τ → 𝕜) where
  U := (fun y : τ → 𝕜 ↦ (y ∘ e : σ → 𝕜)) ⁻¹' D.U
  isOpen_U := D.isOpen_U.preimage (continuous_reindexCoordinates e)
  k := D.k
  f i y := D.f i (y ∘ e)
  analyticAt_f i y hy := AnalyticAt.comp (g := D.f i) (f := fun z : τ → 𝕜 ↦ (z ∘ e : σ → 𝕜))
    (D.analyticAt_f i _ hy) (analyticAt_reindexCoordinates e y)

variable {D e}

omit [CompleteSpace 𝕜] in
lemma mem_reindex_zeroSet {y : τ → 𝕜} : y ∈ (D.reindex e).zeroSet ↔ (y ∘ e : σ → 𝕜) ∈ D.zeroSet :=
  Iff.rfl

variable (D e)

/-- The analytic map `Z(D.reindex e) → Z(D)`, `y ↦ y ∘ e`. -/
def reindexMap : AnalyticMap (D.reindex e) D :=
  AnalyticMap.ofEquations (fun y : τ → 𝕜 ↦ (y ∘ e : σ → 𝕜))
    (fun y _ ↦ analyticAt_reindexCoordinates e y) (fun _ hy ↦ hy.1) _root_.id fun _ _ ↦ rfl

/-- The analytic map `Z(D) → Z(D.reindex e)`, `x ↦ x ∘ e⁻¹`. -/
def reindexInvMap : AnalyticMap D (D.reindex e) :=
  AnalyticMap.ofEquations (fun x : σ → 𝕜 ↦ (x ∘ e.symm : τ → 𝕜))
    (fun y _ ↦ analyticAt_reindexCoordinates e.symm y)
    (fun x hx ↦ by
      change ((x ∘ e.symm) ∘ e : σ → 𝕜) ∈ D.U
      simpa [Function.comp_def] using hx.1)
    _root_.id fun i z ↦ by
      change D.f i ((z ∘ e.symm) ∘ e) = D.f i z
      congr 1
      funext j
      simp

/-- A local model is isomorphic to its copy in reindexed coordinates. -/
def reindexIso : (D.reindex e).toLocallyRingedSpace ≅ D.toLocallyRingedSpace :=
  isoOfInverse (D.reindexMap e) (D.reindexInvMap e)
    (fun x ↦ by
      change ((x ∘ e.symm) ∘ e : σ → 𝕜) = x
      funext j
      simp)
    fun y ↦ by
      change ((y ∘ e) ∘ e.symm : τ → 𝕜) = y
      funext j
      simp

@[simp] lemma reindexIso_hom : (D.reindexIso e).hom = (D.reindexMap e).toHom :=
  rfl

@[simp] lemma reindexIso_inv : (D.reindexIso e).inv = (D.reindexInvMap e).toHom :=
  rfl

end Reindex

end LocalModelData

end AnalyticGeometry
