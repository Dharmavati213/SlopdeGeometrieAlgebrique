/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.AnalyticSpaceChart

/-!
# Germs of sections in a chart, and closed analytic subsets

Let `X` be a locally ringed space and `ι : Z(D) ⟶ X` an open immersion of a local model (a chart).

* `chartStalkEquiv`: the local ring of `X` at a point of the chart is the local ring of the local model.
* `isUnit_germ_iff`: the germ of a section of `𝒪_X` is a unit if and only if its value in the chart is not zero.
* `IsAnalyticSubset Y`: the set `Y` is, locally on `X`, the set of common zeros of finitely many sections of `𝒪_X`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology

namespace AnalyticGeometry

open LocalModelData

section Chart

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {X : LocallyRingedSpace.{0}} {D : LocalModelData 𝕜 E} (ι : D.toLocallyRingedSpace ⟶ X)
  [LocallyRingedSpace.IsOpenImmersion ι]

instance isIso_stalkMap_chart (z : D.zeroSet) : IsIso (ι.stalkMap z) :=
  inferInstanceAs (IsIso (ι.toHom.stalkMap z))

/-- The local ring of `X` at a point of a chart is the local ring of the local model. -/
def chartStalkEquiv (z : D.zeroSet) : X.presheaf.stalk (ι.base z) ≃+* D.Fiber z :=
  (asIso (ι.stalkMap z)).commRingCatIsoToRingEquiv.trans (D.stalkIso z)

/-- The germ of a section of `𝒪_X`, in a chart. -/
lemma chartStalkEquiv_germ (z : D.zeroSet) (W : Opens X) (hz : ι.base z ∈ W) (a : X.presheaf.obj (op W)) :
    chartStalkEquiv ι z (X.presheaf.germ W (ι.base z) hz a) = (ι.c.app (op W) a).1 ⟨z, hz⟩ := by
  have e : ι.stalkMap z (X.presheaf.germ W (ι.base z) hz a) =
      D.presheaf.germ ((Opens.map ι.base).obj W) z hz (ι.c.app (op W) a) :=
    LocallyRingedSpace.stalkMap_germ_apply ι W z hz a
  change D.stalkIso z (ι.stalkMap z (X.presheaf.germ W (ι.base z) hz a)) = _
  rw [e]
  exact stalkIso_germ _ z hz _

/-- The germ of a section of `𝒪_X` is a unit if and only if its value in the chart is not zero. -/
lemma isUnit_germ_iff (z : D.zeroSet) (W : Opens X) (hz : ι.base z ∈ W) (a : X.presheaf.obj (op W)) :
    IsUnit (X.presheaf.germ W (ι.base z) hz a) ↔ D.evalFiber z ((ι.c.app (op W) a).1 ⟨z, hz⟩) ≠ 0 := by
  rw [← isUnit_fiber_iff, ← chartStalkEquiv_germ ι z W hz a]
  exact (MulEquiv.isUnit_map (chartStalkEquiv ι z).toMulEquiv).symm

/-- If the local ring of `X` is a domain, so is the local ring of the chart. -/
lemma isDomain_fiber (z : D.zeroSet) [IsDomain (X.presheaf.stalk (ι.base z))] : IsDomain (D.Fiber z) :=
  (chartStalkEquiv ι z).symm.toMulEquiv.isDomain _

end Chart

/-- A subset of a locally ringed space is *analytic* if it is, locally on `X`, the set of common zeros of finitely many sections
of `𝒪_X`. Such a subset is closed. -/
def IsAnalyticSubset {X : LocallyRingedSpace.{0}} (Y : Set X) : Prop :=
  ∀ x : X, ∃ (W : Opens X) (_ : x ∈ W) (k : ℕ) (a : Fin k → X.presheaf.obj (op W)),
    ∀ (y : X) (hy : y ∈ W), y ∈ Y ↔ ∀ i, ¬ IsUnit (X.presheaf.germ W y hy (a i))

/-- An analytic subset is closed. -/
lemma IsAnalyticSubset.isClosed {X : LocallyRingedSpace.{0}} {Y : Set X} (hY : IsAnalyticSubset Y) : IsClosed Y := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨W, hxW, k, a, ha⟩ := hY x
  have h := (ha x hxW).not.mp hx
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hb : x ∈ X.toRingedSpace.basicOpen (a i) := (X.toRingedSpace.mem_basicOpen (a i) x hxW).mpr hi
  refine Filter.mem_of_superset ((X.toRingedSpace.basicOpen (a i)).isOpen.mem_nhds hb) fun y hy ↦ ?_
  have hyW : y ∈ W := X.toRingedSpace.basicOpen_le (a i) hy
  exact fun hyY ↦ (ha y hyW).mp hyY i ((X.toRingedSpace.mem_basicOpen (a i) y hyW).mp hy)

end AnalyticGeometry
