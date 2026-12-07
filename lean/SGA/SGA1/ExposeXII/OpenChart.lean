/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GrauertRemmertNormalCrossings

/-!
# Regular points of analytic spaces: open charts

An `OpenChart` of an analytic space `X` at `x` is an isomorphism from an open subset of `ℂⁿ` to an open subset of `X`, with `x` in its
image.

* `OpenChart.shrink`: the chart can be made smaller.
* `OpenChart.exists_equations`: in a chart, a closed analytic subset is given near `x` by finitely many holomorphic equations.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

/-- A chart of `X` at `x`: near `x`, the space `X` is an open subset of `ℂⁿ`. -/
structure OpenChart {X : LocallyRingedSpace.{0}} (s : X ⟶ specField ℂ) (x : X) where
  n : ℕ
  V : Set (Fin n → ℂ)
  isOpen_V : IsOpen V
  κ : ((AffineSpace.model n).restrictU V isOpen_V).toLocallyRingedSpace ⟶ X
  isOpenImmersion : LocallyRingedSpace.IsOpenImmersion κ
  comp : κ ≫ s = ((AffineSpace.model n).restrictU V isOpen_V).toSpecField
  c : Fin n → ℂ
  mem_V : c ∈ V
  base_c : κ.base (openPoint c mem_V) = x

namespace OpenChart

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {x : X}

/-- A smaller chart. -/
lemma exists_shrink (K : OpenChart s x) {V' : Set (Fin K.n → ℂ)} (hV' : IsOpen V') (hsub : V' ⊆ K.V) :
    ∃ κ' : ((AffineSpace.model K.n).restrictU V' hV').toLocallyRingedSpace ⟶ X, LocallyRingedSpace.IsOpenImmersion κ' ∧
      κ' ≫ s = ((AffineSpace.model K.n).restrictU V' hV').toSpecField ∧
      ∀ z (hz : z ∈ V'), κ'.base (openPoint z hz) = K.κ.base (openPoint (hV := K.isOpen_V) z (hsub hz)) := by
  let j := (LocalModelData.inclusionMap (AffineSpace.model K.n) K.V K.isOpen_V).toHom
  let j' := (LocalModelData.inclusionMap (AffineSpace.model K.n) V' hV').toHom
  have hj : LocallyRingedSpace.IsOpenImmersion j := LocalModelData.isOpenImmersion_inclusion _ _ _
  have hj' : LocallyRingedSpace.IsOpenImmersion j' := LocalModelData.isOpenImmersion_inclusion _ _ _
  have hr : Set.range j'.base ⊆ Set.range j.base := by
    rintro _ ⟨z, rfl⟩
    have hz := LocalModelData.mem_zeroSet_restrictU.mp z.2
    exact ⟨openPoint z.1 (hsub hz.2), rfl⟩
  let m := LocallyRingedSpace.IsOpenImmersion.lift j j' hr
  have hm : m ≫ j = j' := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hmo : LocallyRingedSpace.IsOpenImmersion m := LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have hκ := K.isOpenImmersion
  have hjs : j ≫ (AffineSpace.model K.n).toSpecField = ((AffineSpace.model K.n).restrictU K.V K.isOpen_V).toSpecField :=
    (LocalModelData.isKLinear_iff_comp_toSpecField j).mp (LocalModelData.AnalyticMap.isKLinear_toHom _)
  have hjs' : j' ≫ (AffineSpace.model K.n).toSpecField = ((AffineSpace.model K.n).restrictU V' hV').toSpecField :=
    (LocalModelData.isKLinear_iff_comp_toSpecField j').mp (LocalModelData.AnalyticMap.isKLinear_toHom _)
  refine ⟨m ≫ K.κ, inferInstance, ?_, fun z hz ↦ ?_⟩
  · rw [Category.assoc, K.comp, ← hjs, ← Category.assoc, hm, hjs']
  · have h1 : j.base (m.base (openPoint z hz)) = j.base (openPoint (hV := K.isOpen_V) z (hsub hz)) := base_congr hm _
    have hjinj : Function.Injective j.base := hj.base_open.injective
    exact congrArg K.κ.base (hjinj h1)

/-- In a chart, a closed analytic subset is given near `x` by finitely many holomorphic equations. -/
theorem exists_equations (K : OpenChart s x) {Y : Set X} (hY : IsAnalyticSubset Y) :
    ∃ (k : ℕ) (g : Fin k → (Fin K.n → ℂ) → ℂ), (∀ i, ∀ᶠ z in 𝓝 K.c, AnalyticAt ℂ (g i) z) ∧
      ∀ᶠ z in 𝓝 K.c, ∃ hz : z ∈ K.V, K.κ.base (openPoint (hV := K.isOpen_V) z hz) ∈ Y ↔ ∀ i, g i z = 0 := by
  have hκ := K.isOpenImmersion
  let D := (AffineSpace.model K.n).restrictU K.V K.isOpen_V
  obtain ⟨W, hxW, k, a, ha⟩ := hY x
  let p : D.zeroSet := openPoint K.c K.mem_V
  have hpW : p ∈ (Opens.map K.κ.base).obj W := by
    change K.κ.base (openPoint K.c K.mem_V) ∈ W
    rw [K.base_c]
    exact hxW
  -- the sections are functions near the point
  have hloc (i : Fin k) : ∃ (O : Opens (TopCat.of D.zeroSet)) (_ : p ∈ O) (hO : O ≤ (Opens.map K.κ.base).obj W)
      (g : (Fin K.n → ℂ) → ℂ) (hg : ∀ y : O, AnalyticAt ℂ g ((y : D.zeroSet) : Fin K.n → ℂ)),
        ∀ y : O, (K.κ.c.app (op W) (a i)).1 ⟨y.1, hO y.2⟩ = D.classOf y.1 g (hg y) := by
    obtain ⟨O, hpO, iO, g, hg, hgs⟩ := (K.κ.c.app (op W) (a i)).2 ⟨p, hpW⟩
    exact ⟨O, hpO, iO.le, g, hg, hgs⟩
  choose O hpO hOW g hg hgs using hloc
  -- an open neighbourhood in `ℂⁿ`
  have hnear (i : Fin k) : ∀ᶠ z in 𝓝 K.c, ∃ hz : z ∈ K.V, (openPoint z hz : D.zeroSet) ∈ O i := by
    obtain ⟨O', hO', he⟩ := isOpen_induced_iff.mp (O i).isOpen
    have hcO' : K.c ∈ O' := by
      have h1 : p ∈ (O i : Set D.zeroSet) := hpO i
      rw [← he] at h1
      exact h1
    filter_upwards [hO'.mem_nhds hcO', K.isOpen_V.mem_nhds K.mem_V] with z hz hzV
    refine ⟨hzV, ?_⟩
    have h1 : (openPoint z hzV : D.zeroSet) ∈ (O i : Set D.zeroSet) := by
      rw [← he]
      exact hz
    exact h1
  refine ⟨k, g, fun i ↦ ?_, ?_⟩
  · filter_upwards [hnear i] with z hz
    obtain ⟨hzV, hzO⟩ := hz
    exact hg i ⟨openPoint z hzV, hzO⟩
  · have hW : ∀ᶠ z in 𝓝 K.c, ∃ hz : z ∈ K.V, (openPoint z hz : D.zeroSet) ∈ (Opens.map K.κ.base).obj W := by
      obtain ⟨O', hO', he⟩ := isOpen_induced_iff.mp ((Opens.map K.κ.base).obj W).isOpen
      have hcO' : K.c ∈ O' := by
        have h1 : p ∈ ((Opens.map K.κ.base).obj W : Set D.zeroSet) := hpW
        rw [← he] at h1
        exact h1
      filter_upwards [hO'.mem_nhds hcO', K.isOpen_V.mem_nhds K.mem_V] with z hz hzV
      refine ⟨hzV, ?_⟩
      have h1 : (openPoint z hzV : D.zeroSet) ∈ ((Opens.map K.κ.base).obj W : Set D.zeroSet) := by
        rw [← he]
        exact hz
      exact h1
    filter_upwards [eventually_all.mpr hnear, hW] with z hz hzW
    obtain ⟨hzV, hzW⟩ := hzW
    refine ⟨hzV, (ha _ hzW).trans (forall_congr' fun i ↦ ?_)⟩
    obtain ⟨_, hzO⟩ := hz i
    rw [isUnit_germ_iff K.κ (openPoint z hzV) W hzW (a i), not_not]
    have e := hgs i ⟨openPoint z hzV, hzO⟩
    have e' : D.evalFiber (openPoint z hzV) ((K.κ.c.app (op W) (a i)).1 ⟨openPoint z hzV, hzW⟩) = g i z := by
      refine (congrArg (D.evalFiber (openPoint z hzV)) e).trans ?_
      exact D.evalFiber_classOf (openPoint z hzV) (g i) (hg i ⟨openPoint z hzV, hzO⟩)
    exact iff_of_eq (congrArg (· = (0 : ℂ)) e')

end OpenChart

end SGA.SGA1.ExposeXII
