/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.AnalyticSpaceChart
import SGA.Foundations.Analytic.WeierstrassFiniteness
import SGA.Foundations.Analytic.WeierstrassSubspace
import SGA.Foundations.Analytic.Nullstellensatz
import SGA.Foundations.Analytic.FiniteMapCoherence

/-!
# The stalk maps of a finite map of analytic spaces are finite

Let `p : Y → Z(D)` be a morphism over `𝕜` from a `𝕜`-analytic space to a local model `Z(D) ⊆ 𝕜ⁿ`,
with `𝕜` algebraically closed. If `y` is an isolated point of its fibre, then `𝒪_{Y,y}` is a finite
`𝒪_{Z(D),p(y)}`-module (`IsAnalyticSpaceOver.finite_stalkMap`). Hence if a fibre `p⁻¹(x)` is finite
and `Y` is Hausdorff, `∏_{p(y) = x} 𝒪_{Y,y}` is a finite `𝒪_{Z(D),x}`-module
(`IsAnalyticSpaceOver.finite_fiberHom`).

Proof. In a chart of `Y`, `p` is an analytic map `Ψ`. The coordinates of the chart (minus their
values) vanish on the fibre of `Ψ` near the point, so they are nilpotent modulo the maximal ideal of
`Z(D)` by the Nullstellensatz (`isNilpotent_classOf_of_eventually_eq_zero`). The finiteness theorem
`finite_comp_stalkPullback` then applies.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter IsLocalRing

/-- A ring map whose image contains the image of a finite ring map is finite. -/
theorem RingHom.Finite.of_forall_exists {A A' B : Type*} [CommRing A] [CommRing A'] [CommRing B]
    {f : A →+* B} (hf : f.Finite) (g : A' →+* B) (h : ∀ a, ∃ a', g a' = f a) : g.Finite := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra A' B := g.toAlgebra
  have hfin : Module.Finite A B := hf
  obtain ⟨T, hT⟩ := hfin.fg_top
  change Module.Finite A' B
  refine ⟨⟨T, eq_top_iff.mpr fun b _ ↦ ?_⟩⟩
  have hb : b ∈ Submodule.span A (T : Set B) := hT ▸ Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
  | smul a x _ hx =>
    obtain ⟨a', ha'⟩ := h a
    have : a • x = a' • x := by
      change f a * x = g a' * x
      rw [ha']
    rw [this]
    exact Submodule.smul_mem _ _ (hx trivial)

namespace AnalyticGeometry

open LocalModelData

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsAlgClosed 𝕜]

/-- **The stalk map of a morphism of analytic spaces at an isolated point of a fibre is finite**. -/
theorem IsAnalyticSpaceOver.finite_stalkMap {Y : LocallyRingedSpace.{0}} {n : ℕ}
    {D : LocalModelData 𝕜 (Fin n → 𝕜)} {p : Y ⟶ D.toLocallyRingedSpace}
    (hY : IsAnalyticSpaceOver 𝕜 Y (p ≫ D.toSpecField)) (y : Y)
    (hiso : ∀ᶠ y' in 𝓝 y, p.base y' = p.base y → y' = y) : (p.stalkMap y).hom.Finite := by
  obtain ⟨n', D', ι, z₀, Ψ, hΨ, hι, rfl, hΨp, hcl⟩ := hY.exists_chart_map y
  let q := ι ≫ p
  have hΨ₀ := hΨ z₀ (D'.mem_U z₀)
  let mk := Ideal.Quotient.mk (D'.ideal z₀ (D'.mem_U z₀))
  let φ : (analyticPresheaf 𝕜 (Fin n → 𝕜)).stalk (Ψ z₀) →+* D'.Fiber z₀ :=
    mk.comp (stalkPullback Ψ hΨ₀)
  -- the fibre of `Ψ` near `z₀`, as a local model
  let e : Fin n → (Fin n' → 𝕜) → 𝕜 := fun i w ↦ Ψ w i - Ψ z₀ i
  have he (i : Fin n) (w) (hw : w ∈ D'.U) : AnalyticAt 𝕜 (e i) w :=
    (analyticAt_apply_comp (hΨ w hw) i).sub analyticAt_const
  let D'' := D'.addEquations e he
  let z₁ : D''.zeroSet := ⟨z₀, mem_addEquations_zeroSet.mpr ⟨z₀.2, fun i ↦ sub_self _⟩⟩
  have hnil (i : Fin n') : ∃ N : ℕ, mk (germOf (fun w ↦ w i - (z₀ : Fin n' → 𝕜) i)
      ((MvPowerSeries.analyticAt_apply i _).sub analyticAt_const)) ^ N ∈
      (maximalIdeal ((analyticPresheaf 𝕜 (Fin n → 𝕜)).stalk (Ψ z₀))).map φ := by
    have hev : ∀ᶠ w : D''.zeroSet in 𝓝 z₁, (w : Fin n' → 𝕜) i - (z₀ : Fin n' → 𝕜) i = 0 := by
      have hcont : Tendsto (fun w : D''.zeroSet ↦ ι.base (addEquationsPoint w)) (𝓝 z₁)
          (𝓝 (ι.base z₀)) := by
        have h1 : Continuous fun w : D''.zeroSet ↦ ι.base (addEquationsPoint w) :=
          ι.base.hom.continuous.comp (continuous_subtype_val.subtype_mk _)
        exact h1.tendsto z₁
      filter_upwards [hcont.eventually hiso] with w hw
      have hΨw : Ψ w = Ψ z₀ := funext fun i ↦ by
        have := (mem_addEquations_zeroSet.mp w.2).2 i
        exact sub_eq_zero.mp this
      have hpw : p.base (ι.base (addEquationsPoint w)) = p.base (ι.base z₀) := by
        have h1 := hΨp (addEquationsPoint w)
        have h2 := hΨp z₀
        exact Subtype.ext (h1.symm.trans (hΨw.trans h2))
      have := hι.base_open.injective (hw hpw)
      rw [sub_eq_zero]
      exact congrArg (fun v : D'.zeroSet ↦ (v : Fin n' → 𝕜) i) this
    obtain ⟨N, hN⟩ := D''.isNilpotent_classOf_of_eventually_eq_zero z₁
      (fun w ↦ w i - (z₀ : Fin n' → 𝕜) i)
      ((MvPowerSeries.analyticAt_apply i _).sub analyticAt_const) hev
    refine ⟨N, ?_⟩
    rw [classOf, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hN
    have hN' : germOf (fun w ↦ w i - (z₀ : Fin n' → 𝕜) i)
        ((MvPowerSeries.analyticAt_apply i (z₀ : Fin n' → 𝕜)).sub analyticAt_const) ^ N ∈
        D'.ideal z₀ (D'.mem_U z₀) ⊔ Ideal.span (Set.range fun j ↦ germOf (e j)
          (he j z₀ (D'.mem_U z₀))) := by
      have h := addEquations_ideal (D := D') (e := e) (he := he) (z₀ : Fin n' → 𝕜) (D'.mem_U z₀)
      exact h ▸ hN
    rw [← map_pow]
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hN'
    rw [← huv, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]
    have hle : Ideal.span (Set.range fun j ↦ germOf (e j) (he j z₀ (D'.mem_U z₀))) ≤
        ((maximalIdeal ((analyticPresheaf 𝕜 (Fin n → 𝕜)).stalk (Ψ z₀))).map φ).comap mk := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hj : germOf (fun v : Fin n → 𝕜 ↦ v j - Ψ z₀ j)
          ((MvPowerSeries.analyticAt_apply j (Ψ z₀)).sub analyticAt_const) ∈
          maximalIdeal ((analyticPresheaf 𝕜 (Fin n → 𝕜)).stalk (Ψ z₀)) := by
        rw [mem_maximalIdeal_stalk_iff, evalStalk_germOf]
        exact sub_self _
      have h' := Ideal.mem_map_of_mem φ hj
      change mk (germOf (e j) (he j z₀ (D'.mem_U z₀))) ∈ Ideal.map φ (maximalIdeal _)
      have h'' : φ (germOf (fun v : Fin n → 𝕜 ↦ v j - Ψ z₀ j)
          ((MvPowerSeries.analyticAt_apply j (Ψ z₀)).sub analyticAt_const)) =
          mk (germOf (e j) (he j z₀ (D'.mem_U z₀))) := by
        change mk (stalkPullback Ψ hΨ₀ _) = _
        rw [stalkPullback_germOf]
      rw [← h'']
      exact h'
    exact hle hv
  have hφ : φ.Finite := finite_comp_stalkPullback mk Ideal.Quotient.mk_surjective Ψ hΨ₀ hnil
  -- the map of fibres of the local models
  have hfib : (fiberMapOf q z₀).Finite := by
    refine hφ.of_forall_exists _ fun t ↦ ?_
    obtain ⟨G, hG, rfl⟩ := exists_germOf_eq t
    have hG' : AnalyticAt 𝕜 G ((q.base z₀ : D.zeroSet) : Fin n → 𝕜) := hΨp z₀ ▸ hG
    refine ⟨D.classOf (q.base z₀) G hG', (hcl z₀ G hG' hG).trans ?_⟩
    change _ = mk (stalkPullback Ψ hΨ₀ _)
    rw [stalkPullback_germOf]
    rfl
  -- back to the stalks
  have hbij : Function.Bijective (ι.stalkMap z₀).hom :=
    ConcreteCategory.bijective_of_isIso (ι.stalkMap z₀)
  let E := RingEquiv.ofBijective (ι.stalkMap z₀).hom hbij
  have hcomp : (p.stalkMap (ι.base z₀)).hom =
      E.symm.toRingHom.comp ((D'.stalkIso z₀).symm.toRingHom.comp
        ((fiberMapOf q z₀).comp (D.stalkIso (q.base z₀)).toRingHom)) := by
    refine RingHom.ext fun t ↦ ?_
    have h := congrArg (fun k ↦ k.hom t) (LocallyRingedSpace.stalkMap_comp ι p z₀)
    have h₁ : (D.stalkIso (q.base z₀)).symm (D.stalkIso (q.base z₀) t) = t :=
      RingEquiv.symm_apply_apply _ _
    have h₂ : (D'.stalkIso z₀).symm (D'.stalkIso z₀ ((q.stalkMap z₀).hom
        ((D.stalkIso (q.base z₀)).symm (D.stalkIso (q.base z₀) t)))) = (q.stalkMap z₀).hom t :=
      (RingEquiv.symm_apply_apply _ _).trans (congrArg (q.stalkMap z₀).hom h₁)
    refine (E.symm_apply_eq.mpr ?_).symm
    exact h₂.trans h
  rw [hcomp]
  exact (RingHom.Finite.of_surjective _ E.symm.surjective).comp
    ((RingHom.Finite.of_surjective _ (D'.stalkIso z₀).symm.surjective).comp
      (hfib.comp (RingHom.Finite.of_surjective _ (D.stalkIso (q.base z₀)).surjective)))

open LocallyRingedSpace in
/-- If a fibre of `p : Y → Z(D)` is finite and `Y` is Hausdorff, `∏_{p(y) = x} 𝒪_{Y,y}` is a finite
module over `𝒪_{Z(D),x}`. -/
theorem IsAnalyticSpaceOver.finite_fiberHom {Y : LocallyRingedSpace.{0}}
    [T2Space Y.toPresheafedSpace] {n : ℕ}
    {D : LocalModelData 𝕜 (Fin n → 𝕜)} {p : Y ⟶ D.toLocallyRingedSpace}
    (hY : IsAnalyticSpaceOver 𝕜 Y (p ≫ D.toSpecField)) (x : D.toLocallyRingedSpace)
    (hfin : (p.base ⁻¹' {x}).Finite) : (LocallyRingedSpace.fiberHom p x).Finite := by
  have : Finite (p.base ⁻¹' {x}) := hfin
  let _ : Algebra (D.toLocallyRingedSpace.presheaf.stalk x)
    (∀ y : p.base ⁻¹' {x}, Y.presheaf.stalk y.1) := (LocallyRingedSpace.fiberHom p x).toAlgebra
  let _ (y : p.base ⁻¹' {x}) : Algebra (D.toLocallyRingedSpace.presheaf.stalk x)
    (Y.presheaf.stalk y.1) := ((Pi.evalRingHom (fun y : p.base ⁻¹' {x} ↦
      Y.presheaf.stalk y.1) y).comp (LocallyRingedSpace.fiberHom p x)).toAlgebra
  have hmod (y : p.base ⁻¹' {x}) : Module.Finite (D.toLocallyRingedSpace.presheaf.stalk x)
      (Y.presheaf.stalk y.1) := by
    obtain ⟨y, rfl⟩ := y
    have hiso : ∀ᶠ y' in 𝓝 y, p.base y' = p.base y → y' = y := by
      have hcl : IsClosed (p.base ⁻¹' {p.base y} \ {y}) := (hfin.subset Set.sdiff_subset).isClosed
      have hopen := hcl.isOpen_compl.mem_nhds (x := y) (by simp)
      filter_upwards [hopen] with y' hy' he
      by_contra hne
      exact hy' ⟨he, hne⟩
    have h := hY.finite_stalkMap y hiso
    change RingHom.Finite _
    refine h.of_forall_exists _ fun a ↦ ⟨a, ?_⟩
    obtain ⟨W, hW, a, rfl⟩ := D.toLocallyRingedSpace.presheaf.exists_germ_eq a
    rw [RingHom.comp_apply, fiberHom_germ]
    exact (LocallyRingedSpace.stalkMap_germ_apply p W y hW a).symm
  change Module.Finite _ _
  exact Module.Finite.pi

end AnalyticGeometry
