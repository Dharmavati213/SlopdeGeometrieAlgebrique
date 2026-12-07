/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.LocalHomeomorphSpace
import SGA.Foundations.Analytic.LocalModelSections
import SGA.Foundations.Analytic.UniversalProperty

/-!
# Charts of analytic spaces on which given sections are analytic functions

Let `(X, s)` be a `𝕜`-analytic space, `x ∈ W ⊆ X` and `aₖ` finitely many sections of `𝒪_X` over `W`.
There is a chart `ι : Z(D) → X` at `x` with image in `W`, on which the `aₖ` are the classes of
functions `cₖ` analytic on the ambient open set of `D`
(`IsAnalyticSpaceOver.exists_chart_sections`).

For a morphism `p : Y → Z(D)` over `𝕜` to a local model `Z(D) ⊆ 𝕜ⁿ`, this gives a chart of `Y` on
which `p` is the restriction of an analytic map `Ψ` of the ambient spaces
(`IsAnalyticSpaceOver.exists_chart_map`): `p^* [G] = [G ∘ Ψ]` on germs.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter

namespace AnalyticGeometry

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

open LocalModelData

/-- **Charts adapted to finitely many sections**: at a point `x` of a `𝕜`-analytic space, given
finitely many sections `aₖ` over `W ∋ x`, there is a chart with image in `W` on which the `aₖ` are
classes of functions analytic on the whole ambient open set. -/
theorem IsAnalyticSpaceOver.exists_chart_sections {X : LocallyRingedSpace.{0}}
    {s : X ⟶ specField 𝕜} (hX : IsAnalyticSpaceOver 𝕜 X s) {x : X} {W : Opens X} (hx : x ∈ W)
    {κ : Type} [Finite κ] (a : κ → X.presheaf.obj (op W)) :
    ∃ (n : ℕ) (D : LocalModelData 𝕜 (Fin n → 𝕜)) (ι : D.toLocallyRingedSpace ⟶ X)
      (d : D.zeroSet) (c : κ → (Fin n → 𝕜) → 𝕜)
      (hc : ∀ k, ∀ z ∈ D.U, AnalyticAt 𝕜 (c k) z) (hW : ∀ z : D.zeroSet, ι.base z ∈ W),
      LocallyRingedSpace.IsOpenImmersion ι ∧ ι.base d = x ∧ ι ≫ s = D.toSpecField ∧
        ∀ (k : κ) (z : D.zeroSet),
          (ι.c.app (op W) (a k)).1 ⟨z, hW z⟩ = D.classOf z (c k) (hc k z (D.mem_U z)) := by
  obtain ⟨n, D₁, ι₁, hι₁, ⟨d₁, rfl⟩, hs₁⟩ := hX.exists_isOpenImmersion x
  -- represent the sections near `d₁`
  have hrep (k : κ) := exists_classOf_eq (D := D₁) (ι₁.c.app (op W) (a k)) ⟨d₁, hx⟩
  choose V hdV c hc hcV using hrep
  choose U hU hUV using fun k ↦ exists_isOpen_preimage_eq (D := D₁) (V k)
  obtain ⟨U₀, hU₀, hUW⟩ := exists_isOpen_preimage_eq (D := D₁) ((Opens.map ι₁.base).obj W)
  -- the functions are analytic near `d₁`
  have han : ∀ᶠ z in 𝓝 (d₁ : Fin n → 𝕜), ∀ k, AnalyticAt 𝕜 (c k) z :=
    eventually_all.mpr fun k ↦ (hc k d₁ (hdV k)).eventually_analyticAt
  obtain ⟨U₁, hU₁, hU₁o, hdU₁⟩ := eventually_nhds_iff.mp han
  let U' : Set (Fin n → 𝕜) := U₁ ∩ (U₀ ∩ ⋂ k, U k)
  have hU' : IsOpen U' := hU₁o.inter (hU₀.inter (isOpen_iInter_of_finite hU))
  have hdU' : (d₁ : Fin n → 𝕜) ∈ U' := by
    refine ⟨hdU₁, (hUW d₁).mp hx, Set.mem_iInter.mpr fun k ↦ (hUV k d₁).mp (hdV k)⟩
  let D := D₁.restrictU U' hU'
  let j := (inclusionMap D₁ U' hU').toHom
  have hj : LocallyRingedSpace.IsOpenImmersion j := isOpenImmersion_inclusion D₁ U' hU'
  let d : D.zeroSet := ⟨d₁, mem_zeroSet_restrictU.mpr ⟨d₁.2, hdU'⟩⟩
  have hmem (z : D.zeroSet) : (z : Fin n → 𝕜) ∈ U' := (mem_zeroSet_restrictU.mp z.2).2
  have hW (z : D.zeroSet) : (j ≫ ι₁).base z ∈ W :=
    (hUW ((inclusionMap D₁ U' hU').pointMap z)).mpr (hmem z).2.1
  refine ⟨n, D, j ≫ ι₁, d, c, fun k z hz ↦ hU₁ z hz.2.1 k, hW, inferInstance, rfl, ?_,
    fun k z ↦ ?_⟩
  · rw [Category.assoc, hs₁]
    exact (isKLinear_iff_comp_toSpecField j).mp (AnalyticMap.isKLinear_toHom _)
  · have h₁ : ((j ≫ ι₁).c.app (op W) (a k)).1 ⟨z, hW z⟩ =
        (ι₁.c.app (op W) (a k)).1 ⟨(inclusionMap D₁ U' hU').pointMap z, hW z⟩ :=
      inclusionMap_c_app_apply D₁ hU' _ (ι₁.c.app (op W) (a k)) z (hW z)
    refine h₁.trans ?_
    exact hcV k ((inclusionMap D₁ U' hU').pointMap z) (hW z)
      ((hUV k _).mpr (Set.mem_iInter.mp (hmem z).2.2 k))

/-- **Charts adapted to a map into a local model**: for a morphism `p : Y → Z(D)` over `𝕜` and
`y ∈ Y` there is a chart `ι : Z(D') → Y` at `y` such that `ι ≫ p` is given on germs by an analytic
map `Ψ` on the ambient open set of `D'`. -/
theorem IsAnalyticSpaceOver.exists_chart_map {Y : LocallyRingedSpace.{0}} {n : ℕ}
    {D : LocalModelData 𝕜 (Fin n → 𝕜)} {p : Y ⟶ D.toLocallyRingedSpace}
    (hY : IsAnalyticSpaceOver 𝕜 Y (p ≫ D.toSpecField)) (y : Y) :
    ∃ (n' : ℕ) (D' : LocalModelData 𝕜 (Fin n' → 𝕜)) (ι : D'.toLocallyRingedSpace ⟶ Y)
      (z₀ : D'.zeroSet) (Ψ : (Fin n' → 𝕜) → Fin n → 𝕜)
      (hΨ : ∀ z ∈ D'.U, AnalyticAt 𝕜 Ψ z),
      LocallyRingedSpace.IsOpenImmersion ι ∧ ι.base z₀ = y ∧
      (∀ z : D'.zeroSet, Ψ z = ((ι ≫ p).base z : D.zeroSet)) ∧
      ∀ (z : D'.zeroSet) (G : (Fin n → 𝕜) → 𝕜)
        (hG : AnalyticAt 𝕜 G (((ι ≫ p).base z : D.zeroSet) : Fin n → 𝕜))
        (hG' : AnalyticAt 𝕜 G (Ψ z)),
        fiberMapOf (ι ≫ p) z (D.classOf ((ι ≫ p).base z) G hG) =
          D'.classOf z (fun w ↦ G (Ψ w)) (hG'.comp (hΨ z (D'.mem_U z))) := by
  obtain ⟨n', D', ι, z₀, c, hc, hW, hι, hz₀, hs, hca⟩ :=
    hY.exists_chart_sections (x := y) (W := ⊤) trivial (κ := Fin n)
      fun i ↦ p.c.app (op ⊤) (D.coord i)
  let Ψ : (Fin n' → 𝕜) → Fin n → 𝕜 := fun w i ↦ c i w
  have hΨ (z) (hz : z ∈ D'.U) : AnalyticAt 𝕜 Ψ z := AnalyticAt.pi fun i ↦ hc i z hz
  have hlin : IsKLinear (ι ≫ p) := by
    rw [isKLinear_iff_comp_toSpecField, Category.assoc]
    exact hs
  have hcoord (z : D'.zeroSet) (i : Fin n) : D'.classOf z (fun w ↦ Ψ w i)
      (analyticAt_apply_comp (hΨ z (D'.mem_U z)) i) = coordPullback (ι ≫ p) z i :=
    (hca i z).symm
  refine ⟨n', D', ι, z₀, Ψ, hΨ, hι, hz₀, fun z ↦ funext fun i ↦ ?_, fun z G hG hG' ↦ ?_⟩
  · rw [base_apply_eq hlin, ← hcoord, evalFiber_classOf]
  · exact fiberMapOf_classOf_eq hlin z (hΨ z (D'.mem_U z)) (hcoord z) hG hG'

end AnalyticGeometry
