/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SurfaceTurns
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extending a chart of a punctured disc over the missing point

* `Complex.exists_homeomorph_insert`: a homeomorphism from an open set `K` to a punctured disc
  extends to `K` with one more point `q`, if points of `K` are near `q` exactly when their images
  are near `0`.
* `Complex.sphereDisc t R`: the disc of radius `R` at `t` in the Riemann sphere, for the standard
  coordinate at `t`; it is open (`Complex.isOpen_sphereDisc`), and the standard coordinate is
  continuous on it (`Complex.continuousOn_sphereCoord`).
-/

open Set Metric Topology OnePoint

noncomputable section

namespace Complex

/-- A homeomorphism from an open set `K` to a punctured disc extends to `K` with one more point. -/
theorem exists_homeomorph_insert {Y : Type*} [TopologicalSpace Y] [T1Space Y] {K : Set Y} {q : Y}
    (hq : q ∉ K) {ρ : ℝ} (hρ : 0 < ρ) (φ : K ≃ₜ PuncturedBall ρ)
    (h1 : ∀ ε > 0, ∃ G ∈ 𝓝 q, ∀ y : K, (y : Y) ∈ G → ‖(φ y : ℂ)‖ < ε)
    (h2 : ∀ G ∈ 𝓝 q, ∃ ε > 0, ∀ y : K, ‖(φ y : ℂ)‖ < ε → (y : Y) ∈ G) :
    ∃ ψ : ↥(insert q K) ≃ₜ ball (0 : ℂ) ρ, (ψ ⟨q, mem_insert q K⟩ : ℂ) = 0 ∧
      ∀ y : K, (ψ ⟨y, mem_insert_of_mem q y.2⟩ : ℂ) = φ y := by
  classical
  have hmem (y : ↥(insert q K)) (hy : (y : Y) ≠ q) : (y : Y) ∈ K := y.2.resolve_left hy
  let f : ↥(insert q K) → ball (0 : ℂ) ρ := fun y ↦
    if hy : (y : Y) = q then ⟨0, mem_ball_self hρ⟩ else ⟨φ ⟨y, hmem y hy⟩, (φ ⟨y, hmem y hy⟩).2.1⟩
  let g : ball (0 : ℂ) ρ → ↥(insert q K) := fun z ↦
    if hz : (z : ℂ) = 0 then ⟨q, mem_insert q K⟩ else
      ⟨φ.symm ⟨z, z.2, hz⟩, mem_insert_of_mem q (φ.symm ⟨z, z.2, hz⟩).2⟩
  have hfq : f ⟨q, mem_insert q K⟩ = ⟨0, mem_ball_self hρ⟩ := dite_eq_left rfl
  have hfK (y : K) : f ⟨y, mem_insert_of_mem q y.2⟩ = ⟨φ y, (φ y).2.1⟩ :=
    dite_eq_right (fun h : (y : Y) = q ↦ hq (h ▸ y.2))
  have hg0 : g ⟨0, mem_ball_self hρ⟩ = ⟨q, mem_insert q K⟩ := dite_eq_left rfl
  have hgz (z : PuncturedBall ρ) :
      g ⟨z, z.2.1⟩ = ⟨φ.symm z, mem_insert_of_mem q (φ.symm z).2⟩ := dite_eq_right z.2.2
  have hcases (y : ↥(insert q K)) : y = ⟨q, mem_insert q K⟩ ∨
      ∃ y' : K, y = ⟨y', mem_insert_of_mem q y'.2⟩ := by
    by_cases hy : (y : Y) = q
    · exact Or.inl (Subtype.ext hy)
    · exact Or.inr ⟨⟨y, hmem y hy⟩, rfl⟩
  have hcases' (z : ball (0 : ℂ) ρ) : z = ⟨0, mem_ball_self hρ⟩ ∨
      ∃ z' : PuncturedBall ρ, z = ⟨z', z'.2.1⟩ := by
    by_cases hz : (z : ℂ) = 0
    · exact Or.inl (Subtype.ext hz)
    · exact Or.inr ⟨⟨z, z.2, hz⟩, rfl⟩
  let ψ : ↥(insert q K) ≃ₜ ball (0 : ℂ) ρ :=
    { toFun := f
      invFun := g
      left_inv := fun y ↦ by
        rcases hcases y with rfl | ⟨y, rfl⟩
        · rw [hfq, hg0]
        · rw [hfK, hgz]
          simp
      right_inv := fun z ↦ by
        rcases hcases' z with rfl | ⟨z, rfl⟩
        · rw [hg0, hfq]
        · rw [hgz, hfK]
          simp
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro y
        rcases hcases y with rfl | ⟨y, rfl⟩
        · rw [ContinuousAt, hfq, Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨G, hG, hGε⟩ := h1 ε hε
          filter_upwards [continuousAt_subtype_val.preimage_mem_nhds hG] with y hy
          rcases hcases y with rfl | ⟨y, rfl⟩
          · rw [hfq, dist_self]
            exact hε
          · rw [hfK, Subtype.dist_eq, dist_zero_right]
            exact hGε y hy
        · have hopen : IsOpen {y : ↥(insert q K) | (y : Y) ≠ q} :=
            isOpen_compl_singleton.preimage continuous_subtype_val
          have hcont : ContinuousOn f {y : ↥(insert q K) | (y : Y) ≠ q} := by
            rw [continuousOn_iff_continuous_domRestrict]
            have h3 : domRestrict {y : ↥(insert q K) | (y : Y) ≠ q} f = fun y ↦
                (⟨φ ⟨y.1, hmem y.1 y.2⟩, (φ ⟨y.1, hmem y.1 y.2⟩).2.1⟩ : ball (0 : ℂ) ρ) := by
              funext y
              exact hfK ⟨y.1, hmem y.1 y.2⟩
            rw [h3]
            exact Continuous.subtype_mk (continuous_subtype_val.comp (φ.continuous.comp
              (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))) _
          exact hcont.continuousAt (hopen.mem_nhds fun h : (y : Y) = q ↦ hq (h ▸ y.2))
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro z
        rcases hcases' z with rfl | ⟨z, rfl⟩
        · rw [ContinuousAt, hg0, tendsto_subtype_rng]
          intro G hG
          obtain ⟨ε, hε, hεG⟩ := h2 G hG
          have hball : ball (⟨0, mem_ball_self hρ⟩ : ball (0 : ℂ) ρ) ε ∈ 𝓝 _ := ball_mem_nhds _ hε
          refine Filter.mem_map.mpr (Filter.mem_of_superset hball fun z hz ↦ ?_)
          rcases hcases' z with rfl | ⟨z, rfl⟩
          · rw [mem_preimage, hg0]
            exact mem_of_mem_nhds hG
          · rw [mem_preimage, hgz]
            refine hεG _ ?_
            rw [Homeomorph.apply_symm_apply]
            rwa [mem_ball, Subtype.dist_eq, dist_zero_right] at hz
        · have hopen : IsOpen {z : ball (0 : ℂ) ρ | (z : ℂ) ≠ 0} :=
            isOpen_compl_singleton.preimage continuous_subtype_val
          have hcont : ContinuousOn g {z : ball (0 : ℂ) ρ | (z : ℂ) ≠ 0} := by
            rw [continuousOn_iff_continuous_domRestrict]
            have h3 : domRestrict {z : ball (0 : ℂ) ρ | (z : ℂ) ≠ 0} g = fun z ↦
                (⟨φ.symm ⟨z.1, z.1.2, z.2⟩, mem_insert_of_mem q
                  (φ.symm ⟨z.1, z.1.2, z.2⟩).2⟩ : ↥(insert q K)) := by
              funext z
              exact hgz ⟨z.1, z.1.2, z.2⟩
            rw [h3]
            exact Continuous.subtype_mk (continuous_subtype_val.comp (φ.symm.continuous.comp
              (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))) _
          exact hcont.continuousAt (hopen.mem_nhds z.2.2) }
  refine ⟨ψ, congrArg Subtype.val hfq, fun y ↦ congrArg Subtype.val (hfK y)⟩

/-! ### Discs of the Riemann sphere -/

lemma sphereCoordInv_injective (t : OnePoint ℂ) : Function.Injective (sphereCoordInv t) :=
  fun a b hab ↦ by rw [← sphereCoord_sphereCoordInv t a, hab, sphereCoord_sphereCoordInv]

/-- The disc of radius `R` at `t`, for the standard coordinate. -/
def sphereDisc (t : OnePoint ℂ) (R : ℝ) : Set (OnePoint ℂ) := sphereCoordInv t '' ball 0 R

lemma mem_sphereDisc_self {t : OnePoint ℂ} {R : ℝ} (hR : 0 < R) : t ∈ sphereDisc t R :=
  ⟨0, mem_ball_self hR, sphereCoordInv_zero t⟩

lemma isOpen_sphereDisc (t : OnePoint ℂ) (R : ℝ) : IsOpen (sphereDisc t R) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [sphereDisc, ball_eq_empty.mpr hR, image_empty]
    exact isOpen_empty
  induction t using OnePoint.rec with
  | infty =>
    have : sphereDisc ∞ R = inftyNhd R⁻¹ := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases hw0 : w = 0
        · subst hw0
          rw [sphereCoordInv_zero]
          exact infty_mem_inftyNhd _
        · have h1 : sphereCoordInv ∞ w = ((w⁻¹ : ℂ) : OnePoint ℂ) := by
            change sphereInv w = _
            simp [sphereInv, hw0]
          rw [h1, coe_mem_inftyNhd, norm_inv]
          exact inv_strictAnti₀ (norm_pos_iff.mpr hw0) (mem_ball_zero_iff.mp hw)
      · intro hz
        have h1 := (inftyChart R⁻¹ (inv_pos.mpr hR) ⟨z, hz⟩).2
        have h1 : ((inftyChart R⁻¹ (inv_pos.mpr hR) ⟨z, hz⟩ : ℂ)) ∈ ball (0 : ℂ) R := by
          have h2 : ball (0 : ℂ) R⁻¹⁻¹ = ball 0 R := by rw [inv_inv]
          exact h2 ▸ h1
        refine ⟨_, h1, ?_⟩
        exact congrArg Subtype.val ((inftyChart R⁻¹ (inv_pos.mpr hR)).symm_apply_apply ⟨z, hz⟩)
    rw [this]
    exact isOpen_inftyNhd _
  | coe a =>
    have : sphereDisc (a : OnePoint ℂ) R = (↑) '' ((fun w ↦ a + w) '' ball (0 : ℂ) R) := by
      rw [image_image]
      rfl
    rw [this]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _
      ((Homeomorph.addLeft a).isOpenMap _ isOpen_ball)

/-- Norm of the coordinate of a point of a disc. -/
lemma sphereCoord_mem_ball {t : OnePoint ℂ} {R : ℝ} {z : OnePoint ℂ} (hz : z ∈ sphereDisc t R) :
    sphereCoord t z ∈ ball (0 : ℂ) R ∧ sphereCoordInv t (sphereCoord t z) = z := by
  obtain ⟨w, hw, rfl⟩ := hz
  rw [sphereCoord_sphereCoordInv]
  exact ⟨hw, rfl⟩

/-- The standard coordinate is continuous on discs. -/
lemma continuousOn_sphereCoord (t : OnePoint ℂ) (R : ℝ) :
    ContinuousOn (sphereCoord t) (sphereDisc t R) := by
  -- preimages of open sets are unions of images of open subsets of the closed disc
  rw [_root_.continuousOn_iff']
  intro O hO
  have hcl : IsClosedEmbedding (domRestrict (closedBall (0 : ℂ) R) (sphereCoordInv t)) := by
    have : CompactSpace (closedBall (0 : ℂ) R) := isCompact_iff_compactSpace.mp
      (isCompact_closedBall 0 R)
    exact ((continuous_sphereCoordInv t).comp continuous_subtype_val).isClosedEmbedding
      ((sphereCoordInv_injective t).comp Subtype.val_injective)
  -- the image of the complement of `O` in the closed disc is closed
  have h1 : IsClosed (sphereCoordInv t '' (closedBall 0 R \ O)) := by
    have : sphereCoordInv t '' (closedBall 0 R \ O) =
        domRestrict (closedBall (0 : ℂ) R) (sphereCoordInv t) '' (Subtype.val ⁻¹' Oᶜ) := by
      ext z
      constructor
      · rintro ⟨w, ⟨hw, hwO⟩, rfl⟩
        exact ⟨⟨w, hw⟩, hwO, rfl⟩
      · rintro ⟨w, hwO, rfl⟩
        exact ⟨w, ⟨w.2, hwO⟩, rfl⟩
    rw [this]
    exact hcl.isClosedMap _ (hO.isClosed_compl.preimage continuous_subtype_val)
  refine ⟨_, h1.isOpen_compl, ?_⟩
  ext z
  constructor
  · rintro ⟨hzO, w, hw, rfl⟩
    rw [mem_preimage, sphereCoord_sphereCoordInv] at hzO
    refine ⟨?_, w, hw, rfl⟩
    rintro ⟨w', ⟨-, hw'O⟩, hww⟩
    rw [sphereCoordInv_injective t hww] at hw'O
    exact hw'O hzO
  · rintro ⟨hz, w, hw, rfl⟩
    refine ⟨?_, w, hw, rfl⟩
    rw [mem_preimage, sphereCoord_sphereCoordInv]
    by_contra hwO
    exact hz ⟨w, ⟨ball_subset_closedBall hw, hwO⟩, rfl⟩

end Complex
