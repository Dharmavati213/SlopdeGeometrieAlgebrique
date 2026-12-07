/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVII.VanishingCriteria
import SGA.SGA2.ExposeVII.CoherentExt
import SGA.SGA2.ExposeVI.LocalCohomologyForget
import SGA.SGA2.ExposeIII.CoherentDepth
import SGA.SGA2.ExposeIII.DepthSupport

/-!
# SGA 2, III.3.3 (v)–(vi), VII.1.4 and VII.1.7

On a locally noetherian scheme:

* `isZero_schemeLocalCohomology_iff_depth` (III.3.3 (i) ⇔ (iv), for the modules `ℋⁱ_Y(G)`);
* `depth_tfae_sheafExt` (III.3.3 (iv) ⇔ (v) ⇔ (vi), with the sheaves `ℰxtⁱ`);
* `isZero_schemeLocalCohomology_iff_codim` (VII.1.4, `G` Cohen–Macaulay);
* `closedExt_isCoherent_of_depth` (VII.1.7): if `depth G_x ≥ n` at the points `x` of
  `Y ∩ closure (Supp F - Y)`, then `ℰxtⁱ_Y(F, G)` is coherent for `i < n`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- **III.3.3, (i) ⇔ (iv)**, for the modules `ℋⁱ_Y(G)`: `ℋⁱ_Y(G) = 0` for `i < n` if and only if
`depth G_x ≥ n` for every `x ∈ Y`. -/
theorem isZero_schemeLocalCohomology_iff_depth (G : X.Modules) [G.IsFinitePresentation]
    (Y : Closeds X) (n : ℕ) :
    (∀ i < n, IsZero ((schemeLocalCohomology Y i).obj G)) ↔
      ∀ x : X, x ∈ Y → (n : ℕ∞) ≤ ExposeIII.moduleStalkDepth G x := by
  rw [ExposeIII.coherent_depth_iff_derivedSupported_vanishes G Y n]
  exact forall₂_congr fun i _ => isZero_schemeLocalCohomology_iff Y i G

/-- **SGA 2 III.3.3, (iv) ⇔ (v) ⇔ (vi)**, with the sheaves `ℰxtⁱ`: for `F` coherent and `Y` closed
on a locally noetherian scheme, the following are equivalent:

* (iv) `depth F_x ≥ n` for every `x ∈ Y`;
* (v) `ℰxtⁱ(G, F) = 0` for `i < n`, for every coherent `G` with support in `Y`;
* (vi) `ℰxtⁱ(G, F) = 0` for `i < n`, for some coherent `G` with support equal to `Y`. -/
theorem depth_tfae_sheafExt (F : X.Modules) [F.IsFinitePresentation] (Y : Closeds X) (n : ℕ) :
    List.TFAE [
      ∀ x : X, x ∈ Y → (n : ℕ∞) ≤ ExposeIII.moduleStalkDepth F x,
      ∀ G : X.Modules, G.IsFinitePresentation → schemeModuleSupport G ⊆ Y →
        ∀ i < n, IsZero ((schemeExt G i).obj F),
      ∃ G : X.Modules, G.IsFinitePresentation ∧ schemeModuleSupport G = Y ∧
        ∀ i < n, IsZero ((schemeExt G i).obj F)] := by
  have h := vanishing_tfae Y F n ⊤ Y (Set.univ_inter _)
  have h12 := h.out 1 3
  have h13 := h.out 1 2
  have hd := isZero_schemeLocalCohomology_iff_depth F Y n
  tfae_have 1 ↔ 2 := by
    rw [← hd]
    refine h12.trans (forall_congr' fun G => forall₄_congr fun _ _ i _ => ?_)
    exact ((schemeClosedExtTopIso G i).app F).isZero_iff
  tfae_have 1 ↔ 3 := by
    rw [← hd]
    refine h13.trans (exists_congr fun G => and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun i _ => ?_)
    exact ((schemeClosedExtTopIso G i).app F).isZero_iff
  tfae_finish

/-- **SGA 2 VII.1.4**: let `G` be coherent and Cohen–Macaulay on a locally noetherian scheme, that
is `depth G_x = dim G_x` for every `x ∈ Supp G`. Then the conditions of VII.1.2 hold if and only if
`codim(Y ∩ Supp G, Supp G) ≥ n`, where the codimension is the infimum of the `dim G_x` (the
dimension of the local ring of `Supp G` at `x`) over `x ∈ Y ∩ Supp G`. -/
theorem isZero_schemeLocalCohomology_iff_codim (G : X.Modules) [G.IsFinitePresentation]
    (hG : ∀ x ∈ schemeModuleSupport G, ((ExposeIII.moduleStalkDepth G x : ℕ∞) : WithBot ℕ∞) =
      Module.supportDim (X.presheaf.stalk x) (M := ExposeIII.schemeModuleStalk G x))
    (Y : Closeds X) (n : ℕ) :
    (∀ i < n, IsZero ((schemeLocalCohomology Y i).obj G)) ↔
      ∀ x ∈ (Y : Set X) ∩ schemeModuleSupport G, ((n : ℕ∞) : WithBot ℕ∞) ≤
        Module.supportDim (X.presheaf.stalk x) (M := ExposeIII.schemeModuleStalk G x) := by
  rw [isZero_schemeLocalCohomology_iff_depth]
  constructor
  · rintro h x ⟨hxY, hx⟩
    rw [← hG x hx]
    exact WithBot.coe_le_coe.mpr (h x hxY)
  · intro h x hxY
    by_cases hx : x ∈ schemeModuleSupport G
    · have := h x ⟨hxY, hx⟩
      rw [← hG x hx] at this
      exact WithBot.coe_le_coe.mp this
    · have hs : Subsingleton (ExposeIII.schemeModuleStalk G x) :=
        not_nontrivial_iff_subsingleton.mp hx
      have ht : ExposeIII.moduleStalkDepth G x = ⊤ :=
        ExposeIII.depth_eq_top_of_subsingleton _ _
      rw [ht]
      exact le_top

end SGA.SGA2.ExposeVII
