/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVII.Cohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DirectImageSystemColimitPresentation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.SmallEtaleColimitPresentationComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.SmallEtalePresentedSystem

/-!
# SGA 4, Exposé VII, 5.10: the cohomology of a limit and direct images

Let `X` be the limit of the schemes `X_i`, with projections `u_i : X → X_i`. For an abelian sheaf `F`
on `X`, the groups `H^n(X_i, u_{i*} F)` have colimit `H^n(X, F)`.

The proof: `F` is the colimit of the sheaves `u_i^* u_{i*} F` (Stacks 0EYN), so VII 5.7 applies.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.EtaleCohomology.SmallEtaleLimitCohomology

namespace SGA.SGA4.ExposeVII

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  {D : Iᵒᵖ ⥤ Scheme.{u}} {c : Cone D} (hc : IsLimit c)
  [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ i : Iᵒᵖ, CompactSpace (D.obj i)] [∀ i : Iᵒᵖ, QuasiSeparatedSpace (D.obj i)]
  (F : Sheaf (smallEtaleTopology c.pt) AddCommGrpCat.{u + 1})

include hc in
/-- `F` is the colimit of the sheaves `u_i^* u_{i*} F`. -/
theorem isColimitPresentation_directImageSystem :
    IsColimitPresentation (directImageSystem D AddCommGrpCat.{u + 1} c F) F
      (coneDirectImageLeg F) where
  compatible := isCompatibleFamily_coneDirectImageLeg F
  existsUnique_desc H τ hτ := by
    obtain ⟨χ, hχ, huniq⟩ := isPullbackColimitPresentation_directImageSystem F hc H
      (fun i => transportLeg _ H τ i) ((isCompatibleFamily_iff _ H τ).1 hτ)
    have key : ∀ (χ' : F ⟶ H) (i : Iᵒᵖ), coneDirectImageLeg F i ≫ χ' = τ i ↔
        coneDirectImageCounit c F i ≫ χ' = transportLeg _ H τ i := by
      intro χ' i
      have h := transportLeg_comp_iff (directImageSystem D AddCommGrpCat.{u + 1} c F)
        (coneDirectImageLeg F) τ χ' i
      rw [transportLeg_coneDirectImageLeg] at h
      exact h
    exact ⟨χ, fun i => (key χ i).2 (hχ i), fun χ' h => huniq χ' fun i => (key χ' i).1 (h i)⟩

/-- The system of the sheaves `u_{i*} F`, with the maps `u_i^* u_{i*} F → F`. -/
noncomputable def directImagePresentedSystem :
    PresentedSystem (c := c) IsColimitPresentation :=
  presentedSystemOfIsColimitPresentation (directImageSystem D AddCommGrpCat.{u + 1} c F) F
    (coneDirectImageLeg F) (isColimitPresentation_directImageSystem hc F)

/-- VII.5.10: let `X` be the limit of a projective system `(X_i)` of quasi-compact, quasi-separated
schemes over a directed set, with affine transition maps and projections `u_i : X → X_i`. For an
abelian sheaf `F` on `X`, the groups `H^n(X_i, u_{i*} F)` have colimit `H^n(X, F)`: every class on `X` comes
from some `X_i`, and a class on `X_i` that becomes zero on `X` is already zero on a later `X_j`. -/
theorem isCohomologyColimit_directImage (n : ℕ) :
    IsCohomologyColimit (directImagePresentedSystem hc F) n :=
  isCohomologyColimit_of_isLimit D c hc n (directImagePresentedSystem hc F)

end SGA.SGA4.ExposeVII
