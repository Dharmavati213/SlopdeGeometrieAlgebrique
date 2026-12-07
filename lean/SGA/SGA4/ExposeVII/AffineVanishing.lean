/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.AffineOpenVanishing
import SGA.SGA4.ExposeVII.Cohomology

/-!
# SGA 4, Exposé VII, 4.4: the étale cohomology of a quasi-coherent module on an affine scheme

`subsingleton_smallEtaleAssociatedSheaf`: if `S` is affine and `F` is quasi-coherent, then
`H^q(S_ét, F_ét) = 0` for `q > 0`. This is 4.3 and Serre's vanishing theorem.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA4.ExposeVII

attribute [local instance] Stacks.Topology.hasExt_sheafOpens in
/-- VII.4.4: if `S` is affine and `F` is a quasi-coherent module on `S`, then `H^q(S_ét, F_ét) = 0`
for all `q > 0`. -/
theorem subsingleton_smallEtaleAssociatedSheaf (S : Scheme.{u}) [IsAffine S] (F : S.Modules)
    [F.IsQuasicoherent] (q : ℕ) (hq : 0 < q) :
    Subsingleton (Sheaf.H'.{u} (smallEtaleAssociatedSheaf S F) q ((opensToEtale S).obj ⊤)) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have h : Subsingleton (F.toAbSheaf.H' (p + 1) (⊤ : S.Opens)) :=
    F.H'_subsingleton_of_isAffineOpen (isAffineOpen_top S) p
  have h' : Subsingleton
      (Sheaf.H'.{u} ((SheafOfModules.toSheaf S.ringCatSheaf).obj F) (p + 1) ⊤) := h
  exact ((quasiCoherentCohomologyIso S F (p + 1)).addCommGroupIsoToAddEquiv.symm
    ).injective.subsingleton

end SGA.SGA4.ExposeVII
