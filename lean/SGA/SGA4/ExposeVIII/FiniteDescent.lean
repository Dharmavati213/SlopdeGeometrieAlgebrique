/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/FiniteDescent/ResolutionSpectralSequence.lean
-- They were changed for this repository.
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteDescent.SpectralSequence

/-!
# SGA 4, Exposé VIII, 8.1 and 8.2 for finite morphisms: the descent spectral sequence

Let `f : X → Y` be finite and surjective, and let `F` be an abelian sheaf on `Y`. Let `X_n` be the
product of `n + 1` copies of `X` over `Y`.

* 8.2: `F` has a resolution by the sheaves `p_{n*} p_n^* F`, with `p_n : X_n → Y`
  (`exists_exact_cechSheafSequence`).
* 8.1: there is a spectral sequence from the groups `H^q(X_p, F)` to `H^{p+q}(Y, F)`
  (`exists_cechSheafSpectralSequence`).

SGA has `f` integral. It starts the spectral sequence on page two.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeVIII

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Surjective f]
  (F : Sheaf (smallEtaleTopology Y) Ab.{u + 1})

/-- VIII.8.2 for `f` finite and surjective (Stacks 09Z2): the sequence
`0 → F → p_{0*} p_0^* F → p_{1*} p_1^* F → ⋯` is exact. (SGA: `f` integral; its terms are
`A^n ⊗ F`, which are the same sheaves.) -/
theorem exists_exact_cechSheafSequence :
    ∃ (d : ∀ n : ℕ, cechSheaf f F n ⟶ cechSheaf f F (n + 1))
      (haug : cechAug f F ≫ d 0 = 0) (hdd : ∀ n : ℕ, d n ≫ d (n + 1) = 0),
      Mono (cechAug f F) ∧ (ShortComplex.mk _ _ haug).Exact ∧
        ∀ n : ℕ, (ShortComplex.mk _ _ (hdd n)).Exact :=
  Stacks.EtaleCohomology.exists_exact_cechSheafSequence f F

/-- VIII.8.1 for `f` finite and surjective (Stacks 09Z2): a spectral sequence with
`E_1^{p,q} = H^q(X_p, F)`, where `X_p` is the product of `p + 1` copies of `X` over `Y`, converging to
`H^{p+q}(Y, F)`. Convergence: each `H^n(Y, F)` has a finite filtration whose quotients are the
`E_r^{p,q}` for large `r`.

SGA: `f` integral; the sequence starts with `E_2`, the cohomology of the rows of `E_1`, and is
functorial in `F`. The maps on the first page are not identified here. -/
theorem exists_cechSheafSpectralSequence :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{u + 1} 1,
      (∀ p q : ℕ, Nonempty ((E.page 1).X ((p : ℤ), (q : ℤ)) ≅
          AddCommGrpCat.of (Sheaf.H.{u + 1, u + 1}
            ((smallEtalePullbackAb (cechProjection f p)).obj F) q))) ∧
        ∃ (Fil : ∀ (_p : ℤ) (n : ℕ), Subobject (AddCommGrpCat.of (Sheaf.H.{u + 1, u + 1} F n)))
          (hFil : ∀ (p p' : ℤ) (n : ℕ), p ≤ p' → Fil p' n ≤ Fil p n),
          (∀ n : ℕ, ∃ s t : ℤ, s ≤ t ∧ Fil s n = ⊤ ∧ Fil t n = ⊥) ∧
            ∀ (p q : ℤ) (n : ℕ), p + q = (n : ℤ) → ∃ r₀ : ℤ, 1 ≤ r₀ ∧
              ∀ (r : ℤ) (hr : 1 ≤ r), r₀ ≤ r →
                (E.page r hr).d (p, q) (p + r, q + 1 - r) = 0 ∧
                  (E.page r hr).d (p - r, q + r - 1) (p, q) = 0 ∧
                    Nonempty ((E.page r hr).X (p, q) ≅
                      cokernel (Subobject.ofLE (Fil (p + 1) n) (Fil p n)
                        (hFil p (p + 1) n (by omega)))) :=
  Stacks.EtaleCohomology.exists_cechSheafSpectralSequence f F

end SGA.SGA4.ExposeVIII
