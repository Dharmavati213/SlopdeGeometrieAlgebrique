/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIX.FormalFunctions
import SGA.Foundations.Cohomology.ArtinReesFinite

/-!
# SGA 2, Exposé IX, 1.1–1.3: the comparison theorem over an affine base

SGA 2 IX.1.1 replaces, in the theorem on formal functions (EGA III 4.1.5), the properness of
`f : X ⟶ Spec A` by the finiteness of the graded modules `⊕_k H^q(X, Iᵏ M)` over the Rees algebra
`⊕_k Iᵏ`, for `q = m, m + 1`. Its proof is that of EGA III 4.1.5, which uses properness only
through that finiteness (EGA 0_III 13.7.7): the Artin–Rees bounds of
`SGA.Foundations.Cohomology.ArtinReesFinite`.

* `comparisonTheoremStatement`: IX.1.1, φ side, over an affine base;
* `reesFinitenessOfRegularStatement`: IX.1.2 (`t` `M`-regular, `H^q(X, M)` finite);
* `completeBaseComparisonStatement`: IX.1.3 (from IX.1.1, `completeBaseComparisonStatement_of`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.CohomologyAux

namespace SGA.SGA2.ExposeIX

/-- The components `Hᵖ(X, M / I^{n+1} M)` of an element of the formal limit lift to `Hᵖ(X, M)`
when the kernels of `H^{p+1}(X, Iᵐ M) → H^{p+1}(X, M)` form an essentially zero system
(`range_quotMap_eq_of_le`). -/
private lemma exists_lift_of_reesFinite {A : CommRingCat.{u}} [IsNoetherianRing A] (I : Ideal A)
    {X : Scheme.{u}} (f : X ⟶ Spec A) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (M : X.Modules) [M.IsCoherent] (p : ℕ) (h : ReesFinite I f M (p + 1))
    (z : M.formalLimit f I p) (n : ℕ) :
    ∃ y : M.H p, Scheme.Modules.H'.map (M.toQuotientIdealPow f I n) p ⊤ y = z.1 n := by
  obtain ⟨c, hc⟩ := exists_inclPow_eq_zero_of_finite I f M (p + 1) h
  have hr := range_quotMap_eq_of_le I f M p c hc (show n + c ≤ n + c from le_rfl)
  have hz : z.1 n ∈ LinearMap.range
      (Scheme.Modules.H'.map (quotMap I f M (le_of_add_le_left (le_refl (n + c)))) p ⊤) :=
    ⟨z.1 (n + c), formalLimit_quotMap I f M p z _⟩
  rw [hr] at hz
  exact hz

/-- **SGA 2 IX.1.1**, φ side, over an affine base (`ComparisonTheoremStatement`): for `A`
noetherian, `f : X ⟶ Spec A` separated of finite type and `M` coherent, if `⊕_k H^q(X, Iᵏ M)` is
finite over the Rees algebra for `q = m, m + 1`, then `H^m(X, M)` and `H^{m+1}(X, M)` are finite,
`φ_m : H^m(X, M)^ → lim_k H^m(X, M/I^{k+1}M)` is an isomorphism, `φ_{m+1}` is injective, and the
systems `k ↦ H^q(X, M/I^{k+1}M)`, `q = m − 1, m`, are uniformly Mittag-Leffler.

Compared with SGA: as in `ComparisonTheoremStatement` (affine base, no `ρ_i`, `ψ_i`). -/
theorem comparisonTheoremStatement : ComparisonTheoremStatement.{u} := by
  intro A _ I X f _ _ _ M _ m h₀ h₁
  have hML : ∀ q : ℕ, ReesFinite I f M (q + 1) → ∃ c : ℕ, ∀ p p' : ℕ, ∀ h : p + c ≤ p',
      LinearMap.range (Scheme.Modules.H'.map
          (quotMap I f M ((Nat.le_add_right p c).trans h)) q ⊤) =
        LinearMap.range
          (Scheme.Modules.H'.map (quotMap I f M (Nat.le_add_right p c)) q ⊤) := by
    intro q hq
    obtain ⟨c, hc⟩ := exists_inclPow_eq_zero_of_finite I f M (q + 1) hq
    refine ⟨c, fun p p' h ↦ ?_⟩
    exact (range_quotMap_eq_of_le I f M q c hc h).trans
      (range_quotMap_eq_of_le I f M q c hc (le_refl (p + c))).symm
  refine ⟨⟨finite_H_of_finite I f M m h₀, finite_H_of_finite I f M (m + 1) h₁⟩, ?_, ?_, ?_⟩
  · let _ := M.moduleOver f m ⊤
    let _ := Module.compHom (M.formalLimit f I m) f.specStructureRingHom
    obtain ⟨φ, hinj, hφ, hsurj⟩ := exists_injective_adicCompletion_formalLimit I f M m
      (exists_range_ιPow_le_of_finite I f M m h₀)
    exact ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj (exists_lift_of_reesFinite I f M m h₁)⟩, hφ⟩
  · obtain ⟨φ, hinj, hφ, -⟩ := exists_injective_adicCompletion_formalLimit I f M (m + 1)
      (exists_range_ιPow_le_of_finite I f M (m + 1) h₁)
    exact ⟨φ, hinj, hφ⟩
  · rintro q (hq | rfl)
    · exact hML q (hq ▸ h₀)
    · exact hML q h₁

/-- **SGA 2 IX.1.2**, over an affine base (`ReesFinitenessOfRegularStatement`): if `t` is
`M`-regular and `H^q(X, M)` is a finite `A`-module, then `⊕_k H^q(X, tᵏ M)` is finite over the Rees
algebra of `(t)` (`CohomologyAux.finite_reesH_of_mono`: multiplication by `tᵏ` is an isomorphism
`M ≅ tᵏ M`, so the graded module is generated in degree zero). -/
theorem reesFinitenessOfRegularStatement : ReesFinitenessOfRegularStatement.{u} := by
  intro A _ t X f _ _ _ M _ q hreg hfin
  have : Mono (smulA M f t) := hreg
  exact finite_reesH_of_mono f M t q hfin

/-- **SGA 2 IX.1.3**, over an affine base: if moreover `A` is `I`-adically complete,
`H^m(X, M) → lim_k H^m(X, M/I^{k+1}M)` is bijective (`CompleteBaseComparisonStatement`). -/
theorem completeBaseComparisonStatement : CompleteBaseComparisonStatement.{u} :=
  completeBaseComparisonStatement_of comparisonTheoremStatement

end SGA.SGA2.ExposeIX
