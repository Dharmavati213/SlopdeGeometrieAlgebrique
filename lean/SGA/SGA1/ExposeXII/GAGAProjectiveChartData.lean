/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProjectiveSpace
import SGA.Foundations.Analytic.CechLaurentDefs

/-!
# SGA 1, Exposé XII, 4.3 on `ℙⁿ`: the analytic input, as an interface

Serre's proof of GAGA for the twisting sheaves `𝒪(d)` on `ℙⁿ_ℂ = Proj ℂ[x₀, …, xₙ]` compares the
Čech complexes of the standard cover `D₊(xᵢ)` and of its inverse image in `(ℙⁿ)^an`. What it uses
about the analytic space `(ℙⁿ)^an` (`AnalyticGluing.analyticSpace`, glued from the analytic spaces
of the affine opens) is collected in the structure `ProjectiveSpaceChartData n`:

* analytic functions on `φ⁻¹(V)`, for an open `V ⊆ ℙⁿ` containing the torus `D₊(x₀ ⋯ xₙ)`, have
  values at the points of the torus `(ℂ*)^{n+1}` (`eval`), compatibly with restriction and with
  the evaluation of algebraic functions (Laurent polynomials, `sectionToLaurent`);
* on `φ⁻¹(D₊(x_I))` they are determined by these values, and the functions on the torus so
  obtained are the restrictions of the holomorphic functions on the cone
  `{z | zᵢ ≠ 0, i ∈ I}` that are homogeneous of degree `0`;
* `𝒪_{(ℙⁿ)^an}` has no higher cohomology on `φ⁻¹(D₊(x_I))` (Theorem B for `𝒪` on `ℂᵃ × (ℂ*)ᵇ`).

`ProjectiveSpaceChartData n` is data, not a statement; it is constructed in
`SGA.SGA1.ExposeXII.GAGAProjectiveChart` (`projectiveSpaceChartData`).
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

open AnalyticGluing

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The analytic input of Serre's GAGA on `ℙⁿ_ℂ = Proj ℂ[x₀, …, xₙ]` (SGA 1 XII.4.3): values of
analytic functions at the points of the torus, the description of the analytic functions on
`φ⁻¹(D₊(x_I))` as homogeneous holomorphic functions on a cone, and Theorem B for `𝒪` on the
`φ⁻¹(D₊(x_I))`. -/
structure ProjectiveSpaceChartData (n : ℕ) where
  /-- The values on the torus `(ℂ*)^{n+1}` of an analytic function on `φ⁻¹(V)`, for `V`
  containing the torus `D₊(x₀ ⋯ xₙ)`. -/
  eval : ∀ (V : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).Opens),
    projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V →
      ((analyticSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))).presheaf.obj
        (op ((Opens.map (toScheme (Proj (MvPolynomial.homogeneousSubmodule
          (Fin (n + 1)) ℂ))).base).obj V)) →+* (coordTorus (Fin (n + 1)) → ℂ))
  /-- The values are compatible with restriction. -/
  eval_map : ∀ (V V' : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).Opens)
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V)
    (hV' : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V') (h : V' ≤ V)
    (s : (analyticSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))).presheaf.obj
      (op ((Opens.map (toScheme (Proj (MvPolynomial.homogeneousSubmodule
        (Fin (n + 1)) ℂ))).base).obj V))),
    eval V' hV' ((analyticSpace (Proj (MvPolynomial.homogeneousSubmodule
      (Fin (n + 1)) ℂ))).presheaf.map (homOfLE ((Opens.map (toScheme (Proj
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))).base).monotone h)).op s) =
      eval V hV s
  /-- An analytic function on `φ⁻¹(V)`, `V ⊆ D₊(xᵢ)`, is determined by its values on the
  torus. -/
  eval_injective : ∀ (V : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).Opens)
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V) (i : Fin (n + 1)),
    V ≤ projectiveSpace.stdCover (Fin (n + 1)) ℂ i → Function.Injective (eval V hV)
  /-- The values of an algebraic function are those of its Laurent polynomial. -/
  eval_toScheme : ∀ (V : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).Opens)
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V)
    (a : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ), V)),
    eval V hV ((toScheme (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))).c.app
      (op V) a) =
        laurentEval (Fin (n + 1)) (projectiveSpace.sectionToLaurent (Fin (n + 1)) ℂ V hV a)
  /-- The analytic functions on `φ⁻¹(D₊(x_I))` are the holomorphic functions on the cone
  `{z | zᵢ ≠ 0, i ∈ I}` that are homogeneous of degree `0`. -/
  range_eval : ∀ (V : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).Opens)
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V) (I : Finset (Fin (n + 1))), I.Nonempty →
    V = Proj.basicOpen _ (projectiveSpace.prodX (Fin (n + 1)) ℂ I) →
      Set.range (eval V hV) = homogeneousAnalytic (Fin (n + 1)) 0 I
  /-- Theorem B for `𝒪` on `φ⁻¹(D₊(x_I))`. -/
  subsingleton_H' : ∀ (I : Finset (Fin (n + 1))), I.Nonempty → ∀ q : ℕ,
    Subsingleton ((LocallyRingedSpace.Modules.toAbSheaf
      (X := analyticSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)))
      (SheafOfModules.unit _)).H' (q + 1)
        ((Opens.map (toScheme (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))).base).obj
          (Proj.basicOpen _ (projectiveSpace.prodX (Fin (n + 1)) ℂ I))))

end SGA.SGA1.ExposeXII
