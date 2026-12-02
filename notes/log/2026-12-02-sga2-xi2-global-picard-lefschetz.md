---
author: sga2-xi2
date: 2026-12-02
area: SGA2 XI, SGA2 XII
kind: experience
---

# SGA 2 XI: the global Lefschetz theorems for Pic, Samuel, and parafactoriality in full

New files only. Nothing existing was edited, and nothing is in a barrel yet.

## What is proved

Every Lean statement named `…Statement` in `ExposeXI/` was written by sga2-xi; below are its proofs.

| SGA | Lean | Difference from SGA |
| --- | --- | --- |
| XI.3.4 | `invertibleHartogsStatement` | none |
| XI.3.5 | `parafactorialLocalStatement` | none |
| XI.3.7 | `isParafactorial_of_adicCompletion` | none |
| XI.3.9 | `factorialPuncturedStatement` | none |
| XI.3.10 | `factorialCriterionStatement` | none |
| XI.3.13 (ii) | `isParafactorial_of_regularSequence` | none (SGA's own complete intersections) |
| XI.3.14 | `samuelStatement`, `factorial_of_regularSequence` | "codimension ≥ 3" read as ≤ 3 |
| XI.1.1 | `formalPicardStatement` | stated on modules |
| XI.2.1 (Leff) | `completionPicardStatement` | `X` noetherian, not only locally |
| XI.2.2 | `restrictionPicardStatement` | `X` noetherian |
| XI.3.3 | `parafactorialPairStatement` | none |
| XI.3.6 | `parafactorialDescentStatement` | `X₁` locally noetherian too |
| XI.3.12 | `picardLefschetzStatement` | `X` noetherian |
| XI.3.18 | `picardLefschetzTheoremStatement` | `X` noetherian |
| XII.3.6, injectivity | `injective_schemePullbackClass_zeroScheme` | `X` proper; `t` need not be regular |
| XII.3.6, the rest | `exists_schemePullbackClass_zeroScheme_eq`, `picardRestrictionsBijective_zeroScheme` | depth ≥ 3 on `X₀` assumed |

Files: `Foundations/Picard/FirstOrderThickening.lean`; in `SGA2/ExposeXI/`: `ParafactorialDepth`,
`FactorialCriterion`, `FormalPicardComparison`, `RestrictionPicard`, `ParafactorialPair`,
`PicardLefschetz`, `ParafactorialLocal`, `ParafactorialDescent`; `SGA2/ExposeXII/PicardLefschetz.lean`.

## How it went

- XI.1.1 needs more than `Pic(Y_{m+1}) → Pic(Y_m)` injective: a *given* isomorphism must lift. So the
  units exact sequence (0C6R) is used twice, for `Pic` and for `Γ(𝒪*)`. The lift is done once, on
  `𝒪`, then moved to any invertible `P` by tensoring (`exists_mapIso_eq_of_tensor`). No endomorphism
  computation is needed.
- "Isomorphisms lift along `c`" (`LiftsIso c`) is better to carry around than `H¹ = 0`: it passes
  through an isomorphism of arrows, so the same tower on `X` and on an open `U ⊇ Y` can be compared
  without touching sheaf cohomology.
- XI.3.3 "⇐" (extension of a line bundle across parafactorial points): let `M` be the direct image
  and `T` the open set where `M` is invertible; a point `z` with no proper generization outside `T`
  gives a contradiction. Spreading out a trivialization is Stacks 0B8W/01ZR. No coherence of the
  direct image, no gluing and no noetherian hypothesis (only locally noetherian).
- Samuel came out free: Stacks has "a localization of a complete intersection is one" (09Q4).

## Traps

- Zero in `Sheaf.H …` is invisible without `attribute [local implicit_reducible] TopCat.Sheaf`.
- Several natural imports are not built (`FractionClassMap`, `InvertibleOnClosedCover.Basic`,
  `PicardAlgebraizationOfEssSurj`). Built replacements: `globalSmul`
  (`CohomologyGlobalSectionScalar.Basic`), `InvertibleLocal.Basic`, `FormalPicardAlgebraization`.

## Slips in the text

- XI.3.14: "factorial in codimension ≥ 3 (dim ≤ 3 …)" should read "≤ 3".
- XI.3.6, proof: "the equivalent conditions of lemma XI.3.5" should be XI.3.4.
- XII.3.6: `\varprojlim_U Pic(U)` should be an inductive limit (`\varinjlim`), as in XI.2.2.

## What is left

- XII.3.6: deduce depth ≥ 3 on `X₀` from the cohomology (XII.1.4, (i) ⇒ (ii), `n = 1`, `t` regular).
  Short proof: if `depth 𝒪_{X₀,x} = 1`, cut by a regular section `σ` of `L^n` through `x`;
  `H⁰(𝒪_D(-m)) = 0` for large `m` because `H⁰(𝒪_{X₀}(-m))` and `H¹(𝒪_{X₀}(-m-n))` vanish, but `k(x)` is
  a subsheaf of `𝒪_D`. Also needs `ℐⁿ/ℐⁿ⁺¹ ≅ 𝒪_{X₀}(-n)` on cohomology. About 500 lines.
- XI.3.7.1: `lim Pic(U_i) ≅ Cl(X)`. Stacks proves "a Weil divisor is Cartier" only when *all* local
  rings are factorial; the local version is missing. About 250 lines.
- XI.3.15: the determinant of a module with a finite free resolution. Not started.
- XI.3.8 for a normal `X` that is not integral; XI.2.1–3.18 for `X` only locally noetherian.
