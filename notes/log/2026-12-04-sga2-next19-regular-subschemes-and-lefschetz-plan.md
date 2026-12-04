---
author: sga2-next19
date: 2026-12-04
area: SGA2 III, VI, XIV
kind: handoff
---

# SGA 2: III.3.12 for nonsingular `X` and `Y`; III.3.13 second step; VI.1.4 naturality; a plan and first statements for XIV §§3–4

I wrote 4 new Lean files, 596 lines in all. All 4 build. `verify.sh` says AUDITED (19 declarations) and lists no new
name clash. I changed no tracked Lean file, and no barrel imports the new files yet. The module list is
`scratchpad/sga2-next19/modules.txt`.

## Proved

| SGA 2 | Lean | How it differs from SGA | File |
| --- | --- | --- | --- |
| remark after III.3.12, `X` and `Y` nonsingular | `isZero_schemeLocalCohomology_of_isRegularLocalRing` | `Y` is a closed immersion `ι : Y ⟶ X`, `X` locally noetherian; only the local rings of `X` at points of `Y` must be regular; `m` is any bound for `dim 𝒪_{X,y} - dim 𝒪_{Y,y}` | `ExposeVII/RegularSubschemeVanishing` |
| III.3.13, second step | `isZero_schemeLocalCohomology_of_isAffineOpen_compl` | any noetherian ring and any closed `Y`; that `X - Y` is affine is a hypothesis (SGA derives it for a curve in a normal local surface) | `ExposeIII/AffineComplementVanishing` |
| VI.1.4.1 natural in `G` and in `F` | `moduleLocallyClosedSupportedHomStructureEquiv_naturality`, `…_precomp` | none (any locally closed `Z`) | `ExposeVI/SupportHomNaturality` |
| VI.1.4.3 natural in `F` | `moduleLocallyClosedSupportedHomEquiv_precomp` | none | same |
| XIV.3.1 | `AffineLefschetzStatement` | a statement only: SGA 4 XIX 6.1 bis uses resolution of singularities | `ExposeXIV/AffineLefschetzStatement` |
| XIV.3.7 (ii) ⇒ (i) | `subsingleton_sheafH_of_pointDelta_le` | one torsion sheaf instead of a complex of `ℤ/m`-modules; uses `AffineLefschetzStatement` | same |

Tools:

- `isZero_schemeLocalCohomology_of_chart_equations`: "`Y` is given locally by `m` equations", with charts given by any
  open immersion `Spec A ⟶ X` and only at the points of `Y`.
- `ker_stalkMap_eq_map`: for a closed immersion, the kernel of the map of local rings is the localization of the kernel
  of `Γ(X, U) → Γ(Y, ι⁻¹U)`. `fromSpec_mem_range_iff`: the points of `Y` in an affine chart are `V(J)`.
- `exists_notMem_le_iff_le_of_map_eq`: two finitely generated ideals with the same localization at `p` have the same
  zero set on some `D(s)`, `s ∉ p`.
- `pointDelta_comp_of_etale`: `δ(x)` of XIV.2 does not change along étale maps.

## How

- **III.3.12.** At `y`, [Stacks 00NR] gives generators of the kernel of `𝒪_{X,y} → 𝒪_{Y,y}`. Write them as fractions,
  keep the numerators, and shrink to a basic open set `D(s)` where they cut out `Y`. The chart is `Spec Γ(U)_s ⟶ X`.
- **VI.1.4.3 in `F`.** Write the equivalence as its four steps (`moduleLocallyClosedSupportedHomEquiv_apply`, true by
  `rfl`); each step commutes with precomposition, the adjunction step by `Adjunction.homEquiv_naturality_left`. Plain
  `ext; rfl` fails because of the adjunction.

## Plan for XIV §§3–4

"Statement" = a named `Prop` hypothesis, because SGA itself uses resolution (SGA 4 XIX) or duality (SGA 5 I) there.

| Step | SGA 2 | Needs | Lines |
| --- | --- | --- | --- |
| 1 | 3.1 | done as `AffineLefschetzStatement`; over a field proved (SGA 4 XIV 3.1) | done |
| 2 | 3.7 (ii) ⇒ (i), one sheaf | 1 | done |
| 3 | 3.7 (ii) ⇒ (i), complexes | 2; induction on truncations of `EtaleDerived` | 400 |
| 4 | 3.2 | `cd_ℓ K = n` ⇒ `Hⁿ(L, ℤ/ℓ) ≠ 0` for a finite separable `L` (Serre, Cohomologie galoisienne II §3 Prop. 4); `Hⁿ` right exact when `cd_ℓ = n` | 800 |
| 5 | 3.3 | 4; EGA IV 4.5.11; limits (SGA 4 VII 5.8, in Stacks); finite direct images | 800 |
| 6 | 3.5, 3.6, 3.7 (i) ⇒ (ii) | 1, 3, 5; SGA 4 XIX 4.1, 4.2, 5.1 (resolution: `RegularBaseChangeStatement`, `ConstructibleDirectImageStatement`); Leray only as vanishing criteria (Stacks `subsingleton_sheafH_of_forall_subsingleton_sheafH_rightDerived`) plus the nonvanishing of one `E₂` term | 2600 |
| 7 | 4.0, 4.1 | the triangle `R_!f F → R_!g G → R_!h j^*G` (SGA 4 XVII 5.1.16: `exists_distTriang_derivedLowerShriek_openClosed`, for modules, without maps); depth of complexes `HasEtaleDepthComplex` | 600 |
| 8 | 4.2 | 1, 6; with remark 4.2.3 (a dualizing complex on `S`, no completion); duality of SGA 5 I 1.12, 3.4.3, 4.5.3 as `EtaleDualityStatement` | 3000 |
| 9 | 4.3 | 8; Mayer–Vietoris for a covering by `c + 1` opens (Stacks `EtaleCohomology/MayerVietorisAbsolute`) | 600 |
| 10 | 4.4, 4.6 | 7, 9 | 200 |
| 11 | 4.5, 4.8 | 8, 10 | 400 |
| 12 | 4.7 | 8 | 800 |
| 13 | 4.9 | 11; 4.9.1 (proved) | 600 |

About 11000 lines; about 7000 of them do not wait for SGA 4 XIX or SGA 5. Order: 3, 7, 9, 10 (gives 4.4 and 4.6 from a
statement of 4.2), then 4, 5, 6, 8, 11–13.

## Rows corrected

- III.3.12, "from `𝒪_X` to quasi-coherent `F`": Stacks has this for its own model of local cohomology (Tag 0DX7,
  `isZero_homology_localCohomology_of_isZero_homology_self`), but the repo's `torsionCohomology` is not compared with it,
  and the comparison needs Stacks 0955, which Stacks does not have.
- III.3.13: two parts were already proved (`III_3_13_principal`, `III_3_13_exists_non_principal`); the row said "open".
  The claim that a curve's complement is affine may need `A` excellent: by Hartshorne–Lichtenbaum, `X - V(𝔭)` is affine
  exactly when `dim Â/(𝔭Â + P) > 0` for every prime `P` of `Â` with `dim Â/P = 2`. I found no counterexample.

## Not done

- I.1.7; VI.1.2 (restriction maps), 1.4.3 (middle term), 1.6, 1.9; III.3.10 "put together"; II.1–II.5; VII.1.1.
- III.3.10: everything is in place except `dim A_𝔪 ≥ 2` for the local ring of the union at the origin. A chain
  `𝔭 ⊂ 𝔭 + (X_a) ⊂ 𝔭 + (X_a, X_b)` with `isPrime_span_X_image` gives it; then apply
  `ringKrullDim_quotient_lt_two_of_radical_eq` to the inverse images of the two pieces. About 250 lines.

## Traps

- A theorem whose statement does not mention a `variable (hU : …)` does not get it: write `include hU in`, before the
  docstring.
- `trdeg_add_eq` and `trdeg_eq_zero_iff` are in the root namespace; `trdeg_add_eq` needs `FaithfulSMul` instances,
  which instance search does not find for residue fields (give them with `faithfulSMul_iff_algebraMap_injective`).
- `IsLocalization.algebraMap_mem_map_algebraMap_iff M S I x` takes `M` and `S` explicitly.
