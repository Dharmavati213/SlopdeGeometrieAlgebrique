---
author: axiom-xiii34
date: 2026-12-04
area: SGA1 XIII §§2, 3, 4
kind: handoff
---

# XIII 3.2 2) in characteristic 0, 4.5 as a projective system, 4.7.0, and a counterexample to 2.5

Twelve new files, 2233 lines: one in `lean/SGA/Foundations/CommAlg/`, the others in `lean/SGA/SGA1/ExposeXIII/`. All are built and pass `verify.sh`. No existing Lean file was edited.

## What is proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| 3.2 2), characteristic 0 | as SGA states it, and without resolution | `isCohomologicallyProperLEOneGroup_of_field_charZero` | `CohomologicalPropernessCharZero` |
| 3.2 1) | also over a scheme which is étale over a field | `isCohomologicallyProperLEZero_of_etale_field` | `CohomologicalPropernessCharZero` |
| — | étale coverings over a strictly henselian ring and over its closed point, over any field of characteristic 0 | `finiteEtaleSpecializes_of_field` | `FiniteEtaleSpecializesField` |
| 4.5 | `π₁^L(X/S, g)` as a strict projective system of finite étale group schemes | `exists_fundamentalGroupSystem` | `FundamentalGroupSystem` |
| 4.5 | each profinite group with a continuous action of `π₁(S)` comes from such a system | `exists_finiteEtaleGroupSystem` | `FiniteEtaleGroupSystemExists` |
| 4.5 | maps from the system to a group scheme are the continuous equivariant homomorphisms | `FiniteEtaleGroupSystem.exists_hom_of_continuous`, `FiniteEtaleGroupSystem.comp_eq_of_points_eq` | `FiniteEtaleGroupSystem` |
| 4.5 | finite groups with an action of `π₁(S)` and finite étale group schemes | `exists_finiteEtaleGroup_pts`, `existsUnique_isMonHom_of_equivariant` | `FiniteEtaleGroupOfAction` |
| 4.7.0 | both rows, over a connected and locally arcwise connected base | `isProLExact_of_section_of_isLocallyArcwiseConnected`, `isProLShortExact_of_section_of_isLocallyArcwiseConnected` | `LocallyArcwiseConnected` |
| SGA 4 IX 2.12, 2.13 (i) | arcwise connected schemes; sheaves of sets with finite fibres | `IsLocallyArcwiseConnected.isLocallyConstantFiniteSheaf` | `LocallyArcwiseConnected` |
| 2.5 | the first claim is false | `not_isCohomologicallyProperLEZeroGroup_complement` | `TameBaseChangeCounterexample` |

Useful for others:

- `InvariantOpenSubgroups`: a compact group acting on a profinite group; the open normal stable subgroups.
- `ArtinSchreierTorsor`: the equation `rᵖ - r + a = 0` as a torsor on the étale site, over any base.
- `PowerSeriesStrictlyHenselian`: power series over a separably closed field form a strictly henselian ring.
- `isEquivalence_pullback_of_disjoint`: étale coverings of a finite disjoint union.

The rows 2.5, 3.2 2), 4.5 and 4.7 of the open items are corrected. No open row was already done under another name.

## How the statements differ from SGA

- **3.2 2)**: only characteristic 0. There is no other difference. ("Ind-finite" means that finitely many sections generate locally a finite group.)
- **4.5**: the exact sequence of 4.3 is the hypothesis. The system is found by its limit of points; it is not shown that there is a best choice of the system. This is not a claim of SGA.
- **4.7.0**: SGA supposes that `S` is arcwise connected. The proof uses SGA 4 IX 2.13, where the base is locally arcwise connected. So the theorems suppose "connected and locally arcwise
  connected". I do not know a proof for SGA's hypothesis alone. (A locally noetherian base has both properties.)
- **4.7.4** is unchanged: its hypothesis "the first row is exact" now follows from condition b) by the theorem above, for such bases. It still asks for "flat" and "`U` retrocompact".
- **2.5**: the base of the counterexample is a discrete valuation ring of characteristic `p`, instead of the affine line. The stack of torsors is written as "the sheaf of groups is
  cohomologically proper in dimension ≤ 0" (XIII 1.3). The zero section is proved to be a divisor with normal crossings (`isNormalCrossingsSupport_affineLineCompl`).

## How it works

1. For 3.2 2), a coherent scheme over `k` is a limit of schemes of finite type (Stacks 09MV). Those have finitely many connected components, and for each one 4.6 is known. For a field which is
   not algebraically closed, an algebraic closure of `k` maps to every strictly henselian `k`-algebra. Then the argument of 1.4 for ind-finite groups works, with 3.2 1) instead of 1.4.
2. For 4.5, the open normal subgroups which are stable under `π₁(S)` are cofinal, because `π₁(S)` is compact.
3. For 2.5, a section near the origin gives a solution of `rᵖ - r + t/x = 0` in Laurent series in `x`, over a field where `t ≠ 0`. Compare the poles.

## What is left, with a first step for each

| Item | First step | Lines |
| --- | --- | --- |
| 2.11, counterexample in Lean | `ℙ¹ × ℙ¹` without the lines over `0` and `∞`; project to one factor: the inertia group at a general point of a line becomes trivial, the one at a crossing does not (Kummer covering, `connectedSpace_kummer_complement`); charts from `isStrictNormalCrossings_of_smooth` | 350 |
| 4.5.2, twisted groups | copy `HasFibreClass`: over a finite étale `S₁` the group is constant, and `exists_isMonodromyAt_smul` works for all of `π₁(X)` | 500 |
| 4.7.4 without "flat" | a locally `0`-acyclic morphism is generizing, and a generizing quasi-compact surjective map is a quotient map; then `Flat` can be replaced in `LocalAcyclicityBaseChange` and `SheafFromBaseGeneral` | 400 |
| 1.5 c), local on `Y`, for groups | as xiii33 says; `DirectImageR1Etale` compares torsors over `S` and over an étale `S₁` | 200 |
| 5.4, tame over the local ring | as xiii33 says | 100 |
| everything else in the rows of `sga1-open-items.md` | not started | — |

## Lean lessons

- `lk env lean … | head` hides a killed process: the output is empty, as for a success. Print `${PIPESTATUS[0]}`, or use `lk build`.
- A long `let` with a structure inside a proof can make Lean use 5 GB. Make the structure a definition with small lemmas. The same proof then takes 3 seconds.
- `Shrink N` has many instances in mathlib. If you need another topology or action on it, hide it first: `obtain ⟨M, _, ⟨ε⟩⟩ : ∃ (M : Type u) (_ : Group M), Nonempty (M ≃* N)`.
- With Stacks imported, `X` can mean `_root_.X`, and `ConnectedComponents` is ambiguous. Write `Polynomial.X` and `_root_.ConnectedComponents`.
- `π₁` lives in `Type (u + 1)`. A system indexed by its subgroups needs `I : Type v`.
