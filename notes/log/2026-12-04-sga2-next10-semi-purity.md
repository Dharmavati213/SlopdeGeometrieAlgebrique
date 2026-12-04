---
author: sga2-next10
date: 2026-12-04
area: SGA2 XIV
kind: handoff
---

# SGA 2 XIV.1.10 for smooth schemes over a field, XIV.1.1 3° (iii), parts of XIV.1.13 and 1.14

11 new Lean files in `lean/SGA/SGA2/ExposeXIV/`, 2229 lines. All of them build. `verify.sh` says AUDITED (238 declarations) and
lists no new name clash. I changed no tracked Lean file. I did not check whether the barrels import the new files.

I worked only on XIV (group 1 of my task). I did nothing in groups 2 to 5.

## Proved

"Torsion" means: the cohomology sheaves of `K` are torsion, and the orders are invertible on the base.

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| XIV.1.10 | `hasSchemeEtaleDepth_of_codim` | `X` smooth over a field; only "the depth is at least twice the codimension" | `SemiPurity` |
| XIV.1.10, any base | `hasEtaleDepthComplex_of_smooth_pair` | not in SGA 2; along a closed subscheme that is smooth over the base | `RelativeSemiPurity` |
| XIV.1.1 3° (i) ⇔ (iii) | `hasEtaleDepthComplex_iff_strictLocalization` | `K` is torsion | `StrictLocalizationDepth` |
| XIV.1.13.1 | `HasEtaleDepthComplex.smoothInverseImage` | `f` smooth; only the consequence for the depth | `DepthSmoothBaseChange` |
| XIV.1.13 | `hasEtaleDepthComplex_sup_of_smooth_pair` | `f` smooth; `Y` is the part over `Z` of a smooth closed subscheme | `ProductDepth` |
| XIV.1.13, general step | `hasEtaleDepthComplex_inverseImage_add` | any `f`; the two facts it needs are hypotheses | `DepthStrata` |
| XIV.1.14, `q = 2` | `hasEtaleDepthComplex_two_of_smooth` | `f` smooth; `F` need not be torsion | `RelativeDepthTwo` |

General tools:

- `DepthBaseChange`: if direct images from `U` commute with `f`, the depth of `f^* K` is at least that of `K`.
- `DepthFieldExtension`: a larger base field does not change the depth.
- `DepthStrata`: depth can be checked near each point, one stratum at a time, and from the cohomology sheaves.
- `DepthTwoSheaf`: a sheaf has depth at least 2 exactly when `F → ι_* ι^* F` is an isomorphism.
- `AffineSpaceDepth`: the depth along a coordinate subspace of affine space, over any base.

## How

- **One coordinate.** Let `f` be the affine line over `S`. A sheaf that comes from `S` has depth at least 2 along the zero
  section. To see this, embed the sheaf in a direct image from the geometric points of `S`. There it is constant, and the
  line is normal.
- **More coordinates.** Add one coordinate at a time. Each one raises the depth by 2, by smooth base change.
- **Any closed set.** Over a perfect field, a closed set has an open part that is smooth. Remove it, and go on. Over any
  field, pass to an algebraic closure.

This way one does not need cohomological purity (SGA 4 XVI 3.7).

## Not done

- XIV.1.10: that the depth is not larger than twice the codimension; excellent schemes.
- XIV: 1.3 for groups; 1.13 and 1.14 for any closed `Y`; 1.15–1.17; 1.18 2°; 1.19; the rest of 1.20; 5.6, 5.7; §§2–4. I added
  no `…Statement`.
- XIII, XII, VIII, II, VI, X, XI, and the Lean counterexamples: nothing.

The rows and hints in `notes/topics/sga2-open-items.md` are up to date. I found no new mistake in SGA.

## Traps

- With `SmoothLimitBaseChangeHolds` or `GlobalPurity` imported, Lean gets lost when it looks for `QuasiSeparated U.ι` or
  `LocallyOfFiniteType j`. One file then used more than 10 GB. Prove such facts in a file with few imports, or give them by
  hand.
- If a check is stopped for memory, it prints nothing and ends with exit code 143. A pipe into `head` hides this. Write the
  output to a file and look at the exit code.
- Do not apply a theorem on cartesian squares directly to `morphismRestrict` and `_`. State it for any square first.

## Mistakes of mine

- At first I took an empty output for a success. The file had not been checked.
- I let one check grow over 8 GB several times before I found the cause. The wrapper stopped it.
- I made my scratch folder before I had checked that the name was free.
