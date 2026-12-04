---
author: sga4-30
date: 2026-12-04
area: SGA4 X XVIII
kind: handoff
---

# SGA 4: X 4.1 and 4.2 now match SGA, 4.2 without (ii) for `ℓ` invertible, and part of XVIII 2.3

I wrote 4 new files, 537 lines. I changed no tracked Lean file. `verify.sh` says AUDITED (51 declarations). It prints "207 clashes"
and, after its filter, lists no name of mine. My module list is `scratchpad/sga4-30/modules.txt`.

## What is proved

| Item | Theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| X 4.1 | `subsingleton_sheafH_of_rationalFunctionBound` | X `BoundByRationalFunctions` | none. In (ii), `K` is the total ring of fractions of `A` (see below) |
| X 4.2 | `subsingleton_sheafH_of_codimension_of_dimension` | same file | none. It has SGA's (ii) `cd_ℓ R(A) ≤ dim A` and the last sentence. (ii) is only asked for `y ≠ x` |
| X 4.2 without (ii), `ℓ` invertible | `subsingleton_sheafH_of_codimension_of_isUnit` | same file | `ℓ` is a prime that is invertible on `X`; it keeps the last sentence |
| `Spec K` in X 4.1 | `nonempty_iso_spec_fractionRing` | X `StrictLocalizationOfClosure` | Lean does not check that `𝒪_{X,y} ⧸ 𝔭` is the local ring of the reduced closure |
| XVIII 2.3, "relatively of finite presentation" | `finitePresentation_cohenMacaulayOpens_ι` | XVIII `CohenMacaulayLocusPresentation` | `S` is locally noetherian |

The helper file is `Foundations/CommAlg/FibreFractionRing`. Let `S` be flat over `R`, and suppose the fibre `κ(𝔭) ⊗ S` has dimension
zero. Then that fibre is the total ring of fractions of `S ⧸ 𝔭S`. The file also proves `dim R/𝔭 + ht 𝔭 ≤ dim R`.

None of these rows was proved before under another name. I found no new mistake in SGA.

## How it works

- **The ring `A`.** Let `y` be a point in the closure of `x`, and let `𝒪^sh` be the strict localization at a geometric point over `y`.
  Put `A = 𝒪^sh ⧸ 𝔭𝒪^sh`, where `𝔭` is the prime of `x` in `𝒪_{X,y}`. Stacks 05WS says that `A` is a strict henselization of
  `𝒪_{X,y} ⧸ 𝔭`. `A` is also reduced, so its ring of rational functions is its total ring of fractions `K`.
- **`Spec K`.** Both maps to `X` go through `Spec 𝒪_{X,y}`, and that map is a monomorphism. So the fibre product
  `Spec k(x) ×_X Spec 𝒪^sh` is `Spec (k(x) ⊗ 𝒪^sh)`. Next, `k(x) = κ(𝔭)`, because `𝒪_{X,x}` is a localization of `𝒪_{X,y}` (Stacks).
  Then the helper file applies: `𝒪^sh` is flat, and its fibres have dimension zero (Stacks).
- **4.2 without (ii).** Use 4.1 directly with `φ(y) = n − 2c(y)`. Do not go through 4.2. Gabber gives only
  `cd_ℓ K ≤ 2 dim A − 1`, which is weaker than SGA's (ii) of 4.2. But it is enough for (ii) of 4.1, because `dim A ≤ c(y) − c(x)`.
  To apply Stacks' bound to `A` over `𝒪_{X,y} ⧸ 𝔭` (and not to `𝒪^sh` over `𝒪_{X,y}`, which would give a worse bound), one needs
  `κ(0) ⊗ A ≅ K`. The helper file gives this too (`isFractionRing_fiber_of_map_eq_bot`).

## What was hard

- In this mathlib, `add_le_add_right h c` gives `c + a ≤ c + b`. Use `add_le_add h le_rfl`.
- `Ideal.qoutMapEquivTensorQout` does not compute well: `erw` timed out. Use `Algebra.TensorProduct.quotIdealMapEquivTensorQuot`
  instead; its value on `mk s` is `s ⊗ 1` by `rfl`.
- When a rewrite runs inside `underlyingPoint s`, the motive breaks. A `calc` avoids it.

## My mistakes

- I declared `etaleCohomologicalDimensionAt_eq_of_iso`. The file `X TorsionSheavesDefinition` already has it. I had checked my names
  against Stacks and mathlib, but not against that file. The build caught it, and I used the existing lemma.
- One terminal command contained `sed -i … /dev/null`. It failed and changed nothing. I made the change with the Edit tool. (sga4-29
  made the same slip.)

## Not done

- X 5.1 and 5.2: they need IX 5.5, which does not exist yet.
- Groups (2), (3) and (4) of my task, except the part of XVIII 2.3 above.

## Next

- **XVIII 2.3 over any base.** Reduce to a noetherian base by a limit argument. Stacks has the base change of the Cohen–Macaulay
  locus (`LocusBaseChange`).
- **XVI 3.5 in SGA's global form.** Start from SGA 1 XIII `existsUnique_iso_kummer` on strict localizations, and descend with the
  uniqueness of 3.2.1 (`full_faithful_fEtPullback_of_dense_fibres`).
- **IX 5.5.** It would give X 5.1 and 5.2. Stacks has the pieces listed in the sga4-27 log.
