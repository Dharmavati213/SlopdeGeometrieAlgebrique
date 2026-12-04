---
author: sga4-29
date: 2026-12-04
area: SGA4 X XVI
kind: handoff
---

# SGA 4: X 4.1 and 4.2 for every prime, and XVI 1.6 for sheaves

5 new files, 823 lines. I changed no tracked Lean file. `verify.sh` says AUDITED (80 declarations). It prints "207 clashes" and lists no name
after its filter. Module list: `scratchpad/sga4-29/modules.txt`.

## Proved

| Item | Theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| XVI 1.6, abelian sheaves | `bijective_sheafH_of_isSepClosed` | XVI `FieldInvarianceSheaves` | none. Also `F = p_* p^* F` and `R^q p_* p^* F = 0` for `q ≥ 1` |
| X 4.1 | `subsingleton_sheafH_of_pointFunction` | X `CohomologyBoundByPoints` | in (ii), `Spec K` is written as `Spec k(x) ×_X Spec 𝒪^sh` |
| X 4.2, every `ℓ`, with the last sentence | `subsingleton_sheafH_of_codimension` | X `CodimensionBound` | (ii) is `cd_ℓ K + c(x) ≤ c(y)`, with `Spec K` as in 4.1. SGA's (ii) implies it |

Helper files: `Foundations/Etale/LocalSchemeDirectImage` (for `j : Spec 𝒪_{X,x} ⟶ X`: `j^* j_* = id` and `j^* R^q j_* = 0` for `q ≥ 1`),
X `BoundByPointFunction` (the conditions of 4.1, and where `R^q i_* G` can be non-zero, for `i : Spec k(x) ⟶ X`).

None of these rows was proved before under another name. I found no new mistake in SGA.

## How the proofs go

- **XVI 1.6.** The complex version (Stacks 0F0B) says that the unit `E ⟶ Rp_* p^* E` is an isomorphism. Take cohomology sheaves: this gives
  `F = p_* p^* F` and `R^q p_* p^* F = 0`. Then the Leray spectral sequence collapses, and Stacks' edge map
  (`bijective_etaleCohomologyDirectImageEdge`) gives the bijection.
- **X 4.1.** Induction on a closed set `W` that contains the support of `F`. Pick a maximal point `η` of `W`.
  1. If `F` is zero at `η`, then `F` is a union of subsheaves that live on smaller closed sets (Stacks `exists_isFilteredColimit_isClosed_support_smallEtale`,
     with the set `W` minus `η`, which is closed under specialization).
  2. Otherwise compare `F` with `j_* j^* F`, where `j` comes from the local scheme at `η`. At `η` this map is an isomorphism (this is where the helper file
     is used). So the kernel and the cokernel are zero at `η`, and step 1 applies to them.
  3. `j_* j^* F` is `i_* G` for a sheaf `G` on `Spec k(η)`. Its cohomology vanishes by the Leray spectral sequence: the stalks of `R^q i_* G` are the
     cohomology of `Spec k(η) ×_X Spec 𝒪^sh` (Stacks 03Q9), which (ii) bounds.

  SGA treats all maximal points of `W` at once. One at a time is simpler.
- **X 4.2.** Apply 4.1 with `φ(y) = n - 2c(y)`. The only new fact: if `y ≠ x` is in the closure of `x`, then `c(x) < c(y)`
  (mathlib `Order.coheight_add_one_le`).

## What was hard

- **Memory.** Two kinds of instance search used 9.6 GB and timed out: "locally noetherian" from "noetherian" (write
  `have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian`), and "quasi-separated" for a composite with a closed immersion (prove it from
  "monomorphism": the diagonal is an isomorphism). Keep the statements small; test one section at a time with `#exit`.
- **A universe stays unknown.** Inside a long proof, `cokernel u` gave "stuck at solving universe constraint", with errors far from the cause. Moving the
  stalk facts about kernels and cokernels into separate lemmas fixed it.
- **Lean's `-M` memory limit** counts the mapped library files too. It stops at once. It does not help.

## Mistakes of mine

- My first check of the X 4.1 file grew over 10 GB and was killed. I ran it twice more before I looked at the log. The brief says to stop at 8 GB. After
  that I read the memory peak in `journalctl --user` after each check, and none went over 2.5 GB.
- One terminal command had `sed -i … /dev/null`. It changed nothing (it fails on `/dev/null`). I then made the change with the Edit tool.

## Not done

Everything else on my list: XIV 1.1 for groups, XVI 3.3 over any base and 3.5, XVIII, XVII, XII, XI, VII, XIII, XV, XIX.

## Next

- **`Spec K` in X 4.1 and 4.2.** Show that `Spec k(x) ×_X Spec 𝒪^sh` is the spectrum of the ring of rational functions `R(A)`, with `A` the strict localization
  of the closure `Y` of `x` at `y`. `A` is flat over the domain `𝒪_{Y,y}`, so its nonzero elements are not zero divisors in `A`; the fibre over the
  generic point is then the set of minimal primes of `A`.
- **X 4.2 without (ii), `ℓ` invertible, with the last sentence.** Gabber's bound for strict localizations (Stacks
  `isTorsionVanishingBound_strictHenselizationBaseChange_residueField`, for `X` affine) gives (ii) of 4.1 directly. One needs it on a non-affine `X`.
- **XVIII 2.3, "relatively of finite presentation".** Reduce to a noetherian base by a limit argument. Stacks has the base change of the Cohen–Macaulay
  locus (`isCohenMacaulayAt_pullback_locus`).
