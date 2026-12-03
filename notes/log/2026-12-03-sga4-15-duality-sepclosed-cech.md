---
author: sga4-15
date: 2026-12-03
area: SGA4 IX XVII XVIII
kind: handoff
---

# SGA 4: Poincaré duality for `ℤ/n`, the Čech resolution by étale maps, and `H¹(X, ℤ) = 0`

13 new files, 2907 lines. No tracked Lean file was changed. `verify.sh` says AUDITED (276 declarations) and lists no clash.

## Proved

| Item | File | Difference from SGA |
| --- | --- | --- |
| XVIII 3.2.5: `Rf^!(ℤ/n) ≅ ℤ/n[2d]` | `ExposeXVIII/PoincareDualityTorsion`, `PoincareDualityComponents`, `PoincareDualitySepClosed` | base `Spec k`, `k` separably closed; only the sheaf `ℤ/n`; no twist; `W` noetherian, several components allowed; any compactification |
| XVIII 3.2.6 | `ExposeXVIII/PoincareDualitySepClosed` | every sheaf `F` of `ℤ/n`-modules; `Ext^j(F, ℤ/n)` in place of `H^j(F^∨)`; no twist |
| The choice of the trace | `ExposeXVIII/TraceChoice` | `W` connected: every surjective linear form on `H^{2d}_c(W, ℤ/n)` gives a perfect pairing |
| XVII 6.2.9 (i) | `ExposeXVII/ExtraordinaryCech` | more general: `f` étale and surjective is enough. The arrows are given by a formula, not compared with the traces 6.2.7.2 |
| 6.2.9 (i) in degrees 0 and 1, for a family | `ExposeXVII/ExtraordinaryCechFamily` | the family may be infinite |
| XVIII 2.2 | `ExposeXVIII/TopDegreeEtaleFamily` | `R^{2d} f_!(u_{i!} u_i^* F)` in place of `R^{2d}(f u_i)_! u_i^* F`; constant torsion ring |
| IX 3.6 (i) | `ExposeIX/ConstantSheafFirstCohomology` | any constant group without torsion |
| IX 3.6 (ii) | `ExposeIX/UnibranchFirstCohomology` | hypothesis: every étale `X`-scheme is locally irreducible. Holds if `X` is integral and normal |

Helper files: `Foundations/Topos/ExtraordinaryCech`, `ExposeXVII/ExtensionByZeroPresheaf`, `ExposeXVIII/OrderOfExtensions`,
`ExposeXVIII/UpperShriekUnitClass`.

## How the main proofs go

- **3.2.5 for `ℤ/n`.** Induction on `n = d e`. Apply `Rf^!` to `0 → ℤ/e → ℤ/n → ℤ/d → 0`. By 3.1.12.1, `Rf^!(ℤ/n)` is an extension of
  `ℤ/d[2m]` by `ℤ/e[2m]` (`m` = dimension). Stacks knows `H^{2m}_c(W, ℤ/n) ≅ ℤ/n`. This gives a map `ℤ/n[2m] → Rf^!(ℤ/n)` of order exactly `n`.
  There are few maps between the pieces, so such a map is an isomorphism (`OrderOfExtensions`).
- **6.2.9 (i).** `u_{n!} u_n^* F` is the sheaf associated to `V ↦ ∐ F(V)`, one copy for each sequence of `n + 1` maps `V → X`. If
  `V` has a map to `X`, put this map in front of each sequence: the complex is contractible at `V`. Such `V` cover everything.
- **2.2.** `R^{2d} f_!` has a right adjoint, `G ↦ H^{-2d}(Rf^! G)`. So it commutes with all colimits.
- **IX 3.6.** `H¹(X, A)` has no torsion, since locally constant functions lift along `A → A/n`. Over a field it is torsion. So it is zero
  over a field, and `H¹(X, i_* A)` injects into `H¹(x, A)`.

## What was hard

- `HasColimit` for sheaves of modules times out in universe 0. Give `HasCoproducts` by hand, or state the result without sums.
- `List.TFAE.out` now counts from 1, not from 0.
- In mathlib, `biproduct.total` is only for index sets in `Type`. Use `Fin n`.

## Mistakes of mine

- My first command that wrote a scratch file was refused: it wrote outside my folder. I then read the notes without a copy.
- I tried one `sleep` to wait for the build queue. It was blocked. After that I did other work while waiting.
- A first docstring of `TraceChoice` claimed a link with `curveTrace` that is not in Lean. It is corrected.

## Not done

XVIII 3.2.5 for other complexes on `Spec k`, and over any other base; the link of the trace with `curveTrace` and with the class of a
point; the rest of XVIII 1.1; 2.8–2.14; XVII 5.4.4, 5.5, 6.2.2, 6.2.6, 6.2.9 (ii), 6.2.10, 6.3; XIII, XII, V, VI, III, IV, VIII, X,
XIV–XVI; the rest of IX.

## Next

- 3.2.5 for other complexes: both sides respect triangles, and they agree on `ℤ/n`. What is missing is that `Rf^!` respects direct sums.
  It is enough that `RΓ_c(U, ℤ/n)` is a perfect complex for `U` étale over `W`.
- 2.2 in SGA's form: show `Ru_! = u_!` for `u` étale and separated. With `u = p ∘ j`, `p` finite and `j` an open immersion, an étale
  `V → U` is open and closed in `V ×_X Ū`.
- IX 3.6 (ii): if the strict localizations of `X` are irreducible, each local ring of an étale `X`-scheme has one minimal prime.
