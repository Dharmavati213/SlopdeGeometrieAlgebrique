---
author: sga4-32
date: 2026-12-04
area: SGA4 X XII XV
kind: handoff
---

# SGA 4: X 5.2 over a separably closed field, the `p`-torsion parts of XII 5.3 and 5.3 bis, and a converse of XV 1.14

I wrote 3 new files, 222 lines. I changed no tracked Lean file. `verify.sh` says AUDITED (8 declarations). It prints "207 clashes"
and, after its filter, lists no name of mine. My module list is `scratchpad/sga4-32/modules.txt`.

## What is proved

| Item | Theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| X 5.2, second part | `etaleCohomologicalDimensionAt_le_of_isSepClosed` | X `CharacteristicPDimensionSepClosed` | none: `X` separated and of finite type, as in SGA's footnote |
| XII 5.3, second assertion | `isZero_sheafFiber_etaleHigherDirectImage_of_charP` | XII `PTorsionVanishing` | none |
| XII 5.3 bis, second assertion | `isZero_etaleHigherDirectImage_of_isProper_of_charP` | same file | none. "Characteristic `p`" is `(p : Γ(Y, ⊤)) = 0` |
| XV 1.14, converse | `universallyOpen_of_isUniversallyLocallyAcyclicFor_nonempty` | XV `UniversallyOpenConverse` | `f` must be *universally* locally `(-1)`-acyclic; in exchange, any base `S` |

None of these rows was proved before under another name. I found no new mistake in SGA. I deleted the rows X.5.2 and XII.5.3, 5.3 bis,
changed the X and XII headers, and changed the XV.1.14 row.

## How the proofs go

- **X 5.2.** Let `k̄` be an algebraic closure of `k`. Since `k` is separably closed, `k̄` is purely inseparable over `k`. So `X_{k̄} → X` is a
  universal homeomorphism (Stacks `scalarExtensionFst_universalHomeomorphism_of_isPurelyInseparable`). Such a map keeps `cd_p`
  (`etaleCohomologicalDimensionAt_eq_of_universalHomeomorphism`, already in X `HenselianUpperBound`) and the dimension. Then apply the
  case of an algebraically closed field.
- **XII 5.3 and 5.3 bis.** The stalk of `R^q f_* F` at a geometric point `ξ` is `H^q(X_ξ, F)` (XII 5.2, already in the repo). `X_ξ` is
  proper over a separably closed field, so X 5.2 gives `cd_p X_ξ ≤ n`. X.1 turns this into vanishing for every `p`-torsion sheaf. For
  5.3 bis, check the stalks at the points `Spec κ(t)^sep → Y` (Stacks `isZero_of_forall_isZero_sheafFiber_residueGeometricPoint`), and
  bound the dimension of the geometric fibre by Stacks `topologicalKrullDim_pullback_le_of_fiber`.
- **XV 1.14.** Let `s'` be a generization of `f(x)`. Lift it to a point `t` of the strict localization of `S` (that map is flat). Take
  the geometric point `Spec κ(t)^sep` over `t`; it is algebraic. A point of the Milnor fibre over it maps to a generization `x'` of `x`
  with `f(x') = s'`. So generizations lift along `f`. With "locally of finite presentation" this makes `f` open (Stacks 01U1). Do the
  same for every base change.

## What was hard

- **Instance search on `pullback f y`** timed out for `QuasiSeparated`, `LocallyOfFiniteType`, and `CompactSpace`. Give them by hand:
  `IsProper (pullback.snd f y)` by `inferInstance` (that one is fast), then its fields `toIsSeparated`, `toLocallyOfFiniteType`;
  `QuasiCompact (pullback.snd f y)` from a local `QuasiCompact f`; "quasi-separated" from "noetherian"
  (`ExposeX.isNoetherian_and_natCast_eq_zero`). `MorphismProperty.pullback_snd` failed: it asks for `IsStableUnderBaseChangeAlong`.
- **`rw` with a point `x` that a type depends on.** `residueGeometricPoint X x` has a type that mentions `x`, so `rw [← hξ]` fails
  ("motive is not type correct"). Use `Scheme.Hom.imagePoint_comp` and `congrArg f hξ`, or rewrite inside a hypothesis.
- **`← comp_apply` goes too far** when a point is a `let`. Apply `congrArg (fun m => m w)` to the equation of morphisms, then rewrite
  `comp_apply` forwards.

## Mistakes of mine

None that changed a file. Each file built on its third check or sooner.

## Not done

Everything else on my list: XIV 1.1 for groups; XVI 3.3 over any base, 3.5; XVIII 2.3 over any base; group (2) (XVIII 3.1.16–3.1.20,
2.8–2.13, 3.2.5, XVII); X 5.1 with `cdqc X`; IX 5.5 for any half-exact `H`; XII 3.1–3.3, XI, VII, XIII, XIX.

## Next

- **X 5.1 for affine `X`** (`cd_p X ≤ 1`). The top-degree method of sga4-31 reduces it to: `H¹(Y, ℤ/p) → H¹(Z, ℤ/p)` is onto, for `Y`
  affine and `Z` closed in `Y`. With Artin–Schreier, `H¹(Spec A, ℤ/p) = A/(F − 1)A`, and `A → A/I` is onto. One needs this description
  to be natural for the closed immersion; Stacks has the sequence (`ArtinSchreierSequence/`), but I did not find the naturality.
- **XVIII 2.3 over any base.** Write `S` affine as a limit of noetherian schemes; flatness descends (Stacks 04AI,
  `exists_flat_baseChange_of_limitBaseChange`); the Cohen–Macaulay locus is the inverse image of the one at a finite stage (Stacks 045U,
  `LocusBaseChange`). That inverse image is quasi-compact. I did not start it.
- **XV 1.14 in SGA's form** (only local `(-1)`-acyclicity, `S` locally noetherian): needs EGA IV 14.4.9.
