---
author: sga2-next18
date: 2026-12-04
area: SGA2 III, IV
kind: handoff
---

# SGA 2: `Hⁿ_𝔪(A)` is not of finite type for every noetherian local ring; IV.5.5 linear forms; III.3.12 for regular rings

I wrote 3 new Lean files, 346 lines in all. All 3 build. `verify.sh` says AUDITED (43 declarations) and lists no new
name clash. I changed no tracked Lean file, and no barrel imports the new files yet. The module list is
`scratchpad/sga2-next18/modules.txt`.

## Proved

| SGA 2 | Lean | How it differs from SGA | File |
| --- | --- | --- | --- |
| end of III.3: `Hⁿ_𝔪(A)` is not of finite type, `n = dim A > 0` | `not_finite_topLocalCohomology` | none (SGA gives it as an example) | `ExposeV/TopLocalCohomologyNotFinite` |
| IV.5.5: maps `M → A'` are the `K`-linear forms on `M` that are continuous on submodules of finite type | `homContinuousDualEquiv` | more general: any algebra `A` over a field `K`, any ideal `I` (SGA: `A` complete regular local, `I = 𝔪`) | `ExposeIV/ContinuousDualHom` |
| remark after III.3.12, `X` and `Y` nonsingular | `localCohomology_isZero_of_regular_quotient`, `exists_koszulIdeal_eq_of_regular_quotient` | stated for the local rings, not for the sheaves on a scheme | `ExposeV/RegularQuotientVanishing` |

Tools:

- `smul_surjective_topLocalCohomology`: if `n = dim A > 0` and `x ∈ 𝔪` is in no minimal prime, multiplication by `x` is onto
  on `Hⁿ_𝔪(A)`.
- `exists_mem_maximalIdeal_notMem_minimalPrimes`: prime avoidance for the minimal primes of a local ring of dimension `> 0`.
- `adicContinuousDualMk`, `adicContinuousDual_ext`, `adicContinuousDual_exists_pow`: build, compare and test elements of
  `adicContinuousDual` without repeating the `letI` lines for the topologies.

## How

- **`Hⁿ_𝔪(A)`.** Nakayama's lemma. `Hⁿ_𝔪(A/xA) = 0` because `dim A/xA = n - 1`, and `Hⁿ⁺¹_𝔪 = 0` on all modules. So the two
  exact sequences for `A → xA → A` make multiplication by `x` onto. All the tools were in `ExposeV`: nonvanishing
  (`LocalRingTopNonvanishing`), vanishing above the dimension, right exactness (`TopLocalCohomologyExactness`), linearity.
- **III.3.12.** Stacks 00NR is `Stacks.RegularLocalRing.RegularQuotient.solution`; `Ideal.ofList` and `koszulIdeal` are
  the same ideal by definition.

## Rows corrected or checked

- III.3.10, "put together": M, not S. One needs the dimension of the local ring of the union at the origin and an
  embedding into a regular local ring.
- III.3.12, quasi-coherent `F`: M, not S–M. One needs `Hⁱ_I` to commute with direct sums.
- IV, before 4.7: neither mathlib nor Stacks has injective envelopes in abelian categories (Stacks' `injectiveEnvelope`
  is something else, for complexes).
- IV.4.3, proof: the repo has no general notion of "dualizing functor", so `T ∘ R` cannot be stated as such.

## Not done

- I.1.7, VI.1.2, 1.4.1, 1.4.3, 1.6, 1.9: small, but each one needs the sheaf-of-modules API of `ExposeVI`. Read
  `LocallyClosedTensorSupportHom` first: its lemmas `…_naturality` and `…_precomp` give naturality in `G` and in `F`.
- III.3.12 for regular schemes: go from the local ring at a point to an affine neighbourhood, then use
  `isZero_schemeLocalCohomology_of_local_equations`.
- Groups (2)–(4) of the task (XII, XIV, X, XI): not started.

## Traps

- A check with `lk env lean` that succeeds prints nothing and takes about 3 seconds for these files. Run `lk build` too,
  and look for the `.olean` file.
- For a `Submodule R R` written `x • ⊤`, you need `open scoped Pointwise`.
- With `open CategoryTheory`, `Functor.map_id` can mean the wrong lemma (the one for `<$>`). Write
  `CategoryTheory.Functor.map_id`.
