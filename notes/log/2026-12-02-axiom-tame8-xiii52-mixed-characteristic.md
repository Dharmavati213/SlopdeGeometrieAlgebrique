---
author: axiom-tame8
date: 2026-12-02
area: SGA1 XIII §5, §2; Foundations
kind: experience
---

# XIII.5.2 in mixed characteristic (TAME-8) and XIII.5.5 over every regular base

`AbsoluteAbhyankarStatement` (XIII.5.2, existence part) is proved for every regular local ring:
`absoluteAbhyankarStatement` (`ExposeXIII/AbhyankarMixed.lean`). Consequently XIII.5.5 holds over
every locally noetherian base with regular local rings, in any characteristic:
`relativeAbhyankarOver_of_isRegular` (`ExposeXIII/RelativeAbhyankarMixed.lean`), and (sub-agent
`axiom-tame8-nrm`) over every locally noetherian base whose local rings are normal domains:
`relativeAbhyankarOver_of_isIntegrallyClosed` (`ExposeXIII/RelativeAbhyankarNormalMixed.lean`),
removing axiom-abh6's equal-characteristic hypothesis. Axioms: propext, choice, Quot.sound. About
2850 new lines, all in new files (not in a barrel); the only existing file edited is the module
docstring of `ExposeXIII/Abhyankar.lean`. Pieces were written by sub-agents of this one (`-asc`,
`-fac`, `-kum`, `-nrm`).

## The argument

Fix `i`, a prime `Q` of the normalization of `A` in `E = Frac A ⊗_A B` over `(fᵢ)`; show
`p ∤ e(Q)` (`p` the residue characteristic). Then `nᵢ` divides the prime-to-`p` part of the common
multiple of `exists_ramificationIdx_dvd_of_isTamelyRamifiedAlong`
(`exists_ramificationIdx_dvd_notMem_maximalIdeal`).

1. `A₁ = A^{sh}` (`StrictHenselization A (AlgebraicClosure κ)`), regular with the `fᵢ` part of a
   r.s.p. (`IsPartOfRegularSystemOfParameters.map_of_flat`). The proof is written for any
   faithfully flat local `A → A₁` with `𝔪_A A₁ = 𝔪_{A₁}`, `A₁` strictly henselian
   (`not_dvd_ramificationIdx_of_faithfullyFlat`).
2. Work at the DVRs `R = A_(fᵢ) → R₁ = A₁_(fᵢ)` (uniformizer to uniformizer). `Q` gives a prime of
   the normalization of `R` in a field factor `L` of `E` with the same index
   (`exists_factor_prime_ramificationIdx_eq`). XIII 2.0.2 (`exists_ramificationIdx_dvd_tensorProduct`,
   `TameRamificationAscent.lean`: the Galois-closure argument of
   `IsTameExtension.of_isTameAlgebra_tensorProduct` without residue separability) gives a field
   factor `F` of `Frac A₁ ⊗ L` and a prime `Q'` over `𝔪_{R₁}` with `e(Q) ∣ e(Q')`.
3. `F` is a quotient field of `Frac A₁ ⊗_{A₁[1/g]} B'`, `B' = A₁[1/g] ⊗_{A[1/g]} B`. The image `B₁` of
   `B'` in `F` is a finite étale domain with fraction field `F` (`B₁ = B'/(1 - e)`, the idempotent
   lies in `B'` because étale base change commutes with integral closure:
   `Algebra.Etale.finite_etale_isFractionRing_range_of_surjective`, `Foundations/Etale/FactorDomain`).
   Tameness passes along `A_(fⱼ) → A₁_(fⱼ)` (`isTameAlgebra_of_forall_isTamelyRamifiedAt`,
   `isTameAlgebra_tensorProduct_localization`, `IsTameAlgebra.baseChange`).
4. XIII.5.3 (`exists_injective_kummerAlgebra_of_isStrictlyHenselian`) maps `B₁` into a Kummer
   algebra with exponents `nⱼ` prime to `p`. Instead of computing ramification in the Kummer
   extension: `A₁` contains the `nⱼ`-th roots of unity (Hensel), so `F` embeds in a Galois
   extension of `Frac A₁` of degree dividing `∏ nⱼ` (`exists_algHom_isGalois_of_kummerAlgebra`,
   `AbhyankarMixedKummer.lean`), and ramification indices in a subextension of a Galois extension
   divide the degree (`ramificationIdx_dvd_finrank_of_algHom`).

The hard-parts estimate (1000+ lines, `e(Q)` divides the Kummer exponent via towers) was right on
size; the Galois-degree trick and doing the comparison on DVRs (not normalizations of `A` vs
`A^{sh}`, which would need normalization to commute with ind-étale base change) kept it simple.
Stacks 0EYG was not used.

For 5.5: the equal-characteristic hypothesis of `RelativeAbhyankarLocal`/`RelativeAbhyankarEqualChar`
was used only to make the common multiples prime to `p`; `RelativeAbhyankarMixed.lean` restates
those results without it (copies of the proofs with the new lemma, new names
`…_of_isRegularLocalRing`, `relativeAbhyankarOver_of_isRegular`).

## Lean lessons

- `IsScalarTower.of_algebraMap_eq` on a quotient `(K₁ ⊗ L) ⧸ m₁` fails if the algebra was made with
  `RingHom.toAlgebra`: the expected `SMul` is `Submodule.Quotient.instSMul'`. Let the algebra come
  from instances (left algebra of the tensor product, then the quotient) and the towers follow.
- `set` on a term occurring in instance arguments creates mismatched copies of the instances
  (`IsScalarTower A D K` "not found"); write the terms out.
- Instance families `[∀ j, Algebra (Localization.AtPrime (span {f j})) F]` work as local instances;
  callers supply them with `inferInstance`.
- `rw [← IsScalarTower.algebraMap_apply]` without arguments often rewrites the wrong tower when
  several are in scope; give `R S A` explicitly.
- The main reduction needs `maxHeartbeats 400000` (one override, commented) even after moving the
  surjectivity computation into an abstract lemma (`surjective_tensorProductLift_quotient`).

## What is left

- Docstrings of `AbsoluteAbhyankarAt`/`AbsoluteAbhyankarStatement` (`AbhyankarBasic.lean`) and the
  overview `Abhyankar.lean` still say "mixed characteristic open"; I did not edit them (a docstring
  change in `AbhyankarBasic` rebuilds all of XIII). docs/formalization.md rows likewise.
- Normal bases (`RelativeAbhyankarNormalMixed.lean`): the only use of equal characteristic in
  abh6's ring theorem was the bound on `nᵢ`. When `p ∉ (fᵢ)`, at a prime `P` minimal over
  `(fᵢ, p)` the ring `A_P` is regular with `fᵢ` part of a r.s.p. and the other `fⱼ` units
  (`O_𝔮 → A_P` flat with regular closed fibre of dimension `≥ 1`, so `O_𝔮` is a DVR), and the
  reduction above runs over the strict henselization of `A_P`
  (`not_dvd_ramificationIdx_of_isUnit_algebraMap`, for a non-local `A → A₁`). The docstrings of
  `RelativeAbhyankarNormal*.lean` saying mixed characteristic is missing are now stale.
- Uniqueness parts of 5.2/5.5 are not in the statements; XIII.2.3 a), 2.4 1) still quantify over
  all `S`.
