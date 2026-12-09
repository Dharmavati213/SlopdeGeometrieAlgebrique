---
author: axiom-xiii41
date: 2026-12-04
area: SGA1 XIII §5
kind: handoff
---

# XIII 5.4: `U'₁` is tame over the local ring, over any base

One new file, 372 lines: `lean/SGA/SGA1/ExposeXIII/RootAdjunctionTame.lean`. It builds and passes `verify.sh` (AUDITED, no clash of mine). No
existing Lean file was edited. I edited one row of `notes/topics/sga1-open-items.md` (5.1–5.5). The module list is in the scratchpad:
`axiom-xiii41/modules.txt`.

## What is proved

| Item | Result | Main theorem |
| --- | --- | --- |
| 5.4, last claim | `U'₁ ⟶ U₁` is étale | `etale_globalKummer_localRing` |
| 5.4, last claim | `U'₁` is tamely ramified over `X₁ = Spec 𝒪_{X,x}` relative to `S`, any base | `isTamelyRamifiedCovering_globalKummer_localRing` |
| — | a tameness criterion at a point, where the test fields contain roots of unity | `exists_isTameAlgebra_of_hasSections_kummer_of_isPrimitiveRoot` |
| — | over a field with roots of unity and roots of the `cᵢ`, every point of `Spec M[Tᵢ]/(Tᵢ^{nᵢ} - cᵢ)` lies on a section | `hasSections_specMap_kummerAlgebra_of_isPrimitiveRoot` |

With `exists_smooth_globalKummer` and `connectedSpace_globalKummer_localRing` (earlier helpers), all of 5.4 is now proved over any base.

**Differences with SGA.** The divisor is `Σ div fᵢ` with global `fᵢ` (`IsStrictNormalCrossings`), as in SGA's statement. Tameness is
"relative to `S`" and not "relative to `S₁`" (the local scheme of `S`): this is the same, because `X₁ ⟶ S` goes through `S₁ ⟶ S`, which
is a monomorphism. The point `x` is given by a geometric point `ξ` over it, as in `connectedSpace_globalKummer_localRing`. No mistake in SGA.

## How it works

1. **Étale.** Over the strict localization, the Kummer covering is étale (`etale_kummerMap_restrict`), and it is the pullback of `U'₁`
   (the square from the proof of `connectedSpace_globalKummer_localRing`). The map from the strict localization to `Spec 𝒪_{X,x}` is
   surjective, flat and quasi-compact, and mathlib knows that étaleness comes down along such maps (`DescendsAlong`).
2. **Tame.** The plan in xiii39's log ("the lift itself is the section") does not work: over a field `M` in which `fᵢ` has an `nᵢ`-th
   root, `M[T]/(T^n - f)` splits only if `M` has the `n`-th roots of unity. But in the criterion `isTameAlgebra_of_hasSections_kummer`,
   the test fields contain an algebraically closed field, so they do have these roots. The ring form of the criterion
   (`exists_isTameAlgebra_of_hasSections_kummer`) forgets this. So I copied its proof with the extra hypothesis "`M` has a primitive
   `nᵢ`-th root of unity" (about 100 lines, the same proof).
3. Then a prime of `M[Tᵢ]/(Tᵢ^{nᵢ} - cᵢ)` is the kernel of `Tᵢ ↦ αᵢ ζᵢ^{kᵢ}`, so every point lies on a section.
4. The local rings at the maximal points of the divisor in the geometric fibres of `X₁` are discrete valuation rings because
   `Spec 𝒪_{X,x} ⟶ X` is weakly étale (`exists_isDiscreteValuationRing_of_weaklyEtale`).

## What is left (the rest of the task), with a first step for each

I stopped here to keep context for a clean hand-off. Nothing of groups (2)–(5) was started, and I did not check those rows against the
Lean files; the next helper should do that first.

| Item | First step | Lines |
| --- | --- | --- |
| 5.3, the group `π₁^tame(U)` | needs an absolute notion of tame covering (no base `S`; `IsTamelyRamifiedAlong` in ring form) and its Galois category; then the Kummer tower (`KummerUniversalCovering`) gives the universal covering and the group is the limit of the `∏ μ_{nᵢ}`. Note: even the relative group (5.6) is not computed yet | 300 |
| 4.4 third part, flat `Z` | in `exists_proper_smooth_limitModel` replace "smooth" by "flat with separable connected geometric fibres"; `IsStrictNormalCrossings` already forces smoothness near the divisor | 200 |
| 4.7.4 without "flat", "retrocompact" | as in the 4.7 row (SGA 4 XV 1.15 without "flat"; a limit argument for non-quasi-compact `j`) | 600 |
| 2.8 without "smooth" | a noetherian model of a proper `f` with a divisor, and local `0`-acyclicity at the stage | 400 |
| groups (3)–(5) | not started; the plans in the rows still hold | — |

## Lean lessons

- `(@Surjective ⊓ @Flat ⊓ @QuasiCompact) c` as the type of a `have` fails with a universe error ("Type u" vs "Type (u+1)"). State the
  `have` as `(Surjective c ∧ Flat c) ∧ QuasiCompact c` and give `(P := @Etale) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)` to
  `MorphismProperty.of_isPullback_of_descendsAlong`.
- `rw` inside `KummerAlgebra n c ⧸ v.asIdeal` with `v` a point of `Spec` fails ("not type-correct under implicit transparency"). Prove the
  ring statement for an ideal `P` with `[P.IsPrime]`, then apply it to `PrimeSpectrum.asIdeal v`.
- `subst` cannot replace `y` by `η.imagePoint` when the field of `η` depends on `y` (`AlgebraicClosure (residueField y)`). Introduce a
  second point `w` with `η.imagePoint = w` and substitute `w`, as in `TameSpread`.
- A primitive `n`-th root of unity in an algebraically closed field: a root of `cyclotomic n`, then `Polynomial.isRoot_cyclotomic_iff`.
