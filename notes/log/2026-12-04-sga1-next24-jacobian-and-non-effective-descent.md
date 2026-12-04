---
author: sga1-next24
date: 2026-12-04
area: SGA 1 VIII.7.10, IX.5.8, XI.2
kind: handoff
---

# SGA 1: the jacobian, `Ext(A, G)`, and a descent datum that is not effective

10 new Lean files, 2675 lines. All are built and pass `verify.sh` (AUDITED). The clash tool counts 206 clashes with my files
and 205 without them. The extra one is `Scheme.Modules.pullbackCongr.eq_1`. Lean makes this name by itself. It occurs in an
older project file and in a Stacks module that I import.

## Proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| XI.2 | the group `Ext(A, G)`, for every commutative group scheme `G` of finite type | `exists_injective_hom_range_eq_primitiveBundleClasses`, `GroupExt.mk_mul_mk_eq_iff_of_finiteType` | `ExposeXI/ExtensionGroupLaw` |
| IX.5.8 | `π₁` of the jacobian of a curve is the abelianization of `π₁` of the curve | `nonempty_curve_jacobian_equiv` | `ExposeXI/CurveJacobianFundamentalGroup` |
| VIII.7.10 (i) | a descent datum that is not effective | `exists_not_isEffective_of_finrank_eq_two` | `ExposeVIII/NonEffectiveDescent` |

The other seven files hold the steps: `Foundations/GenericFiniteSection`, `ExposeXI/QuotientOfFullDegree`, and in `ExposeVIII`
`DescentDatumOfAction`, `HironakaInvolution`, `HironakaTower`, `HironakaSymmetry`, `HironakaConjugatePoints`.

How these differ from SGA:

- **XI.2.** A principal bundle is a torsor that is a scheme, faithfully flat and quasi-compact over `A`. Nothing else differs.
- **IX.5.8.** "Connected" is written "geometrically irreducible". The jacobian is the group scheme that represents `Pic⁰`,
  rigidified at a rational point. The proof uses one `n`, not every large `n`.
- **VIII.7.10 (i).** It holds for every quadratic Galois extension. SGA asks for a free action on the threefold. This is not
  needed. The theorem does not say that the dimension is 3.

## Corrections

- The row of IX.5.8 said that the Stacks library has no Picard scheme and no Abel–Jacobi map. It has both
  (`PicardScheme/Jacobian/AbelBundle`, `Picard/HilbertSymmetricPower`). Look there before you plan XI.6 or XI.6.11.
- I found no false statement of SGA.

## How the proofs go

- **XI.2.** A torsor with a primitive class does not change under translations of `A`. It is a scheme over a small open set,
  because it has a section over a finite flat covering there. Translations carry this open set over all of `A`.
- **IX.5.8.** `Hilbⁿ(X)` is the symmetric power: `Xⁿ ⟶ Hilbⁿ(X)` has degree `n!`, and the symmetric group acts faithfully.
- **VIII.7.10.** The map `X₀ ↔ X₁`, `X₂ ↔ X₃` of `ℙ³` exchanges the two conics, so it lifts to Hironaka's threefold. Over each
  of the two special points there is a line. The degrees of a line bundle on the two lines add up to `0`. So no affine open set
  contains a point of the first line and its image.

## Not done

I did not start XI.3, VIII.5.8, XII.5.0, the remarks without a number, or a Lean counterexample for X.3.3. The plans below are
not tested.

- **VIII.7.10 (ii)** (600 lines). Take the affine open set `X₀ + X₁ ≠ 0` of `ℙ³`. The swap acts on its ring `B`. Put `A = B^G`,
  and localize at the image of `P`. Inertia is trivial there: a closed set of fixed points would contain `P` or `Q`. So
  `principalCovering_tfae` applies. `T` is the covering, and `S' = T − Q`. Restrict the descent datum on `V` over `T` to `S'`
  (`DescentDatum.pullbackBase`). Suppose that it is effective, with `X` over `S`. Take an affine open set `N` of `X` around
  the image of a point of the line. Its inverse image in `V` over `S'`, together with the image of that set by the symmetry,
  is an open set whose inclusion is an affine morphism. Its complement is a Cartier divisor. Extend this divisor to `V` with
  `exists_isEffectiveCartierDivisor_comap_eq` (Stacks, `Divisors/EffectiveCartier/UFDExtension`). Then use `exists_curve`.
  Also needed: `A` localized is regular of dimension 3.
- **XI.3.** The quotient of the Fermat surface is in the repo (`FermatHypersurface`). For the blow-up, use the Stacks files on
  blow-ups, as in `HironakaTower`. SGA's point is already shown by the Fermat curve example.
- **VIII.5.8**, **XII.5.0**: see the log entry of sga1-next23.

## What was hard

- Lean searches too long for `Nonempty` and `ConnectedSpace` when many Stacks modules are imported. Name the lemma instead of
  `inferInstance`.
- Split a theorem that is too slow into an existence statement and a conclusion. This was enough each time.
- To show that two maps to a blow-up are equal, show that it is an isomorphism over an open set (`hom_ext_of_isIso_restrict`).
