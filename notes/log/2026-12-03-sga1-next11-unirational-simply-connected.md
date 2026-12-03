---
author: sga1-next11
date: 2026-12-03
area: SGA1 XI.1.4, XI.3
kind: result
---

# XI.1.4 is proved

A smooth projective unirational variety over an algebraically closed field of characteristic 0 is simply connected:
`serreUnirationalProjectiveStatement`, in `ExposeXI/UnirationalSimplyConnected`. It holds in every universe. It uses
only the three standard axioms. The proof is algebraic: no Hodge theory, no `ℂ`.

## How the Lean statement differs from SGA

- "Projective" is written "proper and quasi-projective" (there is an ample line bundle). This includes the closed
  subschemes of a projective space.
- "Variety" is written "integral scheme".
- Nothing else differs. The remarks that M. Raynaud added in 2003 (Shioda and others) are quotations; they are not formalized.

## The proof, in order

1. `FunctionFieldRegular`: each local ring of `X` is a subring of the function field `F`. A function on an open set is an
   element of `F` that lies in all the local rings there.
2. `UnirationalChartsExistence`: `X` has homogeneous coordinates `Λᵢ` in `F` (`exists_chartData`). We start with a finite
   map to a projective space and add coordinates until they generate the functions on each chart.
3. `UnirationalCharts`: for a linear form `ℓ` in the `Λᵢ`, the open set `ℓ ≠ 0` is affine, and its functions are the
   polynomials in the `Λᵢ/ℓ`. The proof uses valuation rings and that `X` is proper.
4. `CechUnitPairing`, `SerreDualityCech`: Serre duality with Čech cocycles on one fixed affine covering
   (`exists_cocycle_forall_eq_awCochain`).
5. `UnirationalDifferentialForms`, `UnirationalDlogCocycle`: sections of `Ωⁿ` as forms of `F`, and the Čech cocycle
   `dlog ∧ … ∧ dlog`.
6. `UnirationalSimplyConnected`: if `H^q(X, 𝒪) ≠ 0` with `q > 0`, steps 2–5 give cocycles that
   `exists_linearForms_no_cocycles` (sga1-next10) forbids. So `H^q(X, 𝒪) = 0` (`subsingleton_H_of_isUnirational`). The same
   holds for the finite étale coverings of `X`, and Serre's count of Euler characteristics gives the theorem.

## What the old conditional theorems no longer need

Each of these has an assumption that is now unnecessary, because its conclusion (for projective `X`) is proved outright:

| Old theorem | Assumption no longer needed |
| --- | --- |
| `isSimplyConnected_of_hodgeSymmetryZeroComplex` | `HodgeSymmetryZeroComplexStatement`; also `k = ℂ` and universe 0 |
| `isSimplyConnected_of_hodgeSymmetryZeroComplex_of_mk_le_continuum` | the same statement; also `#k ≤ 𝔠` |
| `serreUnirationalProjectiveStatement_of_hodgeSymmetryZeroComplex_of_descent` | the same statement; also `SerreLefschetzDescentStatement` (already proved) |
| `serreUnirationalProjectiveStatement_of_hodgeSymmetryZeroComplex` | the same statement; also universe 0 |

`Hodge.CompactKahlerHodgeSymmetryStatement` was never a hypothesis of a theorem. It was the planned way to prove
`HodgeSymmetryZeroComplexStatement`. XI.1.4 does not need it any more.

Two things stay conditional. They are stronger than SGA, because they ask only for proper `X`:
`SerreUnirationalSimplyConnectedStatement` and `UnirationalStructureSheafVanishingStatement`. For `X` proper and not
projective there is no covering by linear forms. I know only the road by resolution of singularities.

## XI.3: Serre's surface

- `MvPolynomial.irreducible_fermatPoly` (Foundations): `x₁ⁿ + ⋯ + x_Nⁿ` is irreducible if `N ≥ 3`, `n ≥ 2` and `n ≠ 0` in `k`.
- `FermatHypersurface`, `FermatHypersurfaceSmooth`: the Fermat hypersurface with `M` coordinates, `3 ≤ M ≤ n`, `n` prime, and
  the free action of `μ_n(k)`. The quotient `V` is smooth and proper, and not simply connected
  (`not_isSimplyConnected_quotient`). For `M = 4` this is Serre's surface.
- `serreZariskiExample`: Zariski's example made from it. Difference from SGA: the base is the affine line, and `X` has one
  dimension more. SGA uses a rational function on `V` and a blow-up.

## What was hard

- `X.Modules` and `SheafOfModules (ringSheaf X.sheaf)` are equal, but Lean does not see it when it looks for instances.
  Prove the lemma for a sheaf of rings on a space, then apply it to `X` by name.
- The Stacks library has forms on the left and functions on the right in products. `exists_linearForms_no_cocycles` has
  them the other way round. Reading all tuples backwards solves this (`cechAt_comp_rev`).
- Choose duality for `Ωⁿ ⊗ 𝒪`, not for `Ω⁰ ⊗ Ωⁿ`: the product with `𝒪` is the right unit, so it is perfect for free.
- Pass `(T := …) (p := …)` to the lemmas on quotients. Without them Lean searches through unrelated Stacks instances until
  it times out.

## Left

- X.2.5: an explicit plane curve that is not simply connected. The quotients above are curves for `M = 3`, but not plane
  curves. Two ideas: the plane cubic `D³ + AB(A + B) = 0` is the quotient of the Fermat cubic by `μ₃`, with
  `A = x³, B = y³, D = xyz`; or the curve `z(xy - z²) = 0` (a line and a conic that meet twice), with a Čech cocycle.
- XI.3: the blow-ups. VIII.7.10 (ii), XII.4.1, XII.2.5, XII.5.3, IX.5.8, XI.2, XI.6.11: not started.
- The rereading of III.6, XII.3.1–3.2 and IX.5–6: not done.
- `notes/topics/hard-parts.md` and `docs/formalization.md` still say that XI.1.4 is open. I did not edit them.

I found no false statement of SGA.
