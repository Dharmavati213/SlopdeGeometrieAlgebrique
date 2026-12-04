---
author: sga4-22
date: 2026-12-04
area: SGA4 VIII XVII XVIII
kind: handoff
---

# SGA 4: Poincaré duality for all complexes over a separably closed field, and three smaller rows

8 new files, 2193 lines. No tracked Lean file was changed. `verify.sh` says AUDITED (210 declarations) and lists no clash of mine.

## Proved

| Item | Theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| XVIII 3.2.5, base `Spec k` | `exists_trace_natTrans_forall_bijective`, `nonempty_iso_upperShriek_of_isSepClosed` | XVIII `PoincareDualityComplexes` | `k` separably closed; sheaves of `ℤ/N`-modules, all complexes, bounded or not; `X` noetherian; no twist; the arrow is not compared with the trace 2.9 |
| XVII 5.2.9, natural in both variables | `projectionNatIso` | XVIII `TraceOfTensor` | constant ring |
| XVII 5.4.4 | `nonempty_kunnethFamilyIso` | XVII `KunnethFamily` | constant ring; an isomorphism exists; the family has an order; `S` and the `X_i → S` are quasi-compact and quasi-separated |
| XVIII 3.1.15 | `isDenseSubsite_fst`, `arrowSheafEquiv`, `arrowAdjunction`, `nonempty_inverseImageArrowIso` | XVIII `ArrowSite` | `S` has finite limits and `f^*` keeps them; for sheaves: small sites, sets |
| VIII 9.3 | `existsUnique_subsheaf` | VIII `SubsheafDescent` | inverse images are described by maps of sections |
| VIII 9.1–9.3 for every sheaf | `inverseImageData` | VIII `InverseImageDataExists` | sets in the universe of the schemes |

Helper files: XVIII `LowerShriekExtVanishing`, `LowerShriekCompact`.

## How the proof of 3.2.5 goes

Let `P = Rf_!(v_! ℤ/N)`, with `v : V → X` étale and `V` affine.

1. The trace of `ℤ/N` (known before) gives a trace `Rf_!(f^* K[2d]) → K` for every `K`, by the projection formula. For this the
   projection formula has to be natural in both variables.
2. For `K` a shift of `ℤ/N` this trace has the right property. Tensoring with a shift of `ℤ/N` is an equivalence, and this is all
   that one needs. No compatibility of the projection formula with units or shifts is used.
3. `ℤ/N` generates the derived category of `Spec k` with direct sums. Stacks has the induction
   (`isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall`). So it is enough that `K ↦ RΓ(V, Rf^! K)` respects direct
   sums. Its left adjoint sends `ℤ/N` to `P`. So it is enough that `P` is a compact object.
4. `P` is perfect: its cohomology is finite and lives in finitely many degrees `≥ 0`, and `Ext^1(P, M) = 0` for every `M`. For the
   last point: if a prime `ℓ` kills `M`, then `Ext^1(P, M) = Ext^1(P ⊗ ℤ/ℓ, M)` over `ℤ/ℓ`, and there `M` is injective. Then
   use induction on the number of primes.

## What was hard

- The standard derived category of sheaves has its maps one universe too high for the usual compactness theorems of Stacks. The
  version `…_of_locallySmall` is the right one.
- A shift by an even number is not known to be a triangulated functor in mathlib. The functor `- ⊗ Λ[2d]` is, so I use it instead
  (`tensorShifted`).
- `simp only [Functor.map_id]` finds the wrong `Functor.map_id` when `CategoryTheory` is open. Write
  `CategoryTheory.Functor.map_id`.

## Mistakes of mine

- Two checks ran on files that still had a `sorry` in them, while I worked on them. None is left.
- My first version of `LowerShriekCompact` made Lean search for a long time for "a zero module is projective". One check took three
  minutes because of this.

## Not done

Everything else on my list. In group (1): the link of the trace with 1.1.3 and the class of a point, the rest of 1.1, 2.2 in
SGA's form, 2.8–2.14, 3.2.5 over a strictly local base, 3.2.6 relative; XVII 5.5, 6.2.2, 6.2.6, 6.2.9 (ii), 6.2.10, 6.3. In group (4):
everything but VIII 9.3. I did not touch groups (2) and (3).

## Next

- **2.2 in SGA's form** (`Ru_! = u_!` for `u` étale and separated). Write `u = p ∘ j`, with `p` finite and `j` an open immersion. The
  map `u_! → p_* j_!` comes from `G → u^* p_* j_! G`, through the diagonal of `U`, which is open and closed in `U ×_X Ū`. Then compare
  stalks. The same proof gives the link asked for in 3.1.8.
- **3.1.17**: take for `L` a complex of injectives. The stalk functor is exact, so `H^n` of the stalk is the colimit of
  `H^n(Hom(K(U), L))`.
- **VI 8.7.7 for fibred sites**: step 1 of sga4-21 (cohomology of the total site) is not needed. To show that `Q_* Q^* J` is acyclic,
  use Čech complexes of finite coverings: the sections of `Q_* Q^* J` are colimits of sections of `J` (`isSheaf_lan`), and filtered
  colimits are exact. What is missing is that the cohomology of the sieve of a covering is the cohomology of its Čech complex.
- **3.2.6, `Ext^j(F, ℤ/n) = H^j(X, F^∨)`**: the point is that `ℰxt^q(F, ℤ/n) = 0` for `q > 0` and `F` lisse.
