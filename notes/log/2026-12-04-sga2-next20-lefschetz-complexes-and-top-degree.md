---
author: sga2-next20
date: 2026-12-04
area: SGA2 XIV
kind: handoff
---

# SGA 2 XIV.3.7 (ii) ⇒ (i) for complexes; XIV.3.2 for constant sheaves; what blocks the rest of §§3–4

I wrote 2 new Lean files, 490 lines. Both build. `verify.sh` says AUDITED (58 declarations) and finds no name clash
of mine. I changed no tracked Lean file, and no barrel imports the new files yet. The module list is
`scratchpad/sga2-next20/modules.txt`. This follows the plan in `2026-12-04-sga2-next19-regular-subschemes-and-lefschetz-plan.md`.

## Proved

| SGA 2 | Lean | How it differs from SGA | File |
| --- | --- | --- | --- |
| XIV.3.7, (ii) ⇒ (i) (plan step 3) | `subsingleton_etaleDerivedCohomology_of_pointDelta_le` | assumes `AffineLefschetzStatement` (XIV.3.1, which SGA takes from SGA 4 XIX). `K` is any bounded below object of the derived category of abelian sheaves whose cohomology sheaves are torsion. SGA takes a complex of `ℤ/m`-modules with constructible cohomology. Getting SGA's case needs "the cohomology of a complex of `ℤ/m`-modules is the same among abelian sheaves", which is not formalized | `ExposeXIV/AffineLefschetzComplexes` |
| XIV.3.2 (plan step 4, part) | `exists_nontrivial_sheafH_constantSheaf` | `F` constant, `n ≥ 1`. `ℓ ≠ char K` is not needed | `ExposeXIV/TopDegreeNonvanishing` |

Tools:

- `subsingleton_etaleDerivedCohomology_of_isGE`: the spectral sequence `Hᵖ(X, ℋ^q(K)) ⇒ H^{p+q}(X, K)`, used only to
  prove vanishing. The proof goes one degree at a time along the triangles `τ≤a K → K → τ≥a+1 K`.
  `subsingleton_etaleDerivedCohomology_single`: `Hⁱ(X, M[-q]) = H^{i-q}(X, M)`.
- `nontrivial_sheafH_of_epi`: cohomology is right exact in the top degree.
- `nontrivial_sheafH_fixedField_of_etaleCohomologicalDimensionAt_eq`: Serre's step. If `cd_ℓ K = n ≥ 1`, then
  `Hⁿ(L∞, ℤ/ℓ) ≠ 0`, where `L∞` is the fixed field of a maximal pro-`ℓ` subgroup. This comes from Stacks 0DV8
  (`subsingleton_sheafH_iff_of_isMaximalProPSubgroup`).
- `exists_finiteDimensional_nontrivial_sheafH_of_isAlgebraic`: if `Ω/K` is algebraic, a class on `Spec Ω` comes from a
  finite subextension. This uses Stacks 09YQ (`SmallEtaleLimitCohomology.exists_eq_etaleCohomologyMapTo_of_isLimit`)
  with the limit `fextSpecConeIsLimit`. This is easier than going through the pulled-back diagram of
  `AlgebraicExtensionCohomologyColimit`.
- `exists_nontrivial_sheafH_of_epi`: XIV.3.2 for any `F` killed by `ℓ^k` that maps onto `ℤ/ℓ`.

## What is left, and why I stopped

- **3.2 for constructible `F`** (S–M). `F` becomes constant over some finite separable `K'`. Then one needs
  `cd_ℓ K' ≥ cd_ℓ K`. With Shapiro's lemma (`sheafHSmallEtalePushforwardAddEquiv`) and `nontrivial_sheafH_of_epi`, it is
  enough that the trace `π_*π^*G → G` (`Stacks.EtaleCohomology.finiteEtaleTrace`) is an epimorphism. Stacks only
  proves `unit ≫ trace = d`. To prove it is onto: over an object `U` where `π` is split, `U ×_S Y` is the disjoint union
  of the sheets. So a section of `G` over `U` lifts: take it on one sheet and `0` on the others. Stacks has this product
  splitting only on its bounded site (`splitPushforwardIsoProduct`). **3.2 for `n = 0`** (S): a nonzero constant sheaf on
  `Spec L` has a nonzero global section. The module version is `injective_constantSheafΓAdj_unit_app`.
- **3.3** (L). It also needs the lower bound `cd_ℓ K' ≥ trdeg(K'/k')` for `K'` finitely generated over a separably
  closed field `k'`. This is the equality in SGA 4 X 2.1; the repo has only `≤`. It also needs EGA IV 4.5.11. Steps 5
  and 6 of the plan wait for this.
- **4.1** (M). There are three gaps. First, Stacks gives the triangle of SGA 4 XVII 5.1.16 only as an existence
  statement (`exists_distTriang_derivedLowerShriek_openClosed`), so its map `b` is not known to be the canonical one.
  Second, `ℋ^i_T` is not a functor with a long exact sequence. It can be made one: the map between two cones of units is
  unique, because the cone `C` of `K → Rι_*ι^*K` has `Hom(C, Rι_*M) = Hom(ι^*C, M) = 0`. The long exact sequence then
  needs the octahedral axiom. Third, (iii) also needs base change of `R_!` along étale maps.
- I did not start III.3.10, because steps 3–7 are not all done.

## What I would do next

1. Prove that the trace is an epimorphism (above). Then 3.2 follows as SGA states it, by applying
   `exists_nontrivial_sheafH_of_epi` over `K'`. Read "constructible on `Spec K`" as "constant on a finite separable
   extension".
2. Make `ℋ^i_T` a functor and prove its long exact sequence, as above. Then prove 4.1 (i) ⇔ (ii) for any
   distinguished triangle, and apply it once Stacks names the maps of 0GKP.
3. Prove the lower bound of SGA 4 X 2.1 (this belongs to the SGA 4 X stream). It unblocks 3.3 and then 3.5, 3.6 and
   3.7 (i) ⇒ (ii).

## Traps

- `Module.Projective.of_free` puts `P` in a universe of the form `max u v`. For a type in another universe, instance
  search gets stuck. Prove the fact in a lemma whose `[Module (ZMod ℓ) Q]` is an instance argument. Then apply it with
  `@` and the `AddCommGroup.zmodModule` instance. A `let` instance plus coercion of a linear map to a function fails
  ("Function expected").
- `Algebra.IsSeparable.of_algHom K E' f` takes the target `E'` explicitly, not the source.
- After `rw [← hx, show x = 0 from h0, map_zero]`, a goal `0 = 0` can remain, because the two `0` have different
  types. Close it with `rfl`.
- In the Stacks colimit lemmas, the inverse image is `etaleAbelianInverseImage.{u, u + 1}`, not `.{u, 0}`. The
  constant-sheaf comparison `etaleAbelianInverseImageConstantIso.{u, u + 1}` works at that universe.
