---
author: sga2-next15
date: 2026-12-04
area: SGA2 IV, V, VI, VII, XIII, XIV
kind: handoff
---

# SGA 2: XIII.1.1 is false, XIII.1.2 (i) is true, XIV.1.1 3° (ii bis), the open rows of V

10 new Lean files, 1508 lines. All build. `verify.sh` says AUDITED (227 declarations) and lists no new name clash.
I changed no tracked Lean file. No barrel imports the new files yet.

## Proved

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| IV.1, the inverse functor is `T ↦ T(A)` | `inverseEvaluationIso`, `inverseEvaluationModuleIso` | natural in `T` as groups; as modules for each `T` | `ExposeIV/InverseByEvaluation` |
| V.1.2 | `sourceHomδ_eq_zero_iff_comm`, `exists_sourceHomδ_eq_iff_homotopy` | none | `ExposeV/CyclesAndBoundaries` |
| V (16), (17) | `supportObjectPushforwardHomEquiv`, `supportObjectPullbackIso` | none | `ExposeV/SupportObjectPullback` |
| V (18) | `supportedPushforwardDeltaIso`, `closedImmersionSupportedCohomologyIso` | more general: closed immersions of schemes, all modules | same |
| V.3.1, proof, `Hⁱ(M) = Hⁱ(M̂)` | `localCohomologyCompletionIso` | the local cohomology of Stacks, with `Â ⊗ M` for `M̂` | `ExposeV/LocalCohomologyCompletion` |
| VI.1.7, "splits locally" | `not_exists_section` | counterexample | `ExposeVI/SupportSequenceNotSplit` |
| VII.1.6, remark | `exists_not_nonempty_iso_of_inter_subset` | counterexample | `ExposeVII/SupportInclusionCounterexample` |
| XIII.1.1 | `not_cofinitenessStatement` | counterexample of Hartshorne, over `k[x, y, u, v]` | `ExposeXIII/CofinitenessCounterexample` |
| XIII.1.2 (i) | `bijective_localCohomologyDerived_map_of_free` | for the dual complexes `P = Hom(L, A)`; `Hom_J(L, C(A)) = RΓ_J(P)` is not proved | `ExposeXIII/AffineDuality` |
| XIV.1.1 3° (i) ⇔ (ii bis) | `hasEtaleDepthComplex_iff_bijective_of_sheaf` | none | `ExposeXIV/EtaleDepthBijective` |

Tools:

- `LocalCohomologyTwoGenerators`: `H²_J(M)` for an ideal with two generators, as `M[1/fg]` modulo `M[1/f]` and `M[1/g]`.
- `homology_map_eq_zero` (in `EtaleDepthBijective`): a map of complexes is zero on `H^m` if it kills all classes in `H^m(W, -)`, for
  `W` étale. It says that a section of a cohomology sheaf comes locally from a class.
- `exists_single_epi_homology`, `exists_single_of_isGE`: some map `Z[-m] → L` is surjective on `H^m`; a complex in degrees `≥ m` contains
  its lowest cohomology.

## How

- **XIII.1.1.** The elements `xⁿuⁿ/(uv)ⁿ⁺¹` of `H²` are killed by `u` and `v`. Linear forms on the polynomial ring show that none is a
  combination of the earlier ones.
- **XIII.1.2 (i).** Stacks has the equivalence between complete and torsion complexes. A complex of free modules over a complete ring
  is complete.

## Slips in SGA

I did not see the French text.

- V.3.1, proof: in `Ĥⁱ(M) = Hⁱ(M̂)` the hat on the left cannot be the completion.
- III.2.6, V (12): checked again against the text; the notes are right. VI.1.7 and VII.1.6 now have a Lean counterexample.
- XIV.2.2.1: not done. The plan for the corrected form is in the hints.

## Not done

- IX, X, XI, XII: nothing. I looked at XI.3.7.1, XII.2.6 and IX.1.1–1.3 only; none is short.
- XIII: 1.2 (ii) over a complete ring; 2.1–2.3; no new statements for 4–6.
- XIV: 1.1 2° with the sheaf `R¹i_*` (it exists: `etaleR1Pushforward`; one needs torsors on the localized site and on the scheme);
  1.3, 1.4, 1.6 c), 1.8, 1.9, 1.13–1.20, 2.2.1, 2.3, 3, 4, 5.6, 5.7.
- I, II, III, VI, VII.1.1: nothing new, except the two counterexamples.

## Next

XIV.1.8 for complexes and XIV.2.2.1. Both have a full plan in the hints of `notes/topics/sga2-open-items.md`.

## Traps

- In étale derived categories `cancel_mono` and `rw [Functor.map_zero]` can fail with "stuck at solving universe constraint". Prove the step
  for any exact functor between abelian categories, or use `Iso.cancel_iso_hom_right`.
- `norm_num` does not decide `(2 : Fin 4) = 0`. Use `Fin.reduceEq` and `reduceIte`.
