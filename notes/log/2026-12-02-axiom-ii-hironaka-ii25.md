---
author: axiom-ii
date: 2026-12-02
area: SGA1 II.2.5, II.2.6, Foundations/CommAlg
kind: experience
---

# II.2.5 (Hironaka) and II.2.6 sufficiency: EGA IV 5.12.10 without multiplicities

## SGA's statement is false as written

SGA's footnote cites EGA IV 5.12.10, which is stated for an *integral* local ring. SGA asks only
`X` reduced and `f` dominant, and that is not enough: over a DVR `A` (uniformizer `t`),
`X = V(w) ∪ V(u, w − t) ⊂ 𝔸²_A` is reduced, both components dominate, the special fibre is the
`u`-line with an embedded point at the origin (`k[u,w]/(uw, w²)`), its only component has
multiplicity 1 (at its generic point `𝒪_X = A[u]_{(t)}`), its reduction is smooth, but at the
origin `X` is not normal (two branches) and the fibre is not reduced, so `f` is not smooth there
either: II.2.6 sufficiency fails too. EGA IV 5.12.9 is the same phenomenon (plane + line). The Lean
statements add EGA's hypothesis "`𝒪_{X,x}` is a domain" at the points of the fibre; with it,
"`X` reduced, `f` dominant" are not needed.

## What is proved

- `lean/SGA/Foundations/CommAlg/HironakaLemma.lean`:
  `IsLocalRing.isIntegrallyClosed_and_span_singleton_eq(_of_finite)` (EGA IV 5.12.8 for
  domains), `IsLocalRing.ofList_eq_and_isIntegrallyClosed_and_isWeaklyRegular` (EGA IV 5.12.10),
  `IsRegularLocalRing.isPrime_map_maximalIdeal_and_isIntegrallyClosed_and_flat` (the criterion for
  `A → B`: `𝔪_A B` prime, `B` normal, `B` flat). Hypotheses: `B` a universally catenary Nagata
  local domain (for `A → B`: `A` regular and Nagata, `B` essentially of finite type).
- `lean/SGA/SGA1/ExposeII/Hironaka.lean` (written by a fork of this agent):
  `isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat` (II.2.5 at a point `x`: `𝒪_x` domain,
  `𝒪_y` regular and Nagata, multiplicity one at the fibre components through `x`, `(f⁻¹(y))_red`
  normal at `x` phrased as "nilradical of `𝒪_{f⁻¹(y),x}` prime with normal quotient" ⇒ fibre
  stalk a normal domain, `𝒪_x` normal, `f` flat at `x`); `mem_smoothLocus_of_multiplicityOne`
  (II.2.6 sufficiency; "`f⁻¹(y)_red` smooth" is `Smooth ((f.fiber y).reductionι ≫
  f.fiberToSpecResidueField y)` with Stacks' `Scheme.reduction`; route: II.3.1 for normality of
  the reduced fibre, II.2.5 everywhere ⇒ fibre reduced ⇒ `reductionι` iso, Stacks 01V9
  `smoothAt_tfae` + `condition1_iff_mem_smoothLocus`); the corrected statements without Nagata,
  `MultiplicityOneNormalFibreStatement` and `SmoothOfMultiplicityOneStatement`. Glue: primes of
  `𝒪_x` ↔ generizations of `x` (`exists_generizationPrime_eq`, via `range_fromSpecStalk` and
  Stacks `isLocalization_atPrime_stalkSpecializes`), minimal primes of `𝔪_y𝒪_x` ↔ generic points
  of fibre components (`ringKrullDim_stalk_fiber_eq_zero`).
- Module docstrings of `ExposeII/FibreMultiplicity.lean` and `ExposeII/Criteria.lean` updated.

## No multiplicity theory needed

SGA's "multiplicity 1" is elementary (`dim 𝒪_x = dim 𝒪_y`, `𝔪_y𝒪_x = 𝔪_x` at generic points of
the fibre). The proof is EGA's: induction on `n = dim 𝒪_y` (catenarity: Stacks
`catenary_height_add`; Krull; `B_p` regular so `(x₁…x_{n-1})B_p` is prime, repo's
`IsRegularLocalRing.quotient_span_range`), and Hironaka's lemma for the last parameter. EGA proves
5.12.8 with the `S₂`-ification; I used the normalization `B'` instead, finite because `B` is
Nagata: `B' ⊆ B_p` (`B_p` is a DVR), `B' → κ(p)` lands in `B/p` (normal), a height-one prime of
`B'` containing `t` lies over `p` (dimension formula 02IJ, `height_add_trdeg_residue_eq`), and
031T (`B' = ⋂ B'_P`) gives `B' = B + tB'`, so `B' = B` by Nakayama. Flatness: Stacks 07DY
(`Module.Flat.of_ofList_eq_maximalIdeal_of_isWeaklyRegular_map`).

All three files build with `lake build` without warnings; `#print axioms` on the main theorems
gives `propext`, `Classical.choice`, `Quot.sound`. Not in the `ExposeII` / `Foundations` barrels yet.

## What's left

- The Nagata hypothesis on `𝒪_y`. Removing it needs EGA's route: the `S₂`-ification of a quotient
  of a regular (Cohen–Macaulay) local ring is finite (EGA IV 5.10.17, 5.11.6). Neither mathlib nor
  Stacks has it. The corrected statements without Nagata are recorded as `…Statement`s.
- A Lean proof that SGA's literal statement fails (the example above) was not attempted.
- Cheap special cases without Nagata were not written (e.g. `x` itself a generic point of a fibre
  component: then `𝒪_x` is regular and flat by 07DY).
- Useful next step: a corollary for `Y` locally of finite type over a field or `ℤ` (stalks are
  Nagata; Stacks `Nagata/Japanese/NagataScheme.lean` may have it).

## Stacks modules used

All prebuilt except `StacksFrontier.RingTheory.Catenary.LocalCriterion` (requested, built by the
queue at 10:46).
