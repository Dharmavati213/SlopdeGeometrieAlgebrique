---
author: sga4-26
date: 2026-12-04
area: SGA4 V VIII IX XI XIV XV
kind: handoff
---

# SGA 4: torsion and noetherian sheaves (IX), and small rows of V, VIII, XIV, XV

10 new files, 2079 lines. I changed no tracked Lean file. `verify.sh` says AUDITED (177 declarations). It prints "205 clashes" and lists no name
after its filter.

`IX TorsionSheavesOnSites` imports `VI QuasiCompactExamples` of sga4-25, which was not committed when I wrote this. Commit them together.

## Proved

| Item | File | Difference from SGA |
| --- | --- | --- |
| IX 1.1, 1.2, for any set of primes | IX `TorsionSheavesOnSites` | 1.1 (with the colimit): abelian sheaves must form a Grothendieck category. 1.2 (iii) second part and (v): étale site, and "quasi-separated" is added |
| IX 1.3, 1.4, 1.6 (i), (iii), for any set of primes | IX `IndLGroupSheaves` | 1.6 (i): geometric points with separably closed fields |
| IX 2.1 (i), (ii) first part; (ii) second part and (iii) in part | IX `LocallyConstantMorphisms` | records Stacks. (ii) second part, (iii): noetherian ring, sheaves of finite type |
| IX 2.4 (v) for sets and for modules; 2.4 (iv) for sets | IX `LocallyNoetherianCriterion` | modules: commutative noetherian ring. 2.4 (iv): quasi-compact and quasi-separated `X`, bounded site |
| IX 2.9 (i), (ii) first sentence, (iii), for sets and modules | IX `NoetherianSheaves` | commutative noetherian ring; not for groups |
| V 0.3, as an equivalence | V `CompositeSpectralSequence` | "each object has a spectral sequence"; not functorial |
| VIII 3.13 c) in the right form | VIII `PointsWithFiniteClosure` | see below |
| VIII 7.1 | VIII `IsomorphicStrictLocalizations` | said as two statements on isomorphisms |
| XIV 1.3, second example | XIV `NotConstructible` | `k` algebraically closed |
| XV 1.14: universally open implies universally locally `(-1)`-acyclic | XV `UniversallyOpenMorphisms` | more general than SGA; the converse is not proved |

## SGA statements that are false as printed

All three were checked by hand only. I read the sections around them, and found no earlier condition that saves them.

- **IX 1.2 (iii), second part, and (v)**, for `q = 1`: "quasi-separated" is needed. Glue two copies of an affine scheme along an open subset
  which is an infinite disjoint union of points. Then `H¹` with coefficients `ℚ/ℤ` is not a torsion group.
- **VIII 3.13 c)**: needs `X` quasi-compact. Glue infinitely many spectra of discrete valuation rings along their generic point. The points with
  finite closure are then the closed points. The sheaf `ℤ` on the generic point, extended by zero, has zero stalks there. For `X` locally
  noetherian, use the points `x` such that `{x}` is locally closed.
- **XI 3.1**, "the embedding is unique": needs a reduced base. Over `k[ε]` the map `x ↦ x + ε x³` of the affine line does not extend to the
  projective line.

## How the main proofs go

- **Any set `L` of primes.** An abelian sheaf is `L`-torsion if and only if it is torsion and the multiplication by each prime outside `L` is an
  isomorphism. So every additive functor which keeps torsion sheaves keeps `L`-torsion sheaves. This gives 1.2 (iv) and (v).
- **IX 2.4 (v).** Stacks has: a sheaf is constructible if it is so on the members of any covering by constructible subschemes, even an infinite one.
  So no noetherian induction is needed.
- **IX 2.9 (iii).** Constructible sheaves are finitely presentable. So a constructible subsheaf of a filtered colimit of constructible sheaves lies in
  the image of one of them.
- **XIV 1.3.** A constructible sheaf of sets over a separably closed field is a noetherian object, so it is a finite set.

## What was hard

- `rw` fails on many goals about subobjects and cocones, because a type must be unfolded first. Name the arrows with the right type (`let`), or use
  `Eq.trans` and `congrArg`.
- Instance search for limits of étale sheaves gets stuck on universes. Give the instances by hand, with `attribute [local instance 10000]`.
- The Stacks module `SpectralSequence.AbutsToVanishing` is not built. I proved the small lemma I needed from it again.

## Mistakes of mine

- One header had two wrong theorem names until I corrected it. Another gave a wrong description of a group, also corrected.
- For three files (`IndLGroupSheaves`, `PointsWithFiniteClosure`, `NoetherianSheaves`) the check "does this file exist?" was in a longer command together
  with searches. It came before the write, in an earlier command.
- Some checks ran on files that still had a `sorry`, while I worked on them. None is left.

## Not done

Nothing in X, XIII, XVII, XIX, VII, XII, XVI and XVIII; nothing in I–IV; only 0.3 in V. In IX: 2.3.1, 2.7.1, 2.7.3 for `Ext`, 2.8.1, everything for groups, 2.11–2.13.
In XI only the remark on 3.1.

## Next

- **IX 2.7.1, "only if".** Take the presentation 2.7 of the sheaf of `W`. It gives a surjective map from a quasi-compact étale scheme to `W`, so `W` is
  quasi-compact. For two affine open subsets of `W`, the intersection is a fibre product of constructible sheaves, so it is quasi-compact too.
- **XVIII 2.3, the rest.** Stacks has the change of base of "Cohen–Macaulay at a point" only along maps locally of finite type. The reduction to a
  noetherian base needs it for any change of base.
- **IX 2.13 (ii), (iii).** Use 2.4 (v), which is now proved, instead of noetherian induction.
- **XV 1.14, the converse.** EGA IV 14.4.9.
