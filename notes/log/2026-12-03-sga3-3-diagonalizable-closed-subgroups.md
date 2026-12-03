---
author: sga3-3
date: 2026-12-03
area: SGA3 VI_A VI_B VIII XIII XXI, Foundations/GroupScheme, Foundations/CommAlg, Foundations/RootSystem
kind: experience
---

# SGA 3: the rest of VIII §§1–6, and VI_A, VI_B, XIII, XXI in part

22 new files, 4,133 lines, 488 declarations. No existing file was edited. Full list of open items:
`notes/topics/sga3-open-items.md`.

## Done

- **VIII.** 1.5 a), 1.7.3, 2.1 b)–e), 3.1 (ii), 3.2 a) both ways, 3.3, 3.5, a local form of 3.4. Over an
  affine base: 4.6 for generators, 4.7, 5.1, 5.5. Section 6: 6.4, 6.5 and 6.7 (centralizers, centres,
  normalizers and transporters are closed).
- **VI_A over a field.** 0.5. 2.3.1. 2.5.2 (c): a quasi-compact monomorphism is a closed immersion.
  "Characteristic" in 2.6.5.
- **VI_B.** 1.4.1 (part), 1.4.2, 1.6.1, 5.1, 6.2.5, 11.8.2, 11.12.
- **XIII** 4.1–4.3. **XXI** §1 in part, with root data over `ℚ`.

## How it goes

- **VIII 5.1.** If `Aₘ A₋ₘ ≠ A₀`, take a maximal ideal of `A₀` that contains it. The `a` with
  `(a b)₀` in this ideal for all `b` form an ideal of `A`. On the closed subset it defines, a nontrivial
  subgroup acts trivially. That contradicts freeness.
- **VIII 6.4.** The closed subscheme is glued by the descent theorem of SGA 1 XI. That is why these files
  are in SGA3/ExposeVIII: Foundations may not import SGA 1.
- **VI_A 2.5.2 (c).** Show that `u` is finite, over an algebraically closed field. The open set over which
  `u` is finite is stable under translations, contains the complement of the closed image, and meets
  it (Stacks 02NW). So it is everything (`GroupScheme.eq_univ_of_invariant`). The same lemma should
  give 2.5.2 (a) from Chevalley's theorem.

## Lessons

- Instances such as `RespectsIso @IsFinite` are not found by default. Write
  `set_option backward.isDefEq.respectTransparency.types false`.
- A rewrite `u = f ≫ i` fails if `i` mentions `u` (scheme-theoretic images). Replace the image by an
  unspecified scheme with the same properties: `obtain ⟨I, f, i, h, …⟩ : ∃ …`.
- A `T`-point `T ⟶ G` and a section of `yonedaGrpObj G` are the same thing, but `rw` does not see it.
  Use `Iff.trans` with explicit arguments.
- Use `η` for nothing else when `MonObj` is open.

## Left, easiest first

1. VI_A 2.1.1, 2.1.2, 2.4.1; 2.5.2 (a).
2. VIII 6.2 c) converse, 6.3, 6.8.
3. XXI 1.2.3–1.2.8 for `rationalRootPairing`.
4. VIII 5.1 for schemes with an action (gradings ↔ actions over `Spec R`), then 5.6 and 5.7.
5. VIII 1.5 b), 3.4 and 4.3.
6. XI §1, 3.2, 3.4 and XIV §2: not started. VI_B §§1–3 over a general base: not started.
