---
updated: 2026-12-03
---

# SGA 3: what is proved and what is open

One table per exposé. "Proved" means: a Lean file builds and uses only the three standard axioms. Each
docstring says how the Lean statement differs from SGA's. Sizes are rough: S < 300 lines, M < 1000,
L < 4000, XL more. Reasons and architecture: `sga3-plan.md`.

Exposés not listed here have no Lean file yet (III, VII, IX–XII, XIV–XX, XXII–XXVI).

## I (structures, cohomology of groups)

| Proved | Partly proved | Open |
|---|---|---|
| §§1, 2, 3.2.1, 4.4, 4.5 | 4.6–4.7 and 5.3: base `Spec R`, affine test schemes only | 3.1.4 (S), 4.7.3.1 (S), any base (M) |
| 5.1–5.2 (groups `Hⁿ`, derived functors) | | comodules against Stacks' `EquivariantModule` (M) |

## II (tangent functors, Lie algebras)

| Proved | Partly proved | Open |
|---|---|---|
| §§2, 3.4–3.9, 4.1.1–4.1.2, 4.4–4.10, 4.6.1 | 4.11 (affine groups), 5.2.3, 5.3.1 | 2.2.2 and 3.3 (S), 3.11–3.14 (M), 4.1.3–4.3 (M), 4.11.3–4.11.8 (M), §6 (L) |

## IV, V (sheaves, quotients)

| Proved | Partly proved | Open |
|---|---|---|
| IV 3.3–3.4, parts of §§4–5, 6.1–6.3 | IV 6.4.1 | IV 4.6–4.7 in general (M), 5.2–5.3 (M), 6.7 (M) |
| V 4.1 (iv) for free relations, affine groupoids, finite groups | V 4.2, 7.4 | V 4.1 (i)–(iii) in general (L), 5.1, 6–10 (L) |

## VI_A (groups over a field; SGA: over an artinian ring)

| Item | State | Open part, size |
|---|---|---|
| 0.2, 0.3, 0.5, 0.5.1, 0.5.2 | proved over a field | artinian base, S |
| 1.1–1.2 | open | Cohen–Macaulay, M |
| 1.3.1 | (2) (i) ⇒ (ii), perfect field | S |
| 2.1.1, 2.1.2 | open | S, from Stacks 04KV |
| 2.3.1 | proved over a field (`NeutralComponent`) | |
| 2.4 | proved over a field | |
| 2.4.1 | open | S, from Stacks 04LT |
| 2.5.2 | (c) proved over a field; (a) if `u` is locally quasi-finite | (a) in general S, (b) M |
| 2.5.3, 2.5.4, 2.6.1, 2.6.4, 2.6.6 | open | M |
| 2.6.2, 2.6.5 | proved; "characteristic" for `G` locally of finite type | "characteristic" in general, S |
| 3–5 (quotients) | open | L–XL; nothing can start before 3.2 |
| 6.1, 6.9 | proved | |
| 6.2–6.8, 6.10 | open | L |

## VI_B

| Item | State | Open part, size |
|---|---|---|
| 1.4.1 | (i) ⇔ (v) over a field, `u` quasi-compact | (ii)–(iv), S |
| 1.4.2 | proved over a field | artinian base, S |
| 1.2, 1.3, 1.5, 1.6 | open | M |
| 1.6.1, 5.1, 11.8.2, 11.12 | proved | |
| 5.2 | over a field | S |
| 6.2.5 | (i), (i'), (iii), and (ii) for closed `Y` without the strict transporter | S |
| 6.2.6 | first assertion (centre) | `G/Z` affine, after quotients |
| the rest | open | XL |

## VIII (diagonalizable groups)

| Item | State | Open part, size |
|---|---|---|
| 1.0–1.4 | proved (1.0.1 not as an equivalence) | reflexivity of locally diagonalizable groups, S |
| 1.5 | a) proved | b), S–M: glue with `exists_representableBy_of_isAffinelyRepresentedOn` (needs schemes that are not affine) |
| 1.6, 1.7.1, 1.7.3 | proved | 1.7.2 (ii) for effective data that are not affine, S |
| 2.1 | proved, a)–e) | |
| 3.1–3.3, 3.5 | proved | |
| 3.4 | local form (`u` is locally `D(u')`) | global quotients, S–M |
| 4.1, 4.2, 4.6, 4.7 | proved over an affine base | any base, S |
| 4.3 | open | S–M |
| 4.4, 4.5 | proved (SGA 1 XI) | |
| 5.1, 5.5 | proved over an affine base, for graded algebras | any base, and `P` as a scheme with action, M |
| 5.6–5.8 | open | 5.6, 5.7 S after that; 5.8 needs V 9.1 |
| 6.1, 6.2 b), 6.4, 6.5, 6.7 | proved, with "projective" for "free" (more general in 6.4–6.7) | 6.5 e) for an action on any scheme, S |
| 6.2 c) | direct half, for "projective" | converse, S (VI_B 11.8.2 is available) |
| 6.2 a), 6.3, 6.8 | open | S each |
| §7 | open | needs VI_A 3.2 |

## XIII

| Item | State | Open part, size |
|---|---|---|
| 4.1 | proved over any ring | |
| 4.2, 4.3 | proved over a field with at least `dim L` elements | small finite fields, S (extend the field) |
| 4.4–4.8 | open | M |
| the rest | open | XL |

## XXI (root data)

| Item | State | Open part, size |
|---|---|---|
| 1.1.1–1.1.3, 1.1.5, 1.1.9 | proved | 1.1.4 (in mathlib's definition), 1.1.6–1.1.8, S |
| `ℤ → ℚ` base change | proved (`RootPairing.extendScalars`, any field containing the base ring) | |
| 1.2.1 | (6), (7), (9), (10); (8) for reflections | S |
| 1.2.9, 1.2.10 | for reflections | all of W, S |
| 1.2.3–1.2.8, 1.2.11 | open | S each; mathlib has `finrank_corootSpan_eq'` |
| §§2–7 | open | L–XL |

## Remarks on the sources

- Stacks' tag "VI_B 6.2.6, more general" on 0BF8 claims too much. 6.2.6 also says that `G/Z` is affine.
- VIII 6.7 refers to "6.3 b)". It must be 6.2 b).
- VIII 5.1: our proof is shorter than SGA's. It needs no reduction to a field and no 5.2–5.4. See
  `Foundations/CommAlg/GradedTorsorFree.lean`.
