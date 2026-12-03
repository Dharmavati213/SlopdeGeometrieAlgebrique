---
updated: 2026-12-03
---

# SGA 3: what is proved and what is open

One table per exposé. "Proved" means: a Lean file builds and uses only the three standard axioms. Each
docstring says how the Lean statement differs from SGA's. Sizes are rough: S < 300 lines, M < 1000,
L < 4000, XL more. Reasons and architecture: `sga3-plan.md`.

Exposés not listed here have no Lean file yet (III, VII_B, XII, XIV–XX, XXII–XXVI).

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
| 1.1.1 | proved over a field; "Cohen–Macaulay over `S`" for flat groups, any base | parameters over an artinian base, S |
| 1.1.2, 1.2 | open | M |
| 1.3.1 | (2) (i) ⇒ (ii), perfect field | S |
| 2.1.1, 2.1.2, 2.4.1 | proved over a field | artinian base, S |
| 2.3.1 | proved over a field (`NeutralComponent`) | |
| 2.4 | proved over a field | |
| 2.5.2 | (a), first half, and (c) proved over a field | (b) (dimensions), M |
| 2.5.3 | for homomorphisms | actions, S |
| 2.5.4, 2.6.1, 2.6.4, 2.6.6 | open | M |
| 2.6.2, 2.6.5 | proved; "characteristic" for `G` locally of finite type | "characteristic" in general, S |
| 3.2 | proved for finite locally free subgroups: `G` affine over any base, or of finite type over a field; (iv) a)–d); (i) in schemes, not in ringed spaces | subgroups that are not finite, L; homomorphisms with a finite kernel, M |
| 3.3, 4, 5 | open; 5.4.1 and 6.7 in characteristic zero: next line | L |
| 6.1, 6.2, 6.4, 6.9 | proved | |
| 6.6, 6.7 | proved in characteristic zero, and for a reduced target | in general, L |
| 6.3, 6.5, 6.8, 6.10 | open | L |

## VI_B

| Item | State | Open part, size |
|---|---|---|
| 1.2, first half; 1.2.1 | proved over a field | dimensions, M; artinian base, S |
| 1.3, 1.3.1 | proved over a field, for `G` locally of finite type ("flat": any `G`) | artinian base, S |
| 1.3.0 | open | S (Stacks has (i)) |
| 1.3.1.1 | open | M; the printed proof has a gap, see below |
| 1.3.2, 1.4, 1.4.1, 1.4.2 | proved over a field | artinian base, S |
| 1.5, 1.6.1 | proved | |
| 1.6 | open | M |
| 2.1–2.4 | proved | |
| 2.5 | proved, if the finiteness holds on all of `G` and `H` | finiteness near the unit section only, S |
| 2.6, 2.9–2.12 | proved | |
| 2.7, 2.8 | proved for groups locally of finite type; 2.8 without (iv) | 2.8 (iv), S |
| 3.1, 3.3, 3.4 | proved for group schemes | group functors whose fibres are schemes, S |
| 3.2 | open | S |
| 3.5, 3.6, 3.10.1 | proved, without finiteness of the fibres | `G⁰ = H⁰` in 3.10.1, S |
| 3.7 | (ii), (iii) | (i), S after a definition of "ind-constructible" |
| 3.8, 3.9 | open | S–M (Stacks has "limit preserving ⇔ locally of finite presentation") |
| 3.10 | (i) ⇔ (iii) ⇔ (iv); (ii) if the fibres are locally of finite type | (ii) in general, after 1.3.1.1 |
| 3.11 | proved | |
| 4.1 | (i) for group schemes | (ii), S; schemes with a section, S |
| 4.3 | proved | |
| 4.2, 4.4 | open | M |
| 5.1, 5.2 | proved | |
| 5.3–5.8 | open; "quasi-compact" in 5.5 is 3.6 | L |
| 6.2.5 | (i), (i'), (iii), and (ii) for closed `Y` without the strict transporter | S |
| 6.2.6 | first assertion (centre) | `G/Z` affine, after quotients |
| 11.8.2, 11.12 | proved | |
| the rest | open | XL |

## VII_A

| Item | State | Open part, size |
|---|---|---|
| 4.1 | proved (Stacks) | |
| 4.1.2 | Frobenius is a homomorphism; its kernel, a group scheme, invariant | `Lie(G) = Lie(ker Fr)`, S |
| 4.1.3 | height ≤ 1 | the iterates, S |
| 5.1, 5.2 | proved | `𝒟ér` of a scheme as a sheaf, S |
| 5.2.1 | homomorphisms | sheaves, S |
| 6.1 | affine `G` over a ring of characteristic `p`, sections over the base | any `G`; functoriality in the base, S–M |
| 1.1–1.5, 2.1–2.5 | open | M–L; Stacks has the differential operators |
| 3, 4.1.4, 4.2, 4.3, 5.3–5.5, 7, 8 | open | L–XL |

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
| 5.6 | proved over an affine base, for graded algebras | any base, M |
| 5.7, 5.8 | open | 5.7 S–M (the grading defined by a translation action); 5.8 needs V 9.1 |
| 6.1, 6.2 b), 6.4, 6.5, 6.7 | proved, with "projective" for "free" (more general in 6.4–6.7) | 6.5 e) for an action on any scheme, S |
| 6.2 a) | direct half | converse over an artinian base, S |
| 6.2 c) | direct half, for "projective" | converse, S (VI_B 11.8.2 is available) |
| 6.3 | diagonalizable groups | groups of multiplicative type, S |
| 6.8, 6.8.1 | quasi-free modules: projective ⇒ quasi-free, base change, 6.8.1 | 6.4 for quasi-free, S–M |
| §7 | open | needs VI_A 3.2 |

## IX (groups of multiplicative type)

| Item | State | Open part, size |
|---|---|---|
| 1.1–1.5 | proved (1.5 b): fpqc descent for "multiplicative type" and "torus", étale descent for the isotrivial notions) | a torus has type `ℤʳ` with `r` the dimension of the fibre, S |
| 2.1 | proved, a)–e) | |
| 2.2 | proved, for any group of multiplicative type ("finite": of finite type) | |
| 2.3, 2.4 | open | M: the action of `D(M)` as a grading, then 5.1; general base by descent |
| 2.5 | for `H` of multiplicative type and of finite type: closed immersion | `H` affine, M; `H / G`, M |
| 2.6 | open | needs VIII 7.12 |
| 2.7 | (i) the kernel; (ii) for the kernel | the image and the cokernel, M (see the remark on disjoint unions below) |
| 2.8 | open | after 2.7, M |
| 2.9 | proved (only `H` of finite type) | |
| 2.10, 2.11 | open | S–M after 2.7; 2.11 uses 8.1 |
| 3.1 | proved over an affine base, for comodules | |
| 3.2–3.6 | proved (`S` affine, as in SGA) | |
| 3.2 bis–3.6 bis | open | M; III 4.37 or X 2.1, 4.5 |
| 3.8, 3.9 | open | S–M, with the same averaging (`IntegralLifting`) |
| 4–7 | open | L |
| 8.0 | independence in mathlib | the criterion, S |
| 8.1 | closed subgroups | `G / H`, S after VIII 3.1 |
| 8.2 | open | M |

## X (classification)

| Item | State | Open part, size |
|---|---|---|
| 1.1, 1.2 | open | M: `GroupDescent.exists_grp` gives existence; the anti-equivalence has to be assembled |
| 1.4 | proved; over a separably closed field without "finite type" | the category statement with Galois modules, after 1.2 |
| 2.0 | in Stacks | |
| 2.1 | fully faithful, for every universal homeomorphism | the equivalence for quasi-isotrivial groups, M |
| 2.2 | trivial and locally trivial groups | isotrivial, quasi-isotrivial, S after 2.1 |
| 2.3–2.5 | open | M |
| 3–9 | open | L–XL |

## XI

| Item | State | Open part, size |
|---|---|---|
| 1.2 (i), 1.3 (i) a) b) e), 1.4 (i), 1.9, 1.10, 3.2 | recorded from mathlib and Stacks | |
| 1.11 | affine case | S |
| 1.1, 1.2 (ii), 1.3 c) (ii), 1.4 (ii), 1.5–1.8, 3.3, 3.4 | open | S each |
| 2, 3.1, 3.5–6 | open | XL |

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

- IX 3.1–3.6 need neither the cohomology of groups nor Exposé III. A group of multiplicative type over an affine base has an
  invariant integral (it is unique, so it descends), and points which are trivial modulo a square-zero ideal can be averaged
  with it, for every group scheme `G`. See `Foundations/GroupScheme/IntegralLifting.lean`.
- X 1.4: a group of multiplicative type over a separably closed field is diagonalizable, because `K ⊗ K` is connected for every
  extension `K`. No finite type is needed, and no radicial step (IX 5.4).
- What blocks IX 2.7 and 2.8 in general: the types vary, so one needs a group scheme over a disjoint union from groups over the
  parts. Over a base with constant types `GroupDescent.exists_grp` is enough.

- VI_B 1.3.1.1 (a group with a nonempty open subset of finite type is locally of finite type): the proof in the
  text says that `G` is a Jacobson scheme, and translates closed points to each other. This is not known before
  the conclusion. We do not use 1.3.1.1.
- VI_B 3.5, 3.6 and 3.10.1 do not need that the fibres are locally of finite type. VI_B 2.5 (ii) and 2.8 do not
  need it either.

- Stacks' tag "VI_B 6.2.6, more general" on 0BF8 claims too much. 6.2.6 also says that `G/Z` is affine.
- VIII 6.7 refers to "6.3 b)". It must be 6.2 b).
- VIII 5.1: our proof is shorter than SGA's. It needs no reduction to a field and no 5.2–5.4. See
  `Foundations/CommAlg/GradedTorsorFree.lean`.
