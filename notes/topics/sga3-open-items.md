---
updated: 2026-12-04
---

# SGA 3: what is proved and what is open

One table per exposé. "Proved" means: a Lean file builds and uses only the three standard axioms. Each
docstring says how the Lean statement differs from SGA's. Sizes are rough: S < 300 lines, M < 1000,
L < 4000, XL more. Reasons and architecture: `sga3-plan.md`.

VII_B, XV, XVI, XVIII, XX and XXII–XXVI have no Lean file; they have one table at the end. The whole list was compared with the translation on 2026-12-04 (by readers who did not
compile; I checked some of their rows).

## I (structures, cohomology of groups)

| Proved | Partly proved | Open |
|---|---|---|
| §§1, 2 (main points), 3.2.1, 4.4 (points), 4.5 for `GL_n` | 4.6–4.7 and 5.3: base `Spec R`, affine test schemes only | 4.7.3.1 (S), any base (M) |
| 1.5, 1.5.1, 1.6.1, 1.7.1 b), 1.7.2 (`SliceFunctors`); 1.7.3, 2.3.1, 2.3.3.1, 2.3.5 a) (`AutomorphismFunctors`); 3.1.3, 3.1.4, 3.2 (`LinearHomFunctors`); 4.3.3 (`ClassicalGroups`) | 2.3.8: every point of `W` is a unique product `i(h) u(g)`, and `G` operates on `H` (`AutomorphismFunctors`). 4.5: `O_n` and `Sp_n` are representable by affine schemes (`ClassicalGroups`) | 1.5: the transitivity of `α_S` only on objects, S |
| | 1.8 (constant groups), 3.1.1 (one direction), 4.1 (points), 4.7.2–4.7.3 (quasi-coherent modules), 5.1 (abelian groups, no module structure), 5.3 (the groups, not the formula for `∂`) | rest of these, S each; 4.4.1–4.4.4, 4.7.1.0, 4.7.1.2, 4.7.2.1 (S each) |
| | | 4.6.1–4.6.6 (the functors `V` and `W` and the scheme `V(F)`, M); 6.1–6.7 (equivariant objects; Stacks has `EquivariantModule`, M); 6.8 (M, needed for II 4.11.4) |
| 5.1–5.2 (groups `Hⁿ`, derived functors) | | comodules against Stacks' `EquivariantModule` (M) |

## II (tangent functors, Lie algebras)

| Proved | Partly proved | Open |
|---|---|---|
| 3.7.1 (`EtaleTangentVectors`, any `M`); 4.7.1, 4.8.2 (`LieBracket`: `derive`, `derive_bracket`); 5.3.3, the two inclusions of Lie algebras and "`Lie(K)` is an ideal" (`IdealsOfSubgroups`) | | 5.3.3: the inclusions of groups, S |
| §2, 3.5, 3.9 (groups), 4.1.1–4.1.2, 4.6, 4.9, 4.10 (main points) | 4.11 (affine groups), 5.2.3 (centralizer and normalizer, `M = O`, condition (E)), 5.3.1 (one direction) | 2.2.2 and 3.3 (S), 3.11–3.14 (M), 4.1.3–4.3 (M), 4.11.3–4.11.8 (M; 4.11.4 a), c) are in Stacks), §6 (L) |
| | 2.2 (free modules), 3.3.1 and 3.4 (groups), 3.8 (groups with (E)), 4.4 (condition (ii) is the definition), 4.5–4.8 (units of a good algebra), 5.1 (the functor) | rest of these, S each; §1 (`Hom_{Z/S}`, S–M, needed for 3.11), 2.2.1, 3.1, 3.6.1, 4.1.1.2, 4.4.2, 5.1.1, 5.2.1, 5.2.2, 5.3.0, 5.3.2 (S each); `Aut(F)` is good if `F` is (S–M) |

## III (infinitesimal extensions)

"Affine" means: the base is `Spec R`, and test schemes are affine.

| Item | State | Open part, size |
|---|---|---|
| 0.1–0.5, 0.7 bis–0.10 | affine, as: `ker (X(C / 𝔟 C) → X(C / 𝔞 C))` is the Lie algebra of `X` with values in `𝔞 C / 𝔟 C`, for flat `C`; conjugation is the adjoint action | the functors `X⁺`, `L_X` on all schemes, M |
| 0.6, 0.11–0.14 | open | M (`Aut(E)`: SGA 1 III has the automorphisms of a thickening) |
| 0.7 | a), b) for any scheme and an ideal of square zero are in SGA 1 III (`autThickeningEquivHom`); a) for affine schemes, nilpotent ideal (`LieCoefficients`) | c); any scheme and nilpotent ideal, S |
| 0.17 | open | S |
| 0.15, 0.16 | in SGA 1 III | |
| 1.1.1, 1.1.2 | proved | |
| 1.2.1–1.2.4, 1.3.1–1.3.6 | proved, for functors on any category | |
| 2.1 | case a), affine, `Y` affine and flat; case b) open | M |
| 2.2, 2.3 | the coefficients are the functor `D ↦ Lie(X)(D, D ⊗ V)`, not yet a comodule | S–M |
| 2.4, 2.5 | (a) is IX 3.5, 3.6 | (b), after 0.11 |
| 2.6 | affine | any base, S–M |
| 2.7–2.9 | affine, if `Jⁿ⁺¹ / Jⁿ⁺²` are finitely generated and projective | infinite rank, S |
| 2.10, 2.11 | affine (`ConjugateHomomorphisms`). 2.10 in general form: if all homomorphisms that agree with `u` modulo `𝔞` are conjugates of `u`, then `H¹ = 0` | 2.10 as printed (`Y = X` not affine), S |
| 2.12–2.14 | open | S each: rewrite 2.11 with `Lie(X₀) ⊗ 𝔞 / 𝔟`, then with the weights |
| 3.1 (i) | smooth affine `X`. Uniqueness is false for flat `X`, see below | |
| 3.1 (ii), 3.2, 3.4–3.7 | smooth affine `X`, affine base | flat `X`: replace `Y` by the image of `X`, S–M |
| 2.1 (ii), (iii), 2.4 (a), 2.7, 2.9 (ii), 1.2.3 | weaker than SGA: no theorem with `Z¹` or `H⁰` (2.1); affine base (2.4); only vanishing for direct factors (2.7); `H² = 0` is used twice (2.9); no extension `E_f` (1.2.3) | S each |
| 3.1 (ii), 3.4–3.7 | degrees `≥ 1` only; automorphisms must also commute with `M`; 3.6 and 3.7 start from a given lift `X` | S–M |
| 3.3 | for the laws of 3.5 | in general, S–M |
| 3.8, 3.9 | one step | all steps: lift smooth affine schemes step by step, S–M |
| 3.10 | corrected form, affine: for a given smooth affine scheme `X`, all group laws that lift the given one are isomorphic iff `H² = 0` (`RigidGroupLaws`). The printed text is false, see below | any lifting of the scheme `X₀`, S (after 3.8) |
| 4.1–4.38 | open | L |

## IV, V (sheaves, quotients)

| Proved | Partly proved | Open |
|---|---|---|
| IV 3.3–3.4, parts of §§4–5, 5.2.5, 5.2.7, 5.2.8 (on every site; a quotient is a locally surjective homomorphism, `QuotientSheaves`), 6.1–6.3 | IV 5.2.9 (invariant `K`), 6.4.1 | IV 4.6–4.7 in general (M), 5.2.9 in general (S–M), 5.3 (M), 6.7 (M) |
| IV 1.4–1.12 (`UniversalEffectiveEpimorphisms`; 1.11 for three cases); 2.3–2.5 in any category (`DescentMorphisms`); 3.1.2–3.1.7, 3.3.1–3.3.4, 3.4.1–3.4.7.1 (`EffectiveRelations`); 4.4.5 (ii), 4.4.9–4.4.12 (`SheafRelations`); 4.4.8.1, 5.2.1, 5.2.3 (`SheafGroupQuotients`); 5.2.2, 5.2.4 (`ObjectGroupQuotients`) | IV 3.5.2: (ii) ⇒ (i) if `R` is representable, and one direction of the base change (`EffectiveRelations`); the first description in 3.3.3 is too weak, see below | 3.5.3 as a list of equivalent conditions, S |
| IV §§4.1–4.3 (mathlib); 3.3–3.4 only as fppf and fpqc quotients, 3.5.2 only with affine quotient, 4.4.3 (ii) in SGA 4 IV (`exactness_sheaf`), 4.4.10 for subgroups | IV 5.1.2–5.1.3 (torsors), 6.3.1 (fpqc, single morphisms), 6.4.1–6.4.2 (one fpqc morphism, SGA 1 VIII) | IV 3.2.2–3.2.4, 3.3.5, 4.4.5 (i) and (iii), 4.4.8, 4.4.8.2, 4.5.10–4.5.13, 5.1.6 (iii)–(iv), 5.1.7 (i) ⇒ (ii), 5.2.6, 5.2.10, 6.2.1–6.2.5 (not there), 6.3.2, 6.3.3, 6.4.3, 6.6 (S each), 5.1.8 (M) |
| V 4.1 (iv) for free relations; parts of (i)–(iii) for affine groupoids and finite groups; 4.1.1–4.1.3, 4.2 | V 7.4 (i), one direction | V 1.1–1.2 (S–M), 2 c), 4.1 (i)–(iii) in general (L), 5.1 (M), 6–10 without 9.1 (L) |
| V 3.1 in any category (`BaseChangeCokernel`); 9.1 (`FiniteTypeDescent`, from Stacks 02KL; finite type also if `p` is only locally of finite presentation) | | |

## VI_A (groups over a field; SGA: over an artinian ring)

| Item | State | Open part, size |
|---|---|---|
| 0.2, 0.3, 0.5, 0.5.1, 0.5.2 | proved over a field | artinian base, S |
| 1.1.1 | proved over a field; "Cohen–Macaulay over `S`" for flat groups, any base | parameters over an artinian base, S |
| 1.1.2, 1.2 | open | M |
| 1.3.1 | (2) (i) ⇒ (ii), perfect field | S |
| 2.1.1, 2.1.2, 2.4.1 | proved over a field | artinian base, S |
| 2.3.1 | proved over a field (`NeutralComponent`) | artinian base, S |
| 2.4 | proved over a field | artinian base, S |
| 2.5.2 | (a), first half, and (c) proved over a field | (b) (dimensions), M |
| 2.5.3 | for homomorphisms | actions, S |
| 2.5.4 | (i) without the dimensions, over a field: the connected components are irreducible and quasi-compact (`HomogeneousSpaces`) | dimensions, M; artinian base, S |
| 2.6.1, 2.6.4, 2.6.6 | open | M |
| 2.6.2, 2.6.5 | proved; "characteristic" for `G` locally of finite type | "characteristic" in general, S |
| 3.2 | proved for finite locally free subgroups: `G` affine over any base, or of finite type over a field; (iv) a)–d); (i) in schemes, not in ringed spaces. Also proved for normal closed subgroups of affine groups over a field, without finiteness (`AffineQuotients`), and over any base for subgroups of multiplicative type of affine groups (IX 2.5, `exists_quotient_of_mono_affine`) and for centralizers and normalizers of such subgroups (XI 5.3, 5.3 bis) | other subgroups that are not finite, L; homomorphisms with a finite kernel, M |
| 2.6.0 | proved, as in SGA (`IrreducibleBaseChange`, from Stacks' `mapsTo_irreducibleComponents_baseChange`) | |
| 0.4, 0.4.1, 2.1.3, 2.2 (the text), 2.5.1, 2.5.2 (a) (second half), 2.6.3, 2.6.7 | open | S each; the examples 1.3.2, M |
| 3.3.1, 3.3.2, 4.1–4.6.1, 5.3.2, 5.5.1, 5.6.1, 5.6.2 | open; 4.7.1 is proved for quotients that exist; 5.3.1 and 5.3.3 for sheaves (IV 5.2.7–5.2.8); 3.3.3 for affine `G` and normal `H` | M–L; 5.1, 5.3.1, 5.3.3 for schemes, S |
| 5.4.3 | proved, for groups of finite type and for all commutative affine groups (`AffineCommutativeGroups`) | |
| 5.4.2 | open | M |
| 3.3, 4, 5 | 5.4.1 proved for affine groups (`AffineImages`); the image of a closed subgroup in a quotient of affine groups (`ExposeVIB/AffineQuotients`) | the rest, L |
| 6.1, 6.2, 6.4, 6.9 | proved | |
| 6.6, 6.7 | proved for affine groups over any field, without finiteness (`AffineImages`, `FaithfullyFlatHopf`); in characteristic zero; and for a reduced target | in general, L |
| 6.3, 6.5 | 6.3 is a definition of mathlib; 6.5 (ii) (2) for affine `G` (`exists_affine_quotient`); 6.5 (i) for affine `G` is VI_B 11.13 (`AlgebraicLimits`) | the rest L |
| 6.8, 6.10 | open | L |

## VI_B

| Item | State | Open part, size |
|---|---|---|
| 1.2, first half; 1.2.1 | proved over a field | dimensions, M; artinian base, S |
| 1.3, 1.3.1 | proved over a field, for `G` locally of finite type ("flat": any `G`) | artinian base, S |
| 1.3.0 | proved, (i) and (ii) (`FlatnessLemmas`) | |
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
| 5.3, 5.4 (i), 5.5 | proved. 5.5 needs no finiteness of `G` | 5.4 (ii), S |
| 5.6 | not needed: `SGA3/ExposeVIB/Separation` uses the base change along `G ⟶ S` instead | |
| 5.7, 5.7.1 | proved if an open neighbourhood of the unit section is universally open over `S` (SGA deduces this from "locally constant dimension" with 4.2); 5.7 for open sets inside `G⁰ U` | `G⁰ U` is open, with 4.2 |
| 5.8 | open | 5.8.1 is VI_A 2.6.6, M; 5.8.2 (connected fibres, quasi-separated), S after it; the counterexamples, M |
| 6.2.5 | (i), (i'), (iii), and (ii) for closed `Y` without the strict transporter | S |
| 6.2.6 | first assertion (centre) | `G/Z` affine: for affine `G` over a field it follows from 11.17, S; in general, M |
| 7.1 | (i), (ii), (iii) proved, for any `G` and any family ; in (i), "smooth" is `GeneratedSubgroupsSmooth` | (iii'), S |
| 7.3 | proved, with points instead of sets in (i), and with one more condition in (iii) (conjugation by inverses) (`GeneratedSubgroupsNormalizers`). The printed (i) and (iii) are false, see below. For (iii) the counterexample is in Lean (`NormalizerCounterexample`) | (i) b), S |
| 7.1.1, 7.2.1, 7.4–7.10 | open | M; 7.2.2 is a case of 7.1 |
| 10.2, 10.3 | proved (10.2 for homomorphisms over a scheme, `HomSections`; only the source must be quasi-compact and quasi-separated) | 10.0, 10.1: the parts are in `Foundations/Limits`, S; 10.4–10.14, S–M each, but 10.12–10.13 need 7.8, M |
| 11.8.2, 11.12 | proved | |
| 11.17 | proved, as in SGA: `G / N` is affine, for every affine group `G` over a field and every normal closed subgroup `N` (`ExposeVIA/AffineQuotients`) | the lemmas 11.17.0 and 11.17.1 of SGA's proof (not needed here), S |
| 11.18.1, 11.18.2, 11.18.4 | proved for affine groups (`AffineImages`, `FaithfullyFlatHopf`, `ExposeVIB/AffineQuotients`): images, monomorphisms, normal subgroups as Hopf subalgebras | 11.18.1 for `G` that is not affine, S–M |
| 1.2.2, 1.4.3, 2.7.1, 5.4.1, 6.1 and 6.1.1 (strict transporter), 6.2 (iii) over a base, 6.3, 6.6–6.8, 7.2 (ii), (iii), (v) | open or only a special case; centralizer, normalizer and centre of 6.1 are there as functors | S each |
| 5.6.0–5.6.4, 5.7.2, 6.4, 6.5, 6.9 | open; not needed for 5.5 (`isSeparated_of_canMove`). Centralizers as functors are there | M; 6.5.2–6.5.5, L |
| 6.2.1–6.2.4 | proved as VIII 6.1–6.5, with "projective" | finite presentation; 6.2.2 c) converse, S–M |
| 8.1–8.4 | open (XII and XIX use the group of rational points) | S–M each |
| 9.1, 9.2 | for fppf quotients: (i), part of (ii), (iv), (v), parts of (x)–(xii); 9.2.1 (ii) (`isSeparated_of_isQuotient`) | the rest, M; 9.2.1 (i), S; 9.3, M |
| 10.15, 10.16 | torsors only | S–M |
| 11.0–11.16 | 11.8.2, 11.12 above; 11.13 is proved, with "limit" for the points (`AlgebraicLimits`); 11.14 is proved, without finiteness (`faithfullyFlat_of_injective`); 11.11 (i) ⇒ (v) as a matrix; 11.4–11.6 for affine groups over an affine base; 11.1 in Stacks; 11.7 over an affine base and 11.15 (`SemiInvariants`) | 11.7 bis, 11.8.0, S each; 11.8–11.11, 11.16, M each; 11.11.1, M, with 12.9 |
| 11.18.3 | proved (`range_eq_invariants`) | 11.18.5 (a), S–M |
| 12.1 | affine `G` (`isClosedImmersion_of_mono`) | other `G`, M |
| 12.7 | proved (`FlatnessLemmas`), for any ring `A` and any element that is a nonzerodivisor | |
| 12.2–12.6, 12.8–12.10, 13 | open: anti-affine groups, Chevalley's theorem, bases of dimension 1 and 2 | 12.8, S; 12.4–12.6, XL; the rest M–L |

## VII_A

| Item | State | Open part, size |
|---|---|---|
| 4.1 | proved (Stacks) | |
| 4.1.2 | proved; `Lie(G) = Lie(ker Fr)` for all modules `M` (`FrobeniusIterates`) | |
| 4.1.3 | proved: the iterates, their kernels, height `≤ n`, "characteristic" (`FrobeniusIterates`). For schemes; SGA has functors | |
| 4.1.4 a) | the kernel for a diagonalizable group is `x ^ p = 1` (`FrobeniusIterates`) | `G^(p) = G`, S; b)–d), S each |
| 5.1, 5.2 | proved | `𝒟ér` of a scheme as a sheaf, S |
| 5.2.1 | homomorphisms | sheaves, S |
| 6.1 | affine `G` over a ring of characteristic `p`, sections over the base | any `G`; functoriality in the base, S–M |
| 1.1.1, 1.2 (left), 1.3 for the unit section, 2.1, 2.4 | proved for affine schemes and affine monoids, any base ring | 1.4–1.5, 2.2, 2.3, 2.5, and schemes that are not affine, S–M |
| 5.3, 5.3.1 | proved over any base ring of characteristic `p` | |
| 5.3.2, 5.3.3 | proved for a Lie algebra with a basis; Poincaré–Birkhoff–Witt is proved in `Foundations/LieAlgebra` | |
| 5.3.3 bis, 5.3.4 | proved, for every Lie `p`-algebra (`LiePBaseChange`) | the sheaves in 5.3.4, S |
| 5.4 | proved over any base ring of characteristic `p`: `U_p(L)` is a cocommutative Hopf algebra; functoriality (`HeightOneExact`); products (`EnvelopingAlgebraProducts`) | |
| 5.5.1 | proved for a Lie `p`-algebra with a basis: the primitive elements of `U_p(L)` are `L` | sheaves on any base, M |
| 3.1.1, 3.1.2.1, 3.3.0, 3.3.1 | proved over an affine base, for affine test schemes and finite projective Hopf algebras (`Foundations/CommAlg/HopfDual*`) | any base and test scheme, S–M |
| 5.5.3 | proved over an affine base, `L` free of finite rank | any base, S–M |
| 7.2 | the lemma (`G_p(L)` has height ≤ 1); (i) for affine `G` over an affine base, `L` free of finite rank | any `G`, (ii) and (iii), M |
| 7.4 | (i) ⇒ (ii) and (iii) ⇒ (i') over an affine base, `ω` free of finite rank, `G` affine; (iv) ⇒ (iii) over an affine base, `G` affine (`HeightOneFlat`) | `ω` locally free in (iii) ⇒ (i'), S; `G` not assumed affine, S |
| 8.1.2 | proved for affine groups | `G` not assumed affine, S |
| 8.1.3 | proved, for the algebras of functions (`HeightOneExact`) | as an fppf quotient of schemes, S |
| 2.4 (i), 8.1.2 (as an equivalence) | weaker than SGA: 2.4 has (ii) only; in 8.1.2 every group is some `G_p(L)` | S each |
| 1.1.2–1.2.3, 1.3 (graph), 1.3.1, 2.4.1, 3.1.0, 3.1.2, 4.1.1, 5.5, 5.5.2, 6.1.1, 6.2–6.4.5, 7.0, 7.1, 7.3, 7.5, 8.1.1 | open or only a special case | 6.2–6.4.5 and 1.1.2–1.3.1, M; 5.5, M; the rest S each |
| 8.4 | Stacks: unramified for commutative `G`; `MulNCotangent` | étale at the origin, M. The printed statement is false for general `G`, see below |
| 3.2, 4.1.4, 4.2, 4.3, 8.1.4–8.3, 8.5 | open | L |

## VIII (diagonalizable groups)

| Item | State | Open part, size |
|---|---|---|
| 1.0–1.4 | proved (1.0.1 not as an equivalence) | reflexivity of locally diagonalizable groups, S |
| 1.5 | a), b) proved; in b) the scheme is étale over `S` (`LocallyDiagonalizableHom`) | |
| 1.6 (`Isom`), 1.7.2 (i), 4.5.1, 6.5 e) and 6.7 (strict transporter, kernels, centralizers as groups) | open | S each |
| 1.6, 1.7.1, 1.7.3 | proved | 1.7.2 (ii) for effective data that are not affine, S |
| 2.1 | proved, a)–e) | |
| 3.1–3.3, 3.5 | proved | |
| 3.4 | local form (`u` is locally `D(u')`); the global quotients are in IX (`ImagesCokernels`, `Subgroups`) | `Ker u` when `G` is not of finite type, S |
| 4.1, 4.2, 4.6, 4.7 | proved over an affine base | any base, S |
| 4.3 | open | S–M |
| 4.4, 4.5 | proved (SGA 1 XI) | |
| 5.1, 5.5 | proved over any base, for an action on an affine scheme (IX 2.3, 2.4), even for groups of multiplicative type | |
| 5.6 | proved over any base, for groups of multiplicative type (`ExposeIX/FreeQuotients.isClosedImmersion_orbit`) | |
| 5.7, 5.8 | proved over any base, also for groups of multiplicative type (`ExposeIX/FreeQuotientsFiniteness`) | |
| 6.1, 6.2 b), 6.4, 6.5, 6.7 | proved, with "projective" for "free" (more general in 6.4–6.7) | 6.5 e) for an action on any scheme, S |
| 6.2 a) | direct half | converse over an artinian base, S |
| 6.2 c) | direct half, for "projective" | converse, S (VI_B 11.8.2 is available) |
| 6.3 | proved, for groups of multiplicative type | |
| 6.8, 6.8.1 | quasi-free modules: projective ⇒ quasi-free, base change, 6.8.1 | 6.4 for quasi-free, S–M |
| 7.1 | proved for affine schemes over a Dedekind domain (`SchematicClosure`) | other schemes, S–M; products of two closures, S |
| the rest of §7 | open | 7.2, M, needs nothing new; 7.3 is VII_A 8.5; 7.4–7.12 need VI_A 3.2 over artinian rings, L |

## IX (groups of multiplicative type)

| Item | State | Open part, size |
|---|---|---|
| 1.1–1.5 | proved (1.5 b): fpqc descent for "multiplicative type" and "torus", étale descent for the isotrivial notions). A torus is smooth, and its base change to every field is connected, so its fibres and geometric fibres are connected (`ExposeXIX/TorusFibres`, `IsTorus.smooth`, `IsTorus.connectedSpace_pullback`) | a torus has type `ℤʳ` with `r` the dimension of the fibre, S |
| 2.1 | proved, a)–e) | |
| 2.2 | proved, for any group of multiplicative type ("finite": of finite type) | |
| 2.3 | proved, a) and b) (`FreeQuotientsFiniteness`) | |
| 2.4 | proved | |
| 2.5 | proved | |
| 2.6 | open | needs VIII 7.12 |
| 2.7 | proved | |
| 2.8 | proved, a) and b) | |
| 2.9 | proved (only `H` of finite type) | |
| 2.10 | proved | |
| 2.11 | (i) and (ii) as: every point has an open and closed neighbourhood over which the conclusion holds, and for connected `S`; (iii) proved | the partition of `S` in (i), S; for `S` quasi-compact or locally connected in (ii), S |
| 3.1 | proved over an affine base, for comodules | |
| 3.2–3.6 | proved (`S` affine, as in SGA) | |
| 3.2 bis, 3.3 bis, 3.4 bis | proved (`S` affine) | |
| 3.6 bis | (a) proved for `H₀` of finite type (the lifting is a monomorphism), (b) proved (`ExposeX/FlatLiftingApplications`), (c) is 3.3 bis | |
| 3.8, 3.9 | proved (`S` affine, `J` nilpotent; no finiteness of `X`, `H`) | locally nilpotent ideals over any base, S |
| 4.8, 4.9 | proved over any base; 4.8 b) for subgroups that are immersions (`ExposeXI/SubgroupRigidity`) | |
| 4.1–4.5 | proved for families of morphisms (`SchematicDensity`). 4.1: SGA's definition follows from ours; 4.2 over an affine base; 4.3–4.5 with fewer conditions than SGA | 4.1, the converse, S |
| 4.6 | proved for `X` locally noetherian | `X` locally of finite presentation over `S`, S–M (limits, or Stacks 05DB without its noetherian condition) |
| 4.7 | proved over any base | |
| 5.0 | proved for `S` locally noetherian | |
| 5.1–5.3 | proved: for `S` locally noetherian, and over any base with `G` of finite presentation (`ExposeXI/LimitModels`) | |
| 5.4 | proved over any base, for fpqc coverings (`ExposeXI/CentralDescent`) | universal effective epimorphisms (new edition), S |
| 5.1 bis | proved over any base, for `G` of finite presentation (`ExposeXI/SubgroupRigidity`) | any `G` over a locally noetherian base, S |
| 5.3 bis, 5.4 bis | open. In 5.4 bis "central" is meant, see the sentence before 5.1 bis | 5.3 bis, "closed": S for `S` locally noetherian (specialize a point); 5.4 bis, M |
| 5.5 | proved over any base, without finiteness of `K` (`ExposeXI/KernelAnyBase`) | |
| 5.6 | b) proved over any base; a) proved for subgroups of a smooth affine group with connected geometric fibres (`ExposeXII/CentralNearPoint`) | a) in general needs schematic density (4.3), M |
| 6.1–6.4 | open; not used for 6.5–6.8. 6.3 follows from `ExposeVIB/Fibres`, S | M |
| 1.2 (the implications are strict), 1.4.1 a) (`S` as a sum), 4.10, 6.6.1, 7.4, 8.3 | open; the implications in 1.2 are proved | 1.2 needs X 1.6, M; 8.3, M; the rest S each |
| 6.5–6.7 | proved over any base, with fewer hypotheses than SGA | |
| 6.8 | proved: for `S` locally noetherian, and over any base with `G` of finite presentation (`ExposeXI/KernelAnyBase`) | |
| 7.1, 7.2 | proved | |
| 7.3 | existence | two liftings are conjugate, S–M |
| 8.0 | independence in mathlib | the criterion, S |
| 8.1 | proved for closed subgroups; `G / H` for `G` of finite type (`ExposeXVII/UnipotentToMultiplicative`) | |
| 8.2 | open | M |

## X (classification)

| Item | State | Open part, size |
|---|---|---|
| 1.1 | proved, for any principal action and any base | |
| 1.2 | proved with the corrected condition "an open subgroup of `π` acts trivially"; for finitely generated modules as in SGA | the printed statement is false, see below |
| 1.4 | proved, with the category statement (`isEquivalence_ftCharModule_of_field`) | |
| 2.0 | in Stacks | |
| 2.1 | proved; fully faithful for every universal homeomorphism, the equivalence if étale schemes lift along it; groups of finite type lift | |
| 2.2 | proved, all five cases | |
| 2.3 | proved over an affine base, with a nilpotent ideal (`FlatLifting`); by a direct proof, since IX 3.6 does not apply (there `H` is of multiplicative type, here it is only flat) | any base, locally nilpotent ideals, S |
| 2.4 | proved, (i) and (ii) | |
| 2.5 | proved (with "quasi-compact", as the footnote says) | |
| 3.2, 4.6 (i) | over a strictly henselian local ring, and over a complete noetherian local ring with separably closed residue field: every group of finite type is diagonalizable | henselian local rings ("isotrivial"), S–M; the equivalences 3.2 and 4.6 (ii), M |
| 4.5 | proved over any base | |
| 1.3 (= 5.16), 1.5, 1.6 | open | 1.5, S; 1.6 (tori that are not isotrivial), M |
| 3.5 | proved, with fewer conditions than SGA (`ExposeVIB/Fibres` for "open", `FibreLoci` for "over `U`") | |
| 3.1, 4.0, 4.2, 4.3.0 | parts are there: 3.1, existence for `H` of multiplicative type (`CompleteLocal`); 4.0, half (SGA 1 X); 4.2, an affine scheme (`FiniteHomScheme`); 4.3.0 (`HenselianFinite`) | S each; 3.1 for flat `H`, M |
| 3.2–3.9 (the rest), 4.1, 4.3, 4.4, 4.7–4.9 | open | L |
| 5–9 | open; 5.3–5.11 can now use 4.5 | L–XL |

## XI

| Item | State | Open part, size |
|---|---|---|
| 1.2 (i), 1.3 (i) a) b) e), 1.4 (i), 1.9, 1.10, 3.2 | recorded from mathlib and Stacks | |
| 1.11 | affine case | S |
| 1.1, 1.6 | proved: formally smooth functors and morphisms of functors; for a scheme of finite presentation this is the usual notion | |
| 1.8, 3.3 | the definitions (infinitesimally smooth; "commutes with adic limits") | 1.8 at a point, S |
| 1.2 (ii), 1.3 c) (ii), 1.4 (ii), 1.5, 1.7, 3.4 | open | S each |
| 2.1–2.5 | proved over any base | |
| 2.1 bis | proved for subgroups given by monomorphisms, of finite type | |
| 2.2 bis | proved for affine `G` (`SubgroupTorsion`) | `G` not affine, S |
| 2.3 bis | proved (`SubgroupConjugation`). 2.4 bis is contained in 5.2 bis for affine `G` | |
| 3.1 | proved, (i) ⇔ (ii) ⇔ (iii) | |
| 5.2, 5.3 (first part), 5.4 | proved for smooth separated `G` over any base, without 4.2; 5.4 (iii) on points | |
| 5.1, 5.3 (second part), 5.5 | proved | |
| 5.8 | a) and b) proved | |
| 5.1 bis – 5.4 bis | proved (`SubgroupNormalizer`); 5.4 bis (ii bis) and (iii) on points | |
| 5.5 bis | proved (`SubgroupOrbits`) | |
| 3.5 | second half: a sheaf that is covered by open charts is a scheme (`exists_representing_of_charts`) | first half, from 3.1, S |
| 3.7, 3.8 | used inside the proof of 4.2, not stated for general functors | M |
| 3.11 | for `Hom(D(M), G)` over an affine base: quasi-compact open sets are quasi-affine | general functors, M |
| 3.12 | b) proved, with "of finite type"; a): proved that "affine" is false as printed (`FiniteSubgroupsCounterexample`); corrected form proved for one finite type over `Spec R` (`FiniteSubgroupScheme`): the scheme is a quotient of an affine scheme by a finite group | b) "of finite presentation", S; a): "affine" for one type, any base, S |
| 4.2 | proved, as in SGA (any base, all `H`) | |
| 4.5 | replaced by a statement on centralizers (`NearCentralizers`) | as printed, M |
| 4.1 | proved, as in SGA: any base, `G` smooth and affine (`exists_subgroupScheme`) | |
| 3.10 | proved over any base (`SmoothMono`) | |
| 5.9 | proved (`WeylGroup`): the centralizer is open and closed in the normalizer `N`; the quotient is a scheme, étale, separated and quasi-compact | the quotient as an open subgroup of `Aut(H)`, S–M |
| 5.10 | proved (`WeylCount`); "rank of the fibre" as the number of geometric points | |
| 3.3, 4.4 | the functor of a scheme commutes with adic limits; 4.4 for smooth affine `G`, deduced from 4.1 (`AdicLimits`) | 4.4 for `G` affine, not smooth, S–M (plan in the log of sga3-14) |
| 1.2 (i), 1.3 (i) d), 1.4 (i) at a point, 1.6 (unramified, étale), 2.4 bis (as functors), 5.11 | open or only a special case | S each; 5.6 and 5.7, M |
| 3.6, 3.9, 4.3, 4.6 | open | M; 3.13 (Hilbert schemes), XL |
| 6.1, 6.2, 6.4, 6.10, 6.11 | open | M each |
| 6.3, 6.5–6.9, 6.12 | open; Stacks 07AI (`weilRestriction_representableBy_closedImmersion_of_affineTests`) helps for 6.8 | 6.8, 6.9, M; 6.12 (Murre's theorem), XL; the rest, L |

## XII

Borel's theorem (two maximal tori over an algebraically closed field are conjugate) is proved: `maximalToriConjugateStatement` (`BorelConjugacy`, from
`Foundations/LinearGroup`). "With Borel" means that the Lean theorem has it as a hypothesis. `WithoutBorelHypothesis` states all of them without it, except 1.9 and 2.1 b).
`G` is smooth and affine over `S`, as in SGA's Nos. 1–4.

| Item | State | Open part, size |
|---|---|---|
| 1.0, 1.5 | the reductive rank (largest rank of a subtorus) and the nilpotent rank (smallest dimension of a centralizer of a subtorus); with Borel: they are SGA's | unipotent, semisimple and infinitesimal rank, S each |
| 1.0, last part (quoted from BIBLE) | proved over an algebraically closed field, for a smooth connected affine group: a central maximal torus makes the group nilpotent (`NilpotentGroups`); centralizers of tori are connected; Cartan subgroups are connected and nilpotent (`ConnectedCentralizers`). On the points: a connected nilpotent group is a product of a torus and a unipotent group; a connected group of reductive rank zero is unipotent (`ReductiveRankZero`; as group schemes: `ExposeXIX/SolvableRadical`) | the product as group schemes, S–M (done for commutative groups, XVII 7.2.1) |
| 1.2, 1.3, 1.4 | proved without Borel | 1.2 and 1.4 for other groups; condition a') (after X 8.8) |
| 1.7 a) | proved without Borel | |
| 1.7 b) | (i) ⇒ (ii) ⇒ (ii bis) without Borel; (ii bis) ⇒ (i) with Borel | |
| 1.7 c), d) | proved with Borel | |
| 1.8 | proved, for tori and at points of any base | |
| 1.9, 1.10 | proved with Borel | |
| 1.12 | proved | |
| 1.13, 1.14 | proved for affine `G` | |
| 1.15 | proved without Borel | |
| 1.16 | proved, without "connected fibres" (`CentralTori`); BIBLE's theorem is proved too: a torus of a nilpotent group of matrices is central | |
| BIBLE 5, 6 (quoted, not numbered) | Lie–Kolchin and Borel's fixed point theorem for smooth connected affine groups with solvable group of points (`SolvableGroups`). The fixed point theorem is for closed sets of the projective space of a representation | all complete varieties, M |
| 1.17 | proved with Borel, for smooth affine groups | |
| 2.3 | proved with Borel, for maximal `T` (false without "maximal", see below) | |
| 2.1 | with Borel, for the orders of the groups: a) proved; b): for a maximal torus, the order is constant near a point iff the étale scheme `W` is finite near it (`WeylOrder`) | the classes of groups (from 2.2), M |
| 2.2 | for the number of elements: XI 5.10 over any scheme (`exists_card_weylPoints`) | for groups, M |
| 3.1, 3.2 | proved with Borel over every scheme `T` over `S`, for closed Cartan subgroups (as in SGA's proof); the bijection as two theorems | |
| 3.3 | proved with Borel, for closed Cartan subgroups (`BaseChange`) | |
| 3.4 | proved without Borel, on points | |
| 4.1, 4.2, 4.3 | proved for affine `G`; 4.3 with the geometric fibres (`ReductiveCentre`) | `G` with affine fibres only, S |
| 4.4 | proved, as in SGA: every affine group of finite type over a field (`ReductiveCentreAnyField`). For smooth connected groups over an algebraically closed field the centre is also described as `D(M / N)`, with `N` generated by the weights of a maximal torus on the functions of `G` (`ReductiveCentreField`) | |
| 4.5, 4.6 | proved (`MaximalTorusContainsCentre`, `ConnectedFibres`) | |
| 4.7 | c), first part: if the reductive rank is locally constant, there is a reductive centre (`ReductiveCentreExistence`) | the quotient `G / Z` in b) and c), after VIII 5.8; a), M; d), S–M |
| 4.8 | proved over an affine base and over a field, with the weights on `I / I²`, the dual of the Lie algebra (`RootsReductiveCentre`). In place of "constant ranks": the weights generate the same group on all geometric fibres | any base, S |
| 4.10 | proved, as in SGA (`IntersectionMaximalTori`) | |
| 3.5 | proved for smooth affine groups, without "connected"; also the converse for connected fibres (`NilpotentCartanSubgroups`) | |
| 4.9 | open | S–M: the bracket with the Lie algebra of a torus; `isReductiveCentre_of_rootWeights_of_field` and XIX `isUnipotent_of_reductiveRank_eq_zero` help |
| 6.6 a), b), 6.7 | proved for affine `G` (`exists_conj_of_maximal`, `connectedSpace_centralizer`, `isNilpotent_fieldPoints_of_isCentralSubgroup`, `isCentralSubgroup_of_isNilpotent_field`); "only one maximal torus" in 6.7, on points (`NilpotentCartanSubgroups`) | `G` not affine: Chevalley's theorem, XL |
| 1.1, 1.6, 1.11, 4.4.2, 4.11, 9.2 | open | S–M each |
| 5.1–5.7, 6.1–6.4, 6.6 c)–e) | open: centralizers are affine, quotients, Cartan's criterion | M–L each |
| 6.5, 7.1–7.13, 8.1–8.9, 9.4–9.11 | open: groups that are not affine; subgroups generated by tori (8.2; the printed text is false, see below) | L–XL |

## XIII

| Item | State | Open part, size |
|---|---|---|
| 4.1 | proved over any ring | |
| 4.2, 4.3 | proved over a field with at least `dim L` elements | small finite fields, S (extend the field) |
| 4.4, 4.5, 4.6 | proved over an infinite field, as in SGA (`CartanSubalgebras`) | "invariant under extension of the field" (text after 4.5), S |
| 4.7 | proved over an infinite field (`CartanAutomorphisms`). In SGA's proof `u` must be replaced by its inverse | |
| 4.8 | open | M |
| 1.1, 2.0–2.10 | open: smoothness of `G ×^N W → V`, density theorem, regular elements | 1.1, M–L; the rest XL |
| 3.1–3.7, 5.1–5.8, 6.1–6.6 | open: the same over any base; Lie algebras; subgroups of type (C) | L–XL |

## XIV

| Item | State | Open part, size |
|---|---|---|
| 2.13 | (i) ⇔ (ii) ⇔ (iii) for finite modules; (iv) ⇒ (i) for free modules, condition on all of `Spec A` | the local form, S; (i) ⇒ (iv) for reduced rings, S |
| 1.1 | proved over separably closed fields, for affine `G` (`MaximalToriOverFields`) | all fields, L–XL: finite fields need Lang's theorem, infinite fields need XIII 5 |
| 2.1 | proved if the Lie algebra is a finitely generated projective module (`NilpotentLieAlgebras`) | finitely presented modules, M (reduce to a noetherian ring) |
| 2.2, 2.3 | proved for Lie algebras that are free modules over a ring (`StrictlyNilpotent`) | locally free over a scheme, S |
| 1.3, 1.5, 2.4, 2.5 | open | 1.3 after XII 4.9; S each |
| 2.6–2.8, 2.14, appendix (lemmas 3–5) | open: regular sections, Coxeter elements | M each |
| 1.2, 1.4, 2.9–2.11, 2.15–2.17, 3.1–3.21 | open: conjugacy over a base, type (C) | L each; 1.4, M after 1.1 |
| 4.1–4.12, 5.1–5.6, 6.1–6.11 | open; Borel subgroups of matrix groups exist (`Subgroup.exists_borelSubgroup`) | L–XL |

## XVII (unipotent groups)

| Item | State | Open part, size |
|---|---|---|
| 1.5 | over a field: the polynomials which define closed subgroups of `G_a` are the additive ones; `T` in characteristic 0; only `T ^ (p ^ n)` in characteristic `p` | (iii) as group schemes, after VI_A quotients, M |
| 1.1, 1.3, 2.2 (i), (ii) | unipotent series over any base, by homomorphisms to `G_a`; stable under base change and closed subgroups | 1.1 in terms of quotients, after VI_A 3.2, S |
| 2.4 (i), XII 4.4.1 | proved: a homomorphism from a group of multiplicative type to a group with a unipotent series is trivial, over any base; over a field for unipotent groups | |
| 2.5 | proved | |
| 2.4 (ii) | proved for affine unipotent groups of finite type (`UnipotentToMultiplicative`) | |
| 3.1 iii) | only for the comodule of functions (`HopfFlat`, `HopfUnipotent.exists_finite_sub`) | any comodule, S |
| 3.2, 3.4 | proved for unipotent affine groups over any field, finite dimensional representations (`UnipotentGroups`) | any dimension, S |
| 3.5 | (i) ⇔ (v) ⇔ (vi) proved for affine groups of finite type over any field. They are also equivalent to: there is a series over `k` whose quotients are subgroups of `𝔾_a` (`UnipotentCriterion`, `UnipotentGroups`) | (ii) with SGA's list of quotients, M; (iii), M; (iv), L |
| 1.2, 2.2 | proved for affine groups of finite type, (i)–(iv); 1.2 for any extension of fields (`UnipotentGroups`) | |
| 7.1.1 | a) proved over a field (`CommutativeGroupsProduct`) | b), M; any base, M |
| 7.2.1 | a) proved, as in SGA (`CommutativeGroups`); b) over an algebraically closed field (`CommutativeGroupsProduct`) | b) for perfect fields, S–M (descent) |
| 3.7 | proved for affine groups of finite type: `G(T)` is nilpotent for every `T`, with one bound for all `T` (`NilpotentPoints`) | the Lie algebra, S–M |
| 4.1.1, 4.6.1 | over an algebraically closed field: 4.1.1 (i) ⇔ (v) and 4.6.1 (i) for `𝔾ₘ` (`UnipotentRankZero`) | 4.1.1 over any field, and 4.6.1 (i) with `μ_n`, S–M; the other conditions, M |
| 2.3 bis, 2.6, 3.1 i) and ii), 3.9 bis, 3.10–3.12, 4.2.2, 4.3.2, 4.4.1, 5.8.2, 7.2.2, B.2.1 | open; mostly elementary | S–M each |
| 1.4, 1.6, 1.7, 2.1 (unipotent groups are affine), 2.3, 3.3, 3.6, 3.8, 3.9, 3.9 ter, the rest of §§4–6, 7.3, appendices A, B, C | open | M–XL |

## XIX (reductive groups)

`k` is algebraically closed. "Normal subgroup" means a smooth connected normal closed subgroup.

| Item | State | Open part, size |
|---|---|---|
| 1.2 | the unipotent radical (`ReductiveGroups`) and the radical (`Radical`) exist | the radical by Borel subgroups, L |
| 1.5 | reductive rank zero ⇒ unipotent (`SolvableRadical`). The image of a maximal torus is a maximal torus (`ImageOfTori`). The formula for the ranks: for a surjective `G ⟶ G'` with `G'` connected and a smooth kernel (`ReductiveRankFormula`) | `G'` not connected, S; a kernel that is not smooth, S |
| 1.6.1 | the definition of reductive groups; the unipotent radical is trivial; the radical is a torus (`isReductiveGroup_iff_radical`). Tori are reductive; commutative or solvable reductive groups are tori; solvable normal subgroups of reductive groups are tori and central | |
| 1.3.2 | proved on rational points: `Centr(T)(k) = T(k) · (Centr(T) ∩ rad^u(G))(k)` for a maximal torus `T` (`CartanSubgroups`). The proof does not use Borel subgroups, see the remarks | |
| 1.6.2 | proved as group schemes. (i): if `G` is reductive, the centralizer of a subtorus is reductive (`ReductiveCentralizers`; the centralizer is a closed subgroup with the points of the centralizer, and its smoothness is a hypothesis, which XI 5.3 gives). (ii), (iii), (iv): a maximal torus is its own centralizer; central subgroups are in all maximal tori and diagonalizable; the radical is the largest smooth connected central subgroup (`CartanSubgroups`, `SemisimpleCentre`) | |
| 1.7 | (1.7.1) proved for both radicals, as: a smooth connected group in `H` is in `rad(H)` iff it is in `rad(G)` (`NormalSubgroupRadical`). (1.7.2) proved, for `rad^u` (`QuotientsReductive`). So normal subgroups and quotients of reductive groups are reductive; normal subgroups of semisimple groups are semisimple | the N.B. `f(rad(G)) = rad(G')`, M (needs: a semisimple group has no characters) |
| 1.8 | semisimple ⇔ trivial radical ⇔ reductive with finite centre; `G / rad^u(G)` is reductive, `G / rad(G)` is semisimple; for a central torus `Q`: `G / Q` is semisimple ⇔ `G` is reductive and `Q = rad(G)` (`ReductiveQuotient`, `Radical`, `SemisimpleCentre`). The semisimple rank: `rgred(G) = rgred(G / rad(G)) + rgred(rad(G))` for every smooth connected affine `G` (`SemisimpleRank`). The reductive rank of a torus is its dimension (Krull dimension), and SGA's `rgred(G) = rgss(G) + dim(rad(G))` for reductive `G` (`TorusDimension`; `k[ℤ ^ r]` has dimension `r`: `Foundations/CommAlg/LaurentKrullDimension`) | `rgss(G) = rgss(G / Q)` for central `Q`, M (not S): it needs the image of `rad(G)` in `G / Q` to be `rad(G / Q)` (the N.B. of 1.7), and, for a `Q` that is not smooth, the rank formula 1.5 for a finite kernel (example: `SL₂ → PGL₂`, kernel `μ₂`). 1.11 no longer needs it (`SemisimpleRankOne`) |
| 2.7 | the definitions of reductive and semisimple groups over any base, as in SGA (`isReductive_iff`, `isSemisimple_iff`); base change; both can be checked after one faithfully flat quasi-compact base change (`SemisimpleBase`) | |
| 1.3 (connected centralizers) | in XII (`ConnectedCentralizers`). 1.3.1 proved as SGA states it, as an equality with the intersection itself: `rad^u(G) ∩ Centr(Q)` is a closed subgroup of `Centr(Q)`, and it is `rad^u(Centr(Q))` (`CentralizerUnipotentRadical`, `exists_unipotentRadical_centralizer`; uses 1.4). The two inclusions were there already (`ReductiveCentralizers`) | 1.3.3 (density), M |
| 1.4 | proved as SGA states it, over any base (`InvariantsBaseChange`, `exists_invariants_of_isTorus`). (i): for `Q` of multiplicative type and smooth (a torus is both, `IsTorus.smooth`) and `H` smooth and separated, `H^Q` is a closed subgroup scheme, smooth (`TorusInvariants`, `exists_invariants`). (ii): if `H` is also affine with connected fibres, `H^Q` is affine with connected fibres, and its geometric fibres are connected too (`connectedSpace_fibre_invariants`, `hasConnectedGeometricFibres_invariants`). Over an algebraically closed field: `connectedSpace_invariants_of_isTorus`, with no extra condition on the torus (a torus is smooth and connected, `TorusFibres`). As in SGA, through the semidirect product `H ⋊ Q` (`Foundations/GroupScheme/SemidirectProduct`) and the field case on the geometric fibres. The invariants commute with base change (`actionBaseChange`, `rangeFunctor_baseChange`) | |
| 1.9 | proved for "reductive" (`FieldExtension`, `GeometricFibres`) and "semisimple" (`SemisimpleFieldExtension`); the reductive rank was there already (XII `reductiveRank_baseChange`) | the semisimple rank, S |
| 1.10 | 1.10.3, the inclusion `Centr(G) ∩ T ⊆ ⋂_{α ∈ R} Ker(α)`, proved on rational points, over any field, for any `G` and `j : D(M) ⟶ G` (`toAlgHom_eq_one_of_commute`, `ExposeXIX/CentreRoots`): if `j(t)` is central, then `α(t) = 1` for every root `α`. The other inclusion is XII 4.8 (`isReductiveCentre_of_rootWeights_of_field`) only after one shows that the weights of `T` on `I / I²` (`rootWeights`) are the roots and their inverses; that is not in the repo (see the open part). 1.10.1 and 1.10.2 proved for an affine group `G = Spec A` of finite type over any ring `R` (noetherian for the finiteness of the roots), and `T = D(Γ)` mapping to `G` by a map of bialgebras `φ : A → R[Γ]` (`ExposeXIX/RootSpaces`). The adjoint action of II 4.1 on derivations at the unit is `D ↦ g * D * g⁻¹` (convolution; `LieAffineScheme.lieEquiv_Ad`, `Foundations/GroupScheme/LieAdjointConvolution`). `Lie(G)` is a comodule over `R[Γ]` whose weight spaces are SGA's `𝔤^α` (`HopfAdjoint.adjointComodule`, `mem_weightSpace_iff`; `LieAdjointTorus`, `LieAdjointComodule`). 1.10.1: `isInternal_weightSpace_and_finite_roots`. 1.10.2, `𝔤^0 = Lie(Centr_G(T))`: `mem_lie_centralizer_iff_mem_weightSpace_one`, through II 5.2.3 (ii) (SGA cites (i), a slip: checked against translation/SGA3/ExposeII, where (i) is about normalizers and (ii) about centralizers). For XIX's groups (`ExposeXIX/RootDecomposition`): `𝔤^α` is defined from `G : Grp (Over (Spec R))` and a homomorphism `j : D(M) ⟶ G` only (`weightSubgroup`, an additive subgroup of `Lie(G)(Spec R)`); 1.10.1 for affine `G` of finite type over a noetherian ring (`isInternal_weightSubgroup_and_finite`); 1.10.2 for any `G` and any subgroup with the points of `j(D(M))` (`mem_weightSubgroup_one_iff`); both together for a torus `K : SubgroupSections` of an affine group of finite type over an algebraically closed field (`exists_rootDecomposition`); `𝔤^α` is the Hopf weight space under `Lie(G) ≃ Der(C, k)` (`mem_weightSubgroup_iff`). Dimensions (`ExposeXIX/RootSpaceDimension`): for a smooth connected affine group over any field and any `j : D(M) ⟶ G`, `dim G = dim 𝔤^0 + Σ_{α ∈ R} dim 𝔤^α` (`topologicalKrullDim_eq_finrank_add_sum`), from `dim G = dim_k Lie(G)` (`topologicalKrullDim_eq_finrank`; algebra: `Foundations/GroupScheme/LieDimension`, `HopfTangent.finrank_pointDerivations_eq_ringKrullDim`, a smooth Hopf domain `C` has `dim Der(C, k) = dim C`). For reductive `G` over an algebraically closed field and a maximal torus: `dim 𝔤^0 = rgred G` (`exists_finrank_weightSpace_one`, via 1.10.2 and 1.6.2 (ii)), so `dim G - rgred G = Σ_{α ∈ R} dim 𝔤^α` (`topologicalKrullDim_eq_reductiveRank_add_sum`; `ExposeXIX/RootSpaceZero`). In all of these, `dim 𝔤^α` is measured as the dimension of the matching Hopf weight space | roots come in pairs `±α` and `dim 𝔤^α = 1`, so `Card(R) = dim G - rgred G` (1.10.4): L–XL, see the plan in `notes/log/2026-12-04-sga3-30-*` (BIBLE 12–13 is not in the repo; mathlib's root systems of Lie algebras need characteristic 0); 1.10.3, the inclusion `⋂_{α ∈ R} Ker(α) ⊆ Centr(G)`, M: show that `rootWeights ψ` (XII, defined with `conjPart` on `I / I²`) and `groupRoots j` generate the same subgroup of `M`. This needs `adjoint φ D = Σ_m D ∘ conjPart m` (the two conjugation coactions agree; one is built from points, the other by convolution) and duality `Der(C, k) = (I / I²)^∨` (`pointDerivationsEquivCotangent`) |
| 1.11–1.13, 2.3–2.6, §§3–6 | 1.11 (i) ⇔ (ii) proved, with "`Q = rad(G)`" (`ExposeXIX/SemisimpleRankOne`). (ii) ⇒ (i): `isSemisimpleGroup_quotient_of_central_torus`: `G / Q` is semisimple of rank `1` and `Q` is the radical. (i) ⇒ (ii): `isCentralHom_radical_of_reductiveRank_eq_one`, directly with `Q = rad(G)`, without BIBLE (SGA goes through (v), (iv), (iii)). "`G ≠ T`" is "`G` is not diagonalizable" and "`Q ⊆ T` of codimension 1" is `dim Q + 1 = rgred(G)`. Neither direction needs `rgss(G) = rgss(G / Q)`. 1.12, the parts that need no BIBLE (`ExposeXIX/WeightRestriction`, `RootCentralizers`, `RootCentralizerRank`): `T_α` is `connectedKernel j α`, the image of `D(M / (ℚα ∩ M)) ⟶ D(M) ⟶ G` (`rationalLine α` is `ℚα ∩ M`; this is taken as the definition of "the maximal torus of `Ker α`"), and it is a torus. Over a noetherian ring, for any `j : D(M) ⟶ G` and `π : M → M'`: `Lie(Centr(image of D(π) ≫ j)) = ⨆_{π β = 1} 𝔤^β` (`mem_weightSubgroup_comp_one_iff`; SGA cites II 5.2.2, a slip for II 5.2.3 (ii), checked against translation/SGA3/ExposeII). For reductive `G` and any torus `T`: `Z_α` is a reductive closed subgroup scheme, and `Lie(Z_α) = 𝔤^0 ⊕ ⨁_{β ∈ R ∩ ℚα} 𝔤^β` (`IsReductiveGroup.connectedKernel_centralizer`). For `T` maximal and `α` a root: `rgss(Z_α) = 1` (`IsReductiveGroup.reductiveRank_semisimple_centralizer_eq_one`). With `𝔤^0 = 𝔱` (`exists_finrank_weightSpace_one`), this gives 1.12 (i) ⇒ (ii). The last step of 1.12 (ii) ⇒ (i), "`Lie(U) = 0`, so `U = {e}`": a smooth connected affine group over a field with zero Lie algebra is trivial (`id_eq_one_of_forall_groupLie_eq_zero`, `ExposeXIX/TrivialLieAlgebra`). 1.13 (ii) ⇒ (i) for a group already known to be reductive with `T` maximal (`IsReductiveGroup.isSemisimpleGroup_of_finite_kernel_roots`, `ExposeXIX/CentreRoots`): if `⋂_{α ∈ R} Ker(α)` has finitely many rational points, `G` is semisimple. Open: 1.12 (ii) ⇒ (i) (M–L, no BIBLE; still missing: (a) `Lie(U)` is the sum of the `Lie(U) ∩ 𝔤^β`, from the normality of the Hopf ideal of `U` under the conjugation coaction; (b) `Lie(U) ∩ Lie(Z_α) = 0`, from 1.3.1 `exists_unipotentRadical_centralizer` and `Z_α` reductive; (c) `Lie(U) ∩ 𝔤^0 = 0`, from `𝔤^0 = 𝔱` and `T ∩ U = {e}`), 1.12 (ii) ⇔ (iii), `Lie(Z_α) = 𝔱 ⊕ 𝔤^α ⊕ 𝔤^{-α}`, the full 1.13 ((ii) ⇒ (i) needs 1.12 (ii) ⇒ (i); (i) ⇒ (ii) needs the inclusion `⋂ Ker(α) ⊆ Centr(G)` of 1.10.3, see the 1.10 row), and the rest of 1.11 (the roots `±α`, (iii)–(v)); the last three need 1.10.4 or BIBLE 6.1, 10.4, 11.3, 12.1; the rest is open; it needs groups of semisimple rank one (BIBLE 10–13). The lemma in 3.1 is proved over an affine base `Spec R`, for `T = D(Γ)` and a constant character, with affine test schemes: `W(F)^α = W(F^α)` as subfunctors of `W(F)` (`WeightSubfunctor`, `isWeightVector_iff`), for any comodule (no finiteness needed); `F^α` is a direct summand of `F` (`Comodule.isProj_component`, `projective_weight`) | 3.1 lemma over any base, for any torus (fpqc descent), S–M; the rest L–XL |
| 2.8 | proved as SGA states it, except the last sentence. For a torus (`TorusCentralizerBase`, `IsReductive.exists_centralizer`): the centralizer of a subtorus of a reductive `S`-group is a closed subgroup scheme, and it is reductive. Its geometric fibres are the centralizers of the fibres of the torus (`exists_torus_rangeSections_baseChange`). For a maximal torus `T`: `Centr(T) = T` (`MaximalTorusCentralizer`, `IsReductive.centralizerSections_eq_self`). The tool: a closed immersion `X ⟶ Y` of `S`-schemes, with `X` flat and of finite presentation and `Y` of finite type, is an isomorphism if it is one on every fibre, over any base (`ClosedImmersionFibres`, a form of EGA IV 17.9.5, from Stacks' critère de platitude par fibres) | the last sentence (a torus lies in a maximal torus, étale locally) needs 2.5 |
| 2.1, 2.2 | open | S–M |

## XXI (root data)

| Item | State | Open part, size |
|---|---|---|
| 1.1.1–1.1.6, 1.1.8, 1.1.9, 1.2.2, 1.2.6 | proved | |
| 1.1.7 ("trivial ⇔ no roots"), 1.1.10–1.1.12 | proved (`WeylDuality`) | |
| `ℤ → ℚ` base change | proved (`RootPairing.extendScalars`, any field containing the base ring) | |
| 1.2.1, 1.2.4, 1.2.7–1.2.11 | proved | |
| 1.2.3, 1.2.5 | proved for root pairings over an ordered field (`WeylDuality`) | the link to a root datum over `ℤ`, S |
| 2.1.1, 2.2.1–2.2.6, 2.3.1, 2.3.3–2.3.5, 2.3.7 | proved; 2.3.2 for reduced data | |
| 2.1.2, 2.1.4–2.1.6 (data that are not reduced) | proved (`IndivisibleRoots`); 2.1.2 for the roots only | 2.1.2: the coroots, S |
| 3.1.2–3.1.4 | proved | 3.1.5 with mathlib's definition of a base, S |
| 3.2.1–3.2.9, 3.2.11, 3.2.14, 3.2.16 | proved for reduced data | 3.2.12 for coroots, S; data that are not reduced, S–M |
| 3.3.1, 3.3.2, 3.3.5–3.3.11 | proved for reduced data | |
| 3.4.1–3.4.10 | proved for reduced data; 3.4.1 (iii) as equality of the reflections | |
| 3.5.1–3.5.6 | proved for reduced data (3.5.2 (ii) for positive roots) | |
| 3.6.8–3.6.14 | proved for reduced data | closures, walls and faces of chambers (3.6.3–3.6.7, the end of 3.6.9 (ii)), S |
| 4.0 | the types and the lists of roots and coroots | half-sums, S |
| 4.1, 4.2 | open, not needed | S |
| 4.3 | without the strict part (the stabilizer statement replaces it), for any set of simple roots | S |
| 4.4 | proved | |
| 5.1 | proved for reduced data, without 5.2 | |
| 5.3–5.6 | proved for reduced data | |
| 6.1.1, 6.1.2, 6.1.4 | proved | |
| 6.1.3 | proved without the chambers | S |
| 6.2.1, 6.2.4–6.2.8 | proved; 6.2.7 for adjoint data, one direction for simply connected data; 6.2.8 for reduced adjoint data | 6.2.3, S–M |
| 6.3 | proved (`Radical`, `RadicalPairing`). 6.3.5: the pairing is also shown to be nondegenerate | |
| 6.4 | proved for two factors (`Products`), without the Weyl group of a product; parts for `n` factors (`IrreducibleProducts`) | Weyl group; rest of 6.4.2–6.4.4 for `n` factors, S |
| 6.5.1–6.5.3, 6.5.5 (ii), (iii) | proved ((iii): `sc(R)` is simply connected) | 6.5.5 (i), (iv), 6.5.6–6.5.11, after 6.3, S–M |
| 6.6.2–6.6.5 | proved, for the group of weights defined as the dual of `Γ₀(R^*)` | 6.6.6–6.6.12, S |
| 6.7.1, 6.7.2 | proved | 6.7.3–6.7.8, S |
| 6.8.1–6.8.7 | proved | |
| 7.1.1–7.1.7 | proved (7.1.6, 7.1.7: `IrreducibleProducts`) | |
| 7.2.2, 7.2.3, 7.2.5, 7.2.7 | proved for reduced irreducible data, with `ℓ` instead of `long` | 7.2.4, 7.2.8, 7.2.9, S |
| 7.3.1–7.3.4 | proved for reduced data | the simply connected case is stated for the dual data |
| 7.4.1–7.4.5 | proved for reduced data, with the quotients of the lengths of linked roots | |
| 7.3.5, 7.4.6 | proved, as a statement on Cartan matrices: the list, and the existence of a root datum for every Cartan matrix (`DynkinClassification`) | the groups `E_Δ`, S |
| 7.5.1 | proved | 7.5.2, 7.5.3, S |
| parts of rows above that are called proved, but are not in Lean | 2.1.1 (`α^* = k⁻¹ β^*`), 3.1.2 (partial sums), 3.2.4, 3.2.7 (ordered vector spaces), 3.2.16 (the order), 3.3.9, 3.4.4 (any normal subgroup), 3.4.6 (`ℚ`-span), the strict part of 4.4, 6.3.2–6.3.6 (as root data), 6.6.2–6.6.5 (`Λ(R) ⊂ V(R)`) | S each |
| 3.1.1 | proved, with natural numbers instead of `ℚ₊` (clear the denominators) (`RootRelations`). An integral form was there already (`exists_sub_mem`) | |
| 1.1.13, 2.1.7, 3.1.6–3.1.11, 3.2.10, 3.3.3, 3.3.4, 3.6.1, 3.6.2, 6.5.4, 7.2.1, 7.2.6, 7.4.1 | open or only in mathlib's form. 3.2.10 needs `α ≠ β`, see below | S each |

## Exposés without a Lean file

The last column names what is elementary and needs nothing that is missing.

| Sections | Subject and size | Elementary parts |
|---|---|---|
| VII_B 0–2 | topological algebra, formal varieties, formal groups, L–XL | 2.5.3 C: unipotent Hopf algebras, S–M |
| VII_B 3–5 | characteristic 0 and `p`; homogeneous spaces, L each | 3.1 (PBW is proved); 5.0.1 (Hopf ideals), 5.1.5 |
| XV 1–4 | lifting finite groups and tori, M–L | 1.3, 1.4; 2.8; 3.8, 3.9, 4.7 (algebra) |
| XV 5–8 | functors of smooth subgroups and Cartan subgroups: Hilbert schemes, XL | |
| XVI 1–3 | immersions, quotients, centre: needs XV and Artin's theorem, L–XL | 1.11 over a field |
| XVI 4–6 | unipotent rank zero, rigidity, M–L | |
| XVIII 1–3 | rational maps, M; Weil's theorem, XL | 2.1, S |
| XX 1–4, 6 | groups of semisimple rank one, M–L each, after XIX | 1.14; 2.3 (a functional equation), S–M |
| XX 5 | `SL₂`, `GL₂`, `PGL₂`, M | 5.1–5.7: computations |
| XXII 1–4 | roots, Weyl group, big cell, M–L each | |
| XXII 5, 6 | Borel subgroups, derived group, L–XL | |
| XXIII | uniqueness theorem, M–L each | 1.5 (pinned root data), S |
| XXIV | automorphisms, forms, L | 3.1–3.2 (finite étale part), S–M; 7.1.3 |
| XXV | existence theorem, L each | 4 (quasi-finite homomorphisms) does not need reductive groups, M–L |
| XXVI | parabolic subgroups, L–XL | 2.2, 2.5, 2.6 (groups with a filtration by vector groups), S–M; 6.6 |

## Remarks on the sources

- XI 3.12 a): "affine over `S`" is false as printed. Take `S = Spec k` and `G = G_m`. The finite subgroups of multiplicative type are the `μ_n`, so the
  functor is the sum of infinitely many copies of `S`. This is not quasi-compact. True: it is a sum of affine schemes, one for each finite `M`, as the proof shows.
  No condition set earlier in the section excludes this. Now a Lean theorem, over every nonempty base: `not_isAffineHom_of_represents_finiteSubgroups`.
- XII 2.3: the torus `T` must be maximal. The proof uses this, the statement does not say it. Counterexample without "maximal": `G = G_m ^ 3 ⋊ ℤ/2`, where
  the generator maps `(x, y, z)` to `(x⁻¹, z, y)`; `R` is the first factor, `T` the product of the first two. Then `W(R) = ℤ/2` and `W(T) = 1`. (Not formalized.)
- The next points were found by the readers of 2026-12-04. All of them were compared with the printed text (sga3-21 did the last ones). What is in Lean is said in each point.
  - XII 8.2: "the smallest algebraic subgroup of the same reductive rank" is false. In `GL₂` each maximal torus has the same rank. True: the smallest *normal* subgroup.
    In Lean: two maximal tori of `GL₂` meet only in scalar matrices (`eq_scalar_of_isDiag`, in `ExposeXII/NoncentralTorus`).
  - XII 8.8 b), last assertion: false if `u` is not central (a torus in `SL₂`). 8.7 has the condition. In Lean, for `t ↦ diag(t, 1)` in `GL₂`
    over any field: `exists_not_commute` (`ExposeXII/NoncentralTorus`).
  - III 3.10: false if `X₀` is not affine. For an elliptic curve `H²(X₀, Lie) = 0`, but there are deformations that are not constant. The proof uses 3.5, where the scheme `X` is given.
    In Lean: the corrected form for affine groups (`isZero_iff_forall_equiv`), not the counterexample.
  - VII_A 8.4: `x ↦ xⁿ` is not étale for general `G`, only at the origin (`G = O₂`, `n = 2`; see `sga3-plan.md`).
  - X 5.16 and 5.11 b), c): "isotrivial" asks for one type `M`. So "`S` connected" or "of constant type" is needed (two points, `G_m` on one and `1` on the other).
    In Lean, for 5.16, over two copies of the spectrum of any field: `exists_not_isIsotrivial`. In 5.11 the first step of the printed proof is wrong: it cuts `S` into pieces.
  - II 4.3.3: `d : F → Lie(F)` is said to be the identity. It sends `f` to `ε · f = ε ^ p f = 0`, so it is zero. `F` is still not good. In Lean: `t_smul_frobeniusModule` and
    `not_isGoodModule_frobeniusModule`. The remark that `d` need not respect multiples is also wrong (`smul_restrict_scale`).
  - VI_B 7.3 (iii), normalizer part: false for groups that are not finite. Take the constant group `⟨a, t | t a t⁻¹ = a²⟩`, `f` the point `a` and `φ` the point `t`. Then `t a t⁻¹` is in
    `⟨a⟩`, but `t ⟨a⟩ t⁻¹ = ⟨a²⟩` is smaller. In Lean, over any field, with permutations of `ℚ`: `exists_not_normalizes`.
  - I 6.8.4: "flat `S`-schemes" must be "flat `X`-schemes", or `X` flat. If `S` is the dual numbers over a field and `X` is its closed point, then only the empty
    scheme over `X` is flat over `S`. So `W_P(F)` says nothing about `F`. (Not formalized.)
- IV 3.3.3: SGA describes "universal effective" in two ways and says that they mean the same. They do not. The first one forgets to say that `Y'` is
  the quotient of `X'` by `R'`. In the category of topological spaces every quotient map satisfies the first description, but quotient maps do not stay
  quotient maps after base change. In Lean: `exists_isEffective_not_isUniversalEffective`. The corrected form is `isUniversalEffective_iff_forall`.
- IV 3.5.2, (ii) ⇒ (i): one must ask that `R` is representable (3.1 allows other relations). Otherwise call two points of `X` over `T` equivalent if they
  are equal, or if `T ⟶ S` factors through `S'`. Then `R'` can be effective, but `R` is not effective in general. (The counterexample is not formalized.)
- XII 1.0, Borel's theorem: the proof needs no quotient `G / B`, no Borel subgroups, no Lie–Kolchin and no connectedness. Tori fix a line in a closed orbit, so
  all tori are conjugate into one triangular group. There the points of order `ℓ ^ j` of two tori lie in one finite commutative group, after conjugation.
- XII 1.16: "connected fibres" is not needed. A torus of a nilpotent group of matrices is central, even if the group is not closed.
- XII 1.7 a): Borel's theorem is not needed if the reductive rank is defined as the largest rank of a subtorus, and the nilpotent rank as the smallest
  dimension of the centralizer of a subtorus. Both sets of points are images of open sets under the smooth map of XI 4.1.
- XI 4.1 needs neither 3.12 a) nor 3.7, and no noetherian argument on `U × U`. Pass to pairs (subgroup `K`, homomorphism from `D(M / M ^ n)` into `K`). Pairs
  are covered by open sets of `Hom(D(M / M ^ n), G)`, and one divides by the finite group of automorphisms of `M / M ^ n`.
- XI 3.10 needs no reduction to a field: a surjection between free modules of the same finite rank is bijective.

- VII_A 7.2, end of the proof (the case `W(F)`, added by the editors): `J² ∩ L = [L, L]`, the sequence (†) and the first equality of (2) are false. The
  elements `x^(p) = x^p` are also in `J²`. Example: `L = R x` with `x^(p) = x`. Then `J² = J`, but `L / [L, L] = R`. One must divide by `[L, L]` and by
  the elements `x^(p)`, on both sides. The statement of 7.2 is not affected. (Not formalized.)
- VII_A 7.2, lemma (`G_p(L)` has height `≤ 1`): no symmetric tensors are needed. Elements of `L` act on functions by derivations, so `f ^ p` is constant.
- III 3.1 (i): the counterexample below is now a Lean theorem, `FlatCounterexample.not_unique_factorization`.
- XXI 7.3.5 says that the existence of a root datum for a given Cartan matrix is not easy without the classification. There is a short direct proof. Let
  `Q = ∑ d_i a_ij x_i x_j`, and let `β = w(e_j)` be a root. All `d_a β_a` are divisible by `d_j`. So `β⁺` and `β⁻` are not shorter than `e_j` if they are not zero.
  If both are nonzero, then `Q(β) ≥ Q(β⁺) + Q(β⁻) ≥ 2 Q(e_j)`. But `Q(β) = Q(e_j)`. So the coordinates of a root have one sign.
- VI_A 6.6 for affine groups needs no finiteness: a commutative Hopf algebra over a field is flat over its Hopf subalgebras. The relations between the elements of a
  finite dimensional representation generate a direct summand. So near every point of the image the module is free (`Foundations/CommAlg/HopfFlat`).
- VI_B 11.17 (`G / N` is affine) needs no schemes `G / H`, no reduction to reduced groups, no finiteness. Let `V` be a finite dimensional space of functions, stable under
  left and right translations, and `W` the functions in `V` that are zero on `N`. Elements of `N` act on `W` by right translations with the determinant `χ`, by left
  translations with `χ'`. Since `N` is normal, `G` acts on `W` by conjugation, with the determinant `δ`. So `χ χ' = δ` on `N`. Take a function with `c (g n) = c g χ n`, multiply
  it by one with `c' (g n) = c' g χ' n` and divide by `δ`: this is an invariant function. Such functions generate the ideal of `N` (`Foundations/CommAlg/HopfNormal`).
- XVII 7.2.1 and XII 4.4 need nothing from XVII 4–6. Let `F` be the union of the spaces `F_n`, where `F_{n+1}` consists of the functions `c` with `Δ(c) - c ⊗ 1` in `F_n ⊗ C`.
  These are the functions on `G / M`. Over an algebraically closed field the functions on `G` are the direct sum of the `χ F`, for all characters `χ`.
- XIX 1.3.2 and 1.6.2 (ii) need no Borel subgroups. Let `U` be the unipotent part of the centralizer of a maximal torus `T`. Take a closed orbit `Z` of `G` in a projective space. The
  fixed points of `T` in `Z` are conjugate under the normalizer of `T`, and `U` fixes one of them, so `U` fixes all. The coordinates of the highest weight, and their conjugates, are
  forms on `Z` that are invariant under `U`, without a common zero. So `U` has finite orbits on `Z`, and fixes `Z`. Repeat this in the quotient by the space generated by `Z`:
  `U` is in a normal unipotent subgroup (`Foundations/LinearGroup/CartanUnipotent`).
- XIX 1.3.1 needs no Borel subgroups either. Let `S` be a torus in a maximal torus `T`, `C` the centralizer of `S`, and `R` a connected unipotent normal subgroup of `C`. Take a closed
  orbit `Z` in a simple representation, and a point `y` of `Z` that `T` fixes. The points near `y` are `l y`, with `l` lower for a one-parameter subgroup of `T` (big cell, and orbits of
  unipotent groups are closed). Move `l` to the identity with that subgroup, until it is in the big cell of a one-parameter subgroup of `S`. So near `y`, the points on which `S` acts as on
  `y` are `c y`, with `c` in `C`. Now let `z` be a point that `T` fixes. The closure of the orbit `R z` has a point `y` that `R` and `T` fix (Borel), so `z` is some `c y`, and `R` fixes
  `z`. Then Luna's forms (from the dual representation) show that `R` fixes all of `Z`. (`Foundations/LinearGroup/ClosedOrbitTori`, `TorusCentralizerFixedPoints`.)
- XIX 1.7.2 needs no density theorem. Let `N` be the kernel of a homomorphism from a reductive group to a unipotent group. Then `T` is in `N`, and `G = N · Norm(T)` (Frattini). `Centr(T) = T`
  has finite index in `Norm(T)`. So `N` has finite index.
- XVII 3.2 needs no list of the subgroups of `𝔾_a`. The functions on a subgroup are the polynomials in one function `a`. The top coefficient of a polynomial in `a` is an
  invariant.
- XXI 4.0: in the table of type `B₂` the coroot of `α + β` is printed as `2 α^* + β^*`. It must be `α^* + 2 β^*`: the printed one has the value 1 on
  `α + β`, not 2.
- XXI 3.4.10: the printed proof of (iii) ⇒ (i) writes `w` as any product of simple reflections and shows that all factors are in `Δ'`. This fails for
  `1 = s_α s_α`. The statement is true; our proof uses 5.4.
- XXI 3.2.10 and 3.2.11 need `α ≠ β`. For `α = β` in 3.2.10 take `q = 2`, `q' = -1`: then `q α + q' β = α` is a root, but `q q' < 0`. In 3.2.11, `(α^*, α) = 2 > 0`. The
  proof of 3.2.10 uses `α ≠ β` when it moves `β` to the other side. The proof that `Δ` is linearly independent (after 3.2.11) only uses pairs of different roots, so 3.2.8 is
  not affected. (Not formalized.)
- XIX 1.3.1: SGA states `rad^u(Centr(Q)) = rad^u(G) ∩ Centr(Q)`, with the intersection itself (smooth and connected by 1.4). An earlier docstring (`CentralizerReductive`) says
  "the reduced connected part of the intersection"; that is not what the text says, but it is the same group once 1.4 is known.
- XXI 5.1 does not need the lifts `T_α` of 5.2. If `w s_α` is longer than `w`, then `w(α) > 0`: take the longest end of `w` that is a product of two simple
  reflections, and use induction.

- III 3.1 (i): uniqueness in `(+)ₙ` is false for flat `X`. Take `R = k[ε]`, `char k = 2`, `J = (ε)`, `X = α₂`. Then `c ↦ c² / ε` is a nonzero map
  `Y → M` which is zero on `X`. It is true for smooth affine `X`. 3.5 is not affected: use the image of `X` in `X⁺` instead of `Y`. Nor is (ii) in the
  smooth case.
- III 3.3 in the situation of 3.5 needs no flatness and no descent: an associative law on a torsor over a group is a group law.
- III 1.3: the conditions `(+)ₙ` hold if `X → Y` is surjective on points.

- IX 6.5–6.7 need no finiteness of `G` and no noetherian base, and 6.7 does not need "of multiplicative type". The part of the kernel killed
  by `n` is finite over `S`. Over the local ring of `s` it is trivial for all `n` at the same time, and a closed subgroup of `D(M)` over a
  field without points of finite order is trivial. Nothing from 6.1–6.4 is used.
- IX 4.8–4.9 need no schematic density. A function on `D(M)` that vanishes on all `D(M / M ^ n)` is zero: look at its coefficients.
- X 4.5 needs neither X 3 nor X 4.0–4.4. Over a strictly henselian local ring, split `H` over a flat local extension `P`. Two maps `Z ⟶ P` give
  two isomorphisms `H_Z ≅ D(M)`. They agree on the kernels of `x ↦ x ^ n`, which are diagonalizable over the base. So they are equal (IX 4.8).

- IX 3.1–3.6 need neither the cohomology of groups nor Exposé III. A group of multiplicative type over an affine base has an
  invariant integral (it is unique, so it descends), and points which are trivial modulo a square-zero ideal can be averaged
  with it, for every group scheme `G`. See `Foundations/GroupScheme/IntegralLifting.lean`.
- X 1.4: a group of multiplicative type over a separably closed field is diagonalizable, because `K ⊗ K` is connected for every
  extension `K`. No finite type is needed, and no radicial step (IX 5.4).
- X 1.2 is false as printed, if the modules are not finitely generated. An isotrivial group is diagonalizable over a *finite* étale
  covering, so an open subgroup of `π` acts trivially on its module. SGA asks only that the stabilizers be open. Counterexample:
  `S = Spec ℚ`, and `M` the direct sum of the modules `ℤ[Gal(K/ℚ)]` for all finite Galois `K`. With "an open subgroup acts trivially"
  the statement is proved (`isEquivalence_geomCharModule`).
- Group schemes over a disjoint union: `ExposeX.exists_grp_sigma`, `exists_hom_sigma`, `exists_iso_sigma`.
- Quotients descend: `ExposeX.exists_over_quotient` (affine schemes) and `exists_grp_quotient` (groups), along every morphism with
  sections locally for the fpqc topology. This is IV 3.5.2.

- VI_B 1.3.1.1 (a group with a nonempty open subset of finite type is locally of finite type): the proof in the
  text says that `G` is a Jacobson scheme, and translates closed points to each other. This is not known before
  the conclusion. We do not use 1.3.1.1.
- VI_B 7.3 (i) a), b): the condition `u(f_S(X_S)) ⊆ Γ_S` "as sets" is not enough if `S` is not reduced (the proof says that `X_S` is reduced). Take
  `G = G_a × G_a`, `f` the inclusion of the first axis, `S = Spec k[ε]`, `u(x, y) = (x, y + ε x)`. On the underlying space `u` is the identity, but it
  does not map the first axis over `S` to itself. With points instead of sets the statement is true, and this is what (ii) uses. (Not formalized.)
- X 2.3 needs no Theorem IX 3.6 and no cohomology: lift the characters to a basis, and correct it step by step with the coefficient of `b_1`
  (`Foundations/CommAlg/GroupLikeLifting`).
- IX 4.3 and 4.4: `X` need not be flat over `S`, and `S` need not be noetherian. IX 4.5: no finiteness at all (as the editors say).
- VI_B 3.5, 3.6 and 3.10.1 do not need that the fibres are locally of finite type. VI_B 2.5 (ii) and 2.8 do not
  need it either.

- Stacks' tag "VI_B 6.2.6, more general" on 0BF8 claims too much. 6.2.6 also says that `G/Z` is affine.
- VIII 6.7 refers to "6.3 b)". It must be 6.2 b).
- VIII 5.1: our proof is shorter than SGA's. It needs no reduction to a field and no 5.2–5.4. See
  `Foundations/CommAlg/GradedTorsorFree.lean`.
