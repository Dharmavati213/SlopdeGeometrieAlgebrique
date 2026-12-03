---
updated: 2026-12-03
---

# SGA 1: what is not formalized yet

Made by sga1-sweep on 2026-12-03. How it was made: a script listed every number in `translation/SGA1`
and counted how often the Lean code mentions it. Then the rows were filled in from the code, the latest
log entries and `docs/formalization.md`. Only Exposé X §§2–3 and parts of IX, XI and XIII were read again line
by line, so a few small remarks in other exposés may be missing. Items that are not listed are proved, up to the
differences named in their docstrings. Delete a row when the item is done.

States: **partial** (a special case or weaker form is proved), **stated** (a `…Statement` exists, no proof),
**missing** (nothing in Lean), **remark** (text with no precise claim), **false** (wrong as printed).
"Lines" is a guess at the Lean still needed.

## I, II, IV, V, VI, VIII

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| I.10.3 | étale coverings of normal `Y` = `K`-algebras unramified over `Y` | partial: connected coverings | coverings that are not connected | 200 |
| I.10.4 (ii) | unramified is transitive, any normal `Y'` | false; true for `Y'` integral over `Y` (proved) | — | 0 |
| I.7.9 | monogenic étale local rings | false without `u ∉ 𝔫`; corrected form proved | — | 0 |
| II.2.5, II.2.6 | Hironaka's criterion | false as printed; corrected form proved for `𝒪_y` Nagata | finiteness of the S₂-ification (EGA IV 5.10.17) | 800 |
| II §3, (3.1), (3.2) | dimension and depth formulas for smooth maps | partial: the dimension part | the depth formulas (`RelativeDimension.lean`) | 100 |
| V.6.12 | second assertion | false | — | 0 |
| V.9 | V.5.8 for several components (groupoids) | partial | the groupoid form | 400 |
| VI §§11–12 | examples (`CatOverOver.lean`, `Collage.lean`) | partial | uniqueness "up to unique isomorphism"; sheaves are not a fibered subcategory; presheaves by base change | 200 |
| VIII.3.6 | (i) ⇔ (ii): finite presentation = comes from a noetherian base | partial: affine `X` | the case of non-affine `X` (EGA IV 8.8.2) | 150 |
| VIII.4.9, 4.10 | last example; variant with a flat module of full support | missing | the variant: rerun §4 with a module | 300 |
| VIII.5.10, 7.10 | Hironaka's example; other criteria | remark | a counterexample (Hironaka's threefold) | 2000 |

## III

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| III.5.4 | obstruction class in `H¹(Y₀, 𝒢)` | partial: class in `H¹(Y, i_*𝒢)` | the comparison of the two groups | 150 |
| III.5.6 | which group contains the obstruction | partial | one sentence of identification | 150 |
| III.6.3 | obstruction in `H²(X₀, 𝔤 ⊗ gr)` | proved for affine diagonal, group on `Xₙ` | no diagonal condition (SGA's footnote) | 600 |
| III.6.9 | `H^i(X₀, G ⊗ gr)` | partial: free or flat cases | isomorphism for any `gr` | 200 |
| III.7.1 | lifting locally free sheaves | partial: invertible sheaves | higher rank (Stacks 08VR has the module form) | 500 |

## IX

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| IX.5.4 | pinching points | false as printed; corrected form proved | — | 0 |
| IX.5.5 | `π₁` of a rational curve with a singular point is free | partial: one special point | several points; analytic branches | 300 |
| IX.5.7 | in characteristic 0, `π₁` of a proper scheme is topologically finitely presented | missing | `π₁` of a compact, locally simple space is finitely presented; then XII.5.2 | 700 |
| IX.5.8 | `π₁` of a quotient `S'/Γ` | partial: the group theory | coverings of `S'/Γ` = `Γ`-coverings with trivial inertia | 500 |
| IX.6.1 | exact sequence over a field | proved for quasi-separated fibres; false otherwise (on paper) | the counterexample | 400 |

## X

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| X.2.5 | examples where specialization is not bijective | missing | XI.3 (cones); degenerate elliptic curves | 1500 |
| X.2.6 | `π₁` of a curve: `2g` generators, one relation; exact in characteristic 0 | partial: over `ℂ`, for some number `g` (`exists_isProLSurfaceGroup_curve`) | `g` = genus; other fields; characteristic `p`. See "Next steps for X.2.6" | 700 |
| X.2.7, 3.5, 3.11 | comments | remark | — | 0 |
| X.2.8 | X.2.6 is not exact in characteristic `p` (elliptic curves) | missing | short, from XI.2.1 and Weil | 150 |
| X.2.9, 2.12 | `π₁` of a proper scheme is topologically finitely generated | proved in universe 0 | universes above 0 | 600 |
| X.2.14 | Tamagawa's theorem | remark (quoted from elsewhere) | — | — |
| X.3.7 | when a covering of the geometric generic fibre extends | missing | descent to a finite level | 250 |
| X.3.10 | prime-to-`p` `π₁` of a curve | partial: genus 0 | X.2.6 in characteristic 0 for every field, X.3.9, constancy of the genus (Stacks, `FamilyGenusConstant`) | 200 after X.2.6 |

## XI

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XI.1.4 | smooth unirational varieties in characteristic 0 are simply connected | stated; reduced to `h^{0,q} = h^{q,0}` | Hodge theory. Riemann existence and GAGA do not help | 8000 |
| XI.2 | `Ext(A, G) ≅ H¹(A, G)` as groups; every isogeny divides some `n_A` | partial: bijection of sets; étale isogenies | Baer sum; isogenies that are not étale | 600 |
| XI.3 | cones are simply connected; two counterexamples to X.1.3, X.1.4, X.2.4 | missing | the cone and its blow-up; Serre's surface | 1500 |
| XI.4.6, 4.8 | comments on other notions of torsor and on higher `H^i` | remark | — | 0 |
| XI.5.2 | torsors under `Sp(2n)` are locally trivial; false for `O(n)` | missing | alternating forms, descent | 500 |
| XI.5.3 | `H¹(S, 𝔾_a)` = extensions of `𝒪_S` by `𝒪_S` | partial | extensions of Modules | 300 |
| XI.6.11 | Witt vectors, `ℤ/pⁿ` | remark | Artin–Schreier–Witt | 800 |

## XII

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XII.1.1, 1.2 | `X^an` for every `X`, its universal property, products | partial: separated `X`; universal property for affine `X` | gluing morphisms; non-separated `X`; products of analytic spaces | 1500 |
| XII.1.3.1 | `F ↦ F^an` is exact, faithful, conservative | partial: the functor | stalks of `F^an` | 400 |
| XII.2.1 (ii), (iii), (v) | Cohen–Macaulay, `(Sₙ)`, `(Rₙ)` for `X` and `X^an` | partial: at each local ring | openness or Jacobson argument | 200 |
| XII.2.5 | connected normal analytic spaces stay connected off a thin set | partial: `X` a normal scheme | local parametrization of analytic spaces | 2000 |
| XII.3.1 (v), (vi) | `f` reduced, normal iff `f^an` is | partial: local rings of fibres | EGA IV 12.1.6 | 800 |
| XII.3.1 (viii), (x) | separated, monomorphism for `f^an` | (viii) on points; (x) missing | (x): unramified and injective | 250 |
| XII.3.2 (iv) | immersions | missing | locally closed image | 200 |
| XII.4.1, 4.2 | direct images commute with `an` | missing | `R^p f_*` of Modules, relative GAGA | 4000 |
| XII.5.1, 5.2 | Riemann existence | proved | 5.2: the isomorphism only exists, no map is named | 100 |
| XII.5.3–5.5 | coverings of normal analytic spaces | missing | analytic spaces that are not algebraic (Grauert–Remmert) | 6000 |

## XIII

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.3.1, 1.5 b), 1.10–1.12, 1.15–1.17 | stacks, exact diagrams of stacks | missing | a theory of stacks of torsors on étale sites | 4000 |
| 1.4, 1.7–1.9 | proper morphisms, dimension ≤ 1, groups | partial: dimension ≤ 0 | `R¹f_*` of groups | 2000 |
| 1.13 2), 3), 1.14 | consequences for fibres, specialization | missing | 1.13 1) is done; `R¹f_*` of groups | 600 |
| 2.1.3–2.1.6, 2.2, 2.5–2.9 | tame torsors and stacks, `R¹` tame | missing | 5.5, stacks | 4000 |
| 2.3 a), 2.4 1) b) | tameness, base change for sets | stated | agent axiom-xiii8 | — |
| 2.3 b) | torsors prime to `p` are tame | partial: Galois coverings | torsors under any sheaf of groups | 400 |
| 2.4 2), 2.11 | base change; inertia under specialization | missing | 2.4, 5.6 | 1000 |
| 2.10 | specialization maps of `π₁^L`, tame `π₁` | missing | tame coverings over a strictly local base (2.8) | 1500 |
| 2.12 | tame `π₁` of a punctured curve | partial: `(g, n) = (0, 0), (0, 1), (0, 2)`; topology of punctured curves in every genus (`BranchedCoveringOfSphere.exists_presentation`) | characteristic 0: inertia = loops (`InertiaLoopComparisonStatement`); characteristic `p`: 2.8, 2.10 | 3000 |
| 2.13 | Abhyankar's conjecture for `𝔸¹` | partial: reduced to Raynaud's cases A, B | Raynaud's proof | 20000 |
| 3.1 1), 3.3–3.5 | constructibility, generic base change, asphericity | stated; étale and field cases | resolution, `R¹f_*`, SGA 4 XV 2.1 for groups | 6000 |
| 3.1 2), 3.1.1–3.1.3, 3.2 2) | the same for groups and stacks | missing | the same | 4000 |
| 4.1–4.3 | exact sequence of `π₁` for a non-proper `f` | partial: the formal part | 4.1 from local acyclicity; 4.2, 4.3 from 1.13 | 1000 |
| 4.4 | exact sequences for proper smooth `f` | first part proved; second over special bases | general base; normal crossings (third part) | 2000 |
| 4.6 | `π₁(X × Y) ≅ π₁(X) × π₁(Y)` | partial: normal `X`, `Y` in characteristic 0; proper reduced `X` | resolution, or a descent from the normal case | 1500 |
| 4.7, 4.8 | coinvariants | partial: the group theory | closures; 4.7.4 | 500 |
| 5.5–5.7 | relative Abhyankar lemma and its consequences | 5.5 for normal `S`; uniqueness proved | agent axiom-xiii8; then 5.6, rest of 5.7 | 1500 |
| 6.1–6.3 | finiteness of `π₁` invariants (appendix II) | missing | 2.9, 3.1 | 1500 |

## Next steps for X.2.6

The topology is done: `π₁` of a compact branched covering of the sphere, minus some points, has the surface
presentation, and a smooth proper complex curve is such a covering. Left:

1. **`g` = genus.** Two ways.
   - Riemann–Hurwitz: Stacks 0C1F (`Curves.RiemannHurwitzFormula`, 251 modules still to build). Compare
     with `2g + #p⁻¹(B) + 2d = d #B + 2`, which is proved. Needs: the sum of the ramification indices over a point
     is the degree. About 300 lines.
   - Count double coverings: `#Hom(π₁, ℤ/2) = #Pic[2] = 2^(2 genus)`. The last equality is
     `Stacks.Picard.natCard_torsionBy_eq_pow_genus` (2 modules to build, requested). Needs: Kummer theory for `π₁`
     (as in `ArtinSchreierScheme.lean`), and the repo's `Scheme.Pic` = Stacks' Picard group. About 500 lines.
2. **Other fields of characteristic 0.** Copy `TopologicallyFiniteCharZeroDescent.lean`. Smoothness of relative
   dimension 1 must be descended from `k` to a countable subfield. About 120 lines.
3. **Characteristic `p`.** Copy `TopologicallyFiniteCharP.lean`: lift the curve, then use X.2.4 (a surjection) for
   X.2.6 and X.3.9 (an isomorphism away from `p`) for X.3.10. About 200 lines.
