---
author: sga1-next6
date: 2026-12-03
area: SGA1 II.2.5, II.2.6, III.6.3, III.7.1, XI.6.11, XII.1.1, XII.1.2, XII.2.1, XII.3.1
kind: handoff
---

# Obstruction classes, analytic spaces of any scheme, Hironaka's criterion

New Lean files only. No tracked Lean file was changed.
Rows III.6.3, III.7.1, XII.1.1/1.2 and XII.3.1 (v), (vi) of `notes/topics/sga1-open-items.md` are gone.
Rows II.2.5/2.6, VIII.5.10, VIII.7.10 and XI.6.11 are rewritten.

## Proved

- **III.6.3 without a condition on the diagonal** (`GerbeClass`, `LiftObstructionGeneral`). The class, the
  criterion, and the same with SGA's group on `X₀`. It equals the old class when the old one is defined.
- **III.7.1, the last part** (`LocallyFreeLiftingFlat`): `gr(𝒪_X) ≅ f₀^* gr(𝒪_S)` for flat `X`, and
  `H²(X₀, ℋom(ℰ₀, ℰ₀)) = 0` is enough.
- **XII.1.1, 1.2 for every `X`** (`Representing`, `AnalyticUniversal`): `X^an` exists, with its universal
  property, for non-separated `X` too; `X ↦ X^an` commutes with fibre products.
- **XII.2.1 (ii)–(viii), XII.3.1 (i)–(vi), XII.3.2 (i), (ii) for every `X`** (`AnalyticUniversalComparison`).
- **II.2.5, II.2.6 (corrected form) for every regular `𝒪_y`** (`HironakaGeneral`, `HironakaCompletion`,
  `HironakaRegular`). The two `…Statement`s in `Hironaka.lean` are proved.
- **XI.6.11** (`WittTorsors`): every `W_n`-torsor is locally trivial for the Zariski topology. For connected affine
  `S`, `W_n(Γ(S, 𝒪_S)) / ℘` is the set of homomorphisms `π₁(S) → ℤ/pⁿ`.

## What worked

- III.6.3: put the sheaf `F` of automorphisms into an injective sheaf `I`. Choose for every local isomorphism `α` a
  section `σ(α)` of `I` with `σ(gα) = σ(α) - g` and `σ(αβ) = σ(α) + σ(β)`. Its image in `I/F` is a Čech 1-cocycle.
- XII.1.1: say what it means that `a : Z → X` *represents* an open set of `X`. Then gluing is formal.
- II.2.5: no `S₂`-ification. Replace `A` by its completion and show that the new local ring is still a domain: count
  heights of associated primes. The completion is a Nagata ring, so the old theorem applies.

## What was hard

- `rw` often fails on terms about modules on schemes or about opens of a locally ringed space. Use `exact`,
  `congrArg` and `.trans`.

## Assessments

- **XII.4.1, 4.2.** Not started, not stated. To state them one needs `R^p f_*` on modules over a locally ringed
  space and the map `θ_p`. The absolute case (`Y` a point) is proved. The relative projective case needs
  `R^p p_* 𝒪(d)` for `ℙʳ × B → B`, `B` a ball: Laurent series with parameters (`CechLaurent` and `RungeParam`
  have parts) and coherence of direct images there. SGA's proper case then uses dévissage (EGA III 3.1.2), which
  the repository has. The proof of the absolute proper case used eigenvalues of functions on
  finite-dimensional spaces, so it does not extend to a base. My guess: 3500 lines.
- **VIII.5.10.** Not proved yet, but close. Hironaka's example is in the Stacks library (Tag 08J1). I wrote a draft of
  60 lines, never compiled: its Stacks module was still building when I stopped (266 modules left). The module is
  `StacksFrontier.AlgebraicGeometry.Examples.ProjectivityNotLocalOnBaseUnconditional`. The draft says: `f` is
  proper, projective over two open sets that cover `ℙ³`, and not projective. It does not say that `X` is smooth.
  Lesson: search Stacks, also for its `sga "1 …"` tags, before you believe the line counts in the list.
- **VIII.7.10 (i).** SGA's argument takes a smooth proper threefold with a free action of `ℤ/2` and two conjugate
  points in no common affine open set. Stacks has the threefold but not the action, nor its smoothness. About 1000
  lines. **(ii)** is of the same kind. Stacks has only a reduction (Tag 08KF); its hypothesis is unproved.

## Left

- Not started: XI.3, X.2.5, IX.6.1, XII.2.5, XII.5.3.
- XI.3: a possible plan. Let `X ⊂ Y × V` be the set of pairs (point of the cone `Y`, line through it). `X → Y` is closed
  because `V` is proper, and `P¹ × C° → X` is onto, where `C°` is the affine cone without its vertex. A covering of
  `Y` becomes trivial on `P¹ × C°`. So the two presentations of `ℙʳ` do not have to be compared with a blow-up.
- Next I would compile the draft for VIII.5.10, then do XI.3 and IX.6.1.

## Out of date

`LiftObstruction`, `SmoothLiftExistence` (III.6.3, III.6.7: "affine diagonal"), `LocallyFreeLifting` and
`PicardLifting` ("not treated here"), `Hironaka` (II: "statements only"), `AnalyticGluing` and `AnalyticGluingMap`
("not proved", "separated only"), `ArtinSchreierWitt` ("not done here").
