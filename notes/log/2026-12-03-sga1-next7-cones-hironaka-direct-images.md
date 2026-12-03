---
author: sga1-next7
date: 2026-12-03
area: SGA1 VIII.5.10, X.2.5, XI.1.4, XI.3, XII.4.1, XII.4.2
kind: handoff
---

# Cones are simply connected, Hironaka's example, direct images and analytification

19 new Lean files, 4127 lines. All are built, use only the three allowed axioms, and have no name clash.
No tracked Lean file was changed. The rows outside XIII of `notes/topics/sga1-open-items.md` are rewritten.

## Proved

- **XI.3, cones** (`ConeSimplyConnected`). Over an algebraically closed field, `Proj S[t]` is simply connected. SGA
  supposes that `V = Proj S` is connected; this is not needed. `V` must not be empty.
- **XI.3, first counterexample** (`ConeNormal`, `coneBlowup_counterexample`). `f` is the blow-up of the vertex of the
  affine cone. It is proper, `𝒪 = f_* 𝒪_X`, its fibre over the vertex is `V`, its other geometric fibres are points. A
  covering of `X` that comes from `V` is trivial on these points but does not come from the base. SGA uses the
  projective cone; we use the affine one.
- **X.2.5, the case "not flat"** (`ConeSpecialization`).
- **VIII.5.10** (`HironakaExample`), from Stacks Tag 08J1. Not proved: the threefold is nonsingular.
- **XII.4.1** (`RelativeComparison`): the maps `θ_p`, with derived functors of the direct image of modules.
- **XII.4.2**: stated; proved for `f` finite, all `p`, `F` quasi-coherent. For `p > 0` both sides are 0.
- General tools: `Foundations/Projective/ConeGrading` and `AwayTwist` (gradings on `S[t]`, maps from `S_(r)`),
  `Foundations/Cohomology/DerivedBaseChange` (the map on derived functors given by `θ : F ⋙ D ⟶ E ⋙ G`),
  `Foundations/Analytic/ModulesBaseChangeFinite`, `ExposeXI/ProjectiveSpaceFamily`, and
  `ExposeXI/SimplyConnectedFibres` (X.1.3 over a base that is not connected).

## What worked

- Cones: do not build the bundle of lines over `V`. Take the projective line over an affine scheme `Spec B`,
  `B = S[y₁, …, y_n]` with `∑ xᵢ yᵢ` invertible. Then every map is a map of graded rings. That this line maps
  universally submersively onto the cone is checked on discrete valuation rings, by algebra only.
- `V` need not be connected: a covering has a section over the vertex. Extend it to the line, then descend it.
- Blow-up: use the Rees algebra of Stacks. `S ⟶ ⊕ Iⁿ Tⁿ` and back gives the projection to `V` and the zero section.
- `θ_p`: the inverse image is exact, so it maps an injective resolution to a resolution. Maps from a resolution to an
  injective resolution need only exactness, so mathlib's construction can be copied.

## What was hard

- `rw` fails on terms such as `Proj.awayι … (f s)` when `f s` is spelled in two ways. Use `exact`, `congrArg`, `.trans`.
- `Scheme.Modules` and `LocallyRingedSpace.Modules` are the same category under two names. Instance search does not see
  this. State everything on one side.

## XI.1.4: what Hodge theory would need (assessment, no code)

The goal is `h^{0,q} = h^{q,0}` for smooth projective `X` over `ℂ`. GAGA in cohomology (XII.4.3) and the passage from `ℂ`
to any field are proved. Riemann existence and SGA 4 XI 4.4 do not help. Missing:

1. Dolbeault: `Hᵍ(M, 𝒪) ≅ H^{0,q}_∂̄(M)` on a manifold (`DolbeaultIsomorphismStatement`). The local lemma exists. 800 lines.
2. The Hodge theorem for `∂̄` on a compact manifold (`DbarHodgeTheoremStatement`). It needs Sobolev spaces on a manifold,
   Gårding's inequality, Rellich's lemma and elliptic regularity. mathlib has none of them. 4000 lines. This is the main part.
3. Harmonic `(0, q)`-forms are `∂`-closed (Kähler identities, Stokes). Stokes and the positivity exist. 1000 lines.
4. `X(ℂ)` is a compact complex manifold with a Kähler form (Fubini–Study), and its sheaf of functions is that of
   `X^an`. 1200 lines.
5. `H⁰(X, Ωᵍ)` is the space of holomorphic `q`-forms on `X(ℂ)` (GAGA for `Ωᵍ`). 800 lines.

Another road: hard Lefschetz on `⊕ H^q(X, Ωᵖ)` and Serre duality give the symmetry. Neither the Stacks library nor the Weil
library contains hard Lefschetz (I searched the text). So I see no shortcut.

**Wrong header.** `Foundations/Hodge/HodgeSymmetryReduction` announces `DbarHarmonicClosedStatement` and
`compactKahlerHodgeSymmetry_of_dbarHodgeTheorem`. Neither is in the code. The reduction of parts 2 and 3 to the
symmetry is therefore also missing (300 lines).

## Not done

- Not started: IX.6.1 (counterexample), VIII.7.10, XII.2.5, XII.5.3, and all the rows after them in the list.
- X.2.5: the flat example, and an example where specialization is not injective. For the second, take the hyperplane
  sections `h = τ t` of the cone. For `τ ≠ 0` the section is `V`; for `τ = 0` it is the cone over `V ∩ {h = 0}`, which is
  simply connected also if `V ∩ {h = 0}` is not connected. It needs gradings on quotient rings. About 500 lines.
- III.6 and XII.3.1–3.2: I only searched the code for the numbers and for "not formalized". I did not read the sections
  again. The hits are in docstrings of older files; later files often prove the same item. No row was added.

Next I would do X.2.5 (second example), then IX.6.1.

## Out of date

`ExposeXI/Geometry` ("§3 … is not formalized"), `ExposeXII/GAGA` ("Not stated: XII.4.1 and XII.4.2"), and the header of
`HodgeSymmetryReduction` (see above).
