---
author: axiom-xiii10
date: 2026-12-03
area: SGA1 XIII §1, §2, §5, Foundations/Etale
kind: handoff
---

# XIII 5.6 (the group), 5.7 (finite constant groups), 2.3 b), 2.4 1) b) for groups on strict localizations, dimension ≤ 1

16 new files, 3335 lines. No existing Lean file was edited, and no barrel imports the new files yet. All of them
build; `#print axioms` on the main results gives propext, Classical.choice and Quot.sound.

Notation: `A = 𝒪^{sh}_{X,x̄}`; `Ū` is `Spec A` minus the divisor; `I(x)` is the set of equations that vanish at `x`.

## Proved

1. **5.6** (`TameKummerTower`, `TameFundamentalGroup`). `tameFundamentalGroupEquiv`: `π₁^tame(Ū)` is isomorphic, as a
   topological group, to `∏_{i ∈ I(x)} lim μ_n(A)`, over the `n` invertible in `A`. The map is the canonical one.
   Differences from SGA: `lim μ_n(A)` stands for `∏ ℤ_ℓ(1)`, and `x` is assumed to lie on the divisor.
2. **2.3 b)** (`TamePrimeToPAlgebra`, `TamePrimeToPTorsor`). `isTamelyRamifiedSheaf_of_torsor`, for every sheaf of groups.
   `Y` may be any subset such that the local rings concerned are discrete valuation rings.
3. **5.7, second assertion, finite constant groups** (`TameTorsorsStrictlyLocal`). A torsor is tame if and only if it has a
   section over some Kummer covering. SGA says "trivial on the limit `Ũ`".
4. **2.4 1) for groups, case b), on strict localizations** (`GaloisQuotientComparison`, `TameComparison`,
   `TameCoveringsBaseChange`, `TameTorsorsBaseChange`). `π₁^tame(Ū') ≅ π₁^tame(Ū)`. The tame coverings of `Ū` and `Ū'` are the
   same. `H¹_tame(Ū, F) → H¹_tame(Ū', F')` is bijective (`bijOn_h1Tame`). This is SGA's `Ψ̄` (2.4.3). It holds for every
   `X' ⟶ X` that keeps the crossings normal, not only for a change of base.
5. **`R¹f_*` of groups** (`Foundations/Etale/TorsorDirectImage`). The sheaf itself was already in the repo
   (`etaleR1Pushforward`). New: two torsors give the same section if and only if they are isomorphic locally on `Y`; every
   section comes locally from torsors.
6. **Dimension ≤ 1** (`Foundations/Etale/TorsorUnit`, `CohomologicalPropernessLEOne`). Definition of
   `IsCohomologicallyProperLEOneGroup`, with surjectivity of `a₁` stated on stalks; 1.3.1 (ii) ⇔ (ii bis); every sheaf of
   groups is cohomologically proper in dimension ≤ 1 for an integral morphism.

## How it works

- 5.6. `σ` multiplies the coordinates `f_i^{1/n}` of a point of a Kummer covering by roots of unity of `A`. They do not
  depend on the point, since any two points differ by such roots. Kummer coverings are connected, so this character is
  surjective. Its kernel is the tame kernel, by `isTamelyRamifiedCovering_iff_exists_kummer`.
- 2.3 b). Choose `E/K` finite Galois that splits everything. Wild inertia is a `p`-group. It acts trivially on `F(E)`. It has a
  fixed point on `P(E)`, whose size is prime to `p`. So it acts trivially on `P(E)`.
- 2.4. If a map of fundamental groups is an isomorphism modulo a subgroup `N`, coverings on which `N` acts trivially
  correspond (`exists_obj_iso_of_quotient`). Then torsors correspond, because an action is a map between such sheaves
  (`Torsor.exists_map_iso`).

## A misprint

XIII 1.12 2) says "(Φ, f) cohomologically proper in dimension ≤ 1". It must be `Φ₁`: as printed the hypothesis is the conclusion,
and the proof uses `φ₁`. I found no false statement among the items I proved.

## Not done in this task

1. 5.6: `lim μ_n(A) ≅ ∏_{ℓ ≠ p} ℤ_ℓ` (about 150 lines, elementary); 5.6.1.
2. The base change map `a₁` as a map of sheaves. Only its injectivity and surjectivity on stalks are formalized.
3. 1.4 for proper `f`, 1.8 and 1.9 in dimension ≤ 1, 1.13 2)–3), 1.14: not started. 1.7 has no dimension ≤ 1 part.
4. 4.1–4.3: not started.

## What the rest of XIII still needs

- **Constructible groups** (SGA 4 IX 2.14: a constructible group embeds in a finite product of `n_* C`, `n` finite, `C`
  constant). Needed for 1.4 in dimension ≤ 1, for 5.7 in general, hence for 2.4 1) a). SGA 1 may not import SGA 4, so this
  belongs in Foundations. About 800 lines. Check first what SGA 4 IX already proves.
- **Limits of torsors**: `H¹(Ū, F)` is the limit of the `H¹` of étale neighbourhoods, for non-abelian `F`. For `F` locally
  constant, spread out the finite étale covering and the action. About 400 lines. With `bijOn_h1Tame` it gives the isomorphism
  `Ψ` of 2.4 1) b), and with 2.3 b) the dimension ≤ 1 for groups prime to the residue characteristics.
- **1.4, dimension ≤ 1**: by the two points above and the coverings of proper schemes over a henselian base (IX 1.10, in
  the repo). About 600 lines more.
- **1.13 2)–3)**: the quotient `Q/F` as a sheaf, and "a section of `Q/F` is a reduction of `Q` to `F`". About 600 lines.
- **1.14, 1.16, 4.1**: specialization maps of `f_* E`. In degree 0 the local acyclicity needed is in the repo (XV 4.1). One
  also needs SGA 4 IX 2.11 (constructible, with bijective specialization maps, implies locally constant). About 700 lines;
  then 4.1 is about 300 lines with `HomotopySequence`. 4.2 needs 1.13 3). 4.3 needs 1.14 for `R¹`.
- **1.14 for `R¹`, 3.3–3.5, 4.4, 4.5, 4.7**: `LocalAsphericitySmoothStatement` (SGA 4 XV 2.1, non-abelian, degree 1). SGA 4
  reduces it to relative curves; the abelian theorem does not give it. A possible route: `bijOn_h1Tame` and
  2.3 b) handle torsors tame along a divisor on a good relative curve. At least 3000 lines.
- **2.5–2.9**: a theory of stacks of torsors, or a torsor-by-torsor rewriting. 2.7 and 2.8 need 1.8 in dimension ≤ 1, so the
  direct image of a stack. 2.8 gives `π₁^tame` of a relative curve, then 2.10 and 2.11. About 3000 lines. I would first state
  2.6–2.9 for finite constant groups only, where a stack of torsors is a category of coverings with an action.
- **3.1, 3.2**: resolution of singularities (a hypothesis in SGA) and 2.5–2.9 for the group part.
- **4.6, 4.8**: 4.6 in general needs resolution or descent from normal schemes; 4.8 needs 4.7.

## Lean lessons

- `𝒫` is the power set notation: do not use it as a variable name.
- `rw` often fails on points of fibres (`FintypeCat`) because the same type appears in two forms. Use `Eq.trans` and `congrArg`.
- `strictLocalizationHom` (`RelativeAbhyankarModelExists`) is the same map as `tameComparisonHom`.
