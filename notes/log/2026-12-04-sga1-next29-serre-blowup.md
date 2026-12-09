---
author: sga1-next29
date: 2026-12-04
area: SGA 1 XI.3 (Serre's surface)
kind: handoff
---

# SGA 1 XI.3: Serre's surface, steps 0 and 3 of the plan, and the pencil near `a`

3 new Lean files, 566 lines. All build and pass `verify.sh` (AUDITED, 58 declarations; 212
clashes, none of them mine). Module list: `scratchpad/sga1-next29/modules.txt`. No Stacks module
had to be requested: everything I used was already built.

## Proved

| Item | Main theorem | File |
| --- | --- | --- |
| The Fermat hypersurface in `ℙ^{M-1}` has dimension `M - 2` | `FermatHypersurface.topologicalKrullDim_hypersurface` | `ExposeXI/SerreSurfaceQuotient` |
| Step 0: `V` is noetherian, regular, integral, of dimension 2 | `SerreSurface.quotient_isRegular` | `ExposeXI/SerreSurfaceQuotient` |
| Step 0: the open `U` around `a` is affine | `SerreSurface.exists_affine_parameters` | `ExposeXI/SerreSurfaceQuotient` |
| Step 3: the blow-up `X₁` of `a` and its properties | `SerreSurface.blowUp_point`, `SerreSurface.exists_blowUp` | `ExposeXI/SerreSurfaceBlowup` |
| Step 4, near `a`: over `U` the blow-up is the blow-up of `Spec Γ(V, U)` in `(u, v)`, and the pencil `(u : v)` is a morphism there | `SerreSurface.exists_pencil` | `ExposeXI/SerreSurfacePencil` |

- **Dimension of `F`.** The functions on the chart `xᵢ ≠ 0` are `k[x_j, j ≠ i]/(1 + ∑ x_jⁿ)`
  (`chartAlgEquiv`, built from the repo's `dehom` and `retract`). Stacks'
  `ringKrullDim_quotient_span_singleton` gives dimension `M - 2` for that ring. Since `F` is
  integral, the repo's `topologicalKrullDim_opens_eq_of_isIntegral` says one chart has the
  dimension of `F`.
- **`V`.** It is regular because it is smooth over `k` (Stacks 056S). It is noetherian because it
  is proper over `k`. It is integral because it is irreducible (the image of `F`) and regular.
  `dim V = dim F`: one inequality holds because `q` is integral (the repo's
  `topologicalKrullDim_le_of_isIntegralHom`), the other because `q` is closed and surjective
  (Stacks' `topologicalKrullDim_le_of_surjective_of_isClosedMap`).
- **`U` affine.** `q⁻¹ U = (z t ≠ 0)` is affine and `q` is finite and surjective, so Chevalley's
  theorem applies (Stacks 01ZT, `isAffine_of_finite_surjective`).
- **The blow-up.** `X₁ = blowUp (vanishingIdeal {a})` (Stacks' global blow-up). It is proper over
  `V` and over `k`, integral, regular, of dimension 2. It is an isomorphism over every open that
  misses `a`, and `π_* 𝒪 = 𝒪`. The exceptional curve is a `ℙ¹` of the first kind. The local ring
  at `a` has dimension 2 by `Stacks.Chow.topologicalKrullDim_eq_ringKrullDim_stalk_of_isClosed`
  (with `fieldChowSituation k`).
- **Near `a`.** `exists_blowUpSpec_isOpenImmersion` combines Stacks'
  `exists_isOpenImmersion_blowUp_comap`, `pointIdeal_comap_isOpenImmersion` and
  `nonempty_over_iso_blowUpToBase_vanishingIdeal`. `exists_pencil` then applies `PencilBlowup`.

How the Lean statements differ from SGA:

- `quotient_isRegular` is stated for any finite surjective `q : F ⟶ V` with `V` smooth and proper
  over `k`. `exists_quotient` gives such a `V` for a prime `n ≥ 5`, as in SGA.
- `blowUp_point` and `exists_blowUp` prove that `X₁` is proper over `k`, not projective.
- `exists_pencil` gives the pencil `(u : v)` as a morphism to `ℙ¹` over `Γ(V, U)`, on `π⁻¹ U`
  only. SGA's `f` is `e⁻¹ (u/v)ⁿ` there; the map to `ℙ¹_k` is not made yet.
- No SGA statement in XI.3 was found false.

## What was hard, and tips

- Stacks has **two** blow-ups: `AlgebraicGeometry.blowUp` (Rees "situation") and
  `Stacks.Blowup.blowUp` (Rees "data"). The regular-surface theorems (0AGR, `π_* 𝒪 = 𝒪`, the
  exceptional curve) are about the first. The affine blow-up `Stacks.Blowup.blowUpSpec` (used by
  `PencilBlowup`) is linked to the first by `nonempty_over_iso_blowUpToBase_vanishingIdeal`.
- After `rw [hK] at h1` (rewriting the ideal inside an `∃` about `blowUp (K.comap j)`), the
  pieces can be taken apart normally.
- `congr 2` on `vanishingIdeal ⟨{a}, ha⟩ = vanishingIdeal ⟨{b}, hb⟩` leaves the goal `a = b`.
- `IsZariskiLocalAtTarget.restrict ‹_› U` gives `IsFinite (f ∣_ U)` and `Surjective (f ∣_ U)`.

## Not done: the rest of step 4, and step 5 (plan, about 550 lines)

4b. **The map to `ℙ¹_k` near `a`** (80). We need `(s : t) ↦ (sⁿ : e tⁿ)` from `ℙ¹` over
   `Γ(V, U)` to `line k`. The repo's `Proj.powMap` (`Foundations/Projective/PowerMap`) computes on
   a chart only when `ψ t = x i ^ e`, and `e T₁ⁿ` is not of that form with coefficients in `k`.
   So do it in two steps: first a `powMap` over `Γ(V, U)` with `t = C e⁻¹ * T`, then the base
   change `ℙ¹_{Γ(V,U)} ⟶ ℙ¹_k` (a `powMap` with exponent 1).
4c. **The map off `a`** (120). On `F − B = D₊(x) ∪ D₊(y)`, `(x : y)` is `Proj.mapOfFamily`
   (`Foundations/Projective/ProjPartialMap`) for `S ↦ x, T ↦ y`; then compose with
   `LinePower.powLine`. It is invariant: `act ζ` turns it into `LinePower.act ζ` of it, and
   `LinePower.act_powLine` finishes. Descend it with `isQuotient_restrict` (V.1.4,
   `ExposeV/FiniteQuotientProperties`) on `V − {a}`, whose preimage is `F − B` (`exists_point`).
4d. **Glue** (150). Glue `π⁻¹ U` and `π⁻¹(V − {a}) ≅ V − {a}` with `Scheme.glueOpens`
   (`Foundations/Projective/ToProj`). To show the two maps agree over `U − {a}`, use
   `IsQuotient.hom_ext` for `q` restricted there and compare on `F`, on `D(u)` and on `D(v)`, with
   `pencilChart_toProjSpace`, `Proj.awayι_powMap`, `awayιLift_mapOfFamily` and `fu_pow_mul`.
5. **Zariski's example** (200). The covering is `c : X₁ ×_V F ⟶ X₁`, finite and étale.
   - *Not from a covering of `ℙ¹`:* `ℙ¹` is simply connected, so such a covering would give a
     section of `c`. Over `V − {a}` (where `π` is an isomorphism) that is a section of `q`. Its
     image is open and closed in `F − B`, which is connected because `F` is irreducible. So `q`
     would be one-to-one there, but its fibres have `n` points (free action).
   - *Sections over the geometric fibres off `0, ∞`:* SGA's argument is that over
     `ℙ¹ − {0, ∞}` the covering is the pullback of `z ↦ zⁿ`, through the lift `(x : y)` on
     `X₁ ×_V F`.
   - Flatness of `f`, and connected geometric fibres, still need Stacks lemmas.

## Other

- I edited the XI.3 row of `notes/topics/sga1-open-items.md`.
- Process: every file was made with Write/Edit; no compiling sub-agents; one check at a time.
