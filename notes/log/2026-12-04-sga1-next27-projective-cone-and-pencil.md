---
author: sga1-next27
date: 2026-12-04
area: SGA 1 XI.3 (projective cone, Serre's surface)
kind: handoff
---

# SGA 1 XI.3: the first counterexample on the projective cone; the pencil and the blow-up

5 new Lean files, 1348 lines, 175 declarations. All build and pass `verify.sh` (AUDITED; 209
clashes, none of them in my files). Module list: `scratchpad/sga1-next27/modules.txt`.

## Proved

| Item | Main theorem | File |
| --- | --- | --- |
| XI.3, first counterexample, projective cone | `Cone.projConeBlowup_counterexample` | `ExposeXI/ProjectiveConeCounterexample` |
| XI.3, Serre: the pencil becomes a morphism on the blow-up (local form) | `Pencil.pencilChart_toProjSpace` | `ExposeXI/PencilBlowup` |

The other files hold the steps:

- `Foundations/Projective/ProjPartialMap`: a graded map `φ : A → B` gives a morphism from
  `⋃ D₊(φ(sᵢ)) ⊆ Proj B` to `Proj A`, glued from the charts (`Proj.mapOfFamily`). Mathlib's
  `Proj.map` needs this open set to be all of `Proj B`.
- `ExposeXI/ProjectiveConeChart`: the affine cone `Spec S` is the chart `D₊(t)` of `Y = Proj S[t]`
  (`affineConeChart`, from `S[t]_(t) ≅ S`); the projection from the vertex `Y - {vertex} ⟶ V`
  (`vertexProjection`); its value on the charts `D(xᵢ)`.
- `ExposeXI/ProjectiveConeBlowup`: `X` is the pushout of the blow-up of the affine cone and
  `Y - {vertex}` along `W = Spec S - {vertex}` (Stacks `OpenImmersionPushout`). Maps out of a pushout
  are easy, so `f : X ⟶ Y` and `p : X ⟶ V` are `pushout.desc`. Proved: the two maps to `V` agree on
  `W` (chart by chart), `f` is the blow-up over `D₊(t)` and an isomorphism over `Y - {vertex}`
  (both as pull-back squares), `f` is proper, the fibre over the vertex is `V`.

How the Lean statements differ from SGA:

- **Projective cone.** `S` is a graded domain generated in degree `1` over an algebraically closed
  `k`, `V = Proj S` connected. SGA's `X` is "the projective closure of `𝕍(𝒪_V(1))`". Ours is glued
  from two pieces; we do not prove it is the same scheme (nothing uses it). SGA asks `V` smooth and
  `Y` normal; that matters only for `𝒪_Y = f_* 𝒪_X`, which is proved over the affine cone only
  (`coneBlowup_counterexample`). Everything else SGA says is proved: `f` proper, `X` proper over
  `k`, fibre over the vertex `V`, other fibres points, `Y` simply connected, `X'` connected,
  trivial over the geometric points off the vertex, not from an étale covering of `Y`.
- **Pencil.** For any ring `R` and `x₀, …, x_{m-1}` generating `I`: over `D(xⱼ)` the Stacks map
  `blowUpSpecToProjSpace` (blow-up of `Spec R` in `I` to `ℙ^{m-1}_R`) composed with the section
  `pencilChart` of the blow-up is the point `(x₀/xⱼ : … : x_{m-1}/xⱼ)`. This is the local step of
  SGA's "replace `X` by the blow-up of `a`; then `f` is a morphism". The global surface is not done.

## What was hard

- `Proj.map` needs the irrelevant ideal condition everywhere; the projection from the vertex is
  not defined at the vertex. Gluing charts with `Scheme.Cover.glueMorphisms` and mathlib's
  `Proj.pullbackAwayιIso` worked well (`ProjPartialMap`, 145 lines).
- `inclGraded 𝒜 (x i)` and `Polynomial.C (x i)` are defeq but `rw` fails on types like
  `Away _ (inclGraded 𝒜 (x i))`. State every chart lemma with the same form as the `Proj` API uses
  (`φ (s i)`).
- `blowUpSpec I` is a `def`, not an `abbrev`: `rw [Category.assoc]` fails on composites through it
  ("motive is not type correct"). Use `(Category.assoc _ _ _).trans` and
  `congrArg (f ≫ ·) h` instead.
- `obtain ⟨-, h⟩ := (hp : ∃ hq, P hq)` clears `h` too, since `h` depends on `hq`.
- The graded instance on `MvPolynomial` is local in Stacks: use
  `attribute [local instance] Stacks.Blowup.instGradedAlgebraMvPolynomialFin`.
- `SpecMap_awayMap_awayι` takes `f_deg hm g_deg hx` (no `hm'`).

## Not done: Serre's surface (plan, about 900 lines)

Notation: `F : xⁿ + yⁿ + zⁿ + tⁿ = 0` in `ℙ³`, `n ≥ 5` prime, `G = μ_n` acting with weights
`0, 1, 2, 3` (`FermatHypersurface`; `exists_quotient` gives `V = F/G`, smooth and proper).

1. **The point `a`** (150). On `F`, `x = y = 0` is the orbit of `P = [0:0:1:ζ]`, `ζⁿ = -1`; `G`
   permutes it freely, so it is one point `a` of `V`.
2. **Parameters at `a`** (250). The rational functions `u = x t²/z³`, `v = y t/z²`, `e = (t/z)ⁿ`
   have weight `0`, so they are functions on `V` near `a` (on the image of the `G`-stable open set
   `z t ≠ 0`). At `P`, `(x/z, y/z)` are parameters of `F` (Jacobian: `∂/∂(t/z) = n ζⁿ⁻¹ ≠ 0`) and
   `F ⟶ V` is étale, so `(u, v)` generate the maximal ideal of `𝒪_{V,a}`. And
   `f = (x/y)ⁿ = e⁻¹ (u/v)ⁿ` with `e(a) = -1`. Needs: functions on `V` = `G`-invariant functions on
   `F` (the quotient from `exists_quotient`, check its API first).
3. **The blow-up** (250). Glue `V - {a}` and the blow-up of an affine neighbourhood `U` of `a` in
   `(u, v)` along `U - {a}`, as a pushout, exactly as `ProjectiveConeBlowup` does. Stacks already
   gives regularity (`isRegular_and_topologicalKrullDim_blowUp_vanishingIdeal_singleton`) and the
   exceptional curve `ℙ¹` (`exists_iso_exceptional_projectiveLine`).
4. **`f` as a morphism** (150). On the blow-up chart, `pencilChart_toProjSpace` gives `(u : v)`;
   compose with `z ↦ e⁻¹ zⁿ` on `ℙ¹` (`ProjectiveLinePowerMap` has `z ↦ zⁿ`; the unit `e` needs a
   twist). Off `a`, `f` is `(x/y)ⁿ`. They agree on `U - {a}` by the chart computation.
5. **Zariski's example** (100): `π₁(X₁) = π₁(V)` by birational invariance (`BirationalInvariance`),
   then `zariskiExample_projectiveLine`-style argument for `X₁ ⟶ ℙ¹`.

Also open on the projective cone: `𝒪_Y = f_* 𝒪_X` over all of `Y` (about 80 lines: local on `Y`,
use `isIso_app_coneBlowupToSpec` over `D₊(t)` through the pull-back square, an isomorphism over
`Y - {vertex}`).

I did not start item (3) of the task (III row, II.4.17 (iii bis), IV flattening).

## Other

- In `notes/topics/sga1-open-items.md` I rewrote the XI.3 row: the projective cone is done; what is
  missing is Serre's surface and `𝒪_Y = f_* 𝒪_X` on all of `Y`.
- The docs table entry "XI: 3" can drop "the projective cone"; I did not edit `docs/`.
- I requested `Blowup.RegularSurfaceBlowupGlobal`, `PointBlowupOpenCover`, `AffinePointBlowup`,
  `RegularSurfaceExceptionalCurveGlobal` (all built now; not used yet, needed for Serre's surface).
- No SGA statement in XI.3 was found false.
