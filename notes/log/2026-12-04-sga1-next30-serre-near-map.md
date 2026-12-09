---
author: sga1-next30
date: 2026-12-04
area: SGA 1 XI.3 (Serre's surface)
kind: handoff
---

# SGA 1 XI.3: Serre's surface, the map `f` near `a`

One new Lean file, `lean/SGA/SGA1/ExposeXI/SerreSurfaceNearMap.lean` (175 lines). It builds and
passes `verify.sh` (AUDITED, 20 declarations; 212 clashes, none of them mine). Module list:
`scratchpad/sga1-next30/modules.txt`. No Stacks module had to be requested.

I stopped after this piece because my context was running low. The off-`a` map, the gluing and
step 5 are not done. The plan below replaces the one in the sga1-next29 log.

## Proved (piece 4b of the old plan)

| Item | Declaration |
| --- | --- |
| `(s : t) ↦ (sⁿ : e tⁿ)` from `ℙ¹_R` to `ℙ¹_k`, for `e` a unit of `R` and a ring map `φ : k → R` | `SerreSurface.nearMap` (a `Proj.powMap`) |
| its value on the chart `s ≠ 0` | `awayι_nearMap`, ring map `nearChartRing` |
| the pencil `(u : v)` on the blow-up of `(u, v)`, then `nearMap`, over `D(u)`: `Spec R_u ⟶ D₊(s)` | `pencilChart_nearMap` |
| that map sends `t/s` to `e vⁿ / uⁿ` | `nearValue_mul` |

How it differs from SGA: SGA only writes `f = e⁻¹ (u/v)ⁿ`. Here the map is built for any ring `R`,
any unit `e` and any `φ : k → R`. It is not yet specialised to `R = Γ(V, U)`.

The degree-`n` map `powMap` computes a chart only when `ψ t = x i ^ n` for some `t` of degree 1
over `k`. That holds on the chart `s ≠ 0` (`t = s`), but not on `t ≠ 0` (because of `e`). So the
whole comparison should be done over `D(u)`, which is dense. One map is enough; the two-step
plan of the old log is not needed.

## Tips

- In namespace `SerreSurface`, `vs`/`vt` mean the Fermat variables (`Var 4`). Write
  `CuspidalCubic.vs` for the coordinates of the line. `Proj` is ambiguous with Stacks open: write
  `AlgebraicGeometry.Proj` in types.
- `ℙ¹_R` must be indexed by `Two = ULift (Fin 2)` (`lineCoord`), because `powMap` wants the index
  type in universe `u`.
- `erw` with `awayι (X 0)` against `awayι (lineCoord vs)` times out. `congrArg (f ≫ ·) h` then
  `.trans` is instant.
- `simp only [one_mul]` in a statement about `awayFrac … (hs : _ ∈ ℬ (1 * n))` changes the
  degree inside the proof. Close the gap with `val_injective` and `simp only [val_awayFrac, one_mul]`.

## Plan for the rest (about 450 lines)

1. **Off `a`** (150 lines). Take `φ' : LGr k →+*ᵍ Gr k 4 n` with `S ↦ x`, `T ↦ y`, then
   `Proj.mapOfFamily φ' X ≫ LinePower.powLine` on `D₊(x) ∪ D₊(y)` (= the complement of
   `baseLocus`). For invariance under `act ζ`, use `ext_of_isDominant` (mathlib, `Proj` is
   separated) with the chart `D₊(x)` alone: `x` is fixed by the scaling, so `Proj.awayι_comp_map`
   applies with no rewriting. Then `awayιLift_mapOfFamily` and `awayι_powMap` with `t = S`; the
   ring identity holds because `(ζ y)ⁿ = yⁿ`. Then descend with `isQuotient_restrict` on
   `V − {a}`.
2. **Glue** (150 lines). Add the hypothesis `q ≫ v = toSpec …` (which `exists_quotient` gives),
   so that `φ := v` sends constants to constants. Glue with `Scheme.glueOpens` on
   `{π⁻¹ U, π⁻¹(V − {a})}`; use `IsOpenImmersion.isoOfRangeEq` for `π⁻¹ U ≅ blowUpSpec`. For
   agreement, use `ext_of_isDominant` with the chart over `D(u)`, then
   `IsQuotient.hom_ext` for `q` over `D(u)`. The comparison on `F` is between `(xⁿ : yⁿ)` and
   `(fuⁿ : fe fvⁿ)`. **Use `Proj.homOfLE_chartHom` (`Foundations/Projective/ToProj`)**: two
   maps given by sections agree if the sections differ by a unit power. Here the unit is
   `fd^{2n}`, because `fu = fa fd²`, `fv = fb fd` and `fe = fdⁿ`.
3. **Step 5** (150 lines). *Not from `ℙ¹`*: this works for any `f`. It copies
   `ZariskiExampleProjectiveLine.not_exists_iso_pullback`: an étale cover of `ℙ¹_k` has a section
   (`Scheme.exists_fac_of_etale_of_isSepClosed` together with `ProjectiveSpaceSimplyConnected`),
   which gives a section of `q` over `V − {a}`, which is impossible. *Sections over the fibres
   off `0, ∞`*: this needs the lift `(x : y)` on `X₁ ×_V F`, which is the blow-up of `F` at the
   `n` points of `B` (flat base change of the blow-up). *Flat, connected fibres*: look in Stacks
   for "dominant onto a Dedekind scheme ⇒ flat", and for Stein/Zariski connectedness. These
   were not looked up yet.

No SGA statement in XI.3 was found false.
