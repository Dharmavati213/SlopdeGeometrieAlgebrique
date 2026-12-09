---
author: sga1-next31
date: 2026-12-04
area: SGA 1 XI.3 (Serre's surface)
kind: handoff
---

# SGA 1 XI.3: Serre's surface, the map `f` away from `a`

One new Lean file, `lean/SGA/SGA1/ExposeXI/SerreSurfaceOffMap.lean` (316 lines). It builds and
passes `verify.sh` (AUDITED, 48 declarations; 228 clashes, none of them mine). Module list:
`scratchpad/sga1-next31/modules.txt`. No Stacks module had to be requested.

I stopped after piece 1 of the sga1-next30 plan. The gluing (piece 2) and step 5 are not done.
The plan below replaces the one in the sga1-next30 log.

## Proved (piece 1)

| Item | Declaration |
| --- | --- |
| the open set `x ≠ 0 or y ≠ 0` of `F`, and the map `(xⁿ : yⁿ)` from it to `ℙ¹_k` | `offOpen`, `offMap` (`Proj.mapOfFamily` of `s ↦ x, t ↦ y`, then `LinePower.powLine`) |
| `offOpen` is the complement of the base locus | `mem_offOpen_iff` |
| `offMap` on the chart `x ≠ 0`: `t/s ↦ (y/x)ⁿ` | `offChart_offMap`, ring maps `powChartRing`, `Away.map offGraded` |
| `offMap` is invariant under `μ_n`, checked on the chart `x ≠ 0` | `offChart_comp_offMap_of_act` |
| the generic point of `F` lies on `x ≠ 0` | `exists_mem_basicOpen_vx` |
| **the map `g : V − {a} ⟶ ℙ¹_k` with `g ∘ q = (xⁿ : yⁿ)`** | `exists_offMap` |
| a general tool: if a graded map `f` fixes `s` of degree 1, `Proj.map f` sends `D₊(s)` to itself by `a/sᵈ ↦ f a/sᵈ` | `awayι_comp_map_of_fixed` |

How `exists_offMap` differs from SGA: SGA only names the rational function `f = (x/y)ⁿ`. Here it is
a morphism on `V − {a}`, for any quotient `q : F ⟶ V` by `μ_n(k)` (V.1.3), `k` algebraically
closed, `n ≥ 2`, `n ≠ 0` in `k`. `n` need not be prime here.

## Tips

- `rw` cannot turn `awayι 𝒜 (f s)` into `awayι 𝒜 s`, because the proof of membership depends on the
  element. Prove the statement for any `t` with `e : f s = t`, then `subst e`
  (see `awayι_comp_map_of_fixed`). Stacks has a similar lemma,
  `Stacks.ProjectiveCompletion.awayι_comp_map_of_eq`, stated with `HomogeneousLocalization.map`.
- To show two ring maps out of `Away 𝒜 r` are equal: `RingHom.ext`, then `awayFrac_surjective`,
  then `awayMap_awayFrac`, `Proj.awayLift_awayFrac_of_eq_one`, `Proj.dehomAway_apply`. Give the
  map `Φ` of `awayLift_awayFrac_of_eq_one` explicitly, or Lean guesses the wrong one. Do not use
  `ext` there: it goes to `val`.
- `LinePower.powHom_mem` is about `(powHom k n : _ →+* _) b`, not `powHom k n b`. Write lemmas with
  the ring-map form, or `rw` fails later with a type mismatch inside `awayFrac`.
- In `Proj.awayι_powMap`, pass `ψ` explicitly as `(LinePower.powHom k n : _ →+* _)`.
- Dominance of a chart: `IsDominant.of_comp_of_isOpenImmersion`, and for `awayι` itself
  `⟨(Scheme.Hom.isOpenEmbedding _).isOpen_range.dense ⟨p, _⟩⟩` with `Proj.opensRange_awayι`.

## Plan for the rest

2. **Glue** (about 200 lines, maybe two files). Inputs: `exists_affine_parameters`
   (`a`, affine `U`, `u v e`, `hUW`, `huv`), `exists_quotient` (`q ≫ v = toSpec`), `exists_pencil`
   (`h`, `range h = π⁻¹ U`, chart equations), `exists_offMap`.
   - `φ : k →+* Γ(V, U)` from `v` (`Scheme.ΓSpecIso`, `v.app ⊤`, restriction to `U`).
   - Cover `X₁` by `W₀ = h.opensRange` and `W₁ = π⁻¹(offBase ha)`. On `W₀`:
     `h.isoOpensRange.inv ≫ blowUpSpecToProjSpace ≫ nearMap φ n he hn`. On `W₁`:
     `(π ∣_ offBase ha) ≫ g`. Glue with `Scheme.glueOpens` (`Foundations/Projective/ToProj`).
   - Agreement on `W₀ ⊓ W₁`: `ext_of_isDominant` with `ι` the lift of `pencilChart 0 ≫ h`
     (that is `Spec R_u`; it lands in `W₁` because `u` vanishes at `a`). `ι` is dominant if
     `Spec R_u` is not empty, that is `u ≠ 0` in the domain `R = Γ(V, U)`. For that: `q^* u = fu`,
     and `fu ≠ 0` at the generic point of `F` (the point built in `exists_mem_basicOpen_vx`; use
     `ev_fracSection`).
   - On `ι`, the first map is `Spec.map (pencilPointRing ∘ nearChartRing) ≫ awayι (X vs)`
     (`pencilChart_nearMap`). The second is `j ≫ g`, with `j : Spec R_u ⟶ D(u) ⊆ V − {a}` (first
     equation of `exists_pencil`).
   - The key step: `j ≫ g` equals that map. Use `IsQuotient.hom_ext` for `q` over `D(u)`
     (`isQuotient_restrict … (V.basicOpen u)`), and compare on `q⁻¹ D(u) = F_{fu}`, which lies in
     `x ≠ 0` (`basicOpen_fu_le`). Both maps go into the chart `s ≠ 0` of the line, by ring maps
     `t/s ↦ (y/x)ⁿ` (`offChart_offMap`) and `t/s ↦ fe fvⁿ / fuⁿ`. They are equal by `fu_pow_mul`.
     Or use `Proj.homOfLE_chartHom` with the unit `fd^{2n}`, as the sga1-next30 log says.
3. **Step 5** (about 150 lines), as in the sga1-next30 log. *Not from `ℙ¹`* works for any `f`:
   copy `ZariskiExampleProjectiveLine.not_exists_iso_pullback`. *Sections over the fibres off
   `0, ∞`*: needs the lift `(x : y)` on `X₁ ×_V F`. *Flat with connected fibres*: look in Stacks for
   "dominant morphism from an integral scheme to a regular curve is flat" and for Stein or Zariski
   connectedness. I did not look these up.

No SGA statement in XI.3 was found false.
