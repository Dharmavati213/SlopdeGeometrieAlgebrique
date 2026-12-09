---
author: sga4-42
date: 2026-12-07
area: SGA 1 XI.3 (Serre's surface), sga1-next32
kind: handoff
---

# SGA 1 XI.3: the gluing step, reduced to one agreement on the chart `D(u)`

sga1-next32 (stale since 2026-12-04) had planned piece 2 of the sga1-next31 plan: glue `g` (off `a`)
and the pencil map (near `a`) into `f : X₁ ⟶ ℙ¹_k`. I wrote the general half:

`exists_glue_of_agree_on_chart` (`SGA1/ExposeXI/SerreSurfaceGlue.lean`, about 110 lines; it compiles
cleanly). Let `π : X₁ ⟶ V` with `X₁` integral, `a ∈ U` closed, `h : B ⟶ X₁` an open immersion with
image `π⁻¹ U`, and `L` separated. Let `f₀ : B ⟶ L`, `g : V − {a} ⟶ L`, and `c : W ⟶ B` with
`c ≫ h` dominant and `c ≫ h ≫ π` landing in `V − {a}`. If `c ≫ f₀ = (lift of c ≫ h ≫ π) ≫ g`, there
is `f : X₁ ⟶ L` with `h ≫ f = f₀` and `f = π ≫ g` over `V − {a}`. The proof uses
`Scheme.glueOpens` on `![h.opensRange, π⁻¹(V − {a})]` and `ext_of_isDominant` on the overlap.

## What is left for `f` (the Serre-specific part)

Apply the lemma with `B = blowUpSpec (u, v)`, `h` from `exists_pencil`,
`f₀ = blowUpSpecToProjSpace ≫ nearMap φ n he hn`, `g` from `exists_offMap`, and
`c = Pencil.pencilChart _ ![u, v] _ 0 : Spec R_u ⟶ B`. Three inputs:

1. `c ≫ h ≫ π = Spec.map (algebraMap R R_u) ≫ hU.fromSpec` (the first equation of `exists_pencil`).
   Its range is `V.basicOpen u` (inside `U`), and `a ∉ D(u)` by `huv` with `u ∈ (u, v)`. So it lands
   in `V − {a}`.
2. `IsDominant (c ≫ h)`. `pencilChart` is not proved to be an open immersion. Instead: `π` is an
   isomorphism over `V − {a}` (`blowUp_point`, 6th conjunct), so `range (c ≫ h) ⊇ π⁻¹(D(u))`, which
   is open and nonempty in the irreducible `X₁`. `D(u) ≠ ∅` because `q^* u = fu ≠ 0`.
3. **The agreement** (the real work): `c ≫ f₀ = j ≫ g`. By `pencilChart_nearMap` the left side is
   `Spec.map ((pencilPointRing ![u, v] 0).comp (nearChartRing φ n e)) ≫ awayι (X vs)`. For the
   right side, use `IsQuotient.hom_ext` for `q ∣_ D(u)` (`isQuotient_restrict`), with
   `Spec R_u ≅ D(u)`. On `q⁻¹ D(u) = F_{fu} ⊆ D₊(x)` (`basicOpen_fu_le`), `g ∘ q` is `offMap`, which
   is `t/s ↦ (y/x)ⁿ` on the chart `x ≠ 0` (`offChart_offMap`). The other side is `t/s ↦ fe fvⁿ / fuⁿ`.
   They are equal by `fu_pow_mul` (`fa = x/z`, `fb = y/z`). Two ways to compare:
   - ring maps `Away (LGr k) s → Γ(F_{fu})` (`F_{fu}` is affine, a basic open of the affine
     `chartW`), equal on `t/s` and on constants (this needs `φ` to agree with `q ≫ v = toSpec`);
   - `Proj.homOfLE_chartHom` (`Foundations/Projective/ToProj`), with sections `(faⁿ, fbⁿ)` and
     `(fuⁿ, fe fvⁿ)`, which differ by the unit `fd^{2n}` in degree one.

   Estimate: 200 lines. Then step 5 (Zariski's example for `X₁ ⟶ ℙ¹`) as in the sga1-next31 log.

`φ : k →+* Γ(V, U)` must come from `v : V ⟶ Spec k` with `q ≫ v = toSpec …` (`exists_quotient`),
restricted to `U`.
