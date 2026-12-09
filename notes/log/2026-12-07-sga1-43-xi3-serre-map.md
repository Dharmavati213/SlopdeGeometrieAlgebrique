---
author: sga1-43
date: 2026-12-07
area: SGA 1 XI.3 (Serre's surface)
kind: handoff
---

# SGA 1 XI.3: `f : X₁ ⟶ ℙ¹_k` is a morphism on the blow-up of Serre's surface

New file `lean/SGA/SGA1/ExposeXI/SerreSurfaceMap.lean` (about 530 lines). It builds without
warnings and is in the `ExposeXI` barrel. `#print axioms` gives only `propext`,
`Classical.choice`, `Quot.sound` for `exists_map` and `offBase_agree`. This finishes step 4 of the
sga1-next31 plan (the agreement left in `2026-12-07-sga4-42-xi3-glue-lemma.md`). Step 5 is open.

## Proved

| Item | Declaration |
| --- | --- |
| two ring maps out of the chart `s ≠ 0` of `ℙ¹_k` agree if they agree on constants and on `t/s` | `ringHom_ext_lineChart` |
| `Spec.map (awayToSection f) ≫ awayι f = fromSpec` of `D₊(f)` | `SpecMap_awayToSection_awayι` |
| the image of `D(r) ⊆ Spec Γ(X, U)` in `X` is `X_r` | `range_SpecMap_algebraMap_fromSpec` |
| the constants of `k` descend to `U` | `exists_cst` |
| on `x z t ≠ 0`: `(y/x)ⁿ uⁿ = e vⁿ` | `fracSection_mul_fu_pow` |
| over `D(u)`, `g` is `t/s ↦ e vⁿ/uⁿ` | `offBase_agree` |
| **`f : X₁ ⟶ ℙ¹_k`**: `f = g ∘ π` off `a`; near `a`, the pencil `(u : v)` then `(s : t) ↦ (sⁿ : e tⁿ)` | `exists_map` |

`exists_map` assumes what `exists_blowUp` assumes: `k` algebraically closed, `n ≥ 2` with
`n ≠ 0` in `k`, `q : F ⟶ V` a quotient by `μ_n(k)` (V.1.3), and `V` smooth and proper over `k`
(this gives `X₁` integral, through `quotient_isRegular` and `blowUp_point`).

## How the agreement was done

The log of sga1-next30 proposed `Proj.homOfLE_chartHom`. I used something more direct. The test
scheme is `Spec Γ(F, D)` with `D = D₊(x z t) = D₊(x) ∩ (z t ≠ 0)`. It maps to `Spec R_u` by
`IsLocalization.Away.lift` of `q.appLE U D`, and that map is dominant because the ring map is
injective (`q.appLE` is injective by `SectionsAreInvariant`; restriction from `z t ≠ 0` to `D` is
injective because `F` is integral and `D` is nonempty). On `Spec Γ(F, D)` both maps to `ℙ¹_k` are
`Spec.map` of a ring map out of `k[s,t]_(s)`, followed by `awayι s`:

- the `g` side through `hD.fromSpec = Spec.map res ≫ Spec.map (awayToSection x) ≫ awayι x`
  (`IsAffineOpen.map_fromSpec`, `SpecMap_awayToSection_awayι`) and `offChart_offMap`;
- the near side through `pencilChart_nearMap`.

The two ring maps agree on constants (both are `c z / z`) and on `t/s` (after multiplying by the
unit `uⁿ`, both are `e vⁿ`). Every value is a `Proj.fracSection`, and the identity is checked
pointwise in the localizations (`Proj.section_ext`, `Localization.mk_eq_mk_iff`).

That `pencilChart 0 ≫ h` is dominant (an input of `exists_glue_of_agree_on_chart`): `π` is an
isomorphism over `D(u)` (`blowUp_point`). So the image of the chart contains `π⁻¹ D(u)`, which is
open and nonempty in the irreducible `X₁`. It is nonempty because the generic point of `F` lies
over `D(u)` (`agreeOpen_le_preimage_basicOpen`).

## Tips

- `IndexedProjectiveSpace.X_mem_grading vs` with the ring left implicit made the elaborator loop
  (a whnf timeout at 200000 heartbeats) whenever the expected type still had metavariables. Write
  `X_mem_grading (R := k) vs` everywhere.
- `rw` with a lemma whose implicit degree is `(1 * n) • 1` against a goal built from
  `pow_mem_graded (1 * n)`: the exponent and the degree differ syntactically (`x^(1*n)` against
  `x^((1*n)•1)`). State the lemma with separate exponent and degree (`m`, `d`, with `m = n`,
  `d = n`) and `subst` both.
- `congr 2` on `Spec.map (ofHom a) ≫ ι = Spec.map (ofHom b) ≫ ι` stops at `ofHom a = ofHom b`.
  Use `congrArg (fun ψ ↦ Spec.map (CommRingCat.ofHom ψ) ≫ ι)`.
- For points of `(f ⁻¹ᵁ W).toScheme` built by hand, `rw [morphismRestrict_base_coe]` fails on a
  coercion mismatch (`↥(f ⁻¹ᵁ W)` against `↥↑(f ⁻¹ᵁ W)`); `erw` works.

## What is left in XI.3 (step 5, about 250 lines)

SGA: `X₁` is a nonsingular projective surface, `k(X₁)` is a regular extension of `k(f)`, and
`div f` is divisible by `n`. So the normalization `X₁'` of `X₁` in `K(f^{1/n})` is étale over
`X₁`, trivial on the geometric fibres off `0, ∞`, and not from `ℙ¹`. Here `X₁' = X₁ ×_V F` (the
pullback of `q`). Pieces:

1. *Not from `ℙ¹`*: a covering from `ℙ¹_k` is trivial (`ℙ¹` simply connected), so `q` would have
   a section over `V − {a}`, and `F − (x = y = 0)` is connected. Copy
   `ZariskiExampleProjectiveLine.not_exists_iso_pullback`.
2. *Trivial on fibres off `0, ∞`*: on `f⁻¹(ℙ¹ − {0, ∞})`, `x/y` is an `n`-th root of `f`, which
   splits the pullback of `q`.
3. *`f` flat with geometrically connected fibres*: flatness from "dominant onto a regular curve";
   connectedness from `f_* 𝒪 = 𝒪` or from the regularity of `k(X₁)/k(f)` (SGA's argument with
   the plane curve `Tⁿ + Zⁿ + (1 + gⁿ)Uⁿ = 0`). Not looked up in Stacks yet.
