---
author: axiom-xiii38
date: 2026-12-04
area: SGA1 XIII §§3, 4
kind: handoff
---

# XIII 3.4 b) by limits, and 4.4 at separably closed points

Four new files, 719 lines: two in `lean/SGA/Foundations/`, two in `lean/SGA/SGA1/ExposeXIII/`. All four build and pass `verify.sh`. No existing Lean file was
edited. I edited three rows of `notes/topics/sga1-open-items.md` (3.5, 4.4 and 4.7), and one part of the 2.1.3 row (the plan for 2.8/2.9). The module list is in the
scratchpad: `axiom-xiii38/modules.txt`.

## What is proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| 3.4 | both cases, as SGA states them | `fieldLocalAsphericityStatement` | `ExposeXIII/FieldLocalAsphericityLimit` |
| 3.4 b) | a coherent scheme over a field | `isUniversallyLocallyOneAspherical_of_field_of_desingularizable` | `ExposeXIII/FieldLocalAsphericityLimit` |
| — | a limit of `1`-aspherical affine schemes is `1`-aspherical | `isOneAspherical_of_isLimit` | `ExposeXIII/FieldLocalAsphericityLimit` |
| EGA IV 18.8 | the strict localization of a limit is the limit of the strict localizations | `Scheme.Hom.isLimitStrictLocalizationCone` | `Foundations/StrictLocalizationOfLimit` |
| SGA 4 XV 1.3 | local acyclicity passes to limits; also "universally" | `Scheme.Hom.IsLocallyAcyclicFor.of_isLimit`, `Scheme.Hom.IsUniversallyLocallyAcyclicFor.of_isLimit` | `Foundations/Etale/LocalAcyclicityLimit` |
| 4.4, first part | at geometric points with values in a separably closed field, as SGA states it | `isProLExact_of_isProper_of_flat_of_isSepClosed` | `ExposeXIII/ProperHomotopySequenceSepClosed` |

Useful for others:

- `Scheme.Hom.strictLocalizationHom h ξ₁ ξ₂ e`: the map of strict localizations along `h`, when `ξ₁ ≫ h = ξ₂` holds only up to a proof. It avoids `eqToIso`
  transports. `eq_strictLocalizationHom` is its uniqueness.
- `Scheme.pullbackConstDiagram`, `Scheme.isLimitPullbackConstCone`: if `X` is the limit of the `Gᵢ` over `B`, then `X ×_B T` is the limit of the `Gᵢ ×_B T`.
  This comes from mathlib's `isLimitOfIsPullbackOfIsConnected`.
- `exists_covering_of_section_of_field`: Stacks 0C0J at a point of `S` with values in any field.

## How the statements differ from SGA

- **3.4**: the hypothesis on resolution is asked for integral schemes only, as everywhere in §3. This is weaker than SGA's hypothesis, so the theorem is
  slightly stronger. There is no other difference.
- **4.4, first part**: no difference.
- **The limit theorems** put no hypothesis on the transition maps.

No mistake in SGA was found. No open row was already done under another name. (I checked 3.4 b), 2.8/2.9 for non-constant sheaves, 4.4, 4.7.4, 5.3 and 5.4.)

## How it works

1. **The strict localization of a limit.** Let `A` be the colimit of the rings `𝒪^{sh}_{Xᵢ, x̄ᵢ}`. Then:
   - `A` is a local ring. Its non-units are the elements whose value at the point `A → Ω` is `0`.
   - `A` is henselian: a polynomial over `A` comes from one ring of the diagram, and that ring is henselian.
   - Its residue field is separably closed, for the same reason.
   So the values of the point of `𝒪^{sh}_{X,x̄}` lie in the image of `A → Ω`. By the universal property of the strict localization
   (`existsUnique_lift_strictLocalization`), `A` and `𝒪^{sh}_{X,x̄}` map to each other, and both composites are the identity. No stalks of limits are needed.
2. **Milnor fibres of a limit.** The Milnor fibre of `X ⟶ S` is the pullback of `Spec 𝒪^{sh}_{X,x̄}` along `t̄`. So it is the limit of the Milnor fibres of the
   `Xᵢ ⟶ S`, by step 1 and `isLimitOfIsPullbackOfIsConnected`. For "universally", a base change of `X` is the limit of the base changes of the `Xᵢ`.
3. **`1`-aspherical limits.** The limit is connected (Stacks' `preconnectedSpace_of_isLimit`) and not empty. A Galois covering of the limit with group an
   `L`-group comes from a Galois covering of one `Eᵢ` with the same group (`ExposeX.exists_liftsEndos_of_isLimit`), and that covering is trivial. This is
   the argument of `SGA4/ExposeXVI/AsphericalLimits`, which SGA 1 cannot import, so it is written again.
4. **3.4 b)** as in SGA: `X` is the limit of schemes of finite presentation over `k` (Stacks 09MV, `exists_isLimit_finitePresentation`). Each of them is
   universally locally `1`-aspherical by 3.4 a).
5. **4.4 at separably closed points.** The section over the fibre at `s` pulls back to the fibre at an algebraic closure of the field of `s`. Then the
   existing proof works.

## What is left, with a first step for each

| Item | First step | Lines |
| --- | --- | --- |
| 2.8/2.9 for non-constant tame sheaves, any base | the plan is now in the 2.1.3 row of `sga1-open-items.md`: bring the tame covering down to a noetherian model, using Abhyankar's lemma to describe tameness by finite étale coverings | 700 |
| 4.7.4 without "`U` retrocompact" | it is not 50 lines: `bijective_constantRestrict_of_isPullback` and `exists_etale_section_of_hasSections` both need `j` quasi-compact | 300 |
| 4.4, third part, flat `Z` | as the row says | 200 |
| 5.4, tameness over the local ring | at a maximal point of the divisor in a geometric fibre, only one `fᵢ` vanishes; then `isTamelyRamifiedAlong_kummerAlgebra` applies, after comparing the stalk of the geometric fibre with a localization | 250 |
| 5.3, the group | the Kummer tower (`KummerUniversalCovering`) gives the universal tame covering; the group is the limit of the `∏ μ_{nᵢ}` | 300 |
| 2.1.6 second sequence, 4.5.2 twisted, remark b), 2.12 in other universes, appendix II, 2.11 in Lean, 4.6 in char. `p`, all stack rows, 3.1 2) | not started; the plans in the rows still hold | — |

## Lean lessons

- In a `def` whose value is data (here `IsLimit`), `obtain` from an `∃!` fails ("cases failed", large elimination). Use `.exists.choose` and `.choose_spec`.
- `rw [Functor.const_obj_map]` fails in naturality goals ("not type-correct under implicit transparency"). `simp only [Functor.const_obj_obj,
  Functor.const_obj_map, Category.id_comp]` works.
- Inside `namespace AlgebraicGeometry.Scheme.Hom`, `residue` means `Scheme.residue`. Write `IsLocalRing.residue` and `IsLocalRing.residue_surjective`.
- `Ω[X]` failed to parse in a Foundations file that imports Stacks. Write `Polynomial Ω`.
- Rewriting with `hg : Spec.map α ≫ g = ξ` fails when the type of `α` mentions `ξ` ("motive is not type correct"). Go through a `calc` that rewrites
  `Spec.map α ≫ g` instead.
- An instance on `D.obj i` for a diagram defined by `rightOp ⋙ Scheme.Spec` is not found from `Spec _`. Give it with `inferInstanceAs`. The affine-pullback
  instance is `Scheme.Pullback.isAffine_of_isAffine_isAffine_isAffine`.
