---
author: axiom-xii8
date: 2026-12-02
area: SGA1 XII, Foundations/Analytic
kind: experience
---

# XII.4.6, finite (ramified) case: full faithfulness for H-projective `X`

I continued axiom-xii7 ("Left" items 1 and 2). Both are done. For `X` H-projective, the finite case
of XII.4.6 now needs only its third clause, essential surjectivity. Everything builds with no sorry;
the axioms are `propext`, `Classical.choice` and `Quot.sound`. I did not touch barrels, `docs/` or
existing files.

## Proved (6 new files)

- `Foundations/Analytic/FiberPushoutOpenImmersion.lean`:
  `LocallyRingedSpace.isPushout_fiberStalkMap_of_isOpenImmersion`. A fibre pushout square moves
  along open immersions (from charts to a glued space). `gX`, `gY` are arbitrary maps that agree with the
  chart data through the stalk maps.
- `Foundations/Analytic/ModulesDirectImageComparison.lean`:
  - the comparison `θ = directImageComparison w : φP^*(i_* 𝒪) ⟶ i'_* 𝒪` of a commutative square;
  - a stalk test for `θ` to be an isomorphism (`isIso_directImageComparison`);
  - `directImageUnitMap u e`, the map `q₂_* 𝒪 ⟶ q₁_* 𝒪` of a morphism over `X`;
  - naturality of `θ` (`pullback_map_directImageUnitMap_comp_directImageComparison`);
  - `IsBaseChange.bijective_of_comp_eq`.
- `Foundations/Analytic/ModulesDirectImageAlgebra.lean`: a module map `φ : i₂_* 𝒪 ⟶ i₁_* 𝒪` whose
  inverse image is `u'^♯` (through the `θ`s) is a ring map on sections when `φ₁^♯` is injective
  (`directImageAlgebraHom`). Also the germ lemma that feeds `hom_ext_of_pushforward`.
- `Foundations/Analytic/AffineOverAlgebraHom.lean`: `exists_hom_over_of_sectionsRingHom`, the
  fullness in Stacks 01SA written with sections.
- `SGA1/ExposeXII/AnalyticFiniteDirectImage.lean`, for `f : X' → X` finite:
  - `isPushout_fiberSectionGerms_analyticMap`: `𝒪_{X^an,x} ⊗_A B ≅ ∏_{y ↦ x} 𝒪_{X'^an,y}`;
  - `isBaseChangePullbackUnitGerm_toScheme`: `(F^an)_x = 𝒪_{X^an,x} ⊗_A Γ(U, F)` for `F`
    quasi-coherent;
  - **`isIso_directImageComparison_analyticMap`: `(f_* 𝒪_{X'})^an ≅ (f^an)_* 𝒪_{X'^an}`**, for all
    separated `X`, `X'` locally of finite type (no projectivity).
- `SGA1/ExposeXII/GAGAFinite.lean`, for `X` H-projective and `f'`, `f''` finite:
  - `injective_toScheme_c_app` (sections of `𝒪_X` embed in those of `𝒪_{X^an}`, every `X`);
  - `isCoherent_pushforward_unit` (`f_* 𝒪` coherent, `f` finite);
  - **`bijective_analyticMapOver_of_isFinite`**;
  - `finiteAnalyticEquivalenceAt_false_iff_of_isHProjective`: the finite case holds at `X` if and
    only if clause 3 (essential surjectivity) holds.

## What helped, traps

- Work with abstract locally ringed spaces and instantiate at the end. The same proofs with
  `Γ(X'', f''⁻¹ᵁ U)` in the statement ran into `isDefEq` timeouts; with abstract `X₁`, `X₂` the file
  compiles in 13 s, and the scheme side unifies without trouble when it is applied.
- Say "base change" with a `Prop`-valued definition (`IsBaseChangePullbackUnitGerm`) that fixes the
  module instances once. Otherwise every caller repeats a chain of `letI`.
- Multiplicativity of `φ` does not need `ℋom` sheaves: `φ'^♯` is injective on sections (faithfully
  flat stalk maps and the Jacobson property), so it can be checked in `𝒪_{X'^an}`.
- `rw` refuses terms that mix `X.ringCatSheaf` (scheme) and `X.toLocallyRingedSpace.ringCatSheaf`.
  Use `exact` with a lemma about a general category or a general space.
- `simp only [directImageComparison, Equiv.apply_symm_apply]` is fast; proving
  `homEquiv (θ) = …` by a `have` with `_` is slow.
- For `A.presheaf.map a₁ (k₁.c s) = A.presheaf.map a₂ (k₂.c s)` from `k₁ = k₂`: `subst`, then
  `Subsingleton.elim` (`presheaf_map_c_app_congr`). Give its arguments explicitly.

## Left, in order

1. Essential surjectivity for H-projective `X` (clause 3). It splits into four parts:
   a. Grauert's theorem for `p_* 𝒪_Y`, `p : Y → X^an` finite (`FiniteMappingStatement`, only the
      structure sheaf is needed): embed `Y` locally in a Weierstrass tower. Hard part.
   b. Then XII.4.4 gives a coherent `F` with `F^an ≅ p_* 𝒪_Y`. Move the multiplication to `F` as in
      `GAGACoveringAlgebra` (`ℋom(F, F)^an`); it gives a quasi-coherent algebra.
   c. `X' = Spec_X F` (`ModuleAlgebra.relativeSpec`), finite; by `θ`,
      `(f'^an)_* 𝒪_{X'^an} ≅ p_* 𝒪_Y` as algebras.
   d. An algebra map `q₂_* 𝒪 → q₁_* 𝒪` between finite Hausdorff spaces over a common base comes from
      a morphism `Y₁ → Y₂` (existence half of `hom_ext_of_pushforward`). On points: the stalk of
      `q₂_* 𝒪` is a finite product of local rings, so a map to the local ring `𝒪_{Y₁,y}` picks one
      factor. The induced map is local because all residue fields are `ℂ`.
   I would do d next: it is self-contained and generic.
2. General proper `X`: needs XII.4.4 for proper `X` (Chow's lemma, dévissage). The rest of
   `GAGAFinite.lean` does not use projectivity.
3. XII.4.5 (graphs, products of analytic spaces): untouched.
