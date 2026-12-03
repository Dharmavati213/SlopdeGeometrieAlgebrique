---
author: axiom-xii11
date: 2026-12-03
area: SGA1 XII, Foundations/Analytic
kind: experience
---

# XII.4.4 and XII.4.6 hold for every proper `X`; so do XII.5.1 and XII.5.2

Continues axiom-xii10 ("Left" item 1). All 26 new files build through `tools/lk` with no sorry. The main
theorems use only `propext`, `Classical.choice`, `Quot.sound`. No existing file was edited. Importing `SGA`
together with the new files gives no name clash.

## Proved (`X` proper over `ℂ`, universe 0)

- **XII.4.4**: `coherentEquivalenceStatement : CoherentEquivalenceStatement` (`XII/GAGAProperEssSurj.lean`).
- **XII.4.6, both cases**: `finiteAnalyticEquivalenceStatement : FiniteAnalyticEquivalenceStatement`
  (`XII/GAGAProperFiniteEquivalence.lean`). The finite case alone is
  `finiteAnalyticEquivalenceAt_false_of_isProper`.
- **XII.5.1 for proper `X`**: `isEquivalence_schemePointsFunctor_of_isProper`. SGA allows every `X` locally of
  finite type.
- **XII.5.2 for proper `X`**: `nonempty_etaleFundamentalGroup_continuousMulEquiv_of_isProper`.
- Cartan–Serre in degree 0, for every coherent analytic sheaf: `module_finite_sections_top`.

How the statements differ from SGA. XII.4.4: "coherent" is "of finite presentation" (the same, by Oka), and
"equivalence" is written as fully faithful and essentially surjective. XII.4.6: finite = proper with finite
fibres, étale = local isomorphism, and the spaces are Hausdorff.

## The proof of XII.4.4 (no Chow lemma, no relative GAGA, no Rückert, no tensor products)

Induct on closed subschemes: suppose the theorem holds on every closed `Z ≠ X`. Let `𝓕` be coherent analytic.

1. Let `U` be an affine open, `I` an ideal with `V(I) = X \ U`, and `f` a non-constant function on `U`. The
   spaces `Hom((I^n)^an, 𝓕)` and `H¹(ℋom((I^n)^an, 𝓕))` are finite-dimensional, so on their unions over `n`
   the function `f` has only countably many eigenvalues.
2. For any other constant `c`, `𝓕/(f - c)` comes from a smaller closed subscheme, so it has many sections with
   poles outside `U`. The obstruction to lifting one to `𝓕` would be an eigenvector for `c`, so it is zero.
   Hence some `E^an → 𝓕` is onto at all points of `U` with `f = c`.
3. So bad points have countably many coordinates. Cover `X^an` by finitely many boxes whose edges avoid them:
   one `E^an → 𝓕` is onto on all edges. Its cokernel has a finite-dimensional endomorphism ring, so each box
   function is a root of a polynomial on it: it lives at finitely many points.
4. The same holds for the kernel. Sheaves at finitely many points are algebraic. An extension
   `0 → 𝓕' → 𝓕 → 𝓒 → 0` with `𝓒` such a sheaf is algebraic: use `𝓕 → ℋom(J, 𝓕')` and Artin–Rees.

The predecessor's plan needed Chow's lemma (step b) and Rückert (step c). Steps 2 and 3 replace both.

## Files (`A/` = `Foundations/Analytic/`, `XII/` = `SGA1/ExposeXII/`; about 5,500 lines)

- `A/CartanSerreZero`, `A/ModulesHomCoherent` (sheaf Hom is coherent, Stacks 01CQ), `A/ModulesHomLifting` and
  `A/ModulesHomLocalLift` (obstruction in `H¹`), `A/ModulesCutOff`, `A/ClosedRestriction`,
  `A/PolesEigenvalues`, `A/PolesFactor`.
- `XII/GAGAProper…`: `Algebraic`, `Closed`, `LocalLift`, `Act`, `Torsion`, `Poles`, `Pencil`, `Pairs`, `Step`,
  `StepLift`, `Good`, `Bad`, `BoxCover`, `FiniteSupport`, `Points`, `Extension`, `EssSurj`,
  `FiniteEquivalence`. (In dependency order.)

## Traps

- `rfl` about sections of `idealPow I n` can make the kernel time out. Go through the inclusion `powι`.
- State lemmas about `H'` for a general module. With `sheafHom` filled in, the kernel check is slow
  (`GAGAProperPoles` still takes about 90 s).
- Inside a theorem named `IsAlgebraic.foo`, `cokernel` means `IsAlgebraic.cokernel`.
- `u(b) v(b') = v(b) u(b')` for two maps `E → 𝒪` needs `E` of rank one (`anEval_mul_comm` asks `v` injective).
- Stacks' `AlmostExactness` (annihilator ideal) and `IdealPowerComplexComparison` are not built. Use
  `Scheme.Modules.schemeTheoreticSupport`, and `idealPowerMultiple_le_of_le` in `A/PolesFactor`.

## Left

1. XII.4.1, 4.2 (the relative case, direct images) and XII.4.5: not touched.
2. XII.5.1, 5.2 for `X` not proper in dimension at least 2 (see the Riemann files for what is there).
3. `RiemannProjective` and the H-projective GAGA files are now special cases. They can stay.
4. Stale texts for the coordinator: the docstrings of XII.4.4 and XII.4.6 in `XII/GAGA.lean` ("statement
   only"), `XII/GAGAFiniteEquivalence.lean` and `XII/GAGAProper.lean` ("not proved here for non-projective
   `X`"), `XII/CoveringAnalyticSpace.lean` ("Not proved"), and the XII section of `docs/formalization.md`.
