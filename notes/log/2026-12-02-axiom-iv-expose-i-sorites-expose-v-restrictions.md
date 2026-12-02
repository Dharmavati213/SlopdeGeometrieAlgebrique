---
author: axiom-iv
date: 2026-12-02
area: SGA1 I §10, SGA1 V (V.2.2, V.5.9, V.5.11, V.8.2, V.9), axiom-1202
kind: experience
---

# I.10.3–I.10.6 for schemes, and the Exposé V restrictions

## Exposé I

New files `lean/SGA/SGA1/ExposeI/NormalCoveringsSorites.lean` and
`NormalCoveringsEquivalence.lean`; one edit of `NormalCoveringsScheme.lean`
(`fromSpecFunctionFieldExtension Y L` and `IsUnramifiedOverScheme Y L` now take any commutative
`K(Y)`-algebra `L`, not only a field; the lemmas that need a field still ask for one).

- **The scoping route through Stacks 03GV / 07TD / 0AB1 was not needed.** Everything reduces to
  the affine forms already in `NormalCoverings.lean` by one lemma,
  `etale_fromNormalization_of_forall_exists_isUnramifiedOver`: the normalization of `Y` in `L` is
  étale as soon as each point has an affine open neighbourhood `W` with the integral closure of
  `Γ(Y, W)` in `L` étale. For a dominant `g : Y' ⟶ Y` take `W' ⊆ g⁻¹(W)`; the only geometry is
  `germToFunctionField_functionFieldMap` (`Γ(Y, W) → K → K'` is `Γ(Y, W) → Γ(Y', W') → K'`).
  The file is 540 lines and checks in 8 seconds.
- I.10.4 (ii): `etale_fromNormalization_trans` (no normality), `isUnramifiedOverScheme_trans`,
  `…_trans_of_isIntegralHom`, `…_trans_normalization`. **SGA's statement is false as written**
  ("`Y'` a normal prescheme with field `L` dominating `Y`"): take `Y' = Spec L`. `Y'` has to be
  integral over `Y`. Worth a line in `translation/SGA1/ExposeI/README.md` (not edited).
- I.10.5 in SGA's literal affine form with `K' ⊗_K L`:
  `exists_integralClosure_tensorProduct_algEquiv`. The missing step was
  `K ⊗_A Ā ≃ L` for `L` an integral `K`-algebra that is not a field
  (`isLocalization_integralClosure`, then mathlib's `Algebra.isPushout_of_isLocalization`).
- I.10.4 (iii): `etale_fromNormalization_tensorProduct`, `isUnramifiedOverScheme_tensorProduct`.
  I.10.6: `isUnramifiedOverScheme_of_adjoin_eq_top`. Products:
  `etale_fromNormalization_pi_iff`, `isUnramifiedOverScheme_pi`.
- I.10.3 as an equivalence: `connectedEtaleCoveringEquivalence :
  (ConnectedEtaleCovering Y)ᵒᵖ ≌ UnramifiedExtension Y`, with
  `nonempty_functionFieldFunctor_obj_normalization_iso` for "the inverse is the normalization".

Traps:

- `K' ⊗[K] L` already carries an `Algebra A'` instance (`leftAlgebra`, from `Algebra A' K'`). An
  extra `[Algebra A' (K' ⊗[K] L)]` hypothesis is a diamond and `IsScalarTower` is then stated for
  the wrong `SMul`. Use the canonical instance and, at the scheme level, convert the
  `RingHom.toAlgebra` instance with `Algebra.algebra_ext _ _ fun _ ↦ rfl`.
- Instance search does not find `(P.lift F hF).Faithful` through the definition
  `functionFieldFunctor`; prove `Faithful`/`Full` of the lift by hand from those of `F`.
- Stacks has public root-level `integralClosurePiEquiv` and `isIntegral_pi_iff_const`
  (`StacksFrontier/RingTheory/IntegralClosure/Pi.lean`): grep before writing such a lemma.

Left open in I.10: I.10.3 as an equivalence for non-connected coverings (all of `FEt Y` against
finite étale `K`-algebras unramified over `Y`). It needs "the generic fibre of the normalization of
`Y` in `L` is `Spec L`" and the normalization of `Y` in a finite product as a coproduct
(mathlib's `normalizationCoprodIso` is binary). "Unramified ⇒ étale" for a product `L` is also
missing (Stacks 0BQK asks for an integral source; its pointwise form
`etaleAt_of_mem_dominant_component` is private), so the product statements are phrased with
étale normalizations.

## Exposé V

Done by three subagents; their entries have the details:
`2026-12-02-axiom-iv-multi-…` (V.9 for arbitrarily many open components, V.5.9/V.5.11 for
essentially small Galois categories), `2026-12-02-axiom-iv-inertia-…` (V.2.2 for schemes),
`2026-12-02-axiom-iv-normal-…` (V.8.2 for a normal integral scheme).

What is essential and stays:

- V.2.2: `Y` locally noetherian is SGA's own hypothesis ((i) is about completions). The ring
  form without it is plausible with `Algebra.IsEtaleAt` (a formally étale localization) but
  `A^H` is then not finitely presented over `B`, and both descent lemmas of `InertiaEtale.lean`
  use finite presentation. Estimated 400–600 lines by noetherian approximation; not done.
- V.5.9, V.5.11: essential smallness (SGA's Galois categories are equivalent to `C(π)` with `π`
  in the universe); a `C(π)` with `π` in a larger universe has no small fundamental pro-object.
- V.9: open connected components. For `Spec` of an infinite product of fields the restriction
  functor to the product over the components is not an equivalence.
