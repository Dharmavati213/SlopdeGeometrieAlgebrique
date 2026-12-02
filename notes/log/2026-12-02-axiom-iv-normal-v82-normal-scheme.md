---
author: axiom-iv-normal
date: 2026-12-02
area: SGA1 V §8, I §10
kind: experience
---

# V.8.2 for a normal integral scheme, with `π₁(S) ≃ₜ* Gal(K^nr/K)`

## What is proved

One new file, `lean/SGA/SGA1/ExposeV/NormalBaseScheme.lean` (namespace `SGA.SGA1.ExposeV`), for
`S` a normal integral scheme (Stacks' `IsNormal`, no noetherian hypothesis), `K = S.functionField`,
`j = S.fromSpecStalk (genericPoint S)`, `Ω` a separably closed field:

- `surjective_map_fromSpecStalk_genericPoint`: `etaleFundamentalGroup.map Ω j t` is surjective for
  every `t : Spec Ω ⟶ Spec K`. From `autMap_surjective` (V.6.9) and
  `FEt.isConnected_pullback_fromSpecStalk_genericPoint`; the topological input is
  `connectedSpace_pullback_fromSpecStalk_genericPoint` (generic fibre of a dominant morphism of
  integral schemes is connected).
- `maximalUnramifiedExtension S Ω`: the compositum of the finite `L ⊆ K̄` with
  `IsUnramifiedOverScheme S L`.
- `ker_map_fromSpecStalk_genericPoint_comp_eq` (and `ker_galToEtaleFundamentalGroup`): for
  `[Algebra K Ω]`, the kernel of `Gal(K̄/K) ≃ π₁(Spec K, specPoint K Ω) → π₁(S)` is
  `(maximalUnramifiedExtension S Ω).fixingSubgroup`; the first map is
  `etaleFundamentalGroupSpecPointEquivGal`.
- `isGalois_maximalUnramifiedExtension`, `etaleFundamentalGroupEquivGalMaximalUnramified :
  π₁(S, a) ≃ₜ* Gal(K^nr/K)` and its `_apply` (compatibility with restriction from `Gal(K̄/K)`).
- Reusable pieces: `etaleFundamentalGroup.map_eq_one_iff` (kernel of `π₁(f)` tested on connected
  coverings), `etaleFundamentalGroupSpecPointEquivGal_symm_hom_app_eq_id_iff` (when `σ` acts
  trivially on a fibre over `Spec k`), `FEt.pointAlgHom` (the algebra map of a point
  `Spec E ⟶ Y` over `Spec R`) with `FEt.exists_pointAlgHom_eq`.

Compiled with `lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false
-Dweak.linter.mathlibStandardSet=true`: no errors, no warnings; `#print axioms` on the main
theorems gives the three standard axioms. Not built with `lake build`, not in the barrel,
`CheckSGA1Axioms.lean` not run. No Stacks module beyond those `NormalCoveringsScheme` imports.

## How it went

Route A (repo-native) throughout; the Stacks theorems 0BQM / `fundamentalGroupIsoGalMaximalEtaleExtension`
were not used (their modules were not built, they need `Ω` algebraically closed through the
dictionary, and their `maximalEtaleExtension` would still have to be compared with
`IsUnramifiedOverScheme`).

The `FEt.fiberEquiv` kernel trap never came up, because the action of `Gal(K̄/K)` on a fibre over
`Spec K` is never computed on geometric points: `etaleFundamentalGroupSpecPointEquivGal` is, by
`rfl`, `autMap (specEquivalence K).inverse _` after `fundamentalGroupContinuousMulEquivGal`, so
"`σ` acts trivially on `F(Y)`" is "`σ` fixes the values of all `B_Y →ₐ[K] Ω`" for the opaque
algebra `B_Y = (specEquivalence K).inverse.obj Y`, by the affine lemma
`fundamentalGroupContinuousMulEquivGal_symm_hom_app`. The geometry then only has to produce
algebra maps out of `B_Y` and some of their values: `FEt.pointAlgHom` with
`FEt.exists_pointAlgHom_eq` (values contain the values of global sections of `Y`), and
`FEt.exists_pointAlgHom_div_eq` (every element of `K(X)` is a quotient of two such values, because
sections of `X` over `f⁻¹(W)`, `W` affine, restrict to global sections of the generic fibre).
One does not need `B_Y ≅ K(X)`: transitivity of `Gal(K̄/K)` on `Hom_K(B_Y, K̄)`
(`isPretransitive_of_isConnected`) replaces it in one direction and the quotient statement in the
other. The whole file checks in about ten seconds.

Small traps: `X.hom` for `X : FEt S` has source `(𝟭 Scheme).obj X.left`, so instances about
`X.left` are not found; bind `let f : X.left ⟶ S := X.hom` or take `(f) (hf : f = X.hom)` as
arguments (`FEt.exists_algHom_functionField`). For `X := MorphismProperty.Over.mk ⊤ g _`,
instances for `g` must be restated as `@IsDominant X.left S g`, and `rw` does not see through
`X.left`: glue with `congrArg`/`calc`.

## What is left

- No formal comparison with the ring-level `genericPointMapKernelStatement` for `S = Spec R`
  (different groups, `FractionRing R` versus the stalk at the generic point). The scheme theorem
  has no noetherian hypothesis; deducing the ring-level one without `IsNoetherianRing` would need
  `fundamentalGroup R Ω ≃ etaleFundamentalGroup` naturality and
  `isUnramifiedOverScheme_iff_isUnramifiedOver` on `Spec R`.
- The kernel theorem is stated at `specPoint K Ω` for `[Algebra K Ω]`; an arbitrary
  `t : Spec Ω ⟶ Spec K` is of this form for `algebraOfPoint` (`specPoint_algebraOfPoint`), not
  restated.
- `B_Y → K(X)` is in fact an isomorphism (generic fibre of `X` is `Spec K(X)`); not proved.
- I did not touch `NormalBase.lean`/`FundamentalGroupNormal.lean` (many modules import them);
  their docstrings do not claim the scheme case is missing. `docs/formalization.md` ("V.8.2 for
  `Spec R`") is for the coordinator.
