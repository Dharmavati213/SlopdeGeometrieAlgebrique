---
author: axiom-x2
date: 2026-12-02
area: SGA1 X.2.10, X.2.11, X.2.13 (hyperplane form); X.1.6, X.2.5, X.2.7, X.2.8, X.2.9 (char p)
kind: experience
---

# X.2.10–X.2.11 and X.2.13 in SGA's hyperplane form, including non-finite `g`

## What is proved

Two new files, both compile without errors or linter warnings
(`-DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true`),
built with `lake build`; `#print axioms` gives the three standard axioms. Not in the barrels.

`lean/SGA/SGA1/ExposeX/LefschetzHyperplane.lean`: `ℙʳ_k = Proj k[T₀, …, T_r]` (the repo's
`projectiveSpaceOfRing`), `H = Stacks.ProjectiveSpace.hyperplane l` (zero scheme of the section of
`𝒪(1)` given by a linear form, Stacks 089Z), `Y = pullback g H.subschemeι`.
- General: for `g : X ⟶ P` affine and `s` a section of an ample invertible `L` on `P`,
  `X ×_P Z(s) = Z(g^*s)` (Stacks 0B6Y + `IdealSheafData.comapIso`) and `g^*L` is ample, so
  `fullyFaithful_pullback_fst_zeroScheme` (0ELC) and `isEquivalence_pullback_fst_zeroScheme` (0ELE).
- For `g` affine (e.g. finite): `fullyFaithful_pullback_hyperplaneSection`,
  `connectedSpace_hyperplaneSection`, `surjective_map_hyperplaneSection` (X.2.10),
  `connectedSpace_pullback_hyperplaneSection` (X.2.11) with `dim X ≥ 2`;
  `isEquivalence_pullback_hyperplaneSection`, `connectedSpace_and_bijective_map_hyperplaneSection`
  (X.2.13) for `X` with regular local rings, `dim X ≥ 3`.
- X.2.13 in SGA's form (`g` a `k`-immersion): `isAffineHom_of_isImmersion`,
  `connectedSpace_and_bijective_map_hyperplaneSection_of_isImmersion`.

`lean/SGA/SGA1/ExposeX/LefschetzHyperplaneStein.lean`: X.2.10–X.2.11 for **every** `k`-morphism
`g` with SGA's hypothesis `dim g(X) ≥ 2` (`topologicalKrullDim (Set.range g)`), `k` any field:
`connectedSpace_hyperplaneSection_of_range`, `connectedSpace_pullback_hyperplaneSection_of_range`,
`surjective_map_hyperplaneSection_of_range`. Proof by Stein factorization `X → Z → ℙʳ` (not
SGA's Bertini argument): `Z` normal (`isNormal_normalization`, via `isIntegrallyClosed_sections`
for arbitrary nonempty opens), finite over `ℙʳ` with image `g(X)` (`topologicalKrullDim_range_le`),
so the finite case applies to `Z`; then `X ×_ℙ H → Z ×_ℙ H` is closed, surjective, with connected
fibres (Zariski, `connectedSpace_pullback_of_isIso_app_of_isImmersion`,
`connectedSpace_of_isClosedMap`). Covers `X'` are normal integral with the same image; π₁
surjectivity from X.2.11 by `autMap_surjective`.

## What was easy, what was not

Much less friction than expected: every Stacks module needed was prebuilt, and the two zero
schemes (`AlgebraicGeometry.zeroScheme`, `Stacks.Divisors.zeroScheme`) are abbrevs with the same
body, so `Stacks.Divisors.zeroScheme_pullback` applies to the former through a type ascription;
`Scheme.Modules.pullback` (not `modulePullback`) is the pullback to use, since
`Scheme.Modules.isAmple_pullback_of_isAffineHom` + `PowerFamilyBridge.modulesIsAmple_iff_isAmple`
give ampleness in `Stacks.Ample.IsAmple` for it. `MorphismProperty.Over.pullbackComp f g fg hfg`
takes an arbitrary `fg = f ≫ g`, which transports full faithfulness along `comapIso` cleanly.
Useful Stacks lemmas found: `exists_germToFunctionField_eq_of_forall_mem_range` (sections =
⋂ stalks in the function field), `Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap`.
Name clash avoided: `SGA.SGA1.ExposeX.connectedSpace_pullback_of_isIso_app` already exists
(`CoveringOfBase`).

## Not done, and what it needs

- **X.1.6** (homotopy sequence with π₀): needs π₀ as pointed sets, the identification
  `π₀(X̄_y) = Y'_ȳ` for the étale Stein factor `Y'` (X.1.2 is proved), X.1.4 for `X → Y'`, and
  "image of `π₁(Y'_{b'}) → π₁(Y)` = stabilizer of `b'`". Not short.
- **X.2.5, X.2.7, X.2.8**: remarks. The positive content of X.2.5 (isomorphism for smooth `f` in
  residue characteristic 0) is already `exists_bijective_of_tameSpecialization`. The
  counterexamples (degenerating elliptic curves, abelian schemes in char p, X.2.8's elliptic
  curves) need π₁ of nodal/cuspidal curves and of elliptic curves in char p; X.2.7 is a
  meta-remark.
- **X.2.9 in char p**: a route exists from proved pieces, universe 0 only: lift a curve to a
  complete DVR of char 0 (III.7.4, `smoothProperCurveLiftStatement`), specialize
  (X.2.4, `specializationSurjectiveStatement`), char-0 theorem
  (`isTopologicallyFG_etaleFundamentalGroup_of_charZero`), then
  `topologicallyFiniteStatement_of_curve`. Missing glue: (a) a complete noetherian local `A` of
  char 0 with `ResidueField A ≅ k` (Witt vectors: completeness instance); (b) a normal proper curve
  over algebraically closed `k` is `SmoothOfRelativeDimension 1`; (c) `GeometricallyConnected` of
  the lift (`Γ(𝒳, 𝒪) = A` from X.1.2 and connectedness of `X₀`, then
  `geometricallyConnected_of_isIso_app`); (d) `π₁(X₀) ≅ π₁` of the special geometric fibre and
  base-point independence of `IsTopologicallyFG`; (e) image of a topologically f.g. group under a
  continuous surjection; (f) the `dim = 0` case of `hC`. I'd try this next.
