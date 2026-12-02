---
author: axiom-gex
date: 2026-12-02
area: Foundations/Cohomology, EGA III 5.1.4, SGA1 IX, X, III.7
kind: experience
---

# `GrothendieckExistenceStatement` is proved, from Stacks 088F

## What is proved

New file `lean/SGA/Foundations/Cohomology/GrothendieckExistenceProper.lean` (imports
`SGA.Foundations.Cohomology.ExistenceFullyFaithful`,
`StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic` and
`StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.AdicThickeningEssSurj`):

- `AlgebraicGeometry.grothendieckExistenceStatement : GrothendieckExistenceStatement`;
- `grothendieckExistence_essSurj`: the second half, in the repo's vocabulary (`thickening`,
  `thickening.pullbackIso`, `Scheme.Modules.IsCoherent`);
- `exists_iso_adicThickeningCompletion_of_isProper`: Stacks 088F
  (`isEquivalence_adicThickeningCompletionFunctor`) unwound into a module and isomorphisms, in
  Stacks' vocabulary;
- `thickening.transition_eq_adicBaseChangeSucc`, `isLocallyNoetherian_thickening`,
  `AdicCoherentModuleSystem.isoApp`.

Full faithfulness is the in-house `grothendieckExistence_fullyFaithful`. Checked with
`lake env lean` and the lakefile's options (no error, no warning); `#print axioms` gives `propext`,
`Classical.choice`, `Quot.sound`. Not built with `lake build` and not in a barrel.

## What was hard

Nothing mathematical. `thickening f I n` and `thickening.ι` are definitionally Stacks'
`adicBaseChange` and `pullback.fst`; the transition maps are equal by `pullback.hom_ext`; the two
coherence classes agree by `coherent_tfae` (indices of `List.TFAE.out` start at 1 in this mathlib).

The cost was elaboration and kernel time in the compatibility of the transition isomorphisms.
`thickening.pullbackIso` and Stacks' `adicThickeningCompletionTransition` are both built from
`Scheme.Modules.pullbackComp` and `pullbackCongr`, with declared types `(pullback t).obj
((pullback ι).obj F)` and bodies of type `(pullback ι ⋙ pullback t).obj F`. On the concrete fibre
products:

- `rfl`, `exact`, `simp`/`dsimp` steps that compare the two isomorphisms after unfolding time out
  in `whnf`/`isDefEq`, and when the elaborator gets through, the kernel times out (minutes).
  `set_option diagnostics true` shows Lean unfolding the schemes themselves (`Limits.pullback`,
  `limit.cone`, `Set.range`, `npowRec` for `I ^ (n + 1)`): each time it meets
  `Functor.obj (pullback t) _ =?= Functor.obj (pullback ι ⋙ pullback t) F` it first tries to unify
  the implicit categories `(X_{n+1}).Modules =?= X.Modules`, and refuting that on a fibre product
  is expensive. With metavariables around nothing is cached and it is repeated.
- `let P := F.objPreimage S` followed by `congrArg` on `objObjPreimageIso` also sends the kernel
  into the proof of the equivalence. Use `obtain ⟨P, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage ..`.

What works: prove the bookkeeping once for **abstract** schemes `X Y Z` and morphisms
(`hom_eq_comp_pullback_map_comp_of_eq`), taking the two isomorphisms as arguments `T`, `Φ` with
hypotheses `hT : T = (pullbackComp t' ι' ≪≫ pullbackCongr h').app F` and `hΦ : Φ = …`, and the
equality `t = t'` of transition maps as a hypothesis to `subst`. Apply it to the concrete data with
every argument explicit and `rfl` for `hT`, `hΦ`. Then Lean only unfolds one definition at the head
on each side and never compares the two forms of the objects. The file elaborates in a few seconds.

## What is left

- No theorem in the repo takes `GrothendieckExistenceStatement` as a hypothesis, so there is no
  corollary to add. The consumers of existence go through other hypotheses:
  `CohomologyAux.FormalAlgebraizable` (`FiniteEtaleAlgebraization.lean`, a statement about the
  systems `(Yₙ ⟶ X)_* 𝒪` in the `F / I^{n+1} F` vocabulary) and IX.1.10, which is already closed
  from Stacks 0A48. Deriving `FormalAlgebraizable` for every proper `f` from this theorem needs the
  dictionary between `AdicSystem` on `X` and systems on the thickenings (`thickeningIso`); it is
  not cheap and nothing needs it now.
- Docstrings that still describe the essential surjectivity as missing, in files I did not touch:
  `lean/SGA/SGA1/ExposeIII/Schemes.lean` (`SmoothProperCurveLiftStatement`, III.7.4: "the essential
  surjectivity … for coherent sheaves on `ℙⁿ_A`" is now available for every proper scheme);
  `docs/formalization.md` (row `GrothendieckExistenceStatement` of the open statements table).
- The edits to the docstrings of `Statements.lean` and `Basic.lean` change those files' hashes, so
  the next `lake build` rebuilds `SGA.Foundations.Cohomology` and what imports it.
