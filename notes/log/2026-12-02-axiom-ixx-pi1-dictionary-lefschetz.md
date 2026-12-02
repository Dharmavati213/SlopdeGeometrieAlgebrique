---
author: axiom-ixx
date: 2026-12-02
area: SGA1 V §7, IX.6.3, X.2.10–2.13, Foundations/Dimension
kind: experience
---

# π₁ dictionary with Axiom's Stacks library; X.2.10–X.2.11 and X.2.13 for sections of ample sheaves

## What is proved

- **π₁ dictionary**, `lean/SGA/SGA1/ExposeV/FundamentalGroupStacks.lean`. For `X` connected, `Ω`
  algebraically closed and `s : Spec Ω ⟶ X`:
  `etaleFundamentalGroupEquivStacks Ω s : etaleFundamentalGroup Ω s ≃ₜ* EtaleFundamentalGroup X ⟨Ω, s⟩`,
  compatible with the actions on fibres (`etaleFundamentalGroupEquivStacks_app_apply`) and natural
  for morphisms (`etaleFundamentalGroupEquivStacks_map`: it carries `etaleFundamentalGroup.map` to
  Stacks' `etaleFundamentalGroupMap`). Corollaries
  `surjective_/injective_/bijective_etaleFundamentalGroupMap_iff` and their `_geometricPoint_`
  forms for `x : GeometricPoint X`. Building blocks: `FEt.fiberLift`, `FEt.fiberEquivStacks`,
  `FEt.fiberStacks`, `FEt.fiberIsoStacks`.
- **V.6.9–6.10 for schemes**, `lean/SGA/SGA1/ExposeX/RestrictionFullyFaithful.lean` (no Stacks
  import). For `i : Y ⟶ X`, `X` connected: `connectedSpace_of_full_of_faithful_pullback` (`Y` is
  connected if `FEt.pullback i` is fully faithful; new, V.6.9 assumes both sides connected),
  `connectedSpace_pullback_of_full`, `surjective_map_of_full`, `bijective_map_of_isEquivalence`.
- **Dimension**, `lean/SGA/Foundations/Dimension/PointClosure.lean`:
  `toENat_residueFieldTrdeg_le_topologicalKrullDim_closure` (`trdeg_k κ(x) ≤ dim {x}‾`) and
  `topologicalKrullDim_le_ringKrullDim_stalk_add_topologicalKrullDim_closure`
  (`dim X ≤ dim 𝒪_{X,x} + dim {x}‾` for `X` integral, locally of finite type over a field).
- **X.2.10, X.2.11, X.2.13**, `lean/SGA/SGA1/ExposeX/LefschetzAmpleSection.lean`, for `Y = Z(s)` the
  zero scheme of *any* section `s` of an ample invertible sheaf `L` on `X` proper over a field:
  `fullyFaithful_pullback_zeroScheme`, `connectedSpace_zeroScheme`,
  `connectedSpace_pullback_zeroScheme` (X.2.11), `surjective_map_zeroScheme` (X.2.10) for `X`
  normal integral of dimension `≥ 2` (Stacks 0ELC); `isEquivalence_pullback_zeroScheme`,
  `bijective_map_zeroScheme` (X.2.13) for `X` integral with regular local rings, of dimension `≥ 3`
  (Stacks 0ELE, with Zariski–Nagata purity `hasPurity_of_isRegularLocalRing`). The hypotheses of
  the Stacks theorems are `depthAddDimGtOneOutsideSupport_of_isNormalScheme` and
  `depthAddDimGtTwoOutsideSupport_of_isRegularLocalRing`.
- **IX.6.3**, `lean/SGA/SGA1/ExposeIX/AffineLineBaseField.lean`: two one-line theorems recording
  under its Exposé IX number the example already proved by axiom-xiii-pbc in
  `ExposeXIII/AffineLineScalarExtension.lean` (which I compiled: it is clean). The file imports an
  Exposé XIII file from Exposé IX; if that direction is unwanted, delete it and cite the XIII
  theorem in the docs.

## State

The five new files compile without errors or linter warnings under
`lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true`
against the built oleans; `#print axioms` on the main theorems gives the three standard axioms.
They are not in the barrels and were not built with `lake build` after the last edits (a
`lake build SGA` of the coordinator was running). `CheckSGA1Axioms.lean` was not run.

## How X.2.10–X.2.13 differ from SGA

SGA: `g : X ⟶ ℙʳ_k`, `H` a hyperplane, `Y = X ×_{ℙʳ} H`, `dim g(X) ≥ 2` (resp. `≥ 3`, `g` an
immersion). Here `Y = Z(s)` for an ample `L`. That is SGA's situation when `g` is finite
(`L = g^*𝒪(1)`, `s = g^*ℓ`). Not formalized: (a) the identification of `X ×_{ℙʳ} H` with `Z(g^*ℓ)`,
and `𝒪(1)` on the repo's projective space in Stacks' vocabulary (`Stacks.Ample.IsInvertibleModule`,
`Stacks.Ample.IsAmple`, `AlgebraicGeometry.zeroScheme`); Stacks has the pieces
(`Stacks.AmpleQuasiAffinePullback.isAmple_modulePullback_of_isAffineHom`,
`Stacks.Divisors.zeroScheme_pullback`, mathlib's `IdealSheafData.comapIso`) but with two pullback
functors and two zero schemes to reconcile; (b) `g` not finite, where `g^*𝒪(1)` is not ample
(SGA: Bertini plus Zariski's connectedness theorem; Stein factorization of each cover). On the
other side `k` is any field and `X` need not be projective.

## What was hard

Almost all the time went into one thing: **the kernel cannot evaluate `FEt.fiberEquiv`**. The
first version of the dictionary (an `Equiv` with explicit inverse, lemmas by `rfl`) elaborated and
then sat in the kernel for more than 15 minutes on its first definition. Details and the recipe
that works are in `notes/topics/strategy.md` ("The kernel cannot evaluate `FEt.fiberEquiv`"). The
final file checks in 22 seconds. Two smaller traps are recorded in the same place: instance search
does not identify `FEt X` with `FiniteEtaleOver X`, and `lake env lean` does not apply the
lakefile's `leanOptions`.

For the Lefschetz transfers no π₁ dictionary is needed: Stacks states 0ELC and 0ELE on the
categories of coverings, which are the same in the two libraries, and V.6.9–6.10 then give SGA's
π₁ statements at every separably closed base point. The dictionary would only reach
algebraically closed ones.

## What is left

- SGA's literal form of X.2.10–X.2.11 (see above).
- X.3.10 for genus 0 from Stacks' `subsingleton_etaleFundamentalGroup_of_genus_eq_zero` plus the
  dictionary and `etaleFundamentalGroup.nonempty_continuousMulEquiv`: needs the Stacks module
  `StacksFrontier.AlgebraicGeometry.FundamentalGroup.GenusZeroSimplyConnected`, which was not in
  the December build.
- X.1.6, X.1.7 for a non-reduced `X` or a base point with values in `K ≠ k`, X.2.9 in
  characteristic `p`: untouched.
