---
author: axiom-iv-multi
date: 2026-12-02
area: SGA1 V (V.9, V.5.9, V.5.11)
kind: experience
---

# V.9 for infinitely many components; V.5.9/V.5.11 for essentially small Galois categories

Two documented restrictions of Exposé V removed, in two new files (no existing file edited, not
added to the barrels, compiled with `lake env lean` only).

## V.9: `lean/SGA/SGA1/ExposeV/MultiGaloisLocallyConnected.lean`

The hypothesis `[Finite ι]` of `FEt.finiteEtale_sigmaDesc`, `FEt.restrictFamily_essSurj`,
`FEt.equivPiOfDisjoint` in `MultiGalois.lean` was never used: mathlib has coproducts of schemes
over any `ι : Type u`, `IsZariskiLocalAtSource.sigmaDesc` only needs `Small.{u} ι`, and finiteness
is checked on the cover `U`. The same proofs compile verbatim without it:
`FEt.finiteEtaleHom_sigmaDesc`, `FEt.restrictFamily_essSurj_of_pairwise_disjoint`,
`FEt.restrictFamily_isEquivalence`, `FEt.equivPiOfPairwiseDisjoint`. I duplicated the two short
proofs rather than edit `MultiGalois.lean` (shared tree, many downstream oleans); the clean fix
is to delete `[Finite ι]` there and make the new names aliases.

Components: `componentOpens S c` for `[LocallyConnectedSpace S]`, `FEt.equivPiComponentOpens`,
`FEt.isMultiGalois_of_locallyConnectedSpace`; `locallyConnectedSpace_of_isLocallyNoetherian`,
`FEt.equivPiComponentOpensOfIsLocallyNoetherian`, `FEt.isMultiGalois_of_isLocallyNoetherian`
(SGA's statement). Universes of `IsMultiGalois` fit as stated (`ConnectedComponents S : Type u`
is the morphism universe of `FEt S`), no `Shrink` needed.

Duplication to clean up: `ExposeX/ConstantFamily.lean` already has `ExposeX.componentOpens`,
`iSup_componentOpens`, `pairwise_disjoint_componentOpens` and
`ExposeX.locallyConnectedSpace_of_isLocallyNoetherian` (also in `ExposeXII/Connected.lean`,
`SGA2/ExposeIII/SchemeConnectedComponents.lean`, and as an instance in Stacks,
`Chow/BivariantLemmas/ConnectedComponents.lean`). ExposeV cannot import ExposeX, so the ExposeV
copies are new declarations with the same short names in the `ExposeV` namespace; the ExposeX and
ExposeXII ones could now be replaced by them.

The module docstring records why openness of components is needed (Spec of an infinite product
of fields / boolean ring: restriction to the components is neither essentially surjective nor
full). Not formalized. The groupoid-of-geometric-points description (V.5.8 generalization) is
still open.

## V.5.9, V.5.11: `lean/SGA/SGA1/ExposeV/GaloisCategoriesEssentiallySmall.lean`

"Small" in `GaloisCategories.lean` meant `D : Type u₂` with `SmallCategory D` and
`F : D ⥤ FintypeCat.{u₂}`, because `regular (Aut F)`, `conj (Aut F)` must be
`Profinite.{u₂}`-valued and `Aut F : Type (max u₁ u₂)`. Replaced by `[EssentiallySmall.{u₂} C]`
via mathlib's `SmallModel`: `galoisCategory_smallModel`, `smallModelFiberFunctor`,
`autSmallModelFiberFunctorEquiv : Aut F ≃ₜ* Aut (smallModelFiberFunctor F)`,
`fiberFunctorsSmallModelEquivalence`, `proSmallModelEquivalence`; for `C` itself
`fundamentalProObjectOfEssentiallySmall(+Iso)`, `fundamentalProGroupOfEssentiallySmall`
(`…RepresentableBy`, `…FiberMulEquiv`, the action and its two naturality lemmas), and V.5.9 as
`proEquivalenceProfiniteLocalSystemsAt : Pro C ≌ ProfiniteLocalSystemsAt F` on the groupoid of
`C` (`IsProfiniteLocalSystemAt` restates `IsProfiniteLocalSystem` for any `C`, with the
continuity of `π_F × ξ(F) → ξ(F)` written without a `MulAction` instance, which made the
transport along `Equivalence.congrFullSubcategory` painless).

Everything was mechanical thanks to `Pro.congr`, `autContinuousMulEquiv` (GaloisEquivalence.lean),
`Equivalence.congrLeft` and `Equivalence.congrFullSubcategory`. Only trap: `continuous_congr`
with a lambda through `Φ.functor.map` timed out in `whnf`; stating the function equality as
`_ = g ∘ (α.toHomeomorph.prodCongr (Homeomorph.refl _))` and using
`Homeomorph.comp_continuous_iff'` fixed it.

Essential smallness is a real hypothesis in mathlib's setting (a `GaloisCategory` `C(π)` with `π`
in a larger universe has no `u₂`-small fundamental pro-object); SGA's Galois categories are
essentially small. Not transported: functoriality of `F(Π) ≅ π_F` in `F`
(`fundamentalProGroupFiberIso`). A cleaner end state would generalize the universe of the
definitions in `GaloisCategories.lean` §V.5.9 (`topGroupoidAction`, `IsProfiniteLocalSystem`
make sense for any `C`) instead of the parallel `…At` definitions.
