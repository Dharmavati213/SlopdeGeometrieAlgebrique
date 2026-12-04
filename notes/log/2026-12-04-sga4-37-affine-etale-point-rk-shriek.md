---
author: sga4-37
date: 2026-12-04
area: SGA4 XVIII XVII XVI
kind: handoff
---

# SGA 4 XVIII 3.1.20.3 and 3.1.17 (i) at a point; a point of the affine étale site

I wrote 3 new files, about 270 lines in all. I changed no tracked Lean file. `verify.sh` says AUDITED (24 declarations)
and "211 clashes", the same count as before. My module list is `scratchpad/sga4-37/modules.txt`.

## What is proved

| Item | Theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| XVIII 3.1.20.3 | `nonempty_rightDerivedFunctorPlus_arrowUpperShriek_iso` | XVIII `ArrowUpperShriekDerived` | `Λ`-modules for a constant ring `Λ` (SGA: a sheaf of rings `𝒜`). `K^!` is read on `C` through 3.1.15.1. `f^*` is mathlib's `Functor.sheafPullback`. The sites are small, `D` has finite limits and `F` keeps them, as in `ArrowSite` |
| tool | `Scheme.pointAffineEtale s` | `Foundations/Etale/AffineEtalePoint` | the point of the affine étale site given by `s : Spec Ω ⟶ S`, `Ω` separably closed |
| tool | `presheafFiberPointAffineEtaleIso` | same file | the stalk at `s` of a presheaf on `S_ét` is the stalk of its restriction to affine objects |
| XVIII 3.1.17 (i) at a point, Example 3.1.18 | `nonempty_derivedUpperShriek_homology_stalk_iso`, `…_stalkSmallEtale_iso` | XVIII `UpperShriekStalk` | the colimit runs over the affine étale neighbourhoods. They are cofinal, so the colimit is SGA's. Same hypotheses as `derivedUpperShriek_homology_affineEtale`. The stalks are those of the underlying abelian groups, in the universe `u + 2` |

How the proofs go:
- **3.1.20.3.** `K^! ≅ f^*` (3.1.20.2) and `f^*` is exact, so `K^!` is exact. Stacks'
  `rightDerivedFunctorPlusIsoMapDerivedCategoryPlus` says: on `D⁺`, the right derived functor of an exact functor
  is that functor applied to complexes. Then the iso `K^! ≅ f^*` is moved along the localization
  (`Localization.liftNatIso`, Stacks' `mapHomotopyCategoryPlusIsoOfIso`).
- **The point.** Its fibre at `U` is `(pointSmallEtale s).fiber` at `Spec U`. The neighbourhoods are cofiltered, and
  the inclusion into all étale neighbourhoods is initial. Both come from mathlib's
  `IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful` and `initial_of_exists_of_isCofiltered_of_fullyFaithful`.
  The key input: every étale neighbourhood receives a map from an affine one (an affine open set around the image of
  `s`). The covering condition is the same argument as mathlib's `Point.comap`. That function itself cannot be used:
  `AffineEtale.Spec` is not representably flat when `S` is not affine.

Instance traps (3.1.20.3): with Stacks imported, instance search times out on `PreservesFiniteLimits` of
`sheafPullback`. Name the instance: `Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat`.
`EnoughInjectives (Sheaf J (ModuleCat Λ))` needs `Sheaf.isGrothendieckAbelian_of_essentiallySmall` as a local
instance. Additivity of `sheafPullback` does not come from `left_adjoint_additive`, because the pushforward has no
`Additive` instance. Get it from binary biproducts instead.

## Not done, and why

- **XVIII 3.1.17 (ii).** Needs the hyperext spectral sequence. **(iii)** needs pro-objects of modules and (ii).
- **XVII 5.5, 6.2.2, 6.2.6, 6.2.10, 6.3.** I checked the rows and read 6.2.5–6.2.6. None is cheap. 6.2.6 needs
  three things: `𝒪_x` finite over `𝒪_s` (strict localizations, `f` quasi-finite); the rank at the generic point; and
  the proof that this rank is a weighting. 5.5 and 6.3 are thousands of lines.
- **XVI 3.5, global form.** Not started. The proof descends from strict localizations (uniqueness 3.2.1, existence
  through XV 1.12). Its row says about 200 lines; SGA's global form looks more like 500.

## Next

For 3.1.17 (i) with a general `K`, the same steps work for any presheaf whose sheafification is known. For (iii)
with `Rf^!`: stalks detect isomorphisms (`isConservativeFamilyOfPoints_pointSmallEtale`), and
`presheafFiberPointAffineEtaleIso` moves the stalks to the affine site.
