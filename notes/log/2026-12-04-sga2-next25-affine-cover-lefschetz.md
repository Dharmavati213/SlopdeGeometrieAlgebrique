---
author: sga2-next25
date: 2026-12-04
area: SGA2 XIV
kind: handoff
---

# SGA 2 XIV.4.3 and 4.4 over a complete strictly local base

I wrote 3 new Lean files. All three build. `verify.sh` printed AUDITED (85 declarations) and listed no clash of
mine. I changed no tracked Lean file, and no barrel imports the new files yet. The module list is
`scratchpad/sga2-next25/modules.txt`. This continues sga2-next24.

## Proved

Each theorem takes two `Prop` hypotheses: `AffineLefschetzStatement` (XIV.3.1) and `EtaleLocalDualityStatement`
(SGA 5 duality). The base is `S = Spec A`, with `A` complete, strictly henselian, noetherian, excellent and
containing `ℚ`. The closed set is `T = {t}`.

| Statement | Lean | How it differs from SGA | File |
| --- | --- | --- | --- |
| XIV.4.3 | `hasEtaleDepthComplex_derivedLowerShriek_of_affine_cover` | only over the base above (SGA reduces to it by 4.2.1, which is not formalized); `F` is also bounded above; `R_!f` goes through any compactification | `ExposeXIV/LocalDualityAffineCover` |
| 4.3 for any `U₁` étale over `U` (the form of clause (b) of the duality statement) | `hasEtaleDepthComplex_derivedLowerShriek_of_etale_affine_cover` | `U₁` must have affine diagonal and be a union of `c + 1` affine opens | same |
| XIV.4.4 | `bijective_closedRestrictionMap_of_affine_cover` | same base; SGA asks `F` on `X` to be bounded below with constructible cohomology, here `F|_U` must be bounded with constructible cohomology | `ExposeXIV/LefschetzRestrictionAffineCover` |
| 4.1, (i) ⇒ (iii), for `S' = S` itself | `bijective_closedRestrictionMap_of_hasEtaleDepthComplex` | none beyond those of 4.1 | same |
| the Mayer–Vietoris step of 4.3: if `Hᵠ = 0` for `q > N` on every affine open, then `Hᵠ = 0` for `q > N + c` on a union of `c + 1` of them | `subsingleton_opensH_iSup_of_isAffineOpen`, `subsingleton_sheafH_of_affine_cover` | needs affine diagonal | `ExposeXIV/AffineCoverLefschetz` |
| 3.7 (ii) ⇒ (i) on a union of `c + 1` affine opens: `Hⁱ = 0` for `i > n + c` | `subsingleton_etaleDerivedCohomology_of_pointDelta_le_of_cover`, `…_of_etale_cover` | as for 3.7 (sga2-next20) | `AffineCoverLefschetz`, `LocalDualityAffineCover` |

Tools in the same files:
- `smallEtalePullbackAbIsoOpensRestrict`: the inverse image along an open immersion is the restriction (Stacks'
  `smallEtaleOpensRestrict`). This is the missing piece sga2-next24 named. It is one line: Stacks'
  `smallEtalePullbackAbRestrictionIso V.ι`, in `ClopenDecomposition`.
- `derivedLowerShriekIdCompIso`: `R_!(𝟙 ≫ f)(𝟙^* F) ≅ R_!f(F)`. It uses `etaleModuleInverseImageIdIso` and
  `Functor.mapDerivedCategoryPlusIdIso` from Stacks. This turns clause (b) of the duality statement, which is about
  `e ≫ f` for `e` étale, into a statement about `f` itself.
- `subsingleton_supported_of_hasEtaleDepthComplex`: if `K` has `T`-depth `≥ n`, then `H^k_T(S, K) = 0` for `k < n`.
- `compactSpace_of_affine_cover`, `isAffineHom_diagonal_terminal_of_isSeparated`.

## How

4.3 follows SGA's proof. On each affine open, 3.1 gives `Hⁱ(V, ℋ^q(D F)) = 0` above a bound. The induction on `c`
uses Stacks' `MayerVietoris.subsingleton_cohomologySup_of_subsingleton`. Its threshold is 0, so I copied Stacks'
`subsingleton_cohomologyPresheaf_preimage_iSup_of_affine` and shifted the threshold to `N` (that module is not
built, and I did not need it). Then clause (b) of the duality statement gives the depth. 4.4 is 4.3 plus the triangle
of 4.1, read in the groups `H^k_T(S, -)`.

## Traps

- Type class search times out on `IsSeparated (i ≫ g)` and `LocallyOfFiniteType i` for an open immersion `i`.
  Give them by hand: `IsSeparated.isSeparated_of_mono (f := i)`;
  `HasRingHomProperty.of_isOpenImmersion (P := @LocallyOfFiniteType) (f := i) fun R _ ↦ RingHom.FiniteType.id R`;
  then `MorphismProperty.comp_mem`.
- `(smallEtalePullbackAb g).map_isZero` fails with a universe error once `OpensAcyclicityTransport` is imported.
  Argue with supports instead (`smallEtaleSupport_pullbackAb_subset_preimage`).
- To build a compactification of `𝟙 ≫ f` from one of `f`, pass `c.property` for the proof field. `inferInstanceAs`
  fails there.

## Checked against translation/SGA2

The numbers of 4.3–4.6 are right: `n - c` in 4.3; bijective for `i < n - c - 1`, injective for `i = n - c - 1` in 4.4
and 4.6. 4.6 says only "a field", but 4.2.0 sets characteristic 0 for the whole section, so it is not misquoted. One
slip: the proof of 4.5 says "from 4.2, applied with `n + 1`", but with `c + 1` affine opens that step is 4.3.

## Not done, and the next step

1. **4.6 (S–M).** Over a separably closed field `k` of characteristic 0, 4.6 is 4.4 with `A = k`. Missing: proofs
   that a field is excellent, strictly henselian and complete. Also missing: `H^i_T = H^i` when `T = S`, that is
   `supportedDerived ⊥ ≅ 𝟭`. The first part of 4.6 (`X` proper) also uses `properSupportedCohomologyEquivOfProper`.
   Over any field of characteristic 0, one must also pass to the separable closure (M).
2. **4.5 (M–L).** Use 4.3 with `n + 1`. Then `Hⁱ(S, R_!f) = 0` (its stalk at `t` is zero), so `Hⁱ(S', R_!f) = 0`
   for `i < n - c`. Then use the triangle `R_!f' → Rg_* → Rh_*` over `S'`.
3. **4.7 (M once the statement is extended).** `EtaleLocalDualityStatement` lacks two things. First, SGA 5 I 4.3.2
   for `D G` and I 1.12 in the form `R_!f(D G) ≅ D(Rf_* G)`. Second, its clause 1 says only that `ℋ^q(D F)` is
   torsion, while 4.7 (ii) is stated for constructible sheaves. To prove (ii) ⇒ (i), make the statement say
   "constructible".
4. **4.2.1 and 4.2 (i) ⇒ (ii)** are unchanged (L and XL); see the row.

## Stacks modules

I requested none. All the modules I used were already built.
