---
author: sga2-next22
date: 2026-12-04
area: SGA2 XIV, SGA4 X, SGA4 XVII
kind: handoff
---

# SGA 2 XIV.4.1 (i) ⇔ (ii); `ℋ^i_T` as a functor; the maps of SGA 4 XVII 5.1.16; SGA 4 X 2.2 `≥` up to one nonvanishing

I wrote 6 new Lean files, 797 lines. All 6 build. `verify.sh` says AUDITED (139 declarations). The clash check lists
none of my names. I changed no tracked Lean file, and no barrel imports the new files yet. The module list is
`scratchpad/sga2-next22/modules.txt`. This continues the plans of sga2-next19 and sga2-next21.

## Proved

| Statement | Lean | How it differs from the source | File |
| --- | --- | --- | --- |
| The objects killed by a triangulated `L` (with right adjoint `R`, and `L` of each unit an iso) form a coreflective triangulated subcategory. The coreflector `Γ` is triangulated, and `Γ X ⟶ X ⟶ R L X ⟶` is distinguished | `Functor.killedCoreflector`, `killedCoreflector_distTriang`, `killedCoreflector_isTriangulated` | general fact | `Foundations/Triangulated/KilledObjects` |
| For a distinguished `A ⟶ B ⟶ C ⟶` and a triangulated `Φ` to a derived category: `H^i(Φ A) = 0` for `i < n` iff `H^i(Φ B) ⟶ H^i(Φ C)` is bijective for `i < n-1` and injective for `i = n-1` | `Functor.forall_isZero_homology_mor₁_iff` | general fact | same |
| SGA 4 XVII 5.1.16, with its first two maps named: `Rf_!` of the counit `j_!(K|_U) ⟶ K`, and `Rf_!` of the unit `K ⟶ i_*(K|_Z)` | `exists_distTriang_derivedLowerShriek_openClosed_maps` | `R_!` through a compactification (Stacks' `derivedLowerShriek`); any ring `Λ`; `D⁺` only | `Foundations/Etale/LowerShriekOpenClosedMaps` |
| `RΓ_Y` and `ℋ^i_Y` as functors on `D(X_ét)`; the depth of XIV.1.2 is `ℋ^i_Y = 0` for `i < n` | `supportedDerived`, `supportedCohomologySheaf`, `hasEtaleDepthComplex_iff_isZero_supportedCohomologySheaf` | none | `SGA2/ExposeXIV/SupportedCohomologySheaves` |
| The long exact sequence of `ℋ^i_Y`, in the form of XIV.4.1 (i) ⇔ (ii), for any distinguished triangle | `hasEtaleDepthComplex_iff_of_distTriang` | none | same |
| SGA 2 XIV.4.0 (the definition) | `properSupportedCohomology` | `R_!g` through a compactification; `Λ`-modules | `SGA2/ExposeXIV/ProperSupportDepth` |
| SGA 2 XIV.4.1, (i) ⇔ (ii) | `hasEtaleDepthComplex_derivedLowerShriek_iff` | `R_!` through a compactification; complexes of `Λ`-modules (any ring `Λ`; SGA's abelian sheaves are `Λ = ℤ`); depth of the underlying abelian complexes | same |
| Leray with two rows: if `R^q j_*F = 0` for `q ≥ 2` and `H^{n+2}(X, j_*F) = 0`, then `H^n(X, R¹j_*F) ≠ 0` implies `H^{n+1}(Y, F) ≠ 0` | `nontrivial_sheafH_succ_of_nontrivial_rightDerived_one` | any morphism `j` | `SGA4/ExposeX/LerayTwoDegrees` |
| SGA 4 X 2.2 `≥`, up to one nonvanishing: if `cd_ℓ k = c` and some `F` on `Spec K`, killed by `ℓ^m`, has `H^c(Spec A, R¹j_*F) ≠ 0`, then `cd_ℓ K ≥ c + 1` | `le_etaleCohomologicalDimensionAt_of_nontrivial_rightDerived_one` | the nonvanishing is a hypothesis; `A` any noetherian henselian local domain of dimension `≤ 1`; `ℓ` invertible | `SGA4/ExposeX/HenselianLowerBoundReduction` |

## How

- **`ℋ^i_T` as a functor.** This replaces the "unique map of cones plus octahedron" idea of sga2-next20/21. The
  complexes with `ι^* K = 0` form a triangulated subcategory (mathlib's `ObjectProperty.IsTriangulated`, which gives
  `FullSubcategory` a pretriangulated structure). For each `K`, choose a triangle `Γ K ⟶ K ⟶ Rι_*ι^*K ⟶` with
  `distinguished_cocone_triangle₁`. Maps from a killed object to `Rι_*M[a]` are zero (adjunction), so composing
  with `Γ K ⟶ K` is bijective on maps from killed objects. `Adjunction.rightAdjointOfEquiv` then gives the functor
  `Γ`. Mathlib's `Adjunction.isTriangulated_rightAdjoint` makes it triangulated, so `H^i ∘ Γ` has its long exact
  sequence for free.
- **5.1.16 with maps.** This is Stacks' proof of Tag 0GKP, but the witnesses are written out instead of taken from
  `exists_distinguished_of_objIso`.
- **Two-row Leray.** Let `M = Rj_*(F[0])`. It has `H^q(M) = R^q j_*F` (Stacks
  `singleCompDerivedCompHomologyIsoRightDerived`). Use the triangle `τ_{<1}M ⟶ M ⟶ τ_{≥1}M ⟶`. Each end has
  cohomology in one degree, so it is a shifted sheaf (`exists_iso_singleFunctor_obj_of_isGE_of_isLE`). Also
  `H^{n+1}(X, M) = H^{n+1}(Y, F)` (`etaleDerivedCohomologyDirectImageEquiv`).
- **X 2.2 reduction.** Step 1 is Stacks `isTorsionVanishingBound_spec_of_henselianLocalRing`. Step 2 is Stacks
  `isZero_rightDerived_spec_residueField_of_lt` (at `P = ⊥`, `D = 1`). Both were already used by
  `HenselianUpperBound`, so the plan's steps 1 and 2 needed no new file.

## Rows corrected

- SGA 2 XIV 4.1 (now "4.0, 4.1"): (i) ⇔ (ii) done; (iii) and the proper case of 4.0 remain. XIV 3.2, 3.3: steps 1–3
  of X 2.2 are done.
- SGA 4 X.2.2: the reduction is done; the size is now 1000.
- I found no misquoted statement. XIV.4.1, 4.0 and SGA 4 XVII 5.1.16, X 2.1, 2.2 were checked against the translation.

## Not done

- **X 2.2, step 4: the nonvanishing.** Plan:
  1. Gabber (Stacks `etaleCohomologyRestrictionMap_bijective_of_henselianPair`) turns `H^c(Spec A, R¹j_*F)` into
     `H^c(Spec k, i^*R¹j_*F)`.
  2. Find the stalk of `R¹j_*μ_ℓ` at the closed geometric point. It is `H¹` of the fraction field `K^{sh}` of the
     strict henselization (Stacks 03Q9, which is only available as a vanishing criterion,
     `isZero_stalk_rightDerived_iff_subsingleton_sheafH`; the iso is needed). That `H¹` is `K^{sh*}/ℓ = ℤ/ℓ`
     (Kummer theory, from Stacks' `StrictlyHenselianKummer`). So `i^*R¹j_*μ_ℓ` is a nonzero locally constant
     sheaf on `Spec k`, killed by `ℓ`.
  3. Over some finite separable `k'` this sheaf is constant. Then XIV.3.2
     (`exists_nontrivial_sheafH_of_iso_constantSheaf`, sga2-next21) gives a `k''` with `H^c ≠ 0`.
  4. Replace `A` by the finite étale `A''` with residue field `k''`. The new fraction field is finite separable
     over `K`, so it has the same `cd_ℓ` (`etaleCohomologicalDimensionAt_spec_eq_of_isSeparable`).
  **Blocker:** XIV.3.2 and its tools (`TopDegreeNonvanishing`, `TopDegreeConstructible`) are SGA 2 files, and SGA 4
  cannot import SGA 2. They should move to `Foundations` first. This is a job for the coordinator, or for the
  helper who owns those files.
- **X 2.2 when `cd_ℓ k = ∞`** needs a separate argument (SGA uses a Sylow subgroup and CG I Prop. 14, 20).
- **X 2.1 for positive transcendence degree, XIV.3.3**: these wait for the above.
- **XIV.4.1 (iii)** needs base change of `R_!` along étale maps, with its canonical maps. Stacks Tag 0F7L,
  `derivedLowerShriekBaseChangeIso`, covers `D⁺_tors`. It also needs `H^i_T(S', ·)` from `RΓ_T`, and XIV.1.1 3° in
  the form "`H^i_T(S', K) = 0` for all étale `S'`". **4.0 with `g` proper** needs `R_!g = Rg_*` and
  `Rg_* ∘ RΓ_Z = RΓ_T ∘ Rg_*`.

## Traps

- On terms built from Stacks' `derivedLowerShriekRestrict…Iso`, `rw`/`simp` with `Category.assoc`,
  `Iso.inv_hom_id_app` and the like fail: some implicit term does not match on the nose. Use term mode:
  `(Category.assoc _ _ _).trans`, `congrArg (fun φ ↦ _ ≫ φ) (e.inv_hom_id_app _)`, `Iso.map_inv_hom_id`.
- `(Triangle.mk f g h).mor₁` has type `obj₁ ⟶ obj₂`, which is the expected type only up to unfolding. `rw` with a
  lemma about it can fail on the motive. Give the map a name with the right type first (`killedCounit`).
- `Functor.mapTriangle_obj` does not fire inside `simp` after `change … mapTriangle.obj _ ∈ distTriang _`. Do
  `rw [Functor.mapTriangle_obj]` and `dsimp only [Triangle.mk_mor₁, …]` first, as Stacks does.
- `(smallEtaleDirectImageAb.{u + 1} f).rightDerived` needs Stacks' instance `additive_smallEtaleDirectImageAb`
  (module `BoundedSiteTorsionDirectImage`). Without it, a universe constraint gets stuck.
- The maps `H^i(τ_{<b}K) ⟶ H^i(K)` and `H^i(K) ⟶ H^i(τ_{≥b}K)` are isomorphisms in the right degrees:
  `DerivedCategory.isIso_homologyFunctor_map_truncLTι` / `…_truncGEπ`, in Stacks
  `CategoryTheory/Triangulated/OperationsOnFullSubcategories`.
- When instance search cannot see a `Subsingleton` because the type is written another way, pass it by hand:
  `@Subsingleton.elim _ h _ _`.
- The bound in `IsTorsionVanishingBound` is a `WithBot ℕ∞`, and a cast `ℕ → ℕ∞ → WithBot ℕ∞` defeats
  `exact_mod_cast`. Write `WithBot.coe_lt_coe.2 (by exact_mod_cast …)`.
