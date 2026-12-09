# Formalization notes

The Lean library in `lean/` follows Grothendieck's numbering of SGA 1 and SGA 2. It uses
mathlib's definitions and results where they exist and adds what mathlib lacks.

## SGA 1 — *Revêtements étales et groupe fondamental*

Entry points: the barrels `SGA.SGA1.ExposeI` … `SGA.SGA1.ExposeXIII` (there is no Exposé VII)
and `SGA.Foundations`, all imported by `lean/SGA.lean`. Each barrel's module docstring lists its
files and what they prove. The SGA 1 conventions, which follow mathlib naming and differ from
those of the SGA 2 files, are in [`lean/SGA/SGA1/CONVENTIONS.md`](../lean/SGA/SGA1/CONVENTIONS.md).
In short:

- The docstring of a declaration for a numbered item starts with the number
  (`/-- IX.4.12: … -/`) and states how the declaration differs from SGA, if it does (extra
  hypotheses, special cases, one direction).
- A numbered statement that is not proved is recorded as a faithful `Prop`-valued `…Statement`
  definition, and the consequences SGA draws from it are proved with it as a hypothesis.
- There is no `sorry`, `admit`, `native_decide` or custom axiom. From `lean/`,
  `lake env lean CheckSGA1Axioms.lean` checks every declaration of `SGA.SGA1.*` and
  `SGA.Foundations.*` and allows only `propext`, `Classical.choice` and `Quot.sound`.
- Prerequisites that mathlib does not have are in `lean/SGA/Foundations/`, with mathlib
  namespaces and naming and references to EGA, SGA 4 and the Stacks Project. The results that
  are out of scope, and why, are listed in
  [`lean/SGA/Foundations/README.md`](../lean/SGA/Foundations/README.md) (below, "the Foundations
  README").
- Besides mathlib, the library depends on two libraries of Axiom Math, pinned in
  `lean/lakefile.toml` on the same mathlib commit: the Stacks Project in Lean (`Stacks`,
  `012108f`) and the Weil conjectures in Lean (`Weil`, `27cdb20`). Results deduced from the
  Stacks library cite their Stacks tags in the module docstrings; no SGA module imports `Weil` yet.

### Coverage by exposé

The longer subsections group the numbered items, each group in SGA order: proved; partial
(proved only in the cases stated in the item); conditional (proved from an open `…Statement`);
stated, not proved; out of scope, with what is proved (what is missing is in the Foundations
README); not formalized or not stated. What is missing for the in-scope open `…Statement`s is in
[Open statements](#open-statements).

#### What is weaker than SGA in I–XII

The text of Exposés I–XII was compared with the Lean statements on December 3, 2026
(`notes/log/2026-12-03-sga1-next18-ramified-coverings-last-reading.md`). These numbered statements are weaker in Lean than in
SGA, or missing. The sentences "every numbered statement is proved" below are to be read with this table. Rows for each, and
for text without a number, are in `notes/topics/sga1-open-items.md`.

| Exposé | Numbers |
| --- | --- |
| I | none |
| II | none (4.17 (iii bis) for affine schemes) |
| III | none (5.2, 5.3, 6.1 with `ℋom(g₀^*Ω, gr)` for SGA's group) |
| IV, VI | none |
| V | none |
| VIII | none |
| IX | none |
| X | 2.14 (remark) |
| XI | 3 (Serre's surface), 6.11 (the dual); 4.6 is false at `H¹(S, G)` (`not_exact_finitelyTrivial`) |
| XII | 5.0 (the definition), 5.6 (quoted) |

Closed since then, with the differences from SGA in the docstrings: I.2.2, II.4.9, 4.11, 5.6, V.6.12 first sentence, VIII.1.12, 5.1,
IX.1.1, 1.2, 1.9, 6.4, XII.3.3, 5.1 (`notes/log/2026-12-04-sga1-next19-small-rows.md`); I.8.2, 10.1, V.5.10, 5.11, more cases
of VIII.6.5, IX.6.2, the specialization map of X.2.3 and 2.4, X.3.8, 3.9, XI.6.1–6.3 and the examples of 6.6 and 6.10
(`notes/log/2026-12-04-sga1-next20-specialization-map.md`); the rest of I.10.1, II.4.17 (iii bis) on affine schemes, IX.4.7
(footnote), IX.6.12, XI.4.7 (the coboundary is not shown to be a homomorphism), XI.5 (functoriality), XI.6.5
(`notes/log/2026-12-04-sga1-next21-descent-and-products.md`); III.1.4–1.7 for rings that are not complete, III.5.4, 5.6, 5.8 and
parts of 5.2, 5.3, 6.1, more cases of VIII.6.5, XI.4.8; the text after X.3.3 on rational maps is false as printed
(`notes/log/2026-12-04-sga1-next22-more-of-iii-viii-xi.md`); III.5.2, 5.3, 6.1 on `Y₀`, X.2.8, X.2.5 again, XI.4.4, the rest of
XI.4.6, XII.2.4 (`notes/log/2026-12-04-sga1-next23-numbered-items.md`); XI.2 for every commutative `G` of finite type, IX.5.8
(the jacobian), VIII.7.10 (i) (`notes/log/2026-12-04-sga1-next24-jacobian-and-non-effective-descent.md`); VIII.5.8 (very ample) and VIII.7.10 (ii) as SGA
states them, and "dimension 3" in VIII.7.10 (i) (`notes/log/2026-12-04-sga1-next25-local-ring-descent-and-very-ample.md`); a Lean
counterexample to the text after X.3.3 (two such rational maps whose composite is not defined in codimension 1), X.1.10 with the
exact rule ("pairwise non-isomorphic" holds only for `p = 2`; infinitely many classes remain, so SGA's point stands), the remark
after I.8.4 (`notes/log/2026-12-04-sga1-next26-rational-maps-artin-schreier-formal-etale.md`); the
projective-cone counterexample of XI.3 (`X` is glued, not shown to be SGA's projective closure; `𝒪_Y = f_* 𝒪_X` only over the
affine cone) and the pencil on a blow-up in local form (`notes/log/2026-12-04-sga1-next27-projective-cone-and-pencil.md`). For Serre's surface in XI.3: the point `a`
and parameters at it on the quotient of the Fermat surface (needs `n ≠ 0` in `k`); `𝒪_Y = f_* 𝒪_X` for the projective cone when
`Y` is normal (`notes/log/2026-12-04-sga1-next28-serre-point-and-parameters.md`). Then: the Fermat
hypersurface has dimension `M - 2`; Serre's quotient `V` is noetherian, regular, integral, of dimension 2; its blow-up `X₁` at
`a` is proper, integral, regular, of dimension 2, with exceptional curve a `ℙ¹` of the first kind; the pencil `(u : v)` is a
morphism near `a` (`notes/log/2026-12-04-sga1-next29-serre-blowup.md`); the map `(s : t) ↦ (sⁿ : e tⁿ)` near `a`
(`SerreSurface.nearMap`, `pencilChart_nearMap`) (`notes/log/2026-12-04-sga1-next30-serre-near-map.md`); the map `g` away from `a`
(`exists_offMap`, `notes/log/2026-12-04-sga1-next31-serre-off-map.md`); **`f : X₁ ⟶ ℙ¹_k` is a morphism** (`SerreSurface.exists_map`,
`notes/log/2026-12-07-sga1-43-xi3-serre-map.md`). XI.3 is still partial: Zariski's example for this `f` (step 5) is open.

Exposé XIII was read in the same way on December 4; the list is in
`notes/log/2026-12-04-axiom-xiii30-generic-asphericity-last-reading.md`.

#### I — Étale morphisms

Every numbered statement is proved, with these qualifications:

- I.3.1 is proved with global diagonals, and at a point: the stalk map at `x` is formally
  unramified iff the diagonal is an open immersion on a neighbourhood of `x`
  (`formallyUnramified_stalkMap_iff_exists_isOpenImmersion_ι_comp_diagonal`,
  `ExposeI/DiagonalAtPoint.lean`).
- I.3.6 (iv) and I.4.7 are proved for the cartesian product of two morphisms
  (`formallyUnramified_pullbackMap`, `etale_pullbackMap`).
- I.7.9 adds the hypothesis `u ∉ 𝔫`, which SGA's proof uses and without which the statement is
  false (`bijective_localRingHom_adjoin_singleton`; counterexample in
  `translation/SGA1/ExposeI/README.md`). I.7.10 is proved over any base ring and at any prime
  (`exists_monic_aeval_eq_zero_and_aeval_derivative_notMem`). Both in
  `ExposeI/MonogenicLocalization.lean`.
- I.10.3–I.10.6 are proved in affine noetherian form (module `NormalCoverings`). For schemes,
  with `Y` integral and normal and no noetherian hypothesis (from Stacks 0BQL and 0BQK;
  `ExposeI/NormalCoveringsScheme.lean`, `NormalCoveringsEquivalence.lean`,
  `NormalCoveringsSorites.lean`; "`L` unramified over `Y`" is `IsUnramifiedOverScheme Y L`, the
  normalization of `Y` in `L` is unramified):
  - I.10.3 for connected coverings, as an equivalence
    `connectedEtaleCoveringEquivalence : (ConnectedEtaleCovering Y)ᵒᵖ ≌ UnramifiedExtension Y`,
    whose inverse is the normalization (`nonempty_functionFieldFunctor_obj_normalization_iso`).
    For a finite product of fields, the normalization of `Y` in
    `∏ Lᵢ` is étale iff each normalization in `Lᵢ` is (`etale_fromNormalization_pi_iff`,
    `isUnramifiedOverScheme_pi`). The equivalence for all coverings is
    `etaleCoveringEquivalence` (`ExposeV/NormalCoveringsAlgebras.lean`).
  - I.10.4 (i) (`isUnramifiedOverScheme_functionField`).
  - I.10.4 (ii) with `Y'` integral over `Y` (`isUnramifiedOverScheme_trans` for a connected étale
    covering `Y'`, `isUnramifiedOverScheme_trans_of_isIntegralHom`,
    `isUnramifiedOverScheme_trans_normalization`). SGA allows any normal `Y'` with field `L`
    dominating `Y`; the statement is then false (`Y' = Spec L`).
  - I.10.4 (iii) for `L` a field algebraic over `K` (`isUnramifiedOverScheme_tensorProduct`), and,
    phrased as "the normalization is étale", for any integral `K`-algebra `L`, for instance a
    finite product of fields (`etale_fromNormalization_tensorProduct`).
  - I.10.5 in SGA's affine form, for `A'` an integrally closed domain and `L` an integral
    `K`-algebra: the normalization of `A'` in `K' ⊗_K L` is `A' ⊗_A Ā`
    (`exists_integralClosure_tensorProduct_algEquiv`).
  - I.10.6 (`isUnramifiedOverScheme_of_adjoin_eq_top`).
- I.10.7–I.10.12 go through EGA IV 15.5.1 and the strict henselization (module
  `GeometricPoints`). I.10.11 adds SGA's standing locally noetherian hypothesis.

#### II — Smooth morphisms

Every numbered statement is proved, II.2.5 and the sufficiency half of II.2.6 with a corrected
hypothesis. SGA's II.2.5 (Hironaka's criterion) is false as stated, with `X` only reduced and `f`
dominant; the counterexample is in `translation/SGA1/ExposeII/README.md`. EGA IV 5.12.10, which SGA
cites, asks `𝒪_x` to be integral. Proved, with `𝒪_x` a domain along the fibre and `𝒪_y` Nagata
(`ExposeII/Hironaka.lean`, `Foundations/CommAlg/HironakaLemma.lean`, without multiplicity theory):
II.2.5 (`isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat`) and the sufficiency in II.2.6
(`mem_smoothLocus_of_multiplicityOne`). Without the Nagata hypothesis they are
`multiplicityOneNormalFibreStatement` and `smoothOfMultiplicityOneStatement` (`ExposeII/HironakaRegular.lean`).

#### III — Infinitesimal lifting

**Proved:**

- III.2.1, without completeness.
- III.3.1–III.3.2, at scheme level.
- III.4.
- III.5.1 for arbitrary schemes (`exists_simplyTransitive_addAction_extensions`,
  `ExposeIII/ExtensionPseudoTorsor.lean`, from Stacks 0CK2), and in Čech form over an affine base.
- III.5.2–III.5.4 in Čech form over an affine base; for arbitrary schemes, III.5.2 as local
  existence of lifts for `f` smooth everywhere (`exists_mem_nonempty_liftsOverBase`), III.5.3 with a
  base-compatible conormal map as hypothesis (`exists_simplyTransitive_addAction_relativeExtensions`)
  and the last assertion of III.5.4 (`exists_simplyTransitive_addAction_globalRelativeExtensions`).
  For `f` smooth, the obstruction class of III.5.4 (`extensionObstruction`,
  `ExposeIII/ExtensionObstruction.lean`): it vanishes iff `g₀` extends
  (`extensionObstruction_eq_zero_iff`), so an extension exists when `H¹ = 0`
  (`exists_extension_of_isZero_sheafCohomologyOne`). The class lies in `H¹(Y, i_*𝒢)` (as
  `sheafCohomologyOne`); for the class on `Y₀` see `gradedExtensionObstruction_eq_zero_iff`. The group is `ℋom(g^*Ω, 𝒞)`
  here; as `g₀^*𝔤 ⊗ gr^{n+1}`, for finitely generated projective graded pieces, it is in `gradedExtensionObstruction`.
- III.5.6 and III.5.7, for affine formal schemes.
- III.5.8, for affine formal schemes.
- The identification `𝒢ₙ ≅ g₀^*𝔤 ⊗ grⁿ` for `Y` flat over `R` with `grⁿ` free
  (`nonempty_extensionGroupSheafIso_of_flat`, `nonempty_sheafHAddEquiv_of_flat`,
  `ExposeIII/ObstructionGroupFree.lean`; general sheaf facts in
  `Foundations/QuasiCoherent/InternalHomClosedPushforward.lean`,
  `IdealSheafFreeTrivialization.lean`), with `𝒢₀` written `ℋom(g₀^*Ω, 𝒪)`. With it, for
  non-affine schemes: III.5.6 for the powers of a maximal ideal (`exists_extension_of_flat`,
  `exists_homSeq_of_flat`), III.5.8 with all `Xₙ` smooth (`exists_isoSeq_of_flat`,
  `isoSeq_eq_of_flat`; `ExposeIII/FormalIsomorphismFlat.lean`), and III.5.9
  (`existsUnique_iso_of_proper_of_flat`, `ExposeIII/ProperIsomorphismLift.lean`).
- III.6.1 and III.6.2 for arbitrary schemes, on global sections (`autThickeningEquivHom`,
  `thickeningHomEquivHom`, `ExposeIII/AutomorphismsThickening.lean`), with the group `ℋom(g^*Ω, 𝒞)`.
- III.5.2, 5.3, 6.1 with SGA's sheaf `g₀^* 𝔤_{X₀/S₀} ⊗ 𝒥`: for `X₀` smooth, `ℋom(g₀^* Ω, 𝒥)` and
  `𝒥 ⊗ g₀^* 𝔤` are isomorphic as modules on `Y₀` (`reducedExtensionGroupIsoTensorTangent`,
  `ExposeIII/ExtensionTangentSheafLocal.lean`).
- III.6.7, existence and uniqueness: for `X₀` quasi-compact with affine diagonal and `S'` locally
  noetherian, a smooth lift exists when `H²(X₀, ℋom(Ω, f^*𝒞)) = 0`
  (`exists_smooth_lift_of_subsingleton_H_liftBandModule`, `ExposeIII/LiftBandSheafHom.lean`), and
  two lifts are isomorphic when `H¹ = 0` (`exists_iso_of_isZero_sheafCohomologyOne`), by SGA's Čech
  proof (`ExposeIII/CechObstruction.lean`, `LiftBand*.lean`, `LiftCech*.lean`,
  `SmoothLiftExistence.lean`; the band of local automorphisms is the sheaf `ℋom(Ω, f^*𝒞)`,
  `liftBandSheafHomStatement`).
- III.6.10, existence for `𝓘 = 𝔪` maximal and `X₀` quasi-compact with affine diagonal, from
  `H²(X₀, 𝔤) = 0` (`exists_smooth_tower_of_subsingleton_H_relativeTangentModule`,
  `ExposeIII/SmoothFormalLift.lean`, with `𝒢ₙ ≅ 𝔤 ⊗ grⁿ⁺¹`, `ExposeIII/LiftBandModuleAdic.lean`);
  uniqueness over a noetherian local ring (`exists_isoSeq_of_smooth_formal_lifts`). Also, when
  `X₀` is the union of two affine opens, by the older route (`TwoChartLift.lean`).
- III.6.8.
- III.6.9, for `S` affine, `f` quasi-compact and quasi-separated and `G` flat quasi-coherent
  (`nonempty_tensorSections_cohomology_iso`, `ExposeIII/CohomologyFlatTensor.lean`, Stacks 0GN5);
  SGA's locally free case is not derived separately.
- III.7.2 (`exists_isProjectiveMorphism_algebraization`, `ExposeIII/ProjectiveAlgebraization.lean`,
  from Stacks 089A = EGA III 5.4.5), with "projective" read as Stacks' `IsProjectiveMorphism`. Its
  input, the case of III.7.1 for invertible sheaves flat over an affine base with
  `H²(X₀, 𝒪) = 0` (existence only), is `surjective_schemePullbackClass_of_flat`
  (`ExposeIII/PicardLifting.lean`).
- III.7.3 in SGA's form: for `A` complete noetherian local and `X₀` smooth and projective over its
  residue field with `H²(X₀, 𝔤) = H²(X₀, 𝒪) = 0`, there is a smooth projective lift over `A`
  (`exists_smooth_isProjectiveMorphism_lift_of_subsingleton_H_relativeTangentModule`,
  `ExposeIII/SmoothFormalLift.lean`); earlier, for `X₀` a union of two affine opens
  (`exists_smooth_isProjectiveMorphism_lift`).
- III.7.4: `smoothProperCurveLiftStatement` proves `SmoothProperCurveLiftStatement`
  (`ExposeIII/CurveLiftCurve.lean`), through a finite flat map to `ℙ¹`
  (`smoothProperCurveFiniteFlatStatement`).

- III.6.3: the obstruction class in `H²(X, 𝒢)`, zero iff a smooth lift exists (`liftObstruction`,
  `liftObstruction_eq_zero_iff`, for `X` with affine diagonal) and equal to the class of every affine
  family of lifts (`AffineLiftFamily.obstruction_eq_liftObstruction`); the isomorphism classes of
  lifts are a torsor under `H¹(X, 𝒢)` (`smoothLiftClassesAddTorsor`)
  (`ExposeIII/LiftObstruction.lean`, `LiftTorsor.lean`). For any first order thickening, with
  `𝒢 = ℋom(Ω, f^*𝒞)` on `Xₙ` in place of SGA's `𝔤 ⊗ gr` on `X₀`.
- III.5.6 and III.6.10 for a general ideal with projective graded pieces
  (`exists_homTower_of_projective`, `exists_smooth_tower_of_projective`,
  `exists_isoTower_of_projective`; `ExposeIII/GradedExtension.lean`, `GradedFormalLift.lean`). For the
  group that contains the obstruction see `gradedExtensionObstruction` (`ObstructionGroupTensor`).

III.6.3 without a diagonal condition is `nonempty_smoothLift_iff_smoothLiftObstruction`; III.7.1 for locally free
sheaves is `nonempty_locallyFreeLift_iff`, and `nonempty_locallyFreeLift_of_flat` for flat `X`.

III.6.5: local lifts exist iff the obstruction in `H⁰(S, R²f_*𝒢)` is zero
(`notes/log/2026-12-03-sga1-next13-weakly-holomorphic-functions.md`).

**Not formalized:** III.6.9 as an isomorphism for general `gr`.

#### IV — Flat morphisms

Every numbered statement is proved. The remark after IV.6.11 (a noetherian base is a finite
disjoint union of locally closed pieces over which a coherent sheaf becomes flat) is proved in
affine form (`exists_free_stratification`, `ExposeIV/FlatStratification`).

#### V — The fundamental group: generalities

Every numbered statement is proved, with these qualifications:

- V.2.2 for schemes, with `Y` locally noetherian as in SGA (`exists_etale_of_inertiaGroup_subset`,
  `bijective_completionMap_of_decompositionGroup_subset`, `ExposeV/InertiaEtaleScheme.lean`). The
  ring form needs `B` noetherian.
- V.5.9 and V.5.11 for essentially small Galois categories, which is SGA's generality
  (`proEquivalenceProfiniteLocalSystemsAt`, `fundamentalProGroupOfEssentiallySmall`,
  `ExposeV/GaloisCategoriesEssentiallySmall.lean`). In mathlib's universe-polymorphic setting
  essential smallness cannot be dropped: there are Galois categories with no small fundamental
  pro-object.
- V.8.2 for normal integral schemes, with no noetherian hypothesis and `Ω` separably closed:
  `π₁(S) ≃ₜ* Gal(K^nr/K)` (`etaleFundamentalGroupEquivGalMaximalUnramified`,
  `ExposeV/NormalBaseScheme.lean`). The earlier ring form for `Spec R` is not formally compared
  with it.
- V.9 for schemes whose connected components are open, arbitrarily many of them, hence for every
  locally noetherian scheme (`FEt.isMultiGalois_of_isLocallyNoetherian`,
  `ExposeV/MultiGaloisLocallyConnected.lean`). Openness of the components is needed: the
  statement fails for the spectrum of an infinite product of fields.
- The second assertion of V.6.12 is false and is not formalized.

#### VI — Fibered categories and descent

Every numbered statement is proved, on mathlib's fibered categories.

#### VIII — Faithfully flat descent

Every numbered statement is proved: VIII.6.4 over a noetherian base, as in SGA, the rest over an
arbitrary base. Ampleness and quasi-projectivity (VIII.5.8, VIII.7.7–VIII.7.8) use
`SGA.Foundations.Projective`.

#### IX — Descent of étale morphisms

**Proved:**

- IX.1.2–IX.1.9, over any base.
- IX.1.10 (= X.2.1) for every proper `X`, and more generally over any henselian local ring `A`
  (`etaleCoveringsOfClosedFibreStatement` proves `EtaleCoveringsOfClosedFibreStatement`;
  `isEquivalence_pullback_closedFibre_of_henselianLocalRing`,
  `ExposeIX/EtaleCoveringsClosedFibreProper.lean`). This is Stacks 0A48, from the Stacks library,
  which goes through Grothendieck's existence theorem for finite algebras (Stacks 088C). The
  earlier special cases remain: `X` projective
  (`ExposeX.isEquivalence_pullback_closedFibreInclusion_of_isClosedImmersion`), `X` integral
  and normal (`ExposeX.isEquivalence_pullback_closedFibreInclusion_of_isNormalScheme`), and full
  faithfulness for every proper `X` (`full_pullback_closedFibre`, `faithful_pullback_closedFibre`).
- IX.2, over any base.
- IX.2.6, in both directions, with `g` quasi-compact; SGA's finite-type hypothesis is not used.
  The sufficiency half, `UniversallySubmersiveValuativeCriterionStatement`, is proved as
  `universallySubmersiveValuativeCriterion` (`ExposeIX/SubmersiveValuative.lean`), from EGA II
  7.1.7 (`dominatingDVRStatement`) and Krull–Akizuki (`KrullAkizukiFinite.lean`).
- IX.3, over any base.
- IX.4.1–IX.4.11, over any base.
- IX.4.6, in SGA's form: `isEffectiveIffStrictlyLocal` proves
  `IsEffectiveIffStrictlyLocalStatement` (`ExposeIX/StrictlyLocalDescentGeneral.lean`), from
  EGA 0_III 10.3.1 (`flatResidueExtensionStatement`).
- IX.4.9 (`EffectiveDescentOfUniversallyOpenStatement`), unconditionally: its input, the
  existence of quasi-sections (EGA IV 14.5.4, `QuasiSectionStatement`), is proved as
  `quasiSectionStatement` (`ExposeIX/QuasiSection.lean`).
- IX.4.12, over an arbitrary base: `effectiveDescentOfProperStatement` proves
  `EffectiveDescentOfProperStatement` (`ExposeIX/EffectiveDescentGeneral.lean`), from EGA IV
  8.8.2 and 8.10.5 for proper morphisms (`spreadingOutStatement`, `properLimitStatement`).
- IX.6.2, IX.6.4 and IX.6.7.
- IX.6.3: in IX.6.1, `k̄` cannot be replaced by an arbitrary algebraically closed extension. For
  algebraically closed fields `k ⊊ k'` of characteristic `p > 0`, `π₁(𝔸¹_{k'}) → π₁(𝔸¹_k)` is
  surjective but not injective (`not_bijective_etaleFundamentalGroup_map_affineLine`,
  `not_injective_etaleFundamentalGroup_map_affineLine`, `ExposeIX/AffineLineBaseField.lean`, from
  Stacks 0A47).
- IX.6.6 (`steinFactorizationLocalIsoStatement` proves `SteinFactorizationLocalIsoStatement`,
  `ExposeIX/SteinFactorizationLocalIsoProof.lean`), by base change to `Spec 𝒪̂_{S,s}` (Stacks 03GY)
  and the complete local case.
- IX.6.5 over an arbitrary base, as in SGA (`localProperDescentStatement` proves
  `LocalProperDescentStatement`, `ExposeIX/LocalProperDescentGeneral.lean`): the locally noetherian
  case (`localProperDescent_iff_of_isLocallyNoetherian`) through the Stein factorization and IX.4.10,
  then a noetherian model by EGA IV 8 (`ExposeIX/LocalProperDescent{Limit,Model}.lean`), keeping the
  connected component `F'₁` by spreading out open neighbourhoods of `F'₁` and of its complement in
  the fibre.
- IX.6.8 and IX.6.11, over an arbitrary base: `properDescentStatement` and
  `geometricFibresStatement` prove `ProperDescentStatement` and `GeometricFibresStatement`
  (`ExposeIX/ProperDescentGeneral.lean`).
- IX.6.9.
- IX.5.1 for schemes whose `S'`, `S''`, `S'''` have open components, possibly infinitely many
  (`galoisTypeGroupEquivEtaleFundamentalGroup`, `ExposeIX/DescentPresentationScheme.lean`): where SGA
  picks one component of `S''` joining `s'₀` to `s'` (its footnote says that it need not exist), a
  chain of components is used, which always exists (`nonempty_descentWalk`).
- IX.5.2 and IX.5.3 for every effective descent morphism
  (`isTopologicallyFG_etaleFundamentalGroup_of_effectiveDescent`,
  `isTopologicallyFP_etaleFundamentalGroup_of_effectiveDescent`), "topologically finitely presented"
  (not defined in SGA) having its usual profinite meaning.
- IX.5.6 with SGA's hypotheses (`connectedSpace_and_surjective_map_and_ker_map_eq`,
  `ExposeIX/ConnectedFibresDescent.lean`).
- IX.6.10, by a simpler example than SGA's (`exists_isGeometricallyTrivial_and_not_exists_iso_pullback`,
  `ExposeIX/NonProperDescentCounterexample.lean`); the remark on universally open maps is false as printed; a corrected form
  is `isGeometricallyTrivial_iff_of_flat`.
- IX.6.12 for `X'` étale, separated and quasi-compact over `X` (SGA does not say separated)
  (`isConstructible_setOf_isGeometricallyTrivialAt`), and over a Jacobson base
  (`forall_isGeometricallyTrivialAt_of_forall_isClosed`).

**Partial:**

- IX.5.2, for a descent morphism `g` with `S'` and `S''` connected, only in the abstract form of
  Galois categories (`DescentDiagram.DiagonalPoint.exists_finite_topologicalClosure_eq_top`).
- IX.5.2 for schemes, without IX.5.1 and with `S'` and `S''` possibly disconnected, when `S` is
  noetherian and connected and `g` is proper and surjective instead of an effective descent
  morphism (`isTopologicallyFG_etaleFundamentalGroup_of_isProper_of_surjective`).
- IX.5.4 (pinching; the full statement, corrected, is below): also the consequence "`π₁(S')` is topologically finitely generated if
  `π₁(S)` is", under hypotheses that replace SGA's: `g` proper and surjective, `S` locally
  noetherian, `S'` connected, everything over a separably closed field `k`, the points of
  `S' ×_S S'` off the diagonal finitely many and closed, `S' ×_S S' ×_S S'` with finitely many
  connected components, all of these carrying `k`-points
  (`isTopologicallyFG_etaleFundamentalGroup_of_pinching`). These hypotheses hold for a finite
  surjective morphism onto a scheme of finite type over an algebraically closed field that is an
  isomorphism off finitely many closed points
  (`isTopologicallyFG_etaleFundamentalGroup_of_isFinite_of_isIso_morphismRestrict`), for example
  the normalization of a curve
  (`isTopologicallyFG_etaleFundamentalGroup_normalization_of_isTopologicallyFG`).
- IX.5.8: `isEquivalence_quotientCoverings`, `nonempty_symmetricPower_equiv` and the files around them; the jacobian of a
  curve is missing.
- IX.6.1 (`ExactSequenceStatement`), with the closed fibre also quasi-separated.
- IX.6.12 for `X'` proper over `X` (an étale covering of `X`), `S` locally noetherian: the set of
  `s` where the covering of `X_s` is geometrically trivial is open
  (`isOpen_setOf_isGeometricallyTrivial`), so over a noetherian base the conditions of IX.6.7–IX.6.8
  and IX.6.11 need only be checked at the closed points
  (`mem_essImage_iff_forall_isClosed_isGeometricallyTrivial`,
  `ker_autMap_eq_geometricFibres_isClosed`; `ExposeIX/GeometricallyTrivialLocus.lean`). The proof
  goes through IX.6.7, not IX.6.6.

- IX.5.4, corrected: for `T` closed and discrete with separably closed residue fields
  (`pinchingStatementWith_isClosed_and_isSepClosed`, `PinchingData.isGaloisTypeCompletion_pinchHom`).
  As printed it is false (`not_pinchingStatement`, universe 0), and each condition alone is not enough
  (`not_pinchingStatementWith_isClosed`, `not_pinchingStatementWith_isSepClosed`).
- IX.5.5 for a finite surjective `ℙ¹ → S` with one special closed point, over an algebraically closed
  field (`nonempty_freeProfiniteGroup_equiv_of_projectiveLine`), counting the points of the fibre;
  for a rational curve with its normalization, `nonempty_freeProfiniteGroup_equiv_of_rational_curve`.

IX.5.7 is `isTopologicallyFP_etaleFundamentalGroup_universe`.

The end of IX.6.10 is false (`exists_universallyOpen_and_not_exists_iso_pullback`). The jacobian in IX.5.8 is done for a given
map `Symⁿ(X) → J` with the expected properties.

**Not formalized:** the existence of that map (Picard scheme and Abel–Jacobi map).

#### X — Specialization of the fundamental group

**Proved:**

- X.2.10 and X.2.11 (Lefschetz for π₁) in SGA's form, for every `k`-morphism `g : X ⟶ ℙʳ_k`,
  `X` normal, integral and proper over a field `k` (SGA: algebraically closed), with
  `dim g(X) ≥ 2`, and `Y = X ×_{ℙʳ} H` for a hyperplane `H`: `Y` and the inverse images of connected
  étale coverings are connected (`connectedSpace_pullback_hyperplaneSection_of_range`) and
  `π₁(Y) → π₁(X)` is surjective (`surjective_map_hyperplaneSection_of_range`;
  `ExposeX/LefschetzHyperplaneStein.lean`, by Stein factorization rather than SGA's Bertini
  argument). For `g` affine (e.g. finite), also the full faithfulness of restriction
  (`fullyFaithful_pullback_hyperplaneSection`, `ExposeX/LefschetzHyperplane.lean`).
- X.2.13 in SGA's form, for `g` a `k`-immersion and `X` with regular local rings of dimension
  `≥ 3`: `Y` is connected and `π₁(Y) ≅ π₁(X)`
  (`connectedSpace_and_bijective_map_hyperplaneSection_of_isImmersion`); more generally for `g`
  affine (`isEquivalence_pullback_hyperplaneSection`). These come from Stacks 0ELC and 0ELE for
  the zero scheme of a section of an ample invertible sheaf (`ExposeX/LefschetzAmpleSection.lean`),
  through `X ×_{ℙʳ} H ≅ Z(g^*ℓ)`.
- X.1.1–X.1.5. X.1.2 goes through EGA III 7.8.10, in `SGA.Foundations.Cohomology`.
- X.1.8–X.1.10.
- X.3.1–X.3.4 (Zariski–Nagata purity, in every dimension).
- X.3.6.
- The core of X.3.8, the case to which SGA reduces it in X.3.7: `TameLiftingDVRStatement`,
  proved as `tameLiftingDVRStatement`. Hence, for `f` proper and smooth with geometrically
  connected fibres over the spectrum `Y` of a complete discrete valuation ring with separably
  closed residue field, `y₀` closed and `y₁` generic: X.3.8
  (`exists_tameSpecialization_of_isDiscreteValuationRing`) and X.3.9
  (`exists_primeToQuotientEquiv_of_isDiscreteValuationRing`; an isomorphism in residue
  characteristic 0, `exists_bijective_specialization_of_isDiscreteValuationRing`).
- X.3.8 over every locally noetherian base `Y`, as in SGA, for any specialization `y₁ ⤳ y₀`, in
  the existence form (a homomorphism with SGA's properties exists): `tameSpecializationStatement`
  proves `TameSpecializationStatement` (`ExposeX/TameLiftingGeneral.lean`). The reduction to the
  case above is `tameSpecializationStatement_of_exists_isDiscreteValuationRing`, with EGA II 7.1.7
  in the form `IsLocalRing.exists_isDiscreteValuationRing_dominating`
  (`SGA.Foundations.CommAlg.DominatingDVR`).
- X.3.9 over the same bases, from X.3.8 (`exists_primeToQuotientEquiv_of_tameSpecialization`; an
  isomorphism when `κ(y₀)` has characteristic 0, `exists_bijective_of_tameSpecialization`).
- X.2.1–X.2.4 for every proper `X`, from IX.1.10 (`ExposeX/SpecializationProper.lean`):
  - X.2.1: `completeLocalBaseStatement` proves `CompleteLocalBaseStatement`; on fundamental
    groups, `bijective_map_closedFibreInclusion` and
    `bijective_autWhiskerLeft_closedFibreInclusion`;
  - X.2.2, as "`π₁(X̄₀) → π₁(X)` is injective with image the kernel of `π₁(X) → π₁(Y)`"
    (`exactSequence_of_completeLocal_of_isProper`);
  - X.2.3, with `f_* 𝒪_X = 𝒪_Y` in place of "`X̄₀` connected" (equivalent by X.1.2):
    `exists_continuous_surjective_specialization_of_completeLocal` with the lifting hypothesis
    supplied by `ExposeIX.liftsFiniteEtale_fiberι_closedPoint_of_statement`; there is no
    separate theorem for it;
  - X.2.4: `specializationSurjectiveStatement` proves `SpecializationSurjectiveStatement`.

  The earlier proofs for `X` projective
  (`exists_continuous_surjective_specialization_of_isClosedImmersion` for X.2.4) and for `X`
  integral and normal (`isEquivalence_pullback_closedFibreInclusion_of_isNormalScheme`) remain.

**Partial:**

- X.1.7, complete: any base point with values in an algebraically closed field, `X` not necessarily
  reduced (`bijective_map_prod_of_isAlgClosed`, `ExposeX/ProductGeneral.lean`).
- X.2.14 (remark), only the sentence "`R ≅ κ⟦T⟧`": a complete discrete valuation ring of
  characteristic `p > 0` is isomorphic to the power series ring over its residue field
  (`nonempty_ringEquiv_powerSeries_of_charP`, `ExposeX/EqualCharacteristicDVR.lean`, Cohen's
  structure theorem from the Stacks library). Tamagawa's theorem quoted there is not formalized.
- X.3.10 (every genus: `exists_isProLSurfaceGroup_primeToP_universe`), and for `g = 0`: a proper smooth curve of genus 0 over an algebraically closed field is
  simply connected (`subsingleton_etaleFundamentalGroup_of_genus_eq_zero`), so `π₁(X₀)^(p)` is
  trivial (`subsingleton_primeToQuotient_of_genus_eq_zero`; `ExposeX/GenusZero.lean`). Curves and
  the genus are the Stacks library's `IsCurve` and `genus`; the proof is that library's
  (Riemann–Hurwitz), transported along `etaleFundamentalGroupEquivStacks`, not SGA's
  transcendental one.

**Proved in universe 0** (out of scope in SGA's sense, since SGA uses the transcendental X.2.6):

- X.2.9 and X.2.12 in every characteristic, for every proper connected `X` over an algebraically
  closed field `k` in `Scheme.{0}` (`topologicallyFiniteStatement`; in every universe
  `topologicallyFiniteStatement_universe`;
  `isTopologicallyFG_etaleFundamentalGroup`, `finite_principalH1`,
  `ExposeX/TopologicallyFiniteCharP.lean`). The reduction to normal proper curves
  (`topologicallyFiniteStatement_of_curve`, through the hyperplane step X.2.10 in existence form,
  `exists_hyperplane_section`); in characteristic 0 the comparison with `X(ℂ)` without Riemann
  existence (`isTopologicallyFG_etaleFundamentalGroup_of_mk_le_continuum`); in characteristic `p`,
  a lift of the curve to the Witt vectors `W(k)` (III.7.4), the specialization X.2.4 from the
  geometric generic fibre, and the characteristic-0 case
  (`isTopologicallyFG_of_smoothOfRelativeDimension_one`). Every universe:
  `topologicallyFiniteStatement_universe`.

**X.1.6**, for any `X` (`range_map_fst_eq_ker_map`, `boundary_eq_iff`, `mem_range_boundary_iff`,
`mem_range_componentsMap_iff`, `surjective_connectedComponentsMap`;
`ExposeX/HomotopySequenceComponents.lean`), the fibre taken at any point with values in an
algebraically closed field.

**X.2.6 and X.3.10**, every genus, universe 0: over an algebraically closed field of characteristic 0, `π₁` of a
smooth proper connected curve is the profinite surface group on `2g` generators, `g = dim H¹(X, 𝒪_X)`
(`exists_isProLSurfaceGroup_of_charZero`, `genus_eq_of_isProLSurfaceGroup`); in characteristic `p`, its
largest quotient prime to `p` (`exists_isProLSurfaceGroup_primeToP`), and `2g` generators with the relation
(`exists_topologicalGenerators_curve`). X.2.8 for abelian varieties of dimension `≥ 1`. Other items of
that day: VIII.3.6 for any scheme, XII.5.2 with a named map, I.10.3 in a form for all étale coverings,
the remark of II §3 (`notes/log/2026-12-03-sga1-cheap-genus-and-short-items.md`). Also X.3.7 for proper `X` with
geometrically connected fibres; III.5.4 (the class lives on `Y₀`), III.5.6 and III.6.9 for finitely generated
projective `gr`; VI.11 b), f); XII.2.1 (ii), (iii), (v), XII.3.1 (x) and XII.3.2 (iv) for separated `X`
(`notes/log/2026-12-03-sga1-next-obstructions-presheaves-monomorphisms.md`). Also XI.5.3, XI.5.2, IX.5.5 with several
singular points, the first part of IX.5.8, VIII.4.9 (last example, over `ℤ`), VIII.4.10 for 4.1–4.6, V.9
(`notes/log/2026-12-03-sga1-next2-torsors-quotients-groupoids.md`). Also XI.2 as groups (Baer sum) and
for isogenies that are not étale, the second part of IX.5.8, and III.7.1 in part
(`notes/log/2026-12-03-sga1-next3-baer-sum-isogenies-quotient-pi1.md`). Also III.7.1 for sheaves of finite
type, VIII.4.10, IX.5.7 (universe 0, proper connected `X`), XI.6.11 in part, XII.3.1 (vi)
(`notes/log/2026-12-03-sga1-next4-locally-free-lifts-ix57-witt.md`). X.2.6, 2.9, 2.12, 3.10 and IX.5.7 in
every universe; more of XI.6.11; XII.3.1 (v) (`notes/log/2026-12-03-sga1-next5-universes-witt-coverings-normal.md`). III.6.3 without a diagonal condition and
with SGA's group on `X₀`, III.7.1 for flat `X`; II.2.5 and II.2.6 for every regular `𝒪_y` with `𝒪_x` a domain (both
`…Statement`s of `ExposeII/Hironaka.lean`); XII.1.1, 1.2 for every `X`, separated or not, with XII.2.1 (ii)–(viii),
3.1 (i)–(vi) and 3.2 (i), (ii); more of XI.6.11
(`notes/log/2026-12-03-sga1-next6-obstructions-analytic-spaces-hironaka.md`). XI.3, the cone (`isSimplyConnected_projectiveCone`) and
the first counterexample on the affine cone (`coneBlowup_counterexample`); X.2.5 when `f` is not flat; VIII.5.10 without
nonsingularity (`hironaka_example`); XII.4.1 for separated `X`, `Y`
(`notes/log/2026-12-03-sga1-next7-cones-hironaka-direct-images.md`). XII.4.2 for `f` proper, `F` coherent and `X`, `Y`
separated (`relativeComparisonStatement`); the maps `θ_p` are natural and commute with connecting maps, agreement with
SGA's Leray maps not proved (`notes/log/2026-12-03-sga1-next8-relative-gaga.md`). XII.4.2 for every `X`, `Y`
(`RelativeComparisonGeneral`); IX.6.1 is false when `X₀` is not quasi-separated (`not_exactSequenceStatement`); Zariski's
flat example of XI.3 over the affine line; X.2.5 in the flat and the separable case, in terms of simply connected fibres;
VIII.5.10 with nonsingularity (`notes/log/2026-12-03-sga1-next9-counterexamples-gaga-any-scheme.md`). XI.1.4 (`serreUnirationalProjectiveStatement`), and
Serre's surface with its free action (`FermatHypersurface*`, `serreZariskiExample`)
(`notes/log/2026-12-03-sga1-next10-unirational-without-hodge.md`,
`notes/log/2026-12-03-sga1-next11-unirational-simply-connected.md`). What is open in SGA 1 is listed in
`notes/topics/sga1-open-items.md`.

X.2.6 and X.3.10 are `exists_isProLSurfaceGroup_of_charZero_universe` and
`exists_isProLSurfaceGroup_primeToP_universe`; X.2.8 is `not_isProLSurfaceGroup_abelianVariety`; X.3.7 is
`nonempty_iso_principalCovering_iff`; X.2.5 is complete (cones, plane curves,
abelian schemes, and the degenerations `cuspidalDegeneration`, `tangentDegeneration`, `secantDegeneration`).

**Not stated:** X.2.7, X.2.14 apart from `R ≅ κ⟦T⟧`, X.3.5, X.3.11 (remarks).

The scheme forms of V.6.9–V.6.10 used here (restriction fully faithful ⇒ connectedness and
surjectivity on π₁, equivalence ⇒ isomorphism) are in `ExposeX/RestrictionFullyFaithful.lean`. The
fundamental group of Exposé V agrees with the Stacks library's, naturally in the scheme
(`etaleFundamentalGroupEquivStacks`, `etaleFundamentalGroupEquivStacks_map`,
`ExposeV/FundamentalGroupStacks.lean`).

#### XI — Examples and complements

**Proved:**

- XI.1.1: `ℙʳ` is simply connected, for all `r`.
- XI.1.2 and XI.1.3, in SGA's form (proper normal `X`), from purity X.3.3 and XI.1.1
  (`rationalSimplyConnectedStatement`, `unirationalFiniteFundamentalGroupStatement`).
- XI.2: `π₁` of a proper connected reduced group scheme over an algebraically closed field is
  commutative (`mul_comm_of_monObj`).
- XI.2, before XI.2.1: for an abelian variety `A` over an algebraically closed field, a connected
  étale covering `A' → A` with a marked point over the origin has a unique group law with the
  marked point as origin making it a homomorphism (`existsUnique_grpObj_coveringOver`), and is
  then an isogeny (`isFinite_coveringHom`, `surjective_coveringHom`).
- XI.2, the disconnected principal coverings: for `A` as above and an ordinary finite commutative
  group `G`, a principal covering `A' → A` with group `G`, not necessarily connected, with a
  rational point over the origin, has a unique group structure with that point as origin for
  which `A' → A` is a homomorphism and `G` acts by translations
  (`existsUnique_grpObj_principalCovering`, `ExposeXI/AbelianVarietyExtension.lean`); it is
  commutative (`PointedPrincipalCovering.isCommMonObj`). SGA leaves the condition on the action of
  `G` implicit; without it the uniqueness fails for disconnected `A'`. Hence
  `Ext(A, G) → H¹(A, G)` is bijective (`extEquivPrincipalH1 : CommExt A G ≃ PrincipalH1 …`,
  `ExposeXI/AbelianVarietyExtensionClasses.lean`), as a map of sets; as groups it is
  `extMulEquivPrincipalH1` (`BaerSum`). Serre's theorem behind it, for `G` a commutative group scheme of finite
  type, is not stated; only the case of a finite constant `G`, the one SGA uses, is treated.
- XI.2.1, key step (Serre–Lang): every connected étale covering of an abelian variety is
  dominated by multiplication by some `n` (`serreLangStatement`), without abelian-variety
  theory.
- XI.2, the fact SGA recalls before XI.2.1: `n_A` is an isogeny for every `n > 0`, in every
  characteristic (`mulNIsogenyStatement` proves `MulNIsogenyStatement`; more precisely `n_A` is
  finite locally free of rank `n^{2g}`, `isFiniteLocallyFreeOfRank_mulN_left`). It is taken from
  the Stacks library (theorem of the cube, Stacks 0BFG and 03RP) through
  `isAbelianVariety_of_smooth` and `mulN_eq_zpow` (`ExposeXI/MulNIsogeny.lean`).
- XI.2.1 (`π₁(A) ≅ lim_n K_n`, the Tate module) in every characteristic
  (`abelianVarietyFundamentalGroupStatement`), and its `ℓ`-primary clause for every prime `ℓ`,
  including `ℓ = char k` (`abelianVarietyPrimaryComponentStatement`), from `MulNIsogenyStatement`
  by `abelianVarietyFundamentalGroupStatement_of_mulNIsogeny`. Without the Stacks library the
  repository proves XI.2.1 in characteristic 0 (`exists_tateModule_equiv_of_charZero`) and the
  `ℓ`-primary clause for `ℓ ≠ char k` (`abelianVarietyPrimaryComponent_of_natCast_ne_zero`).
- Weil's results recalled after XI.2.1, from the Stacks library: `K_n ≅ (ℤ/n)^{2g}` for `n`
  invertible in `k` (`nonempty_torsionPoints_addEquiv`), `T_ℓ(A) ≅ ℤ_ℓ^{2g}` for `ℓ ≠ char k`
  (`nonempty_tateModuleAt_linearEquiv`), and in characteristic `p > 0` one `ν ≤ g` with
  `K_{p^m} ≅ (ℤ/p^m)^ν` for all `m` and `T_p(A) ≅ ℤ_p^ν`
  (`exists_torsionPoints_char_pow_addEquiv`).
- XI.4–XI.6: torsors, non-abelian `H¹`, `H¹(S, G) ≅ H¹(π₁, G(s̄))` for finite étale `G`, Kummer
  and Artin–Schreier theory, `Pic`.
- After XI.5.3: `H¹(S, GL(n)_S)` is in bijection with the set of isomorphism classes of locally
  free Modules of rank `n` (`h1GLnEquivLocallyFree`, and with the Stacks library's
  `IsFiniteLocallyFreeOfRank`, Tag 01C6, `h1GLnEquivFiniteLocallyFreeOfRank`;
  `ExposeXI/GeneralLinearLocallyFree*.lean`). As everywhere in XI §4–5, `H¹(S, GL(n)_S)` is the
  set of classes of fpqc sheaf torsors under `T ↦ GL_n(Γ(T, 𝒪_T))`; the bijection is one of sets,
  with no functoriality in `S`.

**Partial:**

- XI.2, SGA's "every isogeny is a quotient of some `n_A`": for the connected étale coverings
  above, in every characteristic (`exists_surjective_isMonHom_coveringOver_comp_eq_mulN`); for every
  isogeny `A' → A` it is `IsIsogeny.exists_mulN_eq_comp` (`IsogenyQuotient`).

**Out of scope**, with what is proved:

- XI.1.4 (Serre) as in SGA, for `X` projective, is proved without Hodge theory
  (`serreUnirationalProjectiveStatement`, `ExposeXI/UnirationalSimplyConnected.lean`;
  `notes/log/2026-12-03-sga1-next11-unirational-simply-connected.md`). For `X` proper, which is stronger, it is reduced
  to Hodge symmetry `h^{0,q} = h^{q,0}`
  (`serreUnirationalSimplyConnectedStatement_of_hodgeSymmetryZero`); `HodgeSymmetryZeroStatement` is open.
- Toward XI.1.4, in every characteristic, for `X` proper and normal over an algebraically closed
  field: unirational curves are simply connected
  (`isSimplyConnected_of_isUnirational_of_trdeg_eq_one`), and `#π₁` divides the separable degree
  of a unirational parametrization (`natCard_etaleFundamentalGroup_dvd_finSepDegree`).

After XI.5.3, `H¹(S, 𝔾_a)` as the classes of extensions of `𝒪_S` by itself is `h1GaEquivExtensions`. XI.2 for every
commutative `G` locally of finite type (`injective_groupExtToH1`, `range_groupExtToH1`; as groups for affine `G`,
`groupExtMulEquiv`); XI.6.11, `H¹(S, G) ≅ Hom(D(G), Pic_S)` (`h1EquivPicHomCartier`)
(`notes/log/2026-12-03-sga1-next17-extensions-cartier-dual-picard.md`).

#### XII — Algebraic geometry and analytic geometry

**Proved:**

- XII.1: affine analytification.
- XII.2.1 (ii)–(viii) for the local rings at every point `x` of `X^an`, `X` affine or separated:
  `𝒪_{X,φ(x)}` and `𝒪_{X^an,x}` are together Cohen–Macaulay, `(Sₙ)`, regular, `(Rₙ)`, normal,
  reduced, and have the same dimension (`ExposeXII/LocalRings.lean`, `LocalRingsExcellent.lean`,
  `LocalRingsSerre.lean`; for instance `IsComparisonHom.isReduced_iff`,
  `IsComparisonHom.hasSerreCondition_iff`). As in SGA, the ascent reads the property on the
  completion, using that `𝒪_{X,φ(x)}` is excellent (Stacks 07QW, from the Stacks library). For
  `X` itself, `X` separated: (iv), (vi), (vii), (viii)
  (`AnalyticGluing.forall_isRegularLocalRing_stalk_iff_forall_stalk_analyticSpace`,
  `AnalyticGluing.isNormal_iff_forall_stalk_analyticSpace`,
  `AnalyticGluing.isReduced_iff_forall_isReduced_stalk_analyticSpace`,
  `AnalyticGluing.topologicalKrullDim_eq_iSup_ringKrullDim_stalk_analyticSpace`,
  `ExposeXII/LocalRingsScheme.lean`), with the property of `X^an` stated on its local rings. The
  reduction to closed points uses only that `X` is a Jacobson scheme, not the openness of the
  loci that SGA uses.
- XII.2.2: affine form in every universe (`Points.closureComparisonStatement`,
  `ExposeXII/ClosureComparisonUniverse.lean`, from the case `A : Type` by a presentation of `A`);
  scheme form for `X : Scheme.{0}` (`SchemePoints.closureComparison`).
- XII.2.3, through Rückert's Nullstellensatz (proved in `SGA.Foundations.Analytic`), as is XII.2.2.
- XII.2.4 and XII.2.6 (connectedness), without GAGA.

**Partial:**

- XII.1.1–XII.1.2, for separated `X` only: the analytic space `X^an` glued from affine charts,
  `φ : X^an → X` and `f^an` (`AnalyticGluing.analyticSpace`, `AnalyticGluing.analyticMap`), with
  underlying space `X(ℂ)` (`AnalyticGluing.pointsHomeomorph`). For every `X`, separated or
  not, with SGA's universal property, see `AnalyticUniversal`.

**§3, on the spaces of points `X(ℂ)`:**

- XII.3.1 (viii) and XII.3.2 (i), (ii), in both directions.
- XII.3.1 (vii), (xi) and XII.3.2 (v), (vi), in one direction on points; both directions, for every `X` and `Y`, are in
  `MorphismComparisonAnyScheme`.
- XII.3.3 a): étale morphisms give local homeomorphisms.

**§3, for `f^an`**, with `X` and `Y` separated (all in `AnalyticGluing`; for every `X` and `Y` see the end of this list):

- XII.3.1 (i) (`flat_iff_forall_flat_stalkMap_analyticMap`).
- XII.3.1 (ii) (`formallyUnramified_iff_forall_map_maximalIdeal_analyticMap`).
- XII.3.1 (iii) in SGA's form: `f` is étale iff `f^an` is a local isomorphism of analytic spaces
  (`etale_iff_isLocalIsomorphism_analyticMap`, `ExposeXII/EtaleLocalIsomorphism.lean`, through
  Hensel's lemma and the universal property of affine `X^an` on local models); also with "`f^an`
  étale" read as flat and unramified at every point (`etale_iff_forall_analyticMap`).
- XII.3.1 (iv), with "`f^an` smooth" read as flat with regular fibres
  (`smooth_iff_forall_analyticMap`).
- XII.3.1 (v), (vi), on fibre local rings only: at each point `x` of `X^an`, the local ring
  `𝒪_{X,φ(x)}/𝔪_{f(φ(x))}𝒪_{X,φ(x)}` of the fibre of `f` is reduced (resp. a normal domain) iff
  that of `f^an` at `x` is (`isReduced_fibre_analyticMap_iff`,
  `isDomain_and_isIntegrallyClosed_fibre_analyticMap_iff`); so `f` is flat with reduced (resp.
  normal) fibre local rings at the closed points of `X` iff `f^an` is flat with reduced (resp.
  normal) fibre local rings at all points (`flat_and_forall_isReduced_fibre_iff_forall_analyticMap`,
  `flat_and_forall_isIntegrallyClosed_fibre_iff_forall_analyticMap`;
  `ExposeXII/MorphismComparisonFibres.lean`). SGA's statement ("`f` reduced, resp. normal") also
  needs EGA IV 12.1.6 for `f` not proper and the identification of
  `𝒪_{X,x}/𝔪_{f(x)}𝒪_{X,x}` with the local ring of the fibre `X_{f(x)}`; neither is formalized.
- XII.3.1 and XII.3.2 in full, for every `X` and `Y`: (v), (vi) are `flat_and_geometricallyReduced_iff` and
  `isNormal_map_iff`; (vii), (ix), (xi) are `injective_iff_injective_map`, `isIso_iff_map`, `isOpenImmersion_iff_map`;
  XII.3.2 (iii)–(vi) are `isImmersion_iff_map`, `isClosedImmersion_iff_map`, `isProper_iff_map`, `isFinite_iff_map`, with
  `mono_tfae` (`notes/log/2026-12-03-sga1-next12-plane-curves-symmetric-powers.md`).

**§4 and §5**, with what is proved:

- §4 (GAGA): XII.4.3–XII.4.6 are stated (`ExposeXII/GAGA.lean`) and proved (XII.4.5:
  `analyticFullyFaithfulStatement`, `ExposeXII/GAGAMorphism.lean`); XII.4.1 and XII.4.2 are in
  `ExposeXII/RelativeComparison*.lean`.
  Proved, for `X` H-projective (a closed subscheme of some `ℙⁿ_ℂ`), by Serre's route
  (`ExposeXII/GAGASerre.lean` and the `GAGA*` files it imports):
  - XII.4.3, `Hⁱ(X, F) ≅ Hⁱ(X^an, F^an)` for coherent `F`
    (`projectiveCohomologyComparisonStatement`), from the case of `𝒪(d)` on `ℙⁿ` by a Čech–Laurent
    computation (`projectiveSpaceTwistComparisonStatement`) and the acyclicity of `F^an` on the
    standard charts (`projectiveSpaceAnalyticLerayStatement`, from syzygies by twisting sheaves and
    the finite global dimension of the chart rings);
  - the full faithfulness in XII.4.4, `Hom(F, G) ≅ Hom(F^an, G^an)` for coherent `F`, `G`
    (`bijective_analytification_map_of_isHProjective`), and for every separated `X` locally of
    finite type, that `F^an` is of finite presentation
    (`AnalyticGluing.isFinitePresentation_analytification`, `ExposeXII/GAGAHom.lean`).

  - XII.4.4 in full for `X` H-projective (`projectiveCoherentEquivalenceStatement`,
    `ExposeXII/GAGASerreEssSurj.lean`), with the Cartan–Serre finiteness theorem in degree 1, for
    every compact Hausdorff complex analytic space (`cartanSerreFinitenessOneStatement`,
    `Foundations/Analytic/CartanSerreOne.lean`: Fréchet topologies on sections defined by jets,
    compact restrictions, Čech `H¹` and Schwartz's theorem), by Serre's argument on `X ⊆ ℙⁿ`; with Oka's theorem
    at sheaf level (`AnalyticGeometry.isCoherent_unit_of_isAnalyticSpace`), twists by line
    cocycles, and Serre vanishing on closed subschemes of `ℙⁿ`.

  - for every proper `X` over `ℂ` (universe 0): XII.4.3 (`cohomologyComparisonStatement`,
    `ExposeXII/GAGAProper.lean`), XII.4.4 (`coherentEquivalenceStatement`,
    `ExposeXII/GAGAProperEssSurj.lean`; "coherent" is "of finite presentation", the same by Oka's
    theorem) and XII.4.6 in both cases (`finiteAnalyticEquivalenceStatement`,
    `ExposeXII/GAGAProperFiniteEquivalence.lean`; analytic spaces are Hausdorff), with the finiteness of
    `Hᵖ(X^an, F^an)` (`AnalyticGluing.finite_H'_analytification`). The proofs use induction on the
    support and an eigenvalue argument, not Chow's lemma and relative GAGA as in SGA;
  - XII.4.6 for finite étale coverings, for `X` H-projective
    (`finiteAnalyticEquivalenceAt_true_of_isHProjective`, `ExposeXII/GAGAFiniteEtale.lean`), and the
    injectivity in XII.4.5 for every separated `X` locally of finite type (`eq_of_analyticMap_eq`,
    `injective_analyticMapOver`, `ExposeXII/AnalyticFaithful.lean`). The repo's statement of
    XII.4.6 now asks the analytic space to be Hausdorff, as SGA's analytic spaces are: without it,
    `ℙ¹(ℂ)` with one point doubled is a counterexample.
  - XII.4.6 for finite (ramified) morphisms, for `X` H-projective: full faithfulness of `X' ↦ X'^an`
    (`bijective_analyticMapOver_of_isFinite`, `ExposeXII/GAGAFinite.lean`), from
    `(f_*𝒪_{X'})^an ≅ (f^an)_*𝒪_{X'^an}` for `f` finite
    (`isIso_directImageComparison_analyticMap`, `ExposeXII/AnalyticFiniteDirectImage.lean`). The
    finite case is thereby reduced to essential surjectivity
    (`finiteAnalyticEquivalenceAt_false_iff_of_isHProjective`), which is proved.
  - XII.4.6 for `X` H-projective, finite (ramified) and finite étale cases
    (`finiteAnalyticEquivalenceAt_of_isHProjective`, `ExposeXII/GAGAFiniteEquivalence.lean`): every
    Hausdorff analytic space finite over `X^an` is `X'^an` for a finite `X'`
    (`AnalyticGluing.exists_iso_analyticSpace_of_isFiniteMap`), from Grauert's finite mapping theorem
    for the structure sheaf, for any Hausdorff spaces and finite `p`
    (`AnalyticGeometry.isFinitePresentation_pushforward_unit`,
    `Foundations/Analytic/FiniteMapGrauert.lean`).

  Not proved: the Cartan–Serre finiteness theorem in degrees `> 1`
  (`CartanSerreFinitenessStatement`; GAGA does not need it);
  Grauert's theorem for modules other
  than the structure sheaf.
- XII.5.1 (Riemann existence) is proved for every `X` locally of finite type over `ℂ`
  (`schemeRiemannExistenceStatement`, universe 0, with topological coverings of `X(ℂ)`;
  `riemannExistenceStatement`, the affine form in every universe; `AnalyticGluing.analyticRiemannExistence`
  with `X^an`, for separated `X`), without resolution of singularities; XII.5.2 follows
  (`schemeFundamentalGroupComparisonStatement`, the existence of an isomorphism). Earlier special cases:
  - for `X` H-projective (a closed subscheme of some `ℙⁿ_ℂ`), from GAGA
    (`AnalyticGluing.isEquivalence_schemePointsFunctor_of_isHProjective`,
    `ExposeXII/RiemannProjective.lean`): a finite covering of `X(ℂ)` is a complex analytic space
    finite over `X^an` (`ExposeXII/CoveringAnalyticSpace.lean`), its direct image algebra is
    `F^an` for a coherent `F` by XII.4.4, and `F` is a finite étale algebra; with XII.5.2 for
    connected H-projective `X`
    (`AnalyticGluing.nonempty_etaleFundamentalGroup_continuousMulEquiv_of_isHProjective`);
  - for every proper `X` (`isEquivalence_schemePointsFunctor_of_isProper`), with XII.5.2 as the existence
    of an isomorphism (`nonempty_etaleFundamentalGroup_continuousMulEquiv_of_isProper`);
  - when `X(ℂ)` is simply connected
    (`isEquivalence_schemePointsFunctor_of_simplyConnectedSpace`);
  - for schemes locally of finite type over `ℂ` of dimension `≤ 1` (`curveRiemannExistence`,
    `schemeCurveRiemannExistence`);
  - for `𝔾_m` (`riemannExistence_laurentPolynomial`);
  - for `ℂ` minus a finite set and its finite étale coverings
    (`PuncturedPlane.riemannExistence_coordRing`, `PuncturedPlane.riemannExistence_finiteEtale`),
    by this project's route, not SGA's: a meromorphic function with a single pole on a compact
    Riemann surface (`AnalyticGeometry.exists_meromorphic_single_pole`).

  For every `X`, `Ψ` is fully faithful (`schemePointsFunctorFullyFaithful`), and the scheme and
  affine forms of XII.5.1 are equivalent (`schemeRiemannExistence_iff`).
- XII.5.2 follows from XII.5.1 alone, for every connected `X`
  (`schemeFundamentalGroupComparison_of_riemannExistence`, with the isomorphism stated as
  `Nonempty`; affine form `fundamentalGroupComparison_of_riemannExistence`), because `X(ℂ)` is
  locally path-connected and semilocally simply connected (`locallyPathConnectedStatement`,
  `semilocallySimplyConnectedStatement`, without triangulation). The surjection
  `π̂₁(X(ℂ)) ↠ π₁(X)` needs no XII.5.1 (`surjective_autWhiskerLeft_schemePointsFunctor`).
- For `ℙ¹_ℂ` minus `n + 1 ≥ 1` points, `π₁` is isomorphic to the profinite completion of a free
  group on `n` generators (`PuncturedPlane.etaleFundamentalGroup_mulEquiv_completion_freeGroup`;
  an abstract isomorphism, with no generators identified with loops or inertia).

XII.2.5 is in `NormalConnectedComplement`, the agreement of `θ_p` with SGA's Leray maps in `RelativeComparisonLeray`, XII.5.3
in `NormalCoveringsFullyFaithful`; XII.5.4 is proved in general, with
uniqueness and without resolution of singularities (`grauertRemmertStatement`, `grauertRemmert_existsUnique`,
`ExposeXII/GrauertRemmertProof.lean`; `notes/log/2026-12-03-sga1-next16-grauert-remmert-proved.md`). XII.5.5: its first part
(`SinCoveringNoExtension`), and the codimension 2 part for étale coverings (`grauertRemmertEtaleStatement`). Zariski's example
of XI.3 over `ℙ¹` is `zariskiExample_projectiveLine`
(`notes/log/2026-12-03-sga1-next15-grauert-remmert-without-resolution.md`).

XII.5.5 for ramified coverings, in codimension at least 2 (in terms of heights of ideals of germs), is
`nonempty_normalExtension_of_codimAtLeastTwo`; the last sentence of XI.6.11 is `extEquivPrimitivePicHomCartier`
(`notes/log/2026-12-03-sga1-next18-ramified-coverings-last-reading.md`). The current list is `notes/topics/sga1-open-items.md`.

#### XIII — Cohomological properness

**Defined:** in §1, 1.1–1.2, 1.5 a) and c), 1.6 and 1.13 1). For sheaves of groups, 1.3.1 (ii)
is the definition, since stacks of torsors and their inverse images are not available.

**Proved:**

- SGA 4 VIII 5.2 (degree 0), 5.5 and 5.8.
- SGA 4 VIII 5.6 for étale sheaves of sets (`IntegralBaseChangeStatement`, used in 1.9):
  `integralBaseChangeStatement` (`ExposeXIII/IntegralBaseChange.lean`), from Stacks 0EYP (Gabber)
  through `Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom` (Foundations). Hence 1.9 for sheaves
  of sets: in dimension `≤ 0` (`isCohomologicallyProperLEZero_pushforward_iff_of_isIntegralHom`)
  and in dimension `≤ -1` (`isCohomologicallyProperLENegOne_pushforward_iff_of_isIntegralHom`).
- 1.4 for sheaves of sets, over every base: `properBaseChangeStatement` proves
  `ProperBaseChangeStatement` (`isCohomologicallyProperLEZero_of_isProper`,
  `ExposeXIII/ProperBaseChangeGeneral.lean`), from proper base change in degree 0 (Stacks 0A3U)
  through `Scheme.isIso_etaleBaseChangeMap_of_isProper` (Foundations). Hence 1.8 for sheaves of
  sets, in dimension `≤ 0` over every base (`IsCohomologicallyProperLEZero.comp_isProper`) and in
  dimension `≤ -1` (`IsCohomologicallyProperLENegOne.comp_of_universallyClosed`). Over a locally
  noetherian base 1.4 also has a proof by SGA 4's argument, from Gabber's theorem
  (`isCohomologicallyProperLEZero_of_isProper_of_isLocallyNoetherian`).
- SGA 4 XII 5.5 for étale coverings, the form of 1.4 used in §§2–4
  (`HenselianEtaleCoveringsOfClosedFibreStatement`): `henselianEtaleCoveringsOfClosedFibreStatement`
  (`ExposeXIII/ProperBaseChangeFiniteEtale.lean`), which is IX.1.10 over a henselian local ring
  (Stacks 0A48).
- 2.0–2.0.3 and 2.1.1 (locally constant sheaves).
- 3.2 1), for every field (`fieldCohomologicalPropernessStatement`).
- 4.0.
- 4.4, first part, at all geometric points.
- 4.5.
- 5.1, 5.3 and 5.4.
- 5.2 (`absoluteAbhyankarStatement` proves `AbsoluteAbhyankarStatement`,
  `ExposeXIII/AbhyankarMixed.lean`), in every characteristic: in mixed characteristic the
  ramification indices above each `(fᵢ)` have a common multiple prime to `p`
  (`exists_ramificationIdx_dvd_notMem_maximalIdeal`), by XIII.5.3 over the strict henselization.

**Partial:**

- 1.4 for sheaves of groups, in dimension `≤ -1`, for every universally closed `f`
  (`isCohomologicallyProperLENegOneGroup_of_universallyClosed`); hence 1.9 for sheaves of groups
  in dimension `≤ -1` (`isCohomologicallyProperLENegOneGroup_pushforward_iff_of_isIntegralHom`).
- 1.7 for sheaves of groups, in dimension `≤ -1`
  (`IsCohomologicallyProperLENegOneGroup.pushforward`).
- 2.3 b), for Galois étale coverings of a connected `U` whose group has order prime to the residue
  characteristics of `S`, for every `X/S`, `Y` and `U` (`isTamelyRamifiedCovering_of_isGalois`,
  `ExposeXIII/GaloisCoveringsTame.lean`); SGA states it for torsors under a sheaf of groups. The
  case of a curve over a separably closed field, used in 2.12, is `galoisCoveringsTameStatement`.
- 4.7–4.8: the group theory, without closures.

**Stated, not proved:**

- 2.3 a) and 2.4 1), for sheaves of sets (`TameRamificationAtMaximalPointsStatement`,
  `TameBaseChangeStatement`).
- 5.5, existence part (`RelativeAbhyankarStatement`); proved over every locally noetherian base
  whose local rings are normal domains, in every characteristic
  (`relativeAbhyankarOver_of_isIntegrallyClosed`, `ExposeXIII/RelativeAbhyankarNormalMixed.lean`),
  through SGA 2 XIV 1.20, XIII.5.4 over a general base, the transfer of tameness from the geometric
  fibres and XIII.5.2. Non-normal `S` remains (SGA's 5.5 does not ask `S` normal).

**Out of scope**, with what is proved:

- 2.12: its "in other words" form on `ℙ¹` over an algebraically closed `k`, with the inertia
  conditions, for `(g, n) = (0, 0)`, `(0, 1)` at the point `∞` and `(0, 2)` at the points
  `0, ∞`, without Riemann existence (`tameCurvePrimeToPConclusion_projectiveLine_zero`,
  `tameCurvePrimeToPConclusion_projectiveLine_one`,
  `tameCurvePrimeToPConclusion_projectiveLine_two`). 2.12 implies that form
  (`tameCurvePrimeToPStatement_of_tameCurveFundamentalGroupStatement'`).
- 2.13:
  - the Artin–Schreier description of `Hom(π₁(𝔸¹_k), ℤ/p)` (`affineLineArtinSchreier`);
  - `π₁(𝔸¹_k)` is not topologically finitely generated
    (`not_isTopologicallyFG_fundamentalGroup_affineLine`);
  - the necessary condition of Abhyankar's conjecture (`sylowSup_eq_top_of_affineLine`);
  - for the sufficiency: `p`-groups (`exists_surjective_fundamentalGroup_affineLine_of_isPGroup`),
    `S₃` for `p = 2` and `A₄` for `p = 3` (`exists_surjective_of_mulEquiv_perm_fin_three`,
    `exists_surjective_of_mulEquiv_alternatingGroup_fin_four`), and Serre's theorem on `p`-group
    kernels (`SerrePKernel.affineLinePExtension`), with which the conjecture is reduced to
    Raynaud's cases A and B (`SerrePKernel.abhyankarAffineLine_of_patching_of_caseB`);
  - the remark that, for an extension `k ⊆ k'` of algebraically closed fields,
    `π₁(𝔸¹_{k'}) → π₁(𝔸¹_k)` is surjective, and in characteristic `p > 0` not bijective when
    `k' ≠ k` (`surjective_etaleFundamentalGroup_map_affineLine`,
    `not_bijective_etaleFundamentalGroup_map_affineLine`,
    `ExposeXIII/AffineLineScalarExtension.lean`; Stacks 0A47).
- §3, apart from 3.2 1). 3.1 1), 3.3, 3.4 and 3.5 are stated.
  - Of the inputs, SGA 4 XV 4.1 is proved in base-change form (Stacks 0EYS,
    `Scheme.isIso_etaleBaseChangeMap_of_flat_of_geometricallyReduced`, Foundations) and, from it,
    in the Milnor-fibre form used here (`localAcyclicityFlatReducedStatement` proves
    `LocalAcyclicityFlatReducedStatement`, `ExposeXIII/LocalAcyclicitySmooth.lean`, through
    `Foundations/Etale/LocalAcyclicityMilnorOfBaseChange.lean`). SGA 4 XV 2.1 is proved in degree 0
    (`isUniversallyLocallyZeroAcyclic_of_smooth`) and reduced to the triviality of `π₁^L` of the
    Milnor fibres (`localAsphericitySmoothStatement_of_forall_subsingleton`); its non-abelian
    degree-1 part (`LocalAsphericitySmoothStatement`) is open, the Stacks library having only
    abelian coefficients (0GJQ). Smooth base change in degree 0 for sheaves of sets (SGA 4 XVI 1.1):
    `isIso_etaleBaseChangeMap_of_smooth`.
  - 3.3 and 3.4 for étale `f` (`exists_isUniversallyLocallyOneAspherical_of_etale`), and for
    smooth `f` given SGA 4 XV 2.1 (`exists_isUniversallyLocallyOneAspherical_of_smooth`).
  - Over a field, every morphism is locally, not universally, `1`-aspherical
    (`isLocallyOneAspherical_of_field`).
  - The desingularization hypotheses hold for integral schemes of dimension `≤ 1` of finite type
    over a perfect field (`desingularizableUpTo_one`, `stronglyDesingularizableUpTo_one`).
- 4.4, second and third parts. The second part, without the section, is proved over a field
  (`properSmoothHomotopyExactSequence_of_field`), at the closed point of a complete regular local
  base (`isProLShortExact_of_isRegularLocalRing`), and over a complete discrete valuation ring
  with separably closed residue field
  (`properSmoothHomotopyExactSequence_of_isDiscreteValuationRing`).
- 4.6:
  - for `π₁^L`, with `X` proper and reduced (`bijective_proLMap_prod_of_isProper`);
  - with `k` algebraically closed (SGA: separably closed) and `X`, `Y` connected, the
    surjectivity half, in every characteristic (`surjective_map_prod_of_isAlgClosed`);
  - with `k` algebraically closed (SGA: separably closed), in characteristic 0 and without
    resolution of singularities, `π₁(X ×ₖ 𝔸¹) ≅ π₁(X)` for `X` connected, normal and locally of
    finite type (`bijective_map_prod_affineLine_of_isNormalScheme`);
  - for `k` algebraically closed of characteristic 0, without resolution of singularities, 4.6
    for `X` connected, normal, locally of finite type and `Y` connected, normal (or smooth),
    quasi-compact, quasi-separated, locally of finite type
    (`bijective_map_prod_of_isNormalScheme_of_isNormalScheme`,
    `bijective_map_prod_of_isNormalScheme_of_smooth`, with `affineLineOpenInvarianceStatement`,
    `ExposeXIII/KunnethCurveInvariance.lean`).

**Not formalized** (this list is old: see the later entries below and the XIII rows of
`notes/topics/sga1-open-items.md`):

- For sheaves of groups: 1.8; 1.4 in dimension `≤ 0` (neither proved nor stated); 1.7 and 1.9 in
  dimension `≤ 0`; dimension `≤ 1`; 2.4 1).
- The equivalences of 1.3.1, 1.5 b), 1.13 2)–3) and 1.10–1.17 apart from 1.13 1) (see the module
  docstring of `ExposeXIII/CohomologicalProperness.lean`).
- 2.3 b) for torsors that are not Galois coverings with constant group.
- The items of §2 on sheaves of groups and stacks (2.1.3–2.1.6, 2.2, 2.5–2.9), 2.4 2) and 2.11.
- 3.1.1–3.1.3, 3.1 2) and 3.2 2).
- Appendix II (6.1–6.3).

### Open statements

The rows that used to be here are settled: `MultiplicityOneNormalFibreStatement`, `SmoothOfMultiplicityOneStatement`,
`TameRamificationAtMaximalPointsStatement`, `TameBaseChangeStatement` and `RelativeAbhyankarStatement` are proved, and
`ExactSequenceStatement` (IX.6.1 without a separation condition on the fibre) is false (`not_exactSequenceStatement`). What is
still open in SGA 1 is listed in `notes/topics/sga1-open-items.md`. The out-of-scope `…Statement` definitions are in the
Foundations README.

### Corrections to SGA 1

The exposé READMEs under `translation/SGA1/` record, in a table "Found during the Lean
formalization", the points where SGA 1 is wrong or needs an extra hypothesis, with the Lean
declaration that proves or records the corrected form. They concern I.7.9, I.9.8, I.10.4 (ii),
II.2.5 (and with it the sufficiency in II.2.6),
I.10.7 and I.10.9, V.6.8, V.6.11, V.6.12, the remarks after VI.6.1, VI.9, IX.5.4, IX.6.1 (`not_exactSequenceStatement`), the end of IX.6.10
(`exists_universallyOpen_and_not_exists_iso_pullback`), XIII.4.5.1 (`isEmpty_rigidPrincipalClasses_equiv_contHomConj`), X.1.10, the uniqueness
of the group structure on a principal covering of an abelian variety in XI.2, and the proof of
XIII.1.3.1 (recorded in the definition `IsCohomologicallyProperLEZeroGroup`). The same READMEs
list misprints found by the translators (for example IX.2.5, `S'' → S`).

### Foundations

`SGA.Foundations` (`lean/SGA/Foundations/`, about 600 files) contains what SGA 1 needs and
mathlib lacks. The module docstring of `SGA/Foundations.lean` lists the areas:

- EGA II: quasi-affine, ample and quasi-projective morphisms, relative `Proj`, norms and Chow's
  lemma.
- Commutative algebra: regular local rings, Auslander–Buchsbaum, factoriality and Zariski–Nagata
  purity; dimension theory; E. Noether's finiteness of integral closure
  (`Algebra.FiniteType.finite_integralClosure`) and the finite normalization of an integral scheme
  of finite type over a perfect field (`isFinite_fromNormalization_fromSpecStalk_genericPoint`).
- Smooth morphisms: generic smoothness over a perfect field; smooth morphisms are geometrically
  reduced.
- Henselization, strict henselization, strict localization and étale stalks (EGA IV 18).
- Limits of schemes and of finite étale coverings: EGA IV 8 and 15.5.1.
- Cohomology: Čech and derived cohomology of quasi-coherent sheaves, and the EGA III theorems
  (Serre vanishing, finiteness, formal functions, Zariski connectedness, Stein factorization, flat
  base change, Grothendieck existence).
- Euler characteristic (`Cohomology/EulerCharacteristic*`): `hᵖ` and `χ` of coherent modules on
  proper schemes over a field; `χ(Y, 𝒪_Y) = d · χ(X, 𝒪_X)` for `X` proper over a field and
  `Y → X` finite étale of degree `d`, in every characteristic, by dévissage and without
  Riemann–Roch (`eulerCharFiniteEtaleStatement`); on an integral noetherian scheme, an additive
  function of coherent modules that vanishes on modules supported in proper closed subsets is
  determined by the generic rank (`exists_additive_eq_mul_unitModule`).
- Formal schemes.
- Étale sheaves, torsors and non-abelian `H¹`.
- Gabber's theorem and proper base change in degree 0 (`Etale/Gabber*`, `Limits/EtaleSections*`,
  `EtaleStalkProper*`):
  - Gabber's theorem for proper schemes over a noetherian henselian local ring (Stacks 0A3S,
    `properHenselianSectionsStatement`);
  - SGA 4 VII 5.7 (surjectivity) in degree 0, for inverse images over a cofiltered limit of
    quasi-compact quasi-separated schemes with affine transition maps
    (`Scheme.exists_toLimitSections_eq`), and VIII 5.2 in degree 0
    (`Scheme.pushforwardStalkStrictLocalizationStatement`);
  - the base change morphism of a universally closed morphism is injective on stalks
    (`injective_sheafFiber_etaleBaseChangeMap_of_universallyClosed`);
  - an étale morphism with finite fibres and one geometric point in each fibre is an isomorphism
    (`isIso_of_forall_geometricFiberCard_eq_one`);
  - for a proper scheme over a noetherian henselian local ring, every clopen subset of the closed
    fibre is the trace of a clopen subset
    (`exists_isClopen_preimage_closedFibre_of_henselianLocalRing`).
- Base change theorems of the Stacks library, for étale sheaves of sets, transported from sheaves
  with values in `Type (u + 1)` to the repository's `Type u` (`Etale/UniverseLift`,
  `Etale/StacksComparison`: `Scheme.isIso_etaleBaseChangeMap_app_iff_ulift`,
  `Scheme.isIso_etaleBaseChangeMap_app_iff_smallEtaleSetBaseChange`):
  - integral base change, SGA 4 VIII 5.6 (Stacks 0EYP,
    `Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom`, `Etale/IntegralBaseChange`);
  - proper base change in degree 0 over every base, SGA 4 XII 5.1 (i) (Stacks 0A3U,
    `Scheme.isIso_etaleBaseChangeMap_of_isProper`, `Etale/ProperBaseChange`);
  - base change along a flat morphism, locally of finite presentation, with geometrically reduced
    fibres, SGA 4 XV 4.1 in base-change form (Stacks 0EYS,
    `Scheme.isIso_etaleBaseChangeMap_of_flat_of_geometricallyReduced`,
    `Etale/LocalAcyclicityFlatReduced`).
- Local acyclicity (`Etale/LocalAcyclicity*`): locally acyclic morphisms through Milnor fibres
  (SGA 4 XV 1.11), the base change form of Stacks 0A3H and 0EZX, base change morphisms on stalks
  through strict localizations; a connected scheme integral over a strictly henselian local ring
  is simply connected (`isIso_of_isFinite_of_etale_of_isIntegralHom`).
- Pro-objects; the profinite completion of a finitely generated group is topologically finitely
  generated (`ProfiniteGrp.ProfiniteCompletion.exists_finset_dense_closure`).
- Embeddings into `ℂ` of fields of characteristic 0 with `#k ≤ 𝔠`
  (`Complex.nonempty_ringHom_of_mk_le_continuum`).
- Group schemes (`GroupScheme/`): multiplication by `n` acts as `n` on the cotangent space at the
  origin of a monoid scheme over a field, so it is injective on the local ring there when the
  scheme is locally noetherian and `n` is invertible
  (`AlgebraicGeometry.GroupScheme.injective_stalkEnd_pow`); points with values in local rings.
- Topology (`Topology/`):
  - topological coverings;
  - `π₁` of a compact, R₁, path-connected, locally path-connected and semilocally simply
    connected space is finitely generated (`FundamentalGroup.fg_of_compactSpace`);
  - van Kampen for any open cover (groupoid and group forms, and a presentation);
  - `π₁` of finite products, and products of covering maps;
  - connected finite coverings of punctured discs are Kummer coverings
    (`Complex.exists_homeomorph_powRestrict_of_connectedSpace`), and those of `(Δ*)ᵖ × Δ^q` are
    quotients of multi-Kummer coverings (`Complex.exists_subgroup_continuousMap_multiPowRestrict`);
  - `π₁(C ∖ S)` is free on loops around the points of `S`, for `C ⊆ ℂ` open and convex and `S`
    finite (`Complex.exists_freeGroupBasis_fundamentalGroup_diff`);
  - path lifting for proper maps with finite fibres that are coverings over a subset
    (`IsCoveringMapOn.exists_path_lift`, `Topology/CoveringMapOn.lean`);
  - monodromy is transitive on path-connected finite coverings
    (`TopCat.FiniteCovering.exists_monodromy_eq`).
- Semialgebraic geometry (`Semialgebraic/`): Tarski–Seidenberg, the monotonicity theorem,
  semialgebraic choice for compact fibres, a Kurdyka–Łojasiewicz inequality and a
  gradient-descent retraction, so that real algebraic sets are locally contractible, locally
  path-connected and semilocally simply connected
  (`MvPolynomial.locallyContractibleSpace_setOf_eval_eq_zero`,
  `MvPolynomial.semilocallySimplyConnectedSpace_setOf_eval_eq_zero`).
- Analytic geometry and Riemann surfaces (`Analytic/`):
  - convergent power series, Rückert's Nullstellensatz and analytification;
  - sheaves of modules on locally ringed spaces with pullback, pushforward and the maps
    `Hⁿ(Y, M) → Hⁿ(X, f^*M)`;
  - finite and étale morphisms of analytic spaces; the localizations used to glue `X^an`;
  - Oka's coherence theorem, germ form (`AnalyticGeometry.okaCoherence`), and Theorem B for `𝒪`
    on `Δ × ℂᵃ × (ℂ*)ᵇ` (`AnalyticGeometry.polydiscProductVanishing`), both stated in
    `Analytic/Statements.lean`;
  - Dolbeault's lemma and the first Cousin problem on a disc
    (`AnalyticGeometry.exists_contDiffOn_dbar_eq_ball`,
    `AnalyticGeometry.exists_differentiableOn_sub_eq_of_cocycle`);
  - L. Schwartz's theorem on compact perturbations; Montel's theorem;
  - on a compact Riemann surface, every point is the only pole of some meromorphic function
    (`AnalyticGeometry.exists_meromorphic_single_pole`, Forster 14.13);
  - the compact Riemann surface obtained by filling in the punctures of a finite covering of
    `ℂ ∖ S`.
- Field patching (`Patching/`): Cartan factorization and patching of free modules and of Galois
  algebras, on `ℙ¹` over `k⟦t⟧` and on a double cover of that configuration modelled on
  Harbater–Stevenson's node (the identification with their nodal model is not formalized).

### Mathlib correspondences

SGA works with locally noetherian schemes after no. I.2 and defines étale as flat + unramified of
finite type. Mathlib's `Etale` is formally étale of finite presentation. On a locally noetherian
base these agree (`etale_of_flat_unramified_locallyNoetherian`). Universally injective is SGA's
radicial.

| SGA 1 I | Mathlib |
| --- | --- |
| I.1 `Ω¹_{X/Y}` | `Ω[S⁄R]`, `FormallyUnramified` |
| I.2 quasi-finite | `Algebra.QuasiFinite`, `LocallyQuasiFinite`, `QuasiFiniteAt` |
| I.3 net / unramified | `FormallyUnramified`, `Algebra.Unramified` |
| I.3.1 residue / `mS = n` | `FormallyUnramified.iff_map_maximalIdeal_eq` |
| I.3.4 graph | `pullback_lift_diagonal_isPullback` |
| I.4 étale | `Etale`, `Algebra.Etale` |
| I.4.9 covering | `IsFinite` + `Etale`, `CommAlgCat.FiniteEtale` |
| I.5.1 étale + radicial | `IsOpenImmersion.of_flat_of_mono` |
| I.5.5 uniqueness | `FormallyUnramified.hom_ext` |
| I.7 standard étale | `StandardEtalePair`, `IsStandardEtale` |
| I.7.6–I.7.8 | `IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn`, `IsEtaleAt.exists_isStandardEtale` |
| I.9.5 integral closure | `TensorProduct.toIntegralClosure_bijective_of_smooth` |
| I.10 normalization | `Scheme.Hom.toNormalization` |

| SGA 1 V, VI | Mathlib |
| --- | --- |
| V.4–V.5 Galois categories | `PreGaloisCategory`, `GaloisCategory`, `FiberFunctor` |
| VI.2 category over another | `BasedCategory`, `BasedFunctor`, `BasedNatTrans` |
| VI.4 fiber-category | `CategoryTheory.Functor.Fiber`, `HasFibers` |
| VI.5.1 cartesian morphism | `Functor.IsCartesian` |
| strongly cartesian | `Functor.IsStronglyCartesian` (Stacks 02XK) |
| VI.6.1 prefibered / fibered | `Functor.IsPreFibered`, `Functor.IsFibered` |
| VI.8 cloven / Grothendieck construction | `∫ᶜ`, `Pseudofunctor.CoGrothendieck.forget` |
| VI.9 split (1-functor) | `Functor.toPseudofunctor'` then `∫ᶜ` |
| VI.10 cocartesian | `Functor.IsCocartesian` |
| descent data, (pre)stack | `Pseudofunctor.DescentData`, `IsPrestack`, `IsStack` |

Added on 2026-12-03 (`notes/log/2026-12-03-axiom-xiii7-groups-dim-zero-connected-fibres.md`), over every base:

- 1.3.1 (ii) ⇔ (ii bis) for sheaves of groups in dimensions `≤ -1` and `≤ 0`; 1.4, 1.7, 1.8, 1.9 in
  dimension `≤ 0` (1.8 also in dimension `≤ -1`), torsors written `Hom(P, Q)`
  (`ExposeXIII/CohomologicalPropernessGroups.lean`).
- 2.1: normal crossings survive base change; 2.4 1) for sheaves of sets, case a)
  (`isCohomologicallyProperLEZero_of_isLocallyInverseImageFromBase`).
- 5.5, uniqueness (`existsUnique_iso_kummer`); 5.7, part of its first claim, at finite levels.

- 5.5, existence, over every base whose maximal points have characteristic 0, normal or not
  (`relativeAbhyankarOver_of_charZero_maximalPoints`, `ExposeXIII/RelativeAbhyankarGenericCharZero.lean`);
  over every base under a hypothesis that is not SGA's (`relativeAbhyankar_of_modelsEventuallyTame`).

- 5.5 over every base (`relativeAbhyankarStatement`, `ExposeXIII/RelativeAbhyankarGeneral.lean`), 2.3 a)
  (`tameRamificationAtMaximalPointsStatement`), 2.4 1) for sheaves of sets (`tameBaseChangeStatement`), and 5.6 for
  coverings (`isTamelyRamifiedCovering_iff_exists_kummer`).

- 5.6, the tame fundamental group (`tameFundamentalGroupEquiv`, as `∏ lim μ_n`), 2.3 b)
  (`isTamelyRamifiedSheaf_of_torsor`), 5.7 for finite constant groups, 2.4 1) b) for groups on strict
  localizations (`bijOn_h1Tame`), and part of dimension `≤ 1` for groups
  (`notes/log/2026-12-03-axiom-xiii10-xiii56-group-xiii23b-tame-torsors.md`).

- 1.4 in dimension `≤ 1` for `f` proper and `F` locally constant with one finite value
  (`isCohomologicallyProperLEOneGroup_of_isProper_of_locallyConstant`), one direction of 1.9, and the
  surjectivity in 1.13 2) (`notes/log/2026-12-03-axiom-xiii11-xiii14-locally-constant-groups.md`).

- 1.4 in dimension `≤ 1` for `f` proper and every ind-finite sheaf of groups
  (`isCohomologicallyProperLEOneGroup_of_isProper`; not for stacks), 1.9 and 1.13 2) as in SGA, 5.6 as
  `∏ ℤ_ℓ(1)` (`tameFundamentalGroupEquivProd`), 2.7 1) and part of 2.8 for sheaves of sets
  (`notes/log/2026-12-03-axiom-xiii12-xiii14-ind-finite-groups.md`).

- 1.13 3) (`isCohomologicallyProperLEZero_of_isQuotient`), the stalks of `R¹f_*` for sheaves of groups
  (`TorsorSpread`), 5.6.1 for coverings at finite levels
  (`notes/log/2026-12-03-axiom-xiii13-xiii133-stalks-of-r1.md`).

- 2.4 1) b) for tame locally constant sheaves of finite groups: `Ψ` is bijective on stalks
  (`isBijectiveTameBaseChangeR1`), and the last assertion (prime to the residue characteristics)
  (`isCohomologicallyProperLEOneGroup_of_isPrimeToResidueChars`)
  (`notes/log/2026-12-03-axiom-xiii14-xiii241-tame-torsors-case-b.md`).

- `R¹_tame` as a sheaf and 2.4 1) b) as an isomorphism of sheaves
  (`isInverseImage_tameR1BaseChange_of_isLocallyConstantConstructible`); one step of case a); 1.14 in degree 0 for
  sheaves of sets (`restrictsBijectively_specialization`)
  (`notes/log/2026-12-03-axiom-xiii15-xiii241-sheaf-xiii114.md`).

- 5.7 for constructible groups (`isTamelyRamifiedSheaf_torsor_iff_kummer_of_isConstructibleSheaf`, at finite
  levels), and 2.4.3 case a) on strict localizations
  (`notes/log/2026-12-03-axiom-xiii16-xiii57-constructible.md`).

- 2.4 1) in full, case a) included; 1.14 and 1.16 for sets and, for finite groups, the specialization maps on torsors
  and the sheaf `R¹f_*F` (which exists: `directImageR1`); 4.1, 4.2
  (`notes/log/2026-12-03-axiom-xiii17-xiii241a-xiii116-xiii41.md`,
  `notes/log/2026-12-03-axiom-xiii18-xiii42-xiii114-xiii116.md`). `f` is locally acyclic over
  `S` only, as in SGA, and 1.14 holds for ind-`L`-groups
  (`notes/log/2026-12-03-axiom-xiii19-r1-sheaf-xiii114-rigid-torsors.md`).
- 4.3 (`isProLShortExact_of_section`, `X_s` connected); 4.5 as a semidirect product
  (`notes/log/2026-12-03-axiom-xiii20-xiii43-xiii45-finite-fibres.md`).
- 1.8 in dimension `≤ 1` for ind-finite groups over any base (`IsCohomologicallyProperLEOneGroup.comp_of_isProper`);
  4.5.1 is false as printed (`isEmpty_rigidPrincipalClasses_equiv_contHomConj`), with a corrected form; the group theory of
  4.7.3 and 4.8 (`notes/log/2026-12-03-axiom-xiii21-xiii18-gerbes-xiii451.md`).
- 2.4 2) case b) for sets and groups over any base, case a) for sets with constructible sheaves on the base; 2.10 for
  `π₁^L` (cohomological properness over the strictly henselian ring); 4.5.3 in part
  (`notes/log/2026-12-03-axiom-xiii22-constructible-tame-r1.md`).
- 4.6 in characteristic 0 over an algebraically closed field, without resolution: `X` quasi-compact and `Y` of finite type
  (`bijective_map_prod_of_locallyOfFiniteType`), or `X` quasi-compact and quasi-separated and `Y` affine
  (`bijective_map_prod_spec`), both connected; `invarianceCharZeroStatement`; 2.4 2) case a) for groups; 4.4 first part; the
  fibre at another point in 4.5.3; existence of paths in 2.10
  (`notes/log/2026-12-03-axiom-xiii23-kunneth-constructible-groups.md`).
- 4.6 in characteristic 0 in full (`bijective_map_prod_of_connectedSpace`); 4.4 third part over a locally noetherian base,
  without its last sentence; 1.1, 1.6 in dimension `≤ 1`, 1.10.4 for direct images and 1.12 for stacks in groupoids
  given by their extension to all `X`-schemes; 2.6 for locally constant finite groups, 2.7 1), 2.9 and 3.2 2) in part
  (`notes/log/2026-12-03-axiom-xiii24-stacks-definition-normal-crossings.md`).
- 2.4 in full (2.4 2) case a) for sets too); 1.4 and 1.8 for stacks in groupoids in dimension `≤ 0`; 1.10.4 for inverse
  images; 4.5.2 for constant groups
  (`notes/log/2026-12-03-axiom-xiii25-stacks-proper-sheaf-from-base.md`).

- SGA 4 XV 2.1 for sets and groups (`localAsphericitySmoothStatement`, `LocalAsphericitySmooth*`); 4.4 second part and 4.5 for
  proper smooth `f` over a connected locally noetherian base (`properSmoothHomotopyExactSequence`)
  (`notes/log/2026-12-03-sga4-18-smooth-locally-aspherical.md`).
- 2.12 in characteristic 0, every genus and number of points, in universe 0 (`tameCurveFundamentalGroup_charZero`,
  `tameCurvePrimeToPConclusion_charZero`), with `inertiaLoopComparisonStatement`; the last step of 2.11 in part
  (`notes/log/2026-12-03-axiom-xiii26-tame-curve-characteristic-zero.md`).
- 2.12 as SGA states it, in every characteristic, in universe 0 (`tameCurveFundamentalGroupStatement_zero`,
  `tameCurvePrimeToPStatement_zero`); 2.11 for a section of a smooth relative curve in mixed characteristic; 2.10 for tame
  `π₁` and for `π₁^L` in part; 2.7 1), 2.8 in part
  (`notes/log/2026-12-03-axiom-xiii27-tame-curve-all-characteristics.md`).
- 4.7.4 and 4.8 for flat `f`; the tame specialization map of 2.10; 2.8 for sheaves of sets; 2.9 and a corrected 2.11 in
  part (2.11 is false as printed where branches of the divisor cross; by hand)
  (`notes/log/2026-12-03-axiom-xiii28-xiii474-coinvariants.md`).
- 1.4 and 1.8 in dimension `≤ 1` for stacks in groupoids given by their extension to all `X`-schemes
  (`isCohomologicallyProperStackLEOne_of_isProper`); finiteness of `H¹(U, F)` for a normal crossings complement; 2.9 and the
  last sentence of 4.4 over a locally noetherian base (`notes/log/2026-12-04-axiom-xiii29-xiii14-stacks.md`).
- 3.3 (`genericLocalAsphericityStatement`, resolution as a hypothesis, as in SGA; none for relative curves), 3.4 a), 3.5 for
  proper `f`; 4.5 for the complement of a divisor over a locally noetherian base; the main step of a corrected 2.11; 5.7 in
  part. The first claim of 2.5 is false (by hand)
  (`notes/log/2026-12-04-axiom-xiii30-generic-asphericity-last-reading.md`).
- 2.11 corrected (same branches through both points, `f` smooth); 4.4 second part and 4.5 for proper smooth `f` over any
  connected base; 2.8, 2.9 over any base if `U = X` and `f` is smooth; 5.1, 5.2, 5.5, 5.6, 5.7 with the limit `Ũ`
  (`notes/log/2026-12-04-axiom-xiii31-inertia-kummer-limit-any-base.md`).
- 2.0.3, 2.1.3, 2.1.4, 4.7.1, "topologically of finite presentation" in 4.8; 2.8 and 2.9 over any base for constant sheaves;
  4.4 third part over any connected base for smooth `Z`, its last sentence and 4.5 for normal crossings
  (`notes/log/2026-12-04-axiom-xiii32-tame-torsors-and-normal-crossings-any-base.md`).
- 2.10 from any base, and tame without "smooth"; 2.11 corrected, without "smooth"; 5.6.1; 1.5 c) for groups; 4.7.4 as a
  homeomorphism; 5.4 in part (`notes/log/2026-12-04-axiom-xiii33-base-change-specialization-kummer-limit.md`).
- 3.2 2) in characteristic 0 (any field, any quasi-compact quasi-separated `X`, ind-finite groups); 4.5 as a projective system;
  4.7.0 over a connected, locally arcwise connected base; the first claim of 2.5 is false
  (`not_isCohomologicallyProperLEZeroGroup_complement`)
  (`notes/log/2026-12-04-axiom-xiii34-characteristic-zero-group-systems-counterexample.md`).
- 3.1 1) a), first half: over a nonempty open part of an irreducible `S`, finite constant sheaves of sets are cohomologically
  proper in dimension `≤ 0` (`exists_isCohomologicallyProperLEZero_constantSheaf`); constructibility of `f_* F` is not yet proved
  (`notes/log/2026-12-04-axiom-xiii35-generic-base-change-constant-sheaves.md`).
- 3.1 1) a) as SGA states it (`genericCohomologicalPropernessStatement`); 3.1 1) b) when `S` is noetherian and Nagata and `X`, `Y`
  are of finite type (`notes/log/2026-12-04-axiom-xiii36-generic-constructible-sheaves.md`); 3.1 1) b) as SGA states it, for any
  irreducible `S` (`F` constructible in Stacks' sense, which is local on affine opens; the open `S'` is affine), with SGA 4 IX 2.6,
  2.14 for quasi-compact quasi-separated schemes and the comparison of the repo's constructible sheaves with Stacks'
  (`notes/log/2026-12-04-axiom-xiii37-constructible-any-base.md`).
- 3.4 a) and b) (`fieldLocalAsphericityStatement`; resolution asked only for integral schemes, as in the rest of §3); limits of
  strict localizations and of local acyclicity; 4.4, first part, with geometric points in separably closed fields
  (`notes/log/2026-12-04-axiom-xiii38-limits-of-strict-localizations.md`).
- 2.8 for sheaves of sets over any base, for `f` proper and smooth (SGA: proper of finite presentation, `U → S` locally
  0-acyclic); 2.3 a) and 5.5 with tameness at one geometric point above each point
  (`notes/log/2026-12-04-axiom-xiii39-tame-direct-image-any-base.md`).
- 2.9 over any base for tame locally constant sheaves of finite `L`-groups that are not constant, for `f` proper and smooth;
  a sheaf of groups whose sheaf of sets is locally constant with finite values is locally a constant group
  (`notes/log/2026-12-04-axiom-xiii40-tame-r1-any-base.md`).
- 5.4 over any base: the Kummer covering `U'₁ → U₁` is étale and tamely ramified relative to `S`
  (`notes/log/2026-12-04-axiom-xiii41-root-adjunction-tame.md`).

Open: 4.4 (bases that are not noetherian), 4.6 in characteristic `p`, 4.7.4 without "flat", equality in
the corrected 2.11, 1.11 2), small stacks (the existence of an
extension), 1.8 for stacks relative to `S`.

## SGA 2, Exposé I — Local cohomological invariants

Entry point: `lean/SGA/SGA2/ExposeI.lean`. Source: `translation/SGA2/ExposeI/`. Files below are in
`lean/SGA/SGA2/ExposeI/` unless prefixed `ExposeIII/`.

Coefficients are abelian sheaves on a topological space `X`. A closed support is `Z : Closeds X`; a
locally closed one is a witness `W : LocallyClosedIn X` (an open `V` and a closed subset of `V`);
support objects, section functors and their derived functors do not depend on the witness (I.2.2,
I.2.4). SGA's `H_Z^n` is `derivedGammaZSections`, the right derived functors of `Γ_Z`; the Ext model of
I.2.3 bis is `H_Z Z F n := Ext(ℤ_{Z,X}, F, n)` (`H_locallyClosed` for a witness), and
`derivedGammaZSectionsIsoH_Z` identifies the two. SGA's `ℋ_Z^n` is `derivedUnderlineGammaZ`, the derived
functors of `Γ̲_Z = ker(F → j_* j^* F)` (`underlineGammaZ`); I.2.11 compares it with the model
`sheafH_Z_n` (kernel, cokernel, `R^{n-1} j_*`). Mathlib supplies flasque sheaves, pushforward and
pullback, `Ext`, `Functor.rightDerived`, spectral objects and algebraic local cohomology.

### Proved

`F_U` is the restriction of `F` to an open `U`; `Z′` is closed in a locally closed `Z`, `Z″ = Z ∖ Z′`.

| SGA 2 I | Lean | Content |
| --- | --- | --- |
| I.1 (2), (8) | `gammaZ`, `gammaZSections` (`GammaZ.lean`); `underlineGammaZ` (`UnderlineGammaZ.lean`); `underlineGammaZSectionsEquiv`, `underlineGammaZPresheafFunctorIso` (`SupportedSheafSections.lean`) | closed `Z`; `Γ(U, Γ̲_Z F) = Γ_{Z∩U}(F_U)`, natural in `F` and `U`; `Γ̲_Z` additive, left exact |
| I.1 (3)–(4) | `LocallyClosedIn`, `LocallyClosedIn.gamma`, `gammaZSections_restrict_addEquiv` (`LocallyClosed.lean`); `LocallyClosedIn.ofClosed` (`ClosedAsLocallyClosed.lean`) | locally closed `Z`, independent of the open; closed `Z` as a witness |
| I.1 (6), (9) | `zZX_closed`, `underlineGamma_locallyClosed` (`ExtensionByZero.lean`) | closed `i_! = i_*`, open `i^! = i^*`; closed `ℤ_{Z,X}`; `Γ̲_Z` on the open of a witness |
| I.1.3–I.1.4 | `iBang_open`, `openExtensionByZeroAdjunction`, `restrictToOpen_injective` (`OpenExtensionByZero.lean`); `closedSupportAdjunction`, `locallyClosedSupportAdjunction`, `closedSupportPushforwardIso`, `closedSupportPullbackIso` (`ClosedSupportAdjunction.lean`) | `i_! ⊣ i^!` for open, closed, locally closed `Z`; `i_!` exact (closed: fully faithful); `i^!` preserves injectives; `i_* i^! ≅ Γ̲_Z` with counit the inclusion; `i^! ≅ i^* Γ̲_Z` |
| I.1 (13) | `LocallyClosedComposition.lean` | nested locally closed immersions: `(ij)_! = i_! j_!`, `(ij)^! = j^! i^!`, via a homeomorphism of support spaces, compatible with units and counits |
| I.1 (17) | `locallyClosedSingleExtensionSequence_shortExact`, `locallyClosedSingleExtensionSequenceFunctorIso` (`OpenExtensionCounit.lean`, `OpenClosedExtensionSequence.lean`, `LocallyClosedExtensionEndpoints.lean`) | short exact for every `G` on `Z`, natural in `G`; arrows the open counit (monic) and the closed unit (its cokernel); the ends are extensions along single witnesses for `Z″`, `Z′` |
| I.1.6, I.2.3 bis, inputs | `abelianSheafHom` (`InternalHom.lean`); `internalHomSectionsRestrictEquiv` (`TopologicalInternalHom.lean`); `internalSheafExtSheafificationIso` (`SheafExtLocalComparison.lean`); `abelianSheafHomPrecomp`, `internalSheafExtPrecomp` (`InternalHomPrecomposition.lean`, `InternalHomBifunctor.lean`); `localExtRestriction`, `internalExtPresheafSectionsEquiv_restrict` (`SheafExtRestriction.lean`); `localExtδ`, `restrictToOpen_map_shortExact` (`SheafExtConnecting.lean`) | `ℋom`, left exact, and sheaf Ext; `Γ(U, ℋom(F, G)) = Hom(F_U, G_U)`; sheaf Ext is sheafified local Ext, naturally; first-variable maps; restriction and connecting maps of local Ext |
| I.1.6 | `closedSupportHomEquiv` (`ClosedSupportHom.lean`); `closedSupportInternalHomFunctorIso` (`ClosedSupportInternalHom.lean`); `locallyClosedSupportInternalHomFunctorIso` (`InternalHomIntersection.lean`, `LocallyClosedSupportInternalHom.lean`); `openSupportHomEquiv` (`OpenSupportCohomology.lean`) | `Γ_Z = Hom(ℤ_{Z,X}, −)`, `Γ̲_Z = ℋom(ℤ_{Z,X}, −)`, natural; locally closed `Z`: the `ℋom` form, natural also in the open (`Hom` form: I.2.1); open `U`: `Hom(ℤ_{U,X}, F) = F(U)` |
| — | `closedSupportRestrictionIso` (`ClosedSupportRestriction.lean`) | `ℤ_{Z,X}` restricted to an open `U` is `ℤ_{Z∩U,U}`, compatibly with its integer presentation |
| I.1.7 | `ringedSpaceSupportHomEquiv` (`RingedSpaceSupportHom.lean`); `moduleShriekAdjunction`, `moduleShriekUnitHomEquiv`, `moduleShriekUnitHomEquiv_naturality`, `moduleShriekUnitHomEquiv_add` (`ModuleSupportAdjunction.lean`) | Modules, closed `Z`: `Hom(𝒪_X, Γ̲_Z F) = Γ_Z(F)`; locally closed `Z`: `i_! ⊣ i^!` and `Hom(i_!(𝒪_Z), F) = Γ_Z(F)`, natural and additive in `F` |
| I.1.8 | `exact_gammaZ_of_le`, `I_1_8_package` (`ExactSequences.lean`, `Flasque.lean`); `locallyClosedNestedGammaSequence_exact_and_mono`, `locallyClosedNestedGammaSequence_shortExact` (`LocallyClosedNestedGamma.lean`) | left exact, short exact for flasque `F`: closed `Z′ ⊆ Z` (first two names); locally closed `Z`, naturally (last two) |
| I.1.9 | `locallyClosedNestedSheafSequence_exact`, `locallyClosedNestedSheafInclusion_mono`, `locallyClosedNestedSheafSequence_shortExact` (`NestedSupportedPresheafSequence.lean`, `NestedSupportedSheafSequence.lean`, `LocallyClosedNestedSheafSequence.lean`) | the same for `Γ̲`; the maps are inclusion and restriction of sections |
| I.1.10 | `constantSupportSequence_shortExact` (`ConstantSupportSequence.lean`, `ConstantSupportSequenceCompatibility.lean`); `locallyClosedNestedObjectSequence_shortExact`, `nestedClosedSubspaceObjectSequence_shortExact` (`NestedSupportObjects.lean`, `NestedSupportLocallyClosed.lean`, `NestedSupportSubspace.lean`) | `0 → ℤ_{X∖Z,X} → ℤ_X → ℤ_{Z,X} → 0`, first map from the adjunction; `0 → ℤ_{Z″,X} → ℤ_{Z,X} → ℤ_{Z′,X} → 0` for any closed `Z′` of the subspace `Z` |
| | `nestedSupportObjectRestriction_internalHom`, `nestedSupportObjectInclusion_internalHom`, `nestedSupportInternalHomSequenceIso` (`NestedSupportInternalHom.lean`) | `Z` open ∩ closed: `ℋom(−, F)` of that sequence is the I.1.9 sequence, as short complexes; `Hom(−, F)`: I.2.8 |
| I.2.1, I.2.3 bis | `H_Z` (`DerivedFunctors.lean`); `derivedGammaZSections` (`DerivedSupportedSections.lean`); `derivedGammaZSectionsIsoH_Z` (`SupportedCohomologyComparison.lean`) | closed `Z`: the two `H_Z^n` agree naturally in every degree; `Γ_Z` left exact, `R^0 Γ_Z = Γ_Z` naturally |
| | `zZX_locallyClosed`, `H_locallyClosed`, `derivedGammaLocallyClosedIsoExt`, `locallyClosedSupportExtEquiv` (`LocallyClosedCohomology.lean`) | locally closed `Z`: the same, `ℤ_{Z,X}` a composite extension by zero; equal to closed-support cohomology on the witness's open |
| | `localCohomology` (`LocalCohomology.lean`); `ModuleCat.exists_isRegular_tfae` | algebraic `H_J^i(M)` (mathlib); Rees depth criterion for Exposé III |
| I.2.2 | `I_2_2_degree_zero`, `I_2_2_excision_degree_zero`; `supportedExcisionEquiv`, `closedSupportExcisionIso` (`SupportedExcision.lean`) | closed `Z ⊆ V`: `H_Z(X, F) = H_Z(V, F_V)` in every degree, natural; `j_! ℤ_{Z,V} ≅ ℤ_{Z,X}` |
| | `locallyClosedSupportIsoOfSameSet`, `derivedGammaLocallyClosedIndependenceIso`, `locallyClosedCohomologyEquivOfSameSet` (`LocallyClosedIndependence.lean`) | locally closed `Z`: `ℤ_{Z,X}`, `R^n Γ_Z` and Ext independent of the witness, natural |
| I.2.3 | `openSupportExtEquiv` | open `U`: `Ext^n(ℤ_{U,X}, F) = H^n(U, F_U)`, natural, compatible with connecting maps |
| I.2.3 bis (21 bis) | `closedSupportInternalSheafExtIso`, `closedSupportInternalSheafExtIsoModel`, `locallyClosedSupportInternalSheafExtIso` | `ℋ_Z^n` is sheaf Ext from `ℤ_{Z,X}`, closed and locally closed `Z`; also `sheafH_Z_n` |
| I.2.4 | `supportedCohomologySheafificationIso`, `supportedCohomologyPresheafSectionsEquiv` (`DerivedSupportedSheaves.lean`); `sheafH_Z_nSheafificationIso`; `underlineGammaLocallyClosedFunctor`, `locallyClosedCohomologySheafificationIso`, `derivedUnderlineGammaLocallyClosedIndependenceIso` (`LocallyClosedSupportedSheaves.lean`, `OpenSupportedSections.lean`) | `ℋ_Z^n` is the sheafification of `U ↦ H^n_{Z∩U}(U, F_U)`, natural, also for `sheafH_Z_n`; locally closed `Z`: ambient `Γ̲_Z`, its derived functors, the same formula, witness independence |
| I.2.5 | `derivedUnderlineGammaOfOpenIso` (`OpenDerivedSupportedSheaves.lean`) | open `U`: `ℋ_U^n = R^n i_*(F_U)`, natural; exactness of `i_*` not assumed |

**I.2.6**, for closed `Z` and an injective resolution `I` of `F`:

- `supportedTruncationSpectralSequence` (`LocalToGlobalSpectralObject.lean`,
  `LocalToGlobalSpectralSequence.lean`): canonical truncations of `Γ̲_Z I` under derived Hom from
  `ℤ_X`; all pages, differentials and next-page isomorphisms. Inputs: `Γ̲_Z` preserves injectives
  (`SupportedSheafInjective.lean`); `Γ(X, Γ̲_Z I)` computes `H_Z` (`LocalToGlobalResolution.lean`).
- `supportedTruncationSpectralSequenceE2Equiv` (`LocalToGlobalE2.lean`): `E₂^{p,q} ≅ H^p(X, ℋ_Z^q F)`;
  the pages live in `AddCommGrpCat.{u+1}` and the isomorphism crosses universes.
  `supportedLocalToGlobalAbelianSpectralObject_isFirstQuadrant` (`LocalToGlobalFirstQuadrant.lean`):
  every `E_r`, `r ≥ 2`, vanishes outside the first quadrant.
- `supportedSpectralObjectTotalEquivH_Z` (`LocalToGlobalTotalCohomology.lean`): the total groups are
  `H_Z`, by K-injectivity. `supportedCohomologyFiniteFiltration`,
  `supportedLocalToGlobalStablePageIsoGraded` (`LocalToGlobalConvergence.lean`): a finite image
  filtration of `H^n_Z` from 0 to the whole group, with graded pieces `E_r^{n−q,q}` for `r ≥ n + 2`.
- Functoriality in `F`
  (`LocalToGlobal{SpectralFunctoriality,PageMaps,E2Naturality,TotalNaturality,ConvergenceNaturality}.lean`):
  `supportedAbelianSpectralObjectMap` preserves connecting maps; `supportedTruncationSpectralSequenceMap`,
  `_d`, `_next` commute with differentials and next-page isomorphisms and are determined by the first
  page (`spectralSequence_hom_ext_firstPage`); the E₂, total (with `H_Z_map`), stable-page and
  filtration comparisons are natural (`supportedTruncationSpectralSequenceE2Equiv_naturality`,
  `supportedSpectralObjectTotalEquivH_Z_naturality`,
  `supportedLocalToGlobalStablePageIsoGraded_coefficient_naturality`,
  `H_Z_map_mem_supportedCohomologyFiltration`).
- `supportedTruncationSpectralSequenceFunctor` (`LocalToGlobalCoefficientFunctor.lean`) is a functor:
  these maps, and the total, filtration and graded maps, do not depend on the lift to resolutions;
  a change of resolution gives natural isomorphisms with the cocycle identity; the filtration on
  `H_Z` does not depend on the resolution (`supportedCohomologyFiltrationOnH_Z_independent`).
- Locally closed `Z`: all of the above for the ambient functor, with cohomology on `X` and abutment
  `H_locallyClosed`, as `locallyClosedTruncationSpectralSequence` and companions
  (`LocallyClosedLocalToGlobal{Resolution,SpectralSequence,Convergence,Maps,CoefficientFunctor,E2Naturality,TotalNaturality,ConvergenceNaturality}.lean`).
  Open `Z` is the witness `LocallyClosedIn.ofOpen`.
- `grothendieckSpectralSequenceOfSupportedSheaf` (`OpenInclusionLeray.lean`) names this sequence as
  the Grothendieck spectral sequence of `Γ(X, −) ∘ Γ̲_Z` (by definition, not a comparison);
  `openInclusionLerayE2Equiv`: for open `U`, `E₂^{p,q} ≅ H^p(X, R^q i_*(F_U))`;
  `locallyClosedTruncationSpectralSequenceE2WitnessEquiv` (`LocallyClosedWitnessChangeSpectral.lean`):
  the E₂ terms for two witnesses of one set agree.

| SGA 2 I | Lean | Content |
| --- | --- | --- |
| I.2.7 | `derivedSupportedSheafRestrictionIso` (`SupportedSheafRestriction.lean`); `SupportedSheafBoundary.lean`; `derivedUnderlineGammaZ_stalkSupport_subset_frontier` and its `sheafH_Z_n` and sheaf-Ext versions (`SupportedSheafStalkBoundary.lean`) | closed `Z`: `ℋ_Z^n` commutes with restriction to opens, is 0 on `X ∖ Z`, and on the interior of `Z` for `n > 0`; stalk support in `Z`, in `∂Z` for `n > 0`; also for sheaf Ext and `sheafH_Z_n` |
| | `derivedUnderlineGammaLocallyClosed_stalkSupport_subset_closure`, `_subset_frontier` (`LocallyClosedSheafBoundary.lean`) | locally closed `Z`: 0 off `Z̄`, and on the interior of `Z` for `n > 0`; stalk support in `Z̄`, in `∂Z` for `n > 0` |
| I.2.7 (23 bis) | `closedPushforwardCohomologyEquiv`, `derivedSupportedSheafClosedCohomologyEquiv` (`ClosedSupportCohomology.lean`); `derivedLocallyClosedSupportCohomologyEquiv`, `_naturality` (`LocallyClosedSupportCohomology.lean`) | closed pushforward preserves cohomology; `ℋ_Z^q F = i_* i^* ℋ_Z^q F` and `H^p(X, ℋ_Z^q F) = H^p(Z̄, i^* ℋ_Z^q F)` for `i : Z̄ → X`, natural, closed and locally closed `Z` |
| I.2.8 | `locallyClosedNestedCohomologySequence_exact`, `nestedClosedSubspaceCohomologySequence_exact` (`NestedSupportCohomology.lean`, `NestedSupportLocallyClosed.lean`, `NestedSupportSubspace.lean`); `ext_contravariant_exact` (`ExactSequences.lean`, generic, for a given short exact sequence) | Ext sequence of I.1.10, exact in every degree, natural, boundary the extension class; degree 0 for `Z` open ∩ closed: inclusion and restriction of sections |
| I.2.9 | `relativeCohomologySequence_exact`, `relativeBoundaryEquiv` (`RelativeCohomologySequence.lean`); `relativeRestriction_zero_sections`, `relativeSupportMap_zero_sections` (`RelativeCohomologySections.lean`); `ExposeIII/OrdinaryCohomologyRestriction.lean` | `H_Z → H(X) → H(X ∖ Z) → H_Z[1]` exact, injective at the start; degree 0: inclusion and restriction of sections; middle map ordinary restriction; `H^n(X ∖ Z) ≅ H^{n+1}_Z` if `H^n(X) = H^{n+1}(X) = 0` |
| I.2.10 | `locallyClosedNestedDerivedSheafSequence_exact`, `nestedClosedSubspaceDerivedSheafSequence_exact` (`LocallyClosedNestedSheafCohomology.lean`) | exact in every degree, natural; derived maps of the I.1.9 arrows, boundary from an injective resolution; first map monic; degree 0 gives I.1.9 |
| I.2.11 | `sheafH_Z_n` (`DerivedFunctors.lean`); `derivedUnderlineGammaZIsoModel` (`SupportedSheafModel.lean`, `DerivedSupportedSheafOne.lean`, `SupportedSheafDimensionShift.lean`) | `ℋ_A^0`, `ℋ_A^1` are kernel and cokernel of `F → f_*(F_{X∖A})`, `ℋ_A^i = R^{i−1} f_*(F_{X∖A})` for `i ≥ 2`, natural |
| I.2.12, inputs | `isFlasque_of_injective` (`InjectiveFlasque.lean`); `H_pos_subsingleton_of_isFlasque`, `H_pos_restrict_subsingleton_of_isFlasque` (`FlasqueCohomology.lean`); `gammaZSectionsFunctor_map_shortExact` (`SupportedSectionExactness.lean`); `DerivedFunctors.lean` | injectives are flasque; flasque sheaves are acyclic on every open; `Γ_Z` on every open is exact on sequences with flasque kernel; `H^n_Z` (`n > 0`) vanishes on injectives |
| I.2.12 | `derivedGammaZSections_isZero_of_isFlasque` (`FlasqueResolution.lean`); `H_Z_pos_subsingleton_of_isFlasque`, `H_Z_pos_restrict_subsingleton_of_isFlasque`; `LocallyClosedCohomology.lean`; `derivedUnderlineGammaZ_isZero_of_isFlasque`, `sheafH_Z_n_isZero_of_isFlasque`, `derivedUnderlineGammaLocallyClosed_isZero_of_isFlasque` | flasque `F`, `n > 0`: `H^n_Z = 0` in both forms (closed `Z` also on every open) and `ℋ^n_Z = 0`, closed and locally closed `Z` |
| | `isFlasque_iff_H_Z_one_subsingleton`, `isFlasque_iff_H_Z_pos_subsingleton` (`FlasqueVanishingCriterion.lean`) | `F` flasque iff `H^1_Z(X, F) = 0` for all closed `Z`, iff all positive `H_Z` vanish |
| I.2.13 | `I_2_13_degree_zero_mono_iff`, `I_2_13_degree_zero_one_iso_criterion`, `I_2_14_unit_sections_injective` (`ExactSequences.lean`) | `ℋ^0_Z = 0` iff `F → j_* j^* F` is mono (then injective on sections); `ℋ^0_Z = ℋ^1_Z = 0` iff it is an isomorphism |
| | `derivedSupported_vanishes_iff_intersectionRestriction` (`ExposeIII/CohomologyRestrictionCriterion.lean`) | every `N`: `ℋ^i_Z F = 0` for `i ≤ N` iff, on every open `V`, `H^i(V, F) → H^i(V ∩ U, F)` is bijective for `i < N`, injective for `i = N` |
| | `ExposeIII/RestrictionRedundancy.lean`; `derivedSupported_vanishes_iff_intersectionRestriction_bijective` (`ExposeIII/HigherRestrictionRedundancy.lean`) | `N > 0`: b) follows from a); `N = 1` directly, all `N` by complement-adapted injective effacement and dimension shifting |
| I.2.14 | `supported_vanishing_iff_relativeRestriction` (`RelativeCohomologySequence.lean`); `supported_vanishing_iff_ordinaryRestriction` (`ExposeIII/CohomologyRestrictionCriterion.lean`) | `H^i_Z(X, F) = 0` for `i ≤ n` iff `H^i(X) → H^i(X ∖ Z)` is bijective for `i < n`, injective for `i = n` (relative-sequence, resp. ordinary maps) |

Generic lemmas: `ExtRightDerived*`, `RightDerived*`, `SpectralObject*`, `SpectralSequence*`,
`HomComplex*`, `DerivedTruncation*`, `HomologicalSpectralObject`, `RepresentedFunctorSequence`.

### Open

- **I.1.1–I.1.2** in SGA's form: `i^!(F)` as the unique subsheaf of `i^*(F)`, and `i_!(G)` as the
  subsheaf of `i_*(G)` of sections with support closed in `U`. The functors are constructed directly
  (I.1.3–I.1.4); these characterizations are not stated.
- **I.1.5** `ℋom(i_!G, F) = i_*ℋom(G, i^!F)` for arbitrary `G`; only `G = ℤ_Z` (I.1.6) is proved.
- **I.1.7** For Modules only I.1.6 exists (`ringedSpaceSupportHomEquiv`; Exposé VI's
  `moduleLocallyClosedSupport`); the module `i_! ⊣ i^!` of I.1.3 and I.1.5 are not constructed.
- **I.2.6, comparisons.** For open `Z`, only the E₂ terms are compared with the Leray spectral
  sequence of `Z → X`; no Leray spectral sequence is constructed. For two witnesses of one locally
  closed set, only the E₂ terms are identified.
- **I.2.10 and I.2.8.** The sheaf sequence is not shown to be the sheafification of the group
  sequence; the connecting maps are not compared.
- **Remark after I.2.14**, (30)–(32): the normal orientation sheaf `𝒯_{Y,X}` and the Gysin map are
  not formalized.

## SGA 2, Exposé II — Application to quasi-coherent sheaves on preschemes

Entry point: `lean/SGA/SGA2/ExposeII.lean`; files are in `lean/SGA/SGA2/ExposeII/` unless a path is
given. English: `translation/SGA2/ExposeII/en-body.tex`.

Lean works on `X = Spec R`. For an `R`-module `M`, `affineTildeAbSheaf M` is the associated sheaf `M~`
as an abelian sheaf (`affineTildeSheaf M` keeps the module values), `affineSupportClosed I` is `V(I)`,
and `H_Z`, `H`, `derivedUnderlineGammaZ Z i` (the sheaves `ℋ_Z^i`) are as in Exposé I. SGA's
`lim Ext^i(A/I^n, M)` is mathlib's `localCohomology I i`; `H^i((f), M)` is `stableKoszulCohomology fs M i`,
the colimit over `n` of the cohomology of `Hom(K(f^n), M)`, where `koszulComplex` is the iterated
homotopy cofiber of multiplication by each `f_α`. "Any `R`" means no noetherian hypothesis.

### Proved

| SGA 2 II | Lean | Content |
| --- | --- | --- |
| II.1–II.3 | `II_1_open`, `II_3_restriction`, `II_3_affineChart` (`QuasiCoherentSupported.lean`) | `ℋ_U^n(F) ≅ R^n j_*(j^*F)` for open `U`; `ℋ_Z^n` commutes with restriction to opens; `H_Z` on an affine open of a scheme is `H_Z` on its `Spec` chart |
| II.3, closed `Z`, degree 0 | `schemeModuleGammaZ_isQuasicoherent` (`ExposeVI/QuasiCoherentSupportedModules.lean`) | On a locally noetherian scheme, the sections of a quasi-coherent module supported in `Z` form a quasi-coherent module |
| II.4 | `affineTildeAb_H_pos_subsingleton`, `affineTildeAb_globalSectionsEquiv` (`AffineCohomologyVanishing.lean`), `affineTildeAb_shortExact` (`AffineExactness.lean`) | `H^{n+1}(X, M~) = 0` for `R` noetherian and any `M`; for any `R`, `M ↦ M~` is exact and `Γ(X, M~) ≅ M` |
| II.(4.2)–(4.3) | `affineRelativeLowDegree_exact`, `affineSupportedCohomologyEquivOpen` (`AffineRelativeSequence.lean`) | `R` noetherian, any closed `Z` and `M`: `0 → H_Z^0 → H^0(X) → H^0(X−Z) → H_Z^1 → 0` is exact and `H_Z^{n+2} ≅ H^{n+1}(X−Z)` |
| II.(4.2), degree 0 | `localizationFamilyMap_ker` (`LocalizationKernel.lean`); `powerTorsionEquivAffineSupportedSections`, `powerTorsionEquivGammaZ` (`AffineSupport.lean`) | `ker(M → ∏ M_{f_α})` (finite family) is the torsion `powerTorsion I M`, `I = (f_α)`; for `I` finitely generated, torsion is the module of sections of `M~` supported in `V(I)`, and Exposé I's `gammaZ` |
| II.5 | `II_5`, `II_5_addEquiv` (`KoszulSupportedComparison.lean`); `II_5_zero`, `stableKoszulCohomologyZeroIsoGammaZ` (`AffineComparisonZero.lean`) | `H^n((f), M) ≅ H^n_{V(f)}(M~)` naturally in `M`, for any finite list: every `n` for `R` noetherian, `n = 0` for any `R`. The two factors of `II_5` commute with connecting maps (`localCohomologyToStableKoszul_δ`, `affineLocalCohomologyNatIso_δ`) |
| II.5, one element | `stableKoszulSingletonOneIsoRestrictionCokernel`, `stableKoszulSingleton_isZero_above_one` (`LocalizationCokernelColimit.lean`, `PrincipalCechComparison.lean`) | Any `R`: `H^1((f), M) ≅ coker(Γ(X, M~) → Γ(D(f), M~))`, and `H^i((f), M) = 0` for `i > 1` |
| II.6–II.7 | `II_6_a_affine`, `II_6_b_affine`, `II_7_affine_ordinary_vanishing` (`AffineExtColimitComparison.lean`) | Aliases of `affineLocalCohomologyNatIso`, its components, and `affineTildeAb_H_pos_subsingleton`; `II_2_affine_global` and `GeneralSchemeComparison.lean` hold further aliases |
| II.(7.3) | `affineLocalCohomologyNatIso`, `affineLocalCohomologyAddEquiv`, `affineLocalCohomologyNatIso_δ` (`ConnectingSequenceExtension.lean`, `AffineCohomologyComparison.lean`) | `R` noetherian, any `I`: `localCohomology I n ≅ H^n_{V(I)}(−~)` in every degree, naturally in all modules, compatibly with connecting maps |
| II.(7.3), degree 0 | `localCohomologyZeroIsoAffineSupportedFunctor`, `localCohomologyZeroIsoGammaZ` (`AffineComparisonZero.lean`) | Any `R`, `I` finitely generated: `localCohomology I 0` is the module of supported sections of `M~` (naturally in `M`), and `gammaZ` |
| II.(7.3)–(7.4) | `generatorPowerIdeal_cofinal`, `generatorPowersLocalCohomologyIso` (`FiniteGenerators.lean`, `FiniteGeneratorColimits.lean`) | The ideals `(f^n)` and `I^n` are cofinal; their `Ext` colimits are naturally isomorphic in each degree |
| II.(7.3)–(7.6) | `localCohomologyIsoOfFinal_δ`, `localCohomologyToStableKoszul_δ` (`LocalCohomologyReindexing.lean`, `KoszulLocalCohomologySequence.lean`) | Any `R`: reindexing and `localCohomology (f) i → H^i((f), −)` commute with connecting maps |
| II.(7.5) | `powerTorsion`, `quotientHomEquivTorsionBySet`, `powerTorsion_eq_of_radical_eq` (`Torsion.lean`); `localCohomologyZeroIsoPowerTorsion` (`LocalCohomologyZero.lean`) | Torsion is the union of the annihilators of the `I^n`; `Hom(R/I, M) ≅ {m : Im = 0}` by evaluation at `1`; torsion depends only on the radical (finitely generated ideals); `localCohomology I 0` is torsion |
| II.(7.5), colimits | `quotientHomColimitIso`, `generatorHomColimitIso` (`TorsionColimit.lean`, `GeneratorHomColimit.lean`) | `colim Hom(R/I^n, −)` and `colim Hom(R/(f^n), −)` are naturally the torsion functor |
| II.(7.5), Koszul | `koszulHomologyZeroIsoQuotient`, `koszulCohomologyZeroIsoAnnihilator`, `stableKoszulCohomologyZeroIsoPowerTorsion` (`KoszulDegreeZero.lean`, `KoszulCohomologyZero.lean`) | Any `R`: `H_0(f, R) ≅ R/(f)`; `H^0(f, M)` is the annihilator of `(f)`; `H^0((f), M)` is torsion |
| II.(7.6) | `koszulExtComparison`, `stableKoszulExtComparison`, `stableKoszulExtComparison_zero_isIso` (`KoszulAugmentation.lean`, `ProjectiveComplexLift.lean`, `KoszulExtComparison.lean`, `KoszulExtComparisonZero.lean`) | Lift the augmentation `K(f) → R/(f)` (projective terms) to a projective resolution, unique up to homotopy; dualize, take cohomology and colimits. The map is natural in `M`, independent of the lift, and an isomorphism in degree 0 |
| II.(7.6), connecting maps | `stableKoszulExtComparisonConnectingHom` (`KoszulCoefficientSequence.lean`, `ExtCoefficientSequence.lean`, `ExtColimitSequence.lean`, `KoszulComparisonIsomorphism.lean`) | Connecting maps of finite and stable Koszul cohomology and of `Ext` colimits, with exactness; (7.6) commutes with them |
| II.8 | `II_8`, `stableKoszulExtComparisonIso` (`CohomologicalComparison.lean`, `KoszulComparisonIsomorphism.lean`); `localCohomologyIsoStableKoszul` (`KoszulLocalCohomology.lean`) | `R` noetherian: (7.6) is an isomorphism in every degree, natural in `M` (dimension shifting, `ConnectingSequence.Hom.isIso_of_degree_zero`, with II.9 and II.11); hence `localCohomology (f) i ≅ H^i((f), −)` |
| II.8, regular sequences | `koszulProjectiveResolution`, `koszulExtComparisonIsoOfIsRegular` (`KoszulRegularResolution.lean`) | `R` noetherian local, `f` regular (mathlib's `IsRegular`): `K(f)` is a projective resolution of `R/(f)`, and the finite-stage comparison is a natural isomorphism in every degree |
| II.9 | `II_9_b_iff_c`, `II_9_a_implies_b` (`EssentiallyZero.lean`, `InjectiveDetection.lean`, `InjectiveHomology.lean`, `InjectiveLocalCohomology.lean`, `KoszulCohomology.lean`); `II_9_a_iff_b`, `II_9_a_iff_c` (`KoszulComparisonIsomorphism.lean`) | Any `R`. In each degree `i`: (b) `H^i((f), E) = 0` for injective `E` iff (c) `(H_i(f^n, R))_n` is essentially zero; for `i > 0`, any isomorphism `localCohomology I i ≅ H^i((f), −)` gives (b). (a) (7.6) is an isomorphism in every degree iff (b) for all `i > 0` iff (c) for all `i > 0`; (b) ⇒ (a) is proved only in this all-degree form. Inputs: `Hom` colimits of essentially zero systems vanish, injectives detect essential vanishing, and `Hom(H_i(K), E) ≅ H^i(Hom(K, E))` for injective `E` |
| II.10 | `affineTildeSheaf_isFlasque_of_injective`, `affineTildeAbSheaf_isFlasque_of_injective`, `powerTorsion_injective_of_injective` (`InjectiveLocalization.lean`, `InjectiveTorsion.lean`, `FiniteFractionCover.lean`, `InjectiveFlasque.lean`) | `R` noetherian, `E` injective: `E → E_f` is surjective, torsion in `E` is injective (Artin–Rees, Baer's criterion), and `E~` is flasque |
| II.10, Koszul side | `II_10_koszul_vanishing_of_injective`, `II_10_flasque_implies_koszul` (`TopologicalNoetherianFlasque.lean`) | `R` noetherian, `E` injective, `i > 0`: `H^i_{V(f)}(E~) = 0`; if every such `E~` is flasque, `H^i((f), E) = 0` (by II.5) |
| II.11 | `II_11`, `scalarCofiberHomologyShortComplex_shortExact` (`KoszulComplex.lean`, `KoszulCofiber.lean`, `KoszulProZero.lean`) | Any `R`, noetherian `N`, `i > 0`: `(H_i(f^n, N))_n` is essentially zero. Induction on the list via `0 → H_{i+1}(K)/a → H_{i+1}(Cone a) → Ann(a, H_i(K)) → 0`; Koszul terms are noetherian for noetherian `N` |
| II.11, steps | `Principal.lean`, `PrincipalSystem.lean`, `PrincipalKoszul.lean`, `VariableAnnihilators.lean`, `EssentiallyZero.lean` | One element: the annihilators of `f^n` in a noetherian module stabilize and the transitions vanish uniformly, also with coefficients varying in `n`, so their `Hom` colimits vanish; principal Koszul homology is `M/fM`, `Ann(f)`, then `0`. Essentially zero systems are closed under subobjects, quotients and extensions |
| Examples | `Examples.lean`, `ExamplesII5.lean` | `f = 0` over `ℤ`: `H_1 ≠ 0` in an essentially zero system, zero transition from exponent 2 to 1; empty families; II.5 and II.6 b) for `(2) ⊂ ℤ` |

### Open

- **II.1–II.3**: quasi-coherence of `ℋ_Z^i(F)`, except for closed `Z` in degree 0 on a locally
  noetherian scheme. It needs quasi-coherence of higher direct images of quasi-coherent modules under
  quasi-compact open immersions, which mathlib does not have.
- **II.4**: (4.1) `ℋ_Y^i(F) ≅ (H_Y^i(X, F))~`; vanishing, (4.2) and (4.3) over a non-noetherian ring.
  The degeneration of the spectral sequence I.2.6 in SGA's proof is not stated:
  `II_7_affine_ordinary_vanishing` is only the vanishing of `H^{p+1}(X, M~)`.
- **II.5** in positive degrees over a non-noetherian ring.
- **II.6–II.7**: II.6 a) (the sheaf map `lim 𝓔xt^i(𝒪/I^n, F) → ℋ_Y^i(F)` on a locally noetherian
  scheme), II.6 b) on a non-affine noetherian scheme, and Lemma II.7. The affine results concern
  global sections.
- **II.10** when `Spec A` is a noetherian space and `A` is not a noetherian ring.

## SGA 2, Exposé III — Cohomological invariants and depth

Entry point: `lean/SGA/SGA2/ExposeIII.lean`; files are in `lean/SGA/SGA2/ExposeIII/`.
English: `translation/SGA2/ExposeIII/`.

Module statements (§§1–2, as in SGA, and the affine rows of §3) assume a noetherian ring and finite
modules unless a row says otherwise.
`depth I M : ℕ∞` (III.2.3) is the supremum of the `n` with `Ext^i(N, M) = 0` (`Abelian.Ext`) for `i < n`
and every finite `N` killed by a power of `I`; `localDepth M p` is the depth of `M_p` over `R_p`. SGA's
regular sequences may have zero last quotient: they are mathlib's `IsWeaklyRegular`. §3 uses Exposé I's
notation, with closed supports `Z`. A coherent module is `M : X.Modules` with `M.IsFinitePresentation` on
a locally noetherian scheme (mathlib has no `IsCoherent`); `moduleStalkDepth M x` and
`structureStalkDepth X x` are the depths of `M_x` and `𝒪_{X,x}`.

### Proved

| SGA 2 III | Lean | Content |
| --- | --- | --- |
| III.1 | `sgaAssociatedPrimeSpectrum`, `sgaAssociatedPrimeSpectrum_eq` (`AssociatedPrimes.lean`, also for III.1.1–III.2.1) | Primes that are the annihilator of a nonzero element, over any ring; over a noetherian ring, mathlib's associated primes (radical-annihilator convention) |
| III.1.1–III.1.3 | `associatedPrimes_finite`, `exists_nonzero_smul_eq_zero_iff`, `radical_annihilator_eq_sInf_minimal_associatedPrimes`; `mem_support_iff_exists_associatedPrime`, `mem_support_iff_annihilator_le`, `mem_support_iff_radical_annihilator_le`; `associatedPrimeSpectrum_linearMap` | 1.1: finitely many; their union is the zero divisors; `√ann M` is the intersection of the minimal ones. 1.2: `p ∈ Supp M` iff `p` contains an associated prime, `ann M`, or `√ann M`. 1.3: `Ass Hom(N, M) = Supp N ∩ Ass M` |
| III.2.1 | `lemma_2_1` | The five conditions, including the localization criterion, for finite `N` with `Supp N = V(I)` |
| III.2.2 | `III_2_2_a`, `III_2_2_b` (`RegularExt.lean`) | (a) Any ring and modules: a regular sequence of length `l` in `I` gives `Ext^i(N, M) = 0` for `i < l` if a power of `I` kills `N`. (b) The converse for `Supp N = V(I)`. No `IM ≠ M` hypothesis, unlike mathlib's Rees theorem |
| III.2.3–III.2.4 | `depth`, `le_depth_iff`, `le_depth_iff_exists_regular`, `le_depth_iff_exists_test_module` (`Depth.lean`) | The definition (any ring); `n ≤ depth_I M` iff some regular sequence of length `n` lies in `I`, iff `Ext^i(N, M) = 0` for `i < n` for one finite `N` with `Supp N = V(I)` |
| III.2.5 | `III_2_5` (`Depth.lean`) | `depth_I M = depth_I(M/fM) + 1` for `f ∈ I` regular on `M`, including infinite depth |
| III.2.6 | `III_2_6`, `exists_regular_extension`, `exists_regular_extension_of_depth_top` (`MaximalRegular.lean`); `exists_infinite_regular_extension` (`InfiniteRegular.lean`); `no_maximalRegularSequence_top` (`Examples.lean`) | Depth `n < ∞`: a regular sequence in `I` extends to a maximal one, of length `n`, and to any length `≤ n`. Depth `∞`: it extends by one element, and to an infinite sequence with regular finite prefixes; for `I = R` no maximal one exists. SGA omits the finite-depth hypothesis; the translation keeps SGA's wording |
| III.2.7 | `III_2_7` (`DepthSupport.lean`) | `depth_I M < ∞` iff `Supp M ∩ V(I) ≠ ∅` |
| III.2.8 | `depth_eq_extDepth`, `depth_maximalIdeal_eq_extDepth` (`Depth.lean`) | Depth is the first `i` with `Ext^i(N, M) ≠ 0`, for any finite `N` with `Supp N = V(I)`; in a local ring, `N` the residue field |
| III.2.9–III.2.10 | `III_2_9`, `III_2_10` (`DepthLocalization.lean`) | `depth_I M = inf_{p ∈ V(I)} localDepth M p`; in a semilocal ring, depth along the Jacobson radical is the infimum over maximal ideals |
| III.2.11 | `III_2_11_flat`, `III_2_11_faithfullyFlat` (`DepthBaseChange.lean`) | `R → S` flat, `S` any ring: `depth_I M ≤ depth_{IS}(S ⊗ M)`; equality for `S` faithfully flat and noetherian |
| III.§3, algebra | `le_depth_iff_localCohomology_vanishes`, `depth_eq_iInf_localCohomology` (`DepthLocalCohomology.lean`) | `n ≤ depth_I M` iff `localCohomology I i M = 0` for `i < n`; depth is the first nonzero degree, or `∞`. The `Ext` of `depth` and that of `localCohomology` are linked by a vanishing equivalence |
| III.§3, affine | `le_depth_iff_affine_H_Z_vanishes`, `depth_eq_iInf_affine_H_Z`, `affine_H_Z_vanishes_iff_localDepth`, `affine_H_Z_vanishes_iff_testModule_ext`, `affine_H_Z_vanishes_iff_quotient_ext` (`AffineDepth.lean`) | `n ≤ depth_I M` iff `H^i_{V(I)}(M~) = 0` for `i < n`, iff `localDepth M p ≥ n` on `V(I)`, iff `Ext^i` from a test module, or from `R/I`, vanishes for `i < n` |
| Affine stalks | `affineStalkRingEquiv`, `affineModuleStalkSemilinearEquiv`, `localDepth_eq_actual_stalk_depth` (`AffineStalkDepth.lean`) | `R_p ≅ 𝒪_{X,p}` and `M_p ≅ (M~)_p` compatibly with scalars; `localDepth M p` is the depth of the stalk |
| III.3.1 (i) ⇔ (iii) | `derivedSupported_vanishes_iff_local_H_Z` (`SupportedSheafVanishing.lean`) | Any space and abelian sheaf: `ℋ_Z^i(F) = 0` for `i < n` iff `H^i_{Z∩U}(U, F) = 0` for `i < n` on every open `U`; proof by I.2.6 and sheafification |
| III.3.1 (i) ⇔ (ii) | `derivedSupported_vanishes_iff_intersectionRestriction`, `relativeRestriction_eq_ordinary` (`OrdinaryCohomologyRestriction.lean`, `OpenIntersectionCohomology.lean`, `CohomologyRestrictionCriterion.lean`) | `ℋ_Z^i(F) = 0` for `i ≤ n` iff, on every open `V`, `H^i(V, F) → H^i(V ∩ (X−Z), F)` (`ordinaryCohomologyRestrictionToIntersection`) is bijective for `i < n` and injective for `i = n`; the map of the sequence I.2.9 is this restriction in every degree, and `V ∩ (X−Z)` as an open of `V` is identified with the open of `X` |
| III.3.2, I.2.13 | `derivedSupported_vanishes_two_iff_intersectionRestriction_zero`, `intersectionRestriction_one_injective_of_zero_bijective` (`RestrictionRedundancy.lean`); `derivedSupported_vanishes_iff_intersectionRestriction_bijective`, `intersectionRestriction_highest_injective_of_lower_bijective` (`ComplementInjectiveEffacement.lean`, `RestrictionCoefficientShift.lean`, `HigherRestrictionRedundancy.lean`) | Any abelian sheaf, `n ≥ 0`: `ℋ_Z^i(F) = 0` for `i < n + 2` iff restriction is bijective for `i ≤ n` on every open; injectivity in degree `n + 1` follows. Proof: embed `F` in the direct image of an injective sheaf on `X−Z`, then shift dimension |
| III.3.3 (i), (iii), (iv) | `coherent_depth_iff_derivedSupported_vanishes`, `coherent_depth_iff_local_H_Z_vanishes` (`HomeomorphismSupportedCohomology.lean`, `AffineChartSupportedCohomology.lean`, `CoherentDepth.lean`) | Coherent `M`, every `n`: `moduleStalkDepth M x ≥ n` on `Z` iff `ℋ_Z^i(M) = 0` for `i < n` iff `H^i_{Z∩U}(U, M) = 0` for `i < n` on every open `U`, by transport to affine charts |
| III.3.3 (ii) | `coherent_depth_iff_intersectionRestriction` (`CohomologyRestrictionCriterion.lean`), `coherent_depth_iff_intersectionRestriction_bijective` (`HigherRestrictionRedundancy.lean`) | Coherent `M`: depth `≥ n + 1` on `Z` iff restriction is bijective for `i < n` and injective for `i = n`; depth `≥ n + 2` iff bijective for `i ≤ n` |
| III.3.3 (v), (vi) | `III_3_3_v`, `III_3_3_vi`, `III_3_3_vi_quotient` (`SheafExtDepth.lean`) | Restatements of III.2.4 with module `Ext_R`: all finite `N` killed by a power of `I`; one finite `N` with `Supp N = V(I)`; `N = R/I` |
| III.3.4 | `example_3_4` (`AffineHartogs.lean`) | `R` noetherian local: `depth M ≥ n + 1` iff `H^i(X, M~) → H^i(X − {m}, M~)` is bijective for `i < n` and injective for `i = n`, iff `Ext^i(k, M) = 0` for `i ≤ n`, iff `H^i_m(M~) = 0` for `i ≤ n` |
| III.3.5, affine | `one_le_depth_iff_affineRestriction_injective`, `two_le_depth_iff_affineRestriction_bijective`, `affineRestriction_bijective_of_localDepth` (`AffineHartogs.lean`) | `Γ(X, M~) → Γ(X − V(I), M~)` is injective iff `depth_I M ≥ 1`, bijective iff `depth_I M ≥ 2`; bijective if `localDepth M p ≥ 2` on `V(I)` |
| III.3.5 | `structureStalkDepth_two_le_iff_restriction_bijective`, `structureGlobalHartogsRingEquiv` (`SchemeHartogs.lean`, `SheafHartogsGluing.lean`, `SchemeHartogsCriterion.lean`); `coherent_hartogs_iff`, `coherentHartogsEquiv` (`SchemeModuleStalks.lean`, `AffineQuasicoherentHartogs.lean`, `CoherentAffineCharts.lean`, `CoherentHartogs.lean`) | Locally noetherian `X`: `structureStalkDepth X x ≥ 2` on `Z` iff `𝒪(V) → 𝒪(V − Z)` is bijective for every open `V`; the same for coherent `M` with `moduleStalkDepth`, finite affine coefficient modules coming from `IsFinitePresentation` |
| III.3.6 | `affine_connected_iff_of_localDepth`, `affineConnectedComponents_bijective_of_localDepth`, `affineConnectedComponentsEquiv` (`AffineClopens.lean`, `AffineHartogs.lean`, `AffineConnectedComponents.lean`); `schemeConnectedComponents_bijective_of_stalkDepth`, `schemeConnectedComponentsEquiv` (`SchemeClopens.lean`, `SchemeConnectedComponents.lean`) | Locally noetherian `X`, `structureStalkDepth X x ≥ 2` on `Z`: `π₀(X − Z) → π₀(X)` is bijective, with no quasi-compactness hypothesis; proof through idempotent sections of clopens. Affine form with `localDepth R p ≥ 2` on `V(I)`, including "`X` connected iff `X − V(I)` connected" |
| III.3.7 | `III_3_7_complement`, `III_3_7_of_minDim` (`ConnectednessInCodimension.lean`); `III_3_7`, `III_3_7_list`, `III_3_7_codimension_list` (`ComponentChains.lean`) | Locally noetherian `X` with `dim 𝒪_{X,x} ≥ d ⇒ depth 𝒪_{X,x} ≥ 2`: removing a closed set of local dimension `≥ d` preserves `π₀`; on connected `X`, components are joined by finite chains with `codim(X_i ∩ X_{i+1}) ≤ d − 1`, codimension being the infimum of `dim 𝒪_{X,x}` |
| III.3.8 | `ClosedAntifilter` (`AntifilterConnectedness.lean`); `exists_irreducibleComponents_connected_chain`, `III_3_8_ii_implies_i`, `III_3_8_i_implies_ii`, `III_3_8`, `III_3_8_list` (`LocallyNoetherianComponents.lean`, `AntifilterEquivalence.lean`) | Locally noetherian space, antifilter `Ff` containing each closed set locally in `Ff`: complements of members are connected iff any two components are joined by a chain with `X_i ∩ X_{i+1} ∉ Ff`. Connected means `IsPreconnected`. Components are locally finite (finitely many on a noetherian space) with closed unions; on a connected noetherian space they are joined by chains of meeting components |
| III.3.9 | `III_3_9` (`Catenary.lean`, `EquidimensionalityCriterion.lean`) | `R` noetherian local, `dim R_p ≥ 2 ⇒ depth R_p ≥ 2`, chain condition (`SatisfiesChainCondition`): `dim R/p = dim R` for every minimal prime `p`; the chain condition gives equal dimensions to adjacent components |
| III.3.10 | `III_3_10_depth_lt_two` (`ConnectednessInCodimension.lean`); `not_isPreconnected_linearUnion_diff_origin` (`LinearUnionDisconnected.lean`) | If `π₀(X − Z) → π₀(X)` is not bijective, some point of `Z` has depth `< 2`; in SGA's example the origin disconnects the union of two complementary subspaces, whose pieces have different dimensions (`ringKrullDim_linearUnion_pieces`) |
| III.3.12 | `III_3_12_koszul`, `III_3_12_structure`, `III_3_12` (`HigherVanishingOnStructure.lean`) | `R` noetherian, `Y = V(f_1, …, f_m)`: `H^i_Y(M~) = 0` for `i > m` and every `M` (by II.5); `III_3_12` is the resulting equivalence with the case `M = R` |
| III.3.13 | `III_3_13_principal`, `III_3_13_exists_non_principal`, `III_3_13_relative` (`ExamplesIII313.lean`) | `H^i_{V(f)}(𝒪) = 0` for `i > 1`; a noetherian domain that is not a UFD has a non-principal prime of height 1; `H_Y^{n+2}(𝒪) ≅ H^{n+1}(X − Y, 𝒪)` on a noetherian affine |
| Examples | `depth_top`, `depth_bot`, `depth_int_two` (`Examples.lean`); `ExamplesIII.lean` | Depth `∞` along `R` (lists of `1` are regular), `0` along `0` on a nonzero finite module, `1` for `ℤ` along `(2)`; III.3.3 (vi), III.3.12, III.3.13 over `ℤ` |

### Open

- **III.3.3 (v)–(vi)** with sheaf `𝓔xt^i_𝒪(G, F)` for coherent `G` supported on `Y`, on a locally
  noetherian scheme.
- **III.3.10**: the ring `k[X_1, …, X_5]/(𝔭 ∩ 𝔮)` and the remark on set-theoretic complete
  intersections.
- **III.3.12** for a closed `Y` not cut out by `m` equations, and for `ℋ_Y^i` on a scheme. Both sides of
  `III_3_12` hold when `Y = V(f_1, …, f_m)`.
- **III.3.13** on a normal 2-dimensional noetherian local ring: the complement of a curve is affine, and
  some curve is not cut out by one equation.

## SGA 2, Exposé IV — Dualizing modules and functors

Entry point: `lean/SGA/SGA2/ExposeIV.lean`. English: `translation/SGA2/ExposeIV/`.
Files below are in `lean/SGA/SGA2/ExposeIV/` unless prefixed with another exposé's directory.

`R` is commutative and noetherian unless a row says otherwise. SGA's `T : 𝒞_Y° → Ab` is an
additive functor `(SupportedFGModuleCat J)ᵒᵖ ⥤ AddCommGrpCat` (`𝒞_Y`: finite modules supported in
`V(J)`); `T(M)` is an `R`-module through homotheties, and left exact means `PreservesFiniteLimits`.
Dualizing modules over a local ring follow the supported-module convention
`SupportedDualizingModule H`: `H` is supported at `𝔪` and `Hom(-, H)` satisfies IV.3.1(i) on
`𝒞_𝔪`; IV.4.1's condition alone does not see a summand `N` of `H` with `Γ_𝔪(N) = 0`. Locally
Artinian means finitely generated submodules are Artinian. `Â = AdicCompletion 𝔪 R`, and
`Î = I ⊗ Â` (IV.4.6 footnote), not the adic completion of `I`.

### Proved

| SGA 2 IV | Lean | Content |
| --- | --- | --- |
| IV.1, opening | `additiveFunctorModule`, `additiveFunctorModuleLift` (`AdditiveFunctorModules.lean`) | `T(M)` is an `R`-module via `T` of homotheties; each `T(f)` is linear; forgetting the action gives back `T`. |
| IV.1.1 | `additiveFiniteModuleEvaluation_isIso_iff`, `additiveFiniteModuleRepresentationIso` (`FiniteModuleEvaluation.lean`, `FiniteFreeEvaluation.lean`, `FiniteModuleRepresentation.lean`) | `φ_T : T → Hom(-, T(R))` is an isomorphism iff `T` is left exact; `T(R)` need not be finite. Proof: coordinates on finite free modules, then finite free covers. |
| IV.1, after 1.1 | `finiteModuleFunctorEquivalence` (`FiniteModuleFunctorEquivalence.lean`) | `H ↦ Hom(-, H)`: all modules `≌` additive left-exact functors on finite modules. |
| IV.1.2 | `additiveModuleEvaluation_isIso_iff_preorderLimits`, `additiveModule_representable_iff_preorderLimits` (`FiniteSubmoduleColimit.lean`, `ModuleEvaluation.lean`, `ModuleRepresentation.lean`, `PreorderLimitRepresentation.lean`) | `T` on all modules is represented by `T(R)` iff it preserves limits over preordered sets in `R`'s universe, filtered or not. Every module is the filtered colimit of its finite submodules; products and pullbacks are preorder limits. |
| IV.1.3, setting | `SupportedFGModuleCat`, `supportedQuotientStage`, `supportedQuotientStage_covers`, `supportedFunctorDiagram` (`SupportedFiniteModules.lean`, `SupportedQuotientStages.lean`, `SupportedFunctorDiagram.lean`) | `𝒞_Y` is abelian, the union of the exact full subcategories of finite `R/Jⁿ`-modules. `T(R/Jⁿ)` is a diagram of `R`-modules killed by `Jⁿ`, with injective transitions if `T` is left exact. |
| IV.1.3 | `additiveSupportedFunctorEvaluation_isIso_iff`, `additiveSupportedFunctorRepresentationIso` (`SupportedStageEvaluation.lean`, `SupportedStageRepresentation.lean`, `SupportedFunctorColimit.lean`, `SupportedFunctorEvaluation.lean`, `SupportedFunctorRepresentation.lean`) | `H = colim T(R/Jⁿ)` (`supportedFunctorColimit`) is supported in `V(J)`. `φ_T : T → Hom(-, H)` is independent of `n` and natural, and is an isomorphism iff `T` is left exact; then maps from finite modules to `H` factor through one stage. |
| IV.1.3, end | `supportedModuleFunctorEquivalence` (`SupportedRestrictedHom.lean`, `SupportedFunctorEquivalence.lean`) | Restricted Hom: modules supported in `V(J)` `≌` additive left-exact functors on `𝒞_Y`. |
| IV.1.4 | `supportedDeltaFunctor_vanishing_tfae`, `IntegerCohomologicalSequence` (`IntegerCohomologicalSequence.lean`, `SupportedFunctorVanishing.lean`, `SupportedDeltaVanishing.lean`); `subsingleton_linearMap_iff_of_support_eq_zeroLocus` (`SupportedHomDetection.lean`) | (i)–(iii) are equivalent for bounded-below exact `∂`-functors `(Tⁱ)_{i∈ℤ}` on `𝒞_Y`; `Tⁿ⁻¹ = 0` makes `Tⁿ` left exact. A finite module with support `V(J)` detects vanishing of any module supported in `V(J)`, finite or not. |
| IV.2.1 | `finiteSupportedHomExact_iff_injective` (`InjectivityCriterion.lean`); `powerTorsion_eq_top_iff_support_subset_zeroLocus`, `finiteSupportedHomExact_iff_injective_of_support` (`SupportedModuleTorsion.lean`); `supportedFunctorExact_iff_injective_colimit`, `supportedFunctor_preservesHomology_iff_injective_colimit` (`SupportedFunctorExactness.lean`) | Supported in `V(J)` is the same as `J`-power torsion. For such `H`, `Hom(-, H)` is exact on `𝒞_Y` iff `H` is injective (Artin–Rees and Baer). A left-exact `T` is exact (equivalently `PreservesHomology`) iff `colim T(R/Jⁿ)` is injective. |
| IV.2.2 | `powerTorsion_injective` (`InjectivityCriterion.lean`, from `ExposeII/InjectiveTorsion.lean`) | `H⁰_J(K)` is injective for injective `K`. |
| IV.3.1, Hom form | `moduleBidualEvaluation_isIso_of_artinian_support`, `moduleHomDual_finite_of_artinian_support`, `moduleHomDual_length_of_artinian_support` (`ModuleBidual.lean`, `ModuleBidualFiniteLength.lean`, `ModuleBidualSimpleTests.lean`, `SupportedArtinianDuality.lean`) | `R/J` Artinian, so objects of `𝒞_Y` have finite length. If `H` is injective and `Hom(k, H) ≅ k` for the residue fields at maximal ideals containing `J`, then on `𝒞_Y` canonical evaluation is invertible and `Hom(M, H)` is finite of length `long M`; `H` need not be finite. |
| IV.3.1 | `supportedFunctor_duality_tfae`, `supportedFunctorBidualEvaluationNatTrans`, `supportedFunctorValueIsoOfRepresentation` (`SupportedFunctorDual.lean`, `SupportedFunctorBidualNaturality.lean`, `SupportedFunctorDualityConditions.lean`, `SupportedFunctorDuality.lean`, `ModuleBidualConverse.lean`) | `R/J` Artinian: (i)–(iv) are equivalent for every additive `T`, with left exactness and finite values part of (i). `M → T(T(M))` is natural; representations of `T` respect the `R`-actions. |
| IV.3.2 | `supportedFunctor_exact_and_length_iff_length`, `supportedFunctor_duality_iff_length` (`HomDualLengthExactness.lean`, `SupportedFunctorLengthExactness.lean`) | `R/J` Artinian, `T` left exact: (iv)′ implies (i)–(iv). |
| IV.4.1 | `SupportedDualizingModule`, `supportedDualizingModule_iff_support_functorDuality` (`LocalInjectiveEnvelopes.lean`) | `H` is dualizing iff it is supported at `𝔪` and `Hom(-, H)` satisfies IV.3.1(i). |
| IV.4.2, existence | `nonlocalDualizingFunctor`, `nonlocalDualizingEvaluationIso`, `nonlocalDualizingAntiEquivalence`, `nonlocalDualizingAnnihilator_length` (`NonlocalDualizingFunctor.lean`, `ResidueSumInjectiveEnvelope.lean`, `FiniteLengthHomDuality.lean`, `FiniteLengthModuleCategory.lean`) | Any commutative `R`. For `E` the injective envelope of `⊕_𝔪 R/𝔪`, `Hom(-, E)` is an exact `R`-linear anti-equivalence of finite-length modules with canonical `id ≅ T∘T`. Each `𝔪`-annihilator of `E` is `R/𝔪`, of length 1. |
| IV.4.2, local Artinianness | `allResidueFieldEnvelope_locallyArtinian` (`NonlocalDualizingLocallyArtinian.lean`) | `E` is locally Artinian (essential extensions keep associated primes). |
| IV.4.2, local case | `localFiniteLengthEquivalence` (`LocalFiniteLengthCategory.lean`) | Local `R`: finite-length modules are `𝒞_𝔪` (identity on modules and maps). |
| IV.4.2, representation | `quotient_annihilator_isFiniteLength`, `cofiniteRingQuotientDiagram` (`CofiniteIdeals.lean`); `additiveCofiniteFunctorEvaluation_isIso_iff`, `additiveCofiniteFunctorRepresentationIso` (`CofiniteFunctorRepresentation.lean` and imports) | Any commutative `R`. Ideals `𝔞` with `R/𝔞` of finite length form a filtered system containing the annihilators of finite-length modules. An additive `T` on finite-length modules is represented by `colim_𝔞 T(R/𝔞)` iff it is left exact. |
| IV.4.2, equivalence | `locallyArtinianRestrictedHomFullyFaithful`, `locallyArtinianIsoOfFiniteLengthHom` (`FiniteLengthRestrictedHom.lean`); `locallyArtinianFiniteLengthFunctorEquivalence` (`CofiniteFunctorEquivalence.lean`); `finiteLengthHomExact_iff_injective`, `cofiniteFunctorExact_iff_injective_colimit` (`NonlocalInjectivityCriterion.lean`, `CofiniteFunctorExactness.lean`) | `R` not necessarily local. Restricted Hom: locally Artinian modules `≌` additive left-exact functors on finite-length modules. A locally Artinian `H` is injective iff `Hom(-, H)` is exact there; so `T` is exact iff `colim_𝔞 T(R/𝔞)` is injective. |
| IV.4.2, any dualizing functor | `nonlocalInvolutiveRepresentationIso`, `nonlocalInvolutiveCoefficient_injective`, `nonlocalInvolutiveAnnihilator_length` (`NonlocalDualizingRepresentation.lean`) | `F` an additive `R`-linear contravariant endofunctor of finite-length modules with some natural isomorphism `id ≅ F∘F`, not necessarily canonical evaluation: `F ≅ Hom(-, D)` with `D = colim_𝔞 F(R/𝔞)` injective and locally Artinian, and each `𝔪`-annihilator of `D` (the `𝔪`-primary socle) is `R/𝔪`. |
| IV.4.3 | `finite_local_coinduction_supported_duality`, `SupportedDualizingModule.finite_coinduction` (`CoinductionHomDuality.lean`, `FiniteCoinductionDuality.lean`, `FiniteCoinductionSupport.lean`, `SupportedDualizingTransfers.lean`) | `B` finite over `A`, both noetherian local, `A → B` not assumed local: `Hom_A(B, I)` is dualizing for `B`. Functor form: `T ∘ R` is dualizing for `B` (`supportedFunctor_exact_residue_restrictScalars`, `supportedFunctor_duality_restrictScalars`, `RestrictScalarsDualizingFunctor.lean`). |
| IV.4.4 | `quotientCoinductionAnnihilatorIso`, `quotientAnnihilator_supported_duality`, `SupportedDualizingModule.quotient_annihilator` (`QuotientAnnihilatorDuality.lean`, `SupportedDualizingTransfers.lean`) | `A/𝔞` local: the annihilator of `𝔞` in `I`, which is `Hom_A(A/𝔞, I)` by evaluation at 1, is dualizing for `A/𝔞`. |
| IV.4.5 | `localArtinianTensorCompletionEquiv`, `moduleLocallyArtinian_iff_support_maximalIdeal` (`AdicTensorNilpotent.lean`, `LocalArtinianSupport.lean`, `AdicTensorSupported.lean`) | Local `R`: `x ↦ x ⊗ 1 : M → M ⊗ Â` is bijective for every locally Artinian (equivalently, `𝔪`-supported) `M`, finite or not. |
| IV.4.5, equivalences | `supportedCompletionEquivalence`, `localArtinianCompletionEquivalence`, `finiteSupportedCompletionEquivalence`, `completion_submodule_smul_mem`, `completion_restrictScalars_finite` (`SupportedScalarChange.lean`, `SupportedCompletionEquivalence.lean`, `LocalArtinianFiniteIdeal.lean`, `LocalCompletionEquivalence.lean`, `FiniteSupportedCompletionEquivalence.lean`, `CompletionSubmodules.lean`) | `⊗ Â` and restriction (unit `x ↦ 1 ⊗ x`, counit multiplication) are inverse equivalences on modules supported in `V(J)` (`J`-adic `Â`), on locally Artinian modules and on finite supported modules. `R`-submodules are `Â`-submodules. No noetherian hypothesis on `Â`. |
| IV.4.6 | `completion_supportedDualizingModule_iff`, `SupportedDualizingModule.completion`, `SupportedDualizingModule.completionAddEquiv` (`CompletionHomDuality.lean`, `CompletionDualizingTransfer.lean`, `SupportedDualityTransport.lean`) | Restriction and `⊗ Â` preserve dualizing modules, matching Hom modules and canonical evaluations; `x ↦ 1 ⊗ x` identifies the groups underlying `I` and `Î`. |
| IV.4.7 | `nonempty_moduleInjectiveEnvelope`, `ModuleInjectiveEnvelope.exists_iso` (`EssentialModuleExtensions.lean`); `supportedDualizingModule_iff_injective_essential_residue`, `exists_supportedDualizingModule`, `SupportedDualizingModule.nonempty_iso` (`LocalInjectiveEnvelopes.lean`) | Injective envelopes exist (two Zorn arguments) and are unique up to isomorphism over the base. (c) Dualizing iff injective essential extension of `k` (support derived via IV.2.2); (a) and (b) follow. |
| IV.4.9 | `SupportedDualizingModule.locallyArtinian` (`LocalInjectiveEnvelopes.lean`); `supportedFunctorColimit_locallyArtinian`, `supportedFunctorColimit_annihilator_isFiniteLength`, `supportedFunctorAnnihilatorFiltrationIsColimit` (`SupportedLocallyArtinian.lean`, `SupportedFunctorAnnihilatorStages.lean`, `AnnihilatorFiltrationColimit.lean`) | Dualizing modules are locally Artinian. With `R/J` Artinian, `colim T(R/Jⁿ)` is locally Artinian. For left-exact `T` the stage maps identify `T(R/Jⁿ)` with its `Jⁿ`-annihilators, of which it is the colimit; they have finite length if `T` satisfies IV.3.1(i). |
| IV.5, anti-equivalence | `supportedFunctorAntiEquivalence` (`SupportedFunctorAntiEquivalence.lean`) | `T` satisfying IV.3.1(i) is an anti-equivalence of `𝒞_Y`, with counit the inverse of canonical evaluation. |
| IV.5, orthogonality | `supportedHomOrthogonalOrderIso`, `supportedFunctorOrthogonalOrderIso`, `mem_supportedFunctorOrthogonalOrderIso` (`SupportedHomOrthogonality.lean`); `supportedFunctorOrthogonal_length_eq_colength`, `supportedFunctorOrthogonal_colength_eq_length` (`HomOrthogonalLength.lean`) | Same `T`. Orthogonality through `φ_T` is an order-reversing bijection between submodules of `M` and of `T(M)`; `long N = colong N′` and `colong N = long N′`, infinite lengths included. |
| IV.5, monogenic modules | `supportedFunctor_monogenic_iff_socle_length_le_one`, `localSocle_eq_sSup_simple` (`LocalMonogenicCriterion.lean`, `LocalSocleDuality.lean`) | Same `T`, local `R`: `M` has one generator (zero included) iff the socle of `T(M)` has length ≤ 1. The socle, the `𝔪`-annihilator, is the sum of the simple submodules. |
| IV.5, Artinian ring | `artinianLocalHomIdealOrderIso`, `mem_artinianLocalHomIdealOrderIso` (`ArtinianLocalIdealDuality.lean`) | Artinian local `R`, `H` injective with `Hom(k, H) ≅ k`: `𝔞 ↦` annihilator of `𝔞` in `H` reverses order and is a bijection from ideals to submodules (every module is supported at `𝔪` here). |
| IV.5, `DA ≃ DÂ` | `matlisCompleteCompletionEquivalence` (`MatlisCompleteCompletion.lean`) | Adic completion and restriction: `DA(R) ≌ DA(Â)`, with unit the completion map. |
| IV.5.1, categories | `MatlisArtinianModuleCat`, `MatlisCompleteModuleCat`, `matlisCompleteFiniteEquivalence` (`MatlisCategories.lean`) | `I` is a dualizing module. `CA`: locally Artinian with finite socle. `DA`: `𝔪`-adically complete with every `M/𝔪ⁿ⁺¹M` of finite length; for complete `R`, the finite modules. |
| IV.5.1, complete `R` | `matlisCompleteAntiEquivalence`, `matlisCompleteCategoryAntiEquivalence` (`MatlisCompleteDuality.lean`) | `Hom(-, I)` both ways: `CA(R)ᵒᵖ ≌ FGModuleCat R` and `≌ DA(R)`, with unit and counit built from the two canonical evaluations. |
| IV.5.1, proof | `finiteBidualCompletionIso`, `finiteBidualCompletionIso_evaluation` (`MatlisBidualCompletion.lean`); `homDualCompletionIso_hom`, `SupportedDualizingModule.supported_dual_isAdicComplete`, `matlisHomToComplete` (`MatlisDualComplete.lean`, `MatlisFiniteDual.lean`); `homIdealAnnihilatorQuotientIso` (`HomAnnihilatorQuotient.lean`); `supportedAnnihilatorFiltrationIsColimit` (`SupportedAnnihilatorColimit.lean`) | For finite `M`, `Hom(Hom(M, I), I)` is the adic completion, evaluation being the completion map. For `X` in `CA`, `Hom(X, I)` is in `DA`. Restriction of `Hom(X, I)` to the `𝔞`-annihilator (`I` injective, `𝔞` finitely generated) is onto with kernel `𝔞·Hom(X, I)`. Supported modules are colimits of their power annihilators. |
| IV.5.1, inputs | `maximalIdealAnnihilator_isFiniteLength_of_finite_socle` (`FiniteSocleAnnihilators.lean`); `finite_of_isHausdorff_of_finite_reduction` (`CompleteFiniteModules.lean`); `SupportedDualizingModule.exists_hom_apply_ne_zero`, `SupportedDualizingModule.isIso_of_moduleHomDual_map`, `SupportedDualizingModule.moduleBidualEvaluation_isIso_of_dual` (`SupportedHomCogenerator.lean`); `EssentialIn.localSocle_le`, `EssentialModuleMap.localSocleMap_surjective`, `EssentialModuleMap.localSocle_finite`, `localSocle_finite_of_injective` (`EssentialSocles.lean`) | Finite socle gives finite-length `𝔪ⁿ`-annihilators. Topological Nakayama: over complete `R`, Hausdorff `M` with `M/𝔪M` finite is finite. A dualizing `I` cogenerates all modules; `Hom(-, I)` reflects isomorphisms and reflexivity. Essential embeddings are bijective on socles; finite socle passes to submodules. |
| IV.5.1, completed ring | `matlisArtinianCompletionEquivalence`, `completionSocleRestrictionEquiv` (`MatlisArtinianCompletion.lean`); `adicCompletion_isNoetherianRing` (`NoetherianCompletion.lean`); `matlisCompletedRingAntiEquivalence` (`MatlisCompletedRingDuality.lean`); `matlisCompletedRingHomIso` (`MatlisCompletedHomComparison.lean`) | `⊗ Â` and restriction give `CA(R) ≌ CA(Â)`, with equal socles. Adic completions of noetherian rings are noetherian (any ideal). `CA(R)ᵒᵖ ≌ FGModuleCat Â` by scalar change and `Hom_Â(-, Î)`; after restriction its forward functor is naturally `Hom_R(-, I)`. |
| IV.5.1 | `matlisAntiEquivalence` (`MatlisDuality.lean`); `matlisDualityForwardCompletionIso`, `matlisDualityInverseCompletionIso` (`MatlisDualityTransport.lean`) | Noetherian local `R`, not necessarily complete: `CA(R)ᵒᵖ ≌ DA(R)` with forward functor `Hom_R(-, I)` (definitionally) and inverse completion, `Hom_Â(-, Î)`, restriction; the unit is not identified with canonical evaluation. Transported to `Â`, both functors are naturally `Hom_Â(-, Î)`. |
| IV.5.1, finite length | `matlisFiniteLengthIntersectionEquivalence`, `finiteLength_matlisHomToComplete` (`MatlisFiniteLengthIntersection.lean`) | Finite modules in `CA` are the finite-length modules; both Hom functors and their evaluations restrict to the finite-length duality. |
| IV.5.1, `CA` | `matlisArtinianModuleProperty_iff_isArtinian` (`HomArtinianCriterion.lean`, `CompletionArtinian.lean`, `MatlisArtinianModules.lean`) | `CA` is the category of Artinian modules (orthogonals embed submodule lattices; `R`- and `Â`-submodules of supported modules agree). |
| IV.5.2 | `macaulayFunctor_duality`, `macaulayModule_supportedDualizing`, `macaulayFunctorRepresentationIso`, `coefficientField_finrank_eq_residueDegree_mul_length` (`CoefficientFieldDuality.lean`, `MacaulayDualizingFunctor.lean`, `MacaulayDualizingModule.lean`) | `A` noetherian local, `K → A` a field, `[k : K]` finite (`A` need not be finite over `K`): `dim_K M = [k : K]·long M`, and `Hom_K(-, K)` is dualizing, represented by the dualizing module `A' = colim Hom_K(A/𝔪ⁿ, K)` (`macaulayModule`). |
| IV.5.2, topological dual | `continuous_linearForm_adic_iff`, `macaulayModuleIsoContinuousDual` (`MacaulayContinuousDual.lean`) | A `K`-linear form on `A` is `𝔪`-adically continuous iff it kills some `𝔪ⁿ`; `A'` is the continuous dual. `A` need not be complete. |
| IV.5.3, parameters | `regularLocal_isDomain` (`ExposeIII/RegularLocalDomain.lean`); `regularLocal_exists_regular_parameters`, `regularLocal_isRegular_of_minimal_generating_list` (`ExposeIII/RegularLocalRegularSequence.lean`); `koszulProjectiveResolution`, `koszulExtComparisonIsoOfIsRegular` (`ExposeII/KoszulRegularResolution.lean`) | Regular local rings are domains; minimal generating lists of `𝔪` are regular sequences of length `dim R`. Over a noetherian local ring the Koszul complex of a regular sequence is a projective resolution, and the finite-stage Ext comparison is an isomorphism in every degree, natural in the coefficient. |
| IV.5.3, `Extⁱ(k, R)` | `koszulTopCohomologyIsoQuotient` (`ExposeII/KoszulTopCohomology.lean`); `regularLocal_topResidueModuleExtIso` (`RegularLocalTopExt.lean`); `regularLocal_residueField_projectiveDimension`, `regularLocal_moduleExt_ring_isZero_of_finiteLength` (`RegularLocalExtVanishing.lean`) | Top Hom–Koszul cohomology is the coefficient quotient (any ring and list). `Extⁿ(k, R) ≅ k` as `R`-modules, depending on the ordered parameters; `pd k = n`; `Extⁱ(M, R) = 0` for `i ≠ n` and `M` of finite length. |
| IV.5.3, depth | `regularLocal_depth_eq`, `regularLocal_ext_ring_subsingleton_of_maximalIdeal_pow_annihilator` (`RegularLocalDepth.lean`) | `depth R = n`; `Extⁱ(M, R) = 0` for `i < n` whenever a power of `𝔪` kills `M`. |
| IV.5.3, global dimension | `finite_hasProjectiveDimensionLE_of_residueField`, `regularLocal_finite_hasProjectiveDimensionLE` (`ExposeV/FiniteProjectiveDimension.lean`); `injective_of_cyclic_ext_one`, `hasInjectiveDimensionLE_of_cyclic_ext`, `hasProjectiveDimensionLE_of_cyclic_bound`, `moduleGlobalDimension_eq_residueField`, `regularLocal_moduleGlobalDimension_eq`, `regularLocal_ext_subsingleton_of_gt`, `regularLocal_moduleExt_isZero_of_gt` (`ExposeV/GlobalProjectiveDimension.lean`) | Noetherian local `R`: global dimension `= pd k`, possibly infinite (induction on support dimension; Baer and injective dimension shifting, valid over any ring). Regular `R`: it is `n`, and `Extⁱ(M, N) = 0` for `i > n` and all `M`, `N`. |
| IV.5.3, Ext models | `moduleExtAddEquivAbelianExt` (`ModuleExtDerivedComparison.lean`); `moduleExtLinearIsoAbelianExt` (`ModuleExtDerivedLinear.lean`); `moduleExtLinearIsoAbelianExt_naturality_first`, `moduleExtLinearIsoAbelianExt_naturality_coefficient` (`ModuleExtDerivedNaturality.lean`, `ModuleExtDerivedCoefficientNaturality.lean`) | Any ring: mathlib's module-valued `Ext` and the derived-category `Abelian.Ext` are `R`-linearly isomorphic, naturally in both variables. The IV.5.3 results hold for both. |
| IV.5.4 | `regularLocalTopExtFunctor_exact`, `regularLocalTopExtRepresentationIso`, `regularLocalTopExtModule_injective` (`RegularLocalExtFunctor.lean`); `regularLocalTopExtFunctor_duality`, `regularLocalTopExtModule_dualizing` (`RegularLocalExtDuality.lean`) | `n = dim R`: `Extⁿ(-, R)` is exact and dualizing on `𝒞_𝔪`, represented by the injective dualizing module `I = colim Extⁿ(R/𝔪ʳ, R)`. |
| IV.5.4, `I ≅ Hⁿ_𝔪(R)` | `regularLocalTopExtModuleIsoLocalCohomology`, `regularLocal_localCohomology_dualizing`, `regularLocalTopExtLocalCohomologyRepresentationIso` (`SupportedExtDiagram.lean`, `RegularLocalCohomologyComparison.lean`, `RegularLocalCohomologyDuality.lean`) | `I ≅ Hⁿ_𝔪(R)` (mathlib's `localCohomology`), compatibly with the stage maps; `Hⁿ_𝔪(R)` is dualizing and represents `Extⁿ(-, R)`. |
| IV.5.4, footnote | `regularLocalTopExtModuleIsoSupportedCohomology` (`RegularLocalCohomologyComparison.lean`) | As an abelian group, `I` is `H_Z` (the Ext model of I.2.3 bis) of the structure sheaf of `Spec R`, `Z` the closed point. Module structures are not compared. |
| IV.5.5, first sentence | `regularLocal_localCohomology_nonempty_iso_macaulay` (`RegularMacaulayComparison.lean`) | `R` regular local, `K → R` a field, `[k : K]` finite, `R` not necessarily complete: `Hⁿ_𝔪(R) ≅ A'`, noncanonically. |
| IV.5.5, Koszul colimit | `koszulTopCohomologyRing_transition_add_apply`, `koszulTopCohomologyRing_transition_monomial` (`ExposeII/KoszulTopTransition.lean`); `koszulTopQuotientDiagram`, `koszulTopQuotientColimitIsoLocalCohomology` (`ExposeII/KoszulTopQuotientColimit.lean`) | Any ring: the top Koszul transition `I_r → I_{r+s}` is multiplication by `(x₁⋯xₙ)ˢ`, so `e^r_a ↦ e^{r+s}_{a+s}`. Noetherian ring, any list, any `M`: `colim_r M/(x₁ʳ, …, xₙʳ)M ≅ Hⁿ_{(x)}(M)`, compatibly with stage maps. |
| IV.5.5, power series | `powerSeriesPowerQuotientBasis_apply_prod`, `powerSeriesPowerQuotient_finrank` (`PowerSeriesPowerQuotientBasis.lean`); `powerSeriesPowerQuotientResidue_mul_complement`, `powerSeriesPowerQuotientResidueEquiv` (`PowerSeriesResiduePairing.lean`) | `A = K[[x₁, …, x_d]]` (`MvPowerSeries (Fin d) K`): the `e^r_a` with `0 ≤ aᵢ < r` are a `K`-basis of `I_r`, so `dim I_r = r^d` (`d = 0`, `r = 0` included); for `r ≥ 1`, `(f, g) ↦ ρ_r(fg)` is a perfect pairing. |
| IV.5.5, `v` and `ρ` | `powerSeriesLocalCohomologyIsoMacaulay`, `powerSeriesLocalCohomologyIsoContinuousDual_stage_apply` (`PowerSeriesCoordinateIdeals.lean`, `PowerSeriesResidueContinuous.lean`, `PowerSeriesResidueColimit.lean`, `PowerSeriesLocalCohomologyResidue.lean`); `powerSeriesLocalCohomologyResidue_basis`, `powerSeriesLocalCohomologyResidue_smul`, `powerSeriesLocalCohomologyResidue_nondegenerate`, `powerSeriesTopLocalCohomology_supportedDualizing` (`AdicContinuousDualEvaluation.lean`, `PowerSeriesResidueDuality.lean`) | Same `A`; the coordinates generate `𝔪`. The `ρ_r` glue to an `A`-linear isomorphism `v : H^d_𝔪(A) → A'` sending `f ∈ I_r` to `a ↦` (coefficient of `(x₁⋯x_d)^{r-1}` in `fa`), constructed as a colimit map, not from uniqueness. The `K`-linear residue form `ρ` has `ρ(e^r_a) = 1` if every `aᵢ = r - 1` and `0` otherwise, `v(x)(a) = ρ(ax)`, and `(a, x) ↦ ρ(ax)` is nondegenerate. `H^d_𝔪(A)` is dualizing through `v`. |

### Open

- **IV.4.8:** the reduction of the computation of dualizing modules to regular local rings,
  which needs Cohen's structure theorem (a complete noetherian local ring is a quotient of a
  regular local ring). `adicCompletion_isNoetherianRing` presents `Â` as a quotient of a power
  series ring over `R`, not over a field.
- **IV.5.5,** for a complete regular local ring `A` of equal characteristic: a coefficient field
  `K`; the isomorphism `A ≅ K[[T₁, …, Tₙ]]` given by a system of parameters, hence `v` for such
  `A` (`v` is proved for `K[[x₁, …, x_d]]` with its coordinates); the completed differentials
  `Ωⁿ(A/K)`, their basis `dx₁ ∧ … ∧ dxₙ` and `u : Hⁿ_𝔪(Ωⁿ) → Hⁿ_𝔪(A)`; independence of
  `w = vu` from the parameters and its compatibility with change of base field. The
  correspondence between `A`-linear maps `M → A'` and `K`-linear forms on `M` continuous on
  finitely generated submodules is proved only as `v(x)(a) = ρ(ax)` for `M = H^d_𝔪(K[[x₁, …, x_d]])`.

## SGA 2, Exposé V — Local duality and structure of the `Hⁱ(M)`

Entry point: `lean/SGA/SGA2/ExposeV.lean`; files below are in `lean/SGA/SGA2/ExposeV/` unless prefixed.

`Hⁱ_J(M)` is mathlib's `localCohomology J i`, the colimit of `Extⁱ(R/Jᵏ, M)`, indexed by `ℕ`; SGA's
vanishing for `i < 0` is therefore a convention, and negative shifts in V.3.5–V.3.6 impose no
condition. `D` is `moduleHomDual D` for a `SupportedDualizingModule D` (Exposé IV). SGA's differential
`d(h) = h∘d₁ + (-1)^(s+1) d₂∘h` is `sourceHomComplex`; names starting `source` use it, the others use
mathlib's `HomComplex` ("standard"). V.3.2 uses module sheaves on ringed spaces and the module-valued
derived functors `derivedModuleGammaZSections` of `Γ_Z`.

### Proved

**§1.** `(1.3)`–`(1.5)`, `(6)`, `(8)`–`(9)`, `(12)` are displayed formulas of §1.

| SGA 2 V | Lean | Content |
| --- | --- | --- |
| V.1.1–V.1.2 | `sourceHomδ_v`, `sourceHomδ_comp`, `sourceHomComplexIso`, `sourceHomSign_smul_comp`, `sourceHomLeftHomologyData`, `sourceHomologyComp_mk`, `sourceHomologyAddEquiv_comp` (`SourceHomComplex*.lean`) | `d² = 0`; Leibniz, cocycle and homotopy formulas; cohomology is unscaled cocycles modulo coboundaries; isomorphic to the standard complex (signs below) |
| V.1.1, exact sequences | `homComplexContravariantSequence_shortExact`, `homComplexContravariant_exact₁`–`₃`, `sourceHomContravariantSequence_shortExact`, `sourceHomContravariant_exact₁`–`₃`, `sourceHomContravariantδ_naturality`, `homComplexCovariantSequence_shortExact`, `homComplexCovariant_exact₁`–`₃`, `sourceHomCovariantSequence_shortExact`, `sourceHomCovariantδ_naturality` | natural long exact sequences in every integer degree, both differentials: in the first variable into a degreewise-injective complex, no splitting assumed; in the second from any complex, when the first coefficient is degreewise injective |
| V.1.1, boundaries | `connectingConeCocycle_postcomp`, `homCocycle_connecting_eq_derived`, `sourceHomCocycle_connecting_eq_derived`, `homComplexContravariantδ_mk`, `homComplexContravariantδ_compare`, `sourceHomContravariantδ_compare`, `homComplexCovariantδ_compare`, `sourceHomCovariantδ_compare` | lift-and-differentiate is the derived connecting morphism, through a mapping-cone cocycle; first variable into a degreewise-injective K-injective target, second with K-injective end coefficients |
| `(1.3)` | `homComplexPrecomp_quasiIso`, `sourceInjectiveHomAugmentation_f`, `injectiveHomologyExtAddEquiv`, `sourceInjectiveHomologyExtAddEquiv`, `injectiveHomologyExtAddEquiv_precomp`, `injectiveHomologyExtAddEquiv_postcomp`, with `source` and `_modelChange` variants (`InjectiveHomComplexExt.lean`, `InjectiveHomExtNaturality.lean`, `InjectiveHomModuleExtModelChange.lean`) | the Hom complex of two injective resolutions computes `Ext` through the augmentation (precomposing with a quasi-isomorphism preserves cohomology into a K-injective target); natural in both variables and independent of the resolutions, also for module-valued `Ext` |
| `(1.4)` | `homClassComp_mk`, `homClassComp_assoc`, `homologyComp`, `sourceHomologyComp`, `homologyComp_naturality_first`, `homologyComp_naturality_middle`, `homologyComp_naturality_last`, `sourceHomologyComp_naturality_first`, `sourceHomologyComp_naturality_middle`, `sourceHomologyComp_naturality_last` | composition of representatives is a biadditive, associative pairing on cohomology, natural in all three complexes in every degree |
| `(1.4)`, `(12)` | `homologyComp_connecting`, `sourceHomologyComp_connecting` | the pairing intertwines the two Hom boundaries (signs below); the defect `(12)` is the coboundary of a composite of lifts; only degreewise injectivity is needed |
| `(1.5)` | `injectiveHomologyExtAddEquiv_comp`, `sourceInjectiveHomologyExtAddEquiv_comp`, `extPairing_sequence_connecting`, `moduleExtPairing_naturality_middle` | `(1.3)` carries the product to Yoneda composition, which commutes with both `Ext` connecting maps; the module-valued pairing is natural in all three variables |
| `(6)` | `InjectiveResolutionSequence.ofShortExact`, `nonempty_injectiveResolutionSequence`, `injective_splitRow`, `InjectiveHorseshoe.rowResolution`, `InjectiveHorseshoe.compare`, `InjectiveHorseshoe.compare_augmentation`, `compareHomotopy`, `sequenceCompare_augmentation`, `InjectiveHorseshoe.homotopyFunctor`, `homotopyFunctor_map_eq`, `InjectiveRowResolution.change_trans`, `InjectiveRowResolution.change_naturality` (`InjectiveHorseshoe*.lean`) | with enough injectives, a short exact sequence has a degreewise split, augmented short exact sequence of injective resolutions, which resolves the short complex; maps lift compatibly with all arrows and augmentations, uniquely up to homotopy; changes of resolution are natural and satisfy the cocycle law |
| `(6)`, given resolutions | `injectiveResolutionNatHom`, `InjectiveResolutionSequence.rowResolution`, `InjectiveResolutionSequence.compare`, `InjectiveResolutionSequence.compare_augmentation`, `rowCompareHomotopy`, `InjectiveResolutionSequence.change_trans`, `InjectiveResolutionSequence.change_naturality` | the same for any given augmented resolution sequence |
| `(8)`–`(9)` | `InjectiveResolutionSequence.extClass_augmentation`, `injectiveHomologyExtAddEquiv_contravariantδ`, `injectiveHomologyExtAddEquiv_covariantδ`, `injectiveHomologyModuleExtAddEquiv_contravariantδ`, `sourceInjectiveHomologyModuleExtAddEquiv_covariantδ` and their opposite-convention variants; `InjectiveHorseshoe.covariantδ_compare_naturality`, `InjectiveHorseshoe.contravariantδ_compare_naturality`, `InjectiveResolutionSequence.covariantδ_compare_naturality`, `InjectiveResolutionSequence.contravariantδ_compare_naturality` with `source` variants | the connecting arrow of a resolution sequence is the extension class; `(1.3)` carries Hom boundaries to `Ext` boundaries in every degree, including zero and for module-valued `Ext`; both boundaries commute with comparison maps, no compatible map of resolutions assumed |
| `Ext` boundaries | `projectiveExtCocycle_comp_extClass`, `projectiveExtMk_comp_extClass`, `exists_projectiveExtBoundaryFormula`, `moduleCohomologyMk_δ`, `moduleExtLinearEquivAbelianExt_isoExt_inv_mk`, `moduleExtYonedaCovariantBoundary_eq_signed_extCoefficientδ`, `extColimitYonedaBoundary_eq_signed_extColimitδ`, `localCohomologyYonedaBoundary_eq_signed_localCohomologyδ` | Yoneda composition with an extension class is signed lift-and-differentiate on projective-resolution representatives; every class has such lifts, giving a cocycle; module representatives map to their `extMk` classes; the same on `colim Ext` and `Hⁿ_J`; every degree, including zero |

**§2 and formula (22).** `R` is regular local of dimension `r` unless stated.

| SGA 2 V | Lean | Content |
| --- | --- | --- |
| V.2, (13)–(14) | `localDualityMap`, `localDualityMap_stage`, `localDualityNatTrans`, `localDualityMap_identity_evaluation`, `localDualityMap_ring_top_isIso` (`LocalDualityMap.lean`) | over any commutative ring, the quotient-`Ext` stages give a natural map `Hⁱ_J(M) → Hom(Ext^j(M,P), Hⁿ_J(P))`, `i + j = n`; for `M = P`, `j = 0`, evaluation at the identity class retracts it, and for `M = P = R` it is an isomorphism, every ideal and `n` |
| V.2.1 | `regularLocal_localCohomology_isZero_of_gt`, `regularLocal_localCohomology_ring_isZero_of_ne`, `regularLocal_topLocalCohomology_not_isZero`, `regularLocal_localDualityMap_top_isIso`, `regularLocal_localDualityTopNatIso`, `regularLocal_localDualityMap_isIso`, `regularLocal_localDualityNatIso` (`LocalDuality.lean`) | `Hⁱ(N) = 0` for `i > r`, every `N`; `Hⁱ(R) ≠ 0` iff `i = r`; the map is a natural isomorphism on finite modules for all `i + j = r` (degree `r` by right exactness and finite free covers, then descending induction) |
| (22) | `regularLocal_localCohomologyDualCompletionIso`, `regularLocal_localCohomologyDualCompletionIso_transpose`, `regularLocal_localDualityTransposeMap_isIso`, `regularLocal_localCohomologyDualIsoExt`, `regularLocal_localDualityTransposeNatIso` | `D(Hⁱ(M))` is the completion of `Ext^{r-i}(M,R)`, the transpose being the completion map; for complete `R` the transpose `Ext^{r-i}(M,R) → D(Hⁱ(M))` is a natural isomorphism on finite modules |
| (a)–(c) after (22) | `regularLocal_supportDim_le_iff_localized_vanishing`, `regularLocal_supportDim_le_iff_codimension_ge` | equivalent for any module, including zero, when `i + j = r`; codimension via structure-stalk dimensions |
| V.3.1(ii), `Ext` | `regularLocal_ext_localized_subsingleton_of_lt`, `regularLocal_ext_supportCodimension_ge`, `regularLocal_ext_supportDim_le` | `Ext^j(M,N)_p = 0` if `dim R_p < j`, so support codimension `≥ j` (empty support allowed) and support dimension `≤ r − j`; `M` finite, `N` arbitrary |

**V.3.1.** `R` is noetherian local, neither regular nor complete unless stated; `M` is finite of
dimension `n`; `D` is any supported dualizing module.

| SGA 2 V | Lean | Content |
| --- | --- | --- |
| (i) | `exists_localParameters`, `exists_localParameters_modulo`, `exists_moduleParameters`, `koszulTransition_comp_eq_zero_of_annihilating_prefix`, `stableKoszulCohomology_isZero_of_annihilating_prefix`, `localRing_localCohomology_isZero_of_gt_moduleDim` | `Hⁱ(M) = 0` for `i > n`: there are `n` parameters modulo `Ann M`, and after annihilating elements the Hom–Koszul transitions vanish above degree `n` |
| (i), any module | `localRing_localCohomology_isZero_of_gt` | `Hⁱ(N) = 0` for `i > dim R`, every `N` |
| (ii), Artinian | `FiniteResidueExt.injectiveEnvelope`, `FiniteResidueExt.cokernel_injectiveEnvelope`, `FiniteResidueExt.localCohomology_isArtinian`, `localRing_localCohomology_isArtinian`, `localRing_localCohomology_socle_finite`, `localRing_localCohomology_annihilator_isFiniteLength`, `localRing_localCohomology_dual_completeProperty`; regular case `regularLocal_localCohomology_isArtinian`, `regularLocal_localCohomology_socle_finite`, `regularLocal_localCohomology_annihilator_isFiniteLength`, `regularLocal_localCohomology_dual_completeProperty_of_dualizing` | `Hⁱ(N)` is Artinian if all residue `Ext` of `N` are finite, so for `N` finite (dimension shifting through injective envelopes); finite socle; annihilators of `mᵏ` of finite length; `D(Hⁱ(M))` lies in IV's complete category |
| (ii), finiteness | `localRing_completedLocalCohomologyDual_finite`, `localRing_localCohomology_dual_finite`, `regularLocal_completedLocalCohomologyDual_finite_of_dualizing` | the completion of `D(Hⁱ(M))` is finite over `R̂`; `D(Hⁱ(M))` is finite if `R` is complete |
| (ii), dimension | `localRing_completedLocalCohomologyDual_supportDim_le`, `completeLocal_localCohomology_dual_supportDim_le`, `powerTorsion_quotient_eq_bot`, `exists_regular_on_powerTorsion_quotient`, `localCohomology_powerTorsion_mkQ_isIso`, `localCohomology_linear` | the completed dual of `Hⁱ(M)` has dimension `≤ i` over `R̂`, and so has `D(Hⁱ(M))` if `R` is complete; induction through a regular element on `M` modulo its `m`-power torsion, whose projection is an isomorphism on `Hⁱ`, `i > 0`; scalars on `M` act as scalars on `Hⁱ(M)` |
| (iii) | `localRing_topLocalCohomology_nontrivial`, `localRing_completedTopLocalCohomologyDual_supportDim_eq`, `completeLocal_topLocalCohomology_nontrivial`, `completeLocal_topLocalCohomology_dual_supportDim_eq` | `Hⁿ(M) ≠ 0`; its completed dual has dimension `n` over `R̂`; for complete `R` (or `dim R = 0`), `dim D(Hⁿ(M)) = n` |
| (iii), `Ass` | `supportedLocalCohomologyFunctor_preservesFiniteColimits`, `supportedTopLocalCohomologyDual_isZero_iff`, `localRing_topLocalCohomologyDual_associatedPrimeSpectrum` | `Hⁿ` is right exact on finite modules supported in dimension `≤ n`, and `D(Hⁿ(M')) = 0` iff `Supp M'` misses the generic points of the top-dimensional components; so `Ass D(Hⁿ(M)) = {p ∈ Ass M : dim R/p = n}`, without completeness (by V.3.3, III.1.3, `additiveFunctorModuleLiftIsoOfLinear`) |

**V.3.2.** `f : X → Y` is any morphism of ringed spaces, `Z ⊆ Y` closed, `X' = f⁻¹(Z)`, `f̄ : Γ(Y,𝒪_Y) → Γ(X,𝒪_X)`; no flatness.

| SGA 2 V | Lean | Content |
| --- | --- | --- |
| inputs | `moduleGammaZSectionsFunctor`, `moduleGammaZSectionsForgetIso`, `moduleToSheaf_map_shortExact`, `moduleIsFlasque_of_injective`, `derivedModuleGammaZSections_isZero_of_isFlasque`, `derivedModuleGammaZSections_isZero_pushforward_injective` | `Γ_Z(U, −)` is `𝒪(U)`-linear and forgets to Exposé I's functor; forgetting scalars is exact; injective module sheaves are flasque; higher `Γ_Z` vanishes on flasque sheaves and on `f_*` of injectives |
| (16)–(17) | `ringedModulePushforwardSupportedGlobalIso`, `ringedModuleSupportedGlobalRightDerivedIso`, `gammaZSections_quasiIso_of_boundedBelow_flasque`, `derivedModuleGammaZSectionsForgetIso`, `derivedModuleGammaZSectionsIsoH_Z`, `moduleUnderlyingComplexGlobalScalarRingHom`, `moduleUnderlyingDerivedGlobalScalarRingHom` | `Γ_Z ∘ f_*` and its derived functors are `Γ_{X'}`-cohomology with scalars restricted along `f̄`; forgetting scalars gives Exposé I's `derivedGammaZSections` and the Ext model `H_Z` of I.2.3 bis, naturally; the global ring acts on the underlying complexes and derived objects, compatibly with cochain maps |
| (15), E₂ | `ringedModulePushforwardAdditiveSpectralSequence`, `ringedModulePushforwardAdditiveSpectralSequenceE2Equiv`, `ringedModulePushforwardE2ModuleAddEquiv`, `spectralObjectModuleLift`, `ringedModulePushforwardModuleSpectralSequence`, `ringedModulePushforwardModuleSpectralSequenceForgetIso`, `ringedModulePushforwardModuleE2LinearEquiv`, `ringedModulePushforwardModuleE2LinearEquiv_toAddEquiv` | pages and differentials are `Γ(Y,𝒪_Y)`-linear and forget to the additive spectral sequence; `E₂^{p,q} ≅ H^p_Z(Y, R^q f_* F)` linearly; no commutativity assumed |
| abutment | `ringedModulePushforwardModuleSpectralObject_isFirstQuadrant`, `ringedModulePushforwardSpectralFiniteFiltration`, `ringedModulePushforwardModuleStablePageIsoGraded`, `flasqueGammaComplexDerivedHomEquiv`, `ringedModulePushforwardSpectralAbutmentLinearEquiv`, `ringedModulePushforwardSourceFiniteFiltration` | first quadrant; for `r ≥ n + 2`, `E_r` in total degree `n` is the graded of a finite exhaustive filtration of `Hⁿ_{X'}(X, F)_{[f̄]}` |
| functoriality | `ringedModulePushforwardModuleSpectralSequenceFunctor`, `ringedModulePushforwardModuleSpectralSequenceCoefficientMap_E2`, `ringedModulePushforwardSpectralTotalCoefficientMap_abutment`, `ringedModulePushforwardModuleSpectralSequenceCoefficientMap_add`, `ringedModulePushforwardModuleSpectralSequencePageFunctor_additive`, `ringedModulePushforwardModuleSpectralSequenceResolutionIso_naturality`, `ringedModulePushforwardModuleStablePageIsoGraded_naturality`, `ringedModulePushforwardSourceFiniteFiltration_map_le`, `ringedModulePushforwardSourceFiniteFiltration_eq` | additive and functorial in `F`, independent of lifts, compatible with the E₂ and abutment identifications; changes of resolution are natural with the cocycle law; coefficient maps preserve the filtration, which does not depend on the resolution |

**V.3.3–V.3.6.**

| SGA 2 V | Lean | Content |
| --- | --- | --- |
| V.3.3 | `supportedFunctorColimit_associatedPrimeSpectrum_eq`, `supportedFunctorColimit_associatedPrimeSpectrum_eq_of_components`, `supportedFunctorColimit_associatedPrimes_of_irreducibleComponents` | if left-exact `T` vanishes exactly on modules whose support contains none of the chosen irreducible components of `V(J)`, the associated primes of IV's representing module `supportedFunctorColimit` are the generic points of those components, which are constructed, not supplied |
| V.3.4 | `homeomorphismCohomologyFunctorIso`, `affineChartCohomologyEquiv`, `affineOpen_H_pos_subsingleton` (`ExposeIII/`), `localCohomology_isZero_of_affineComplement`, `localRing_ringKrullDim_le_one_of_affinePuncturedSpectrum`, `irreducibleComponent_codimension_le_one_of_affineComplement` | `R` noetherian: quasi-coherent modules are acyclic on affine opens, so `Spec R ∖ V(J)` affine gives `Hⁱ_J = 0` for `i ≥ 2`; a noetherian local ring with affine punctured spectrum has dimension `≤ 1`, by V.3.1(iii); every irreducible component of a closed set with affine complement has codimension (infimum of stalk dimensions) `≤ 1` |
| (19)–(21) | `koszulSystemBaseChangeIso`, `koszulHomComplexSystemScalarChangeIso`, `localCohomologyScalarChangeIso` (`ExposeII/`), `localRing_localCohomologyScalarChangeIso`, `localRing_localCohomology_length_eq_of_surjective`, `localRing_localCohomology_finiteLength_iff_of_surjective`, `surjectiveHomDualScalarChangeIso`, `surjectiveLocalCohomologyDualIso`, `restrictScalarsAnnihilatorQuotientEquiv`, `restrictScalars_finite_iff_of_surjective`, `restrictScalars_supportDim_of_surjective` | along any map of noetherian rings, Koszul systems and `Hⁱ` commute with change of rings, any coefficients, no flatness; for a surjection of local rings `B → A`: (19) `Hⁱ_{m_B}(M_{[f]}) ≅ Hⁱ_{m_A}(M)_{[f]}`, same length; (20) coinduction is dualizing and `D_A(M)_{[f]} ≅ D_B(M_{[f]})` naturally, also for duals of `Hⁱ`, once the dualizing modules are identified; (21) `B/Ann M_{[f]} ≅ A/Ann M`, so finiteness and dimension of `M` agree |
| V.3.5, duality and `Ext` | `SupportedDualizingModule.moduleHomDual_finiteLength_iff`, `SupportedDualizingModule.moduleHomDual_length` (`ExposeIV/MatlisFiniteLengthDetection.lean`), `finiteProjectiveResolution`, `localizedLinearYonedaObjIso`, `moduleExtLocalizationIso`, `moduleExtLocalizationRingIso`, `regularLocal_localCohomology_length_eq_ext`, `regularLocal_localCohomology_finiteLength_iff_ext_atPrime` | `D` detects finite length and preserves length on all modules, no completeness, and the bidual map is invertible when the dual has finite length; `Ext_R(M,N)_p ≅ Ext_{R_p}(M_p,N_p)`, `R_p`-linearly, for `M` finite and any `N` (also `N = R`); for regular `R`, `Hⁱ(M)` has the length of `Ext^{r-i}(M,R)` and finite length iff that `Ext` vanishes at every nonmaximal prime |
| V.3.5, localization | `localizedPrimeQuotientResidueFieldIso`, `localizedPrimeQuotientResidueFieldIso_hom_mk`, `regularLocal_atPrime_moduleGlobalDimension_le`, `isRegularLocalRing_of_residueField_bound`, `isRegularLocalRing_iff_residueField_projectiveDimension_ne_top`, `regularLocal_atPrime_isRegularLocalRing`, `regularLocal_isRegularRing`, `regularLocal_atPrime_moduleGlobalDimension_eq_ringKrullDim`, `regularLocal_top_associated_mem_ext_support`, `regularLocal_atPrime_dimension_add_quotient` | `(R/p)_p = κ(p)` and `gldim R_p ≤ dim R`; a noetherian local ring is regular iff its residue field has finite projective dimension; so each `R_p` of a regular local `R` is regular, of global dimension `dim R_p`, and `dim R_p + dim R/p = dim R` without assuming catenarity |
| V.3.5, quotients | `localRingHom_surjective`, `localizedRestrictScalarsIso`, `localizedRestrictScalarsIso_hom_mk`, `ringKrullDim_quotient_comap_of_surjective`, `localCohomologyAtPrimeScalarChangeIso`, `puncturedLocalCohomologyVanishing_iff_of_surjective`, `localCohomologyFiniteLengthCriterion_iff_of_surjective` | both conditions of V.3.5 are invariant under a surjection of local rings; primes outside the image contribute nothing |
| V.3.6, depth | `puncturedLocalCohomologyVanishing_le_iff_depth`, `localCohomology_finiteLength_le_iff_depth_of_criterion`, `puncturedDepthBound_iff_of_surjective` | any noetherian local ring: shifted vanishing through degree `n` is the depth bound (infinite depth allowed), so V.3.5 implies V.3.6; the bound is quotient-invariant |
| V.3.5–V.3.6 | `regularLocal_localCohomology_finiteLength_iff_punctured`, `localCohomology_finiteLength_iff_punctured_of_surjective`, `regularLocal_localCohomology_finiteLength_le_iff_depth`, `localCohomology_finiteLength_le_iff_depth_of_surjective` (`LocalCohomologyFiniteLengthCriterion.lean`) | `M` finite over a quotient of a regular local ring: `Hⁱ(M)` has finite length iff `H^{i − dim R/p}_p(M_p) = 0` at each nonmaximal prime `p`; finite length for all `i ≤ n` iff `depth M_p > n − dim R/p` there (the zero module has infinite depth) |

### Sign conventions

| Comparison | standard | SGA's differential |
| --- | --- | --- |
| complex isomorphism `sourceHomComplexIso`, degree `n` | — | `(-1)^(n(n+1)/2)` |
| product versus Yoneda composition | `1` | `(-1)^(ij)` |
| pairing versus the two Hom boundaries, `(12)` | `(-1)^(j+1)` | `(-1)^(i+1)` |
| first-variable Hom boundary versus derived connecting arrow | `(-1)^(n+1)` | `1` |
| second-variable Hom boundary versus derived connecting arrow | `1` | `(-1)^(n+1)` |
| `(1.3)`: Hom boundary versus `Ext` boundary, first / second variable | `(-1)^(n+1)` / `1` | same |

For SGA's differential the derived-arrow rows use the unscaled quotient equivalence and the `(1.3)`
row the scaled augmentation. The Yoneda coefficient boundary is `(-1)^(n+1)` times lift-and-differentiate
on unsigned projective representatives, in every degree, also on `colim Ext` and `Hⁿ_J`. SGA's unsigned
augmentation and pairing formulas, which are incompatible, are not asserted; Lean proves the signed forms above.

### Not formalized

Cohen's structure theorem, used in SGA's proof of V.3.1. Every part of V.3.1 is proved without it.

## SGA 2, Exposé VI — The functors `Ext^•_Z(X; F, G)` and `ℰxt^•_Z(F, G)`

Entry point: `lean/SGA/SGA2/ExposeVI.lean`; files below are in `lean/SGA/SGA2/ExposeVI/` unless prefixed.

Module sheaves are mathlib's `SheafOfModules R` over any ring sheaf; locally closed supports are
`ExposeI.LocallyClosedIn X`. `ℋom(F, G)` is `moduleSheafHomAb F G`, the abelian sheaf of local
module-linear maps (`moduleSheafHom` is the module-valued version over a commutative ring sheaf).
`Ext_Z(X; F, G)` and `ℰxt_Z(F, G)` are right derived functors in the category of module sheaves, valued
in abelian groups and sheaves (`moduleSupportedExtFunctor`, `moduleLocallyClosedSupportedExtFunctor`,
`moduleLocallyClosedSheafExtFunctor`).

### Proved

| SGA 2 VI | Lean | Content |
| --- | --- | --- |
| VI.1.1, `ℋom` | `moduleLocalHomOverEquiv`, `moduleSheafHomAbFunctor`, `moduleSheafHomAbGlobalEquiv` (`ModuleInternalHom.lean`, `ModuleInternalHomFunctor.lean`, `ModuleGlobalHom.lean`) | the local-linear part of the additive internal Hom is a sheaf, since linearity is local; sections over `U` are module maps over `U`; additive and left exact in `G`, contravariant in `F`; global sections are `Hom(F, G)` |
| VI.1.1, `Γ̲_Z` | `moduleGammaZSheafFunctor` (`ModuleSupportedSheaf.lean`) | closed `Z`: a left exact module sheaf whose underlying sheaf is Exposé I's kernel sheaf |
| VI.1.1, `Ext` | `ModuleSupportedExt.lean`, `ModuleSheafExtLinear.lean`, `ModuleLocallyClosedSheafExtLinear.lean` | `Ext_Z` and `ℰxt_Z` for closed and locally closed `Z`, with degree-zero comparisons and positive-degree vanishing on injectives; over a commutative ring sheaf, `ℰxt` and `ℰxt_Z` are module sheaves and `Ext_Z` a `Γ(X,𝒪_X)`-module, forgetting naturally to the additive versions |
| VI.1.2 | `moduleExtPresheafEvalIso`, `moduleLocallySupportedExtPresheafEvalIso`, `moduleLocallySupportedExtSheafificationIso` (`ModuleOpenRestriction*.lean`) | the value on `U` is `Ext` among module sheaves on `U`, ordinary or locally supported, and these presheaves sheafify to `ℰxt_Z`; restriction to an open, and between nested opens, is exact and preserves injectives |
| VI.1.3 | `VI_1_3` (`ModuleOpenRestrictionLocallyClosed.lean`) | excision in every degree for locally closed `Z` in an open `V`, natural in `G` |
| VI.1.4.1–2 | `VI_1_4_1` (`SupportObjectHom.lean`), `VI_1_4_2` (`TensorSupportHom.lean`), `LocallyClosedTensorSupportHom.lean` | commutative structure sheaf: `Γ_Z(ℋom(F,G)) ≅ Hom(𝒪_{X,Z}, ℋom(F,G)) ≅ Hom(𝒪_{X,Z} ⊗ F, G)`, sheafified tensor; closed `Z`, then every locally closed `Z`, natural in both variables |
| VI.1.4, `θ` | `moduleLocallyClosedSupportedExtTensorIso`, `moduleLocallyClosedSupportedExtTensorIso_precomp` (`TensorSupportExtNaturality.lean`) | `Extⁱ(𝒪_{X,Z} ⊗ F, G) ≅ Extⁱ_Z(X; F, G)` in every degree, locally closed `Z`, natural in `F` and `G` |
| VI.1.4.3 | `VI_1_4_3`, `moduleSupportedHomFunctorIso`, `moduleSupportedHomEquiv_precomp`, `moduleSupportedInternalHomFunctorIso`, `moduleSupportedExtViaSupportedSheafIso`, `moduleLocallyClosedSupportedHomFunctorIso` (`ModuleSupportedHom.lean`, `ModuleLocallyClosedSupportedHom.lean`) | `Γ_Z(ℋom(F,G)) ≅ Hom(F, Γ̲_Z(G))` through the factorization and inclusion maps, natural in both variables, with a sheaf form compatible with restriction; derived in every degree (a comparison of composites, not VI.1.6.3); also for locally closed `Z` |
| I.1.7, used in VI.1.4 | `ringedSpaceSupportHomEquiv` (`ExposeI/RingedSpaceSupportHom.lean`) | `Hom(𝒪_X, Γ̲_Z(F))` is the sections of `F` supported in closed `Z` |
| VI.1.5 | `ModuleOpenSubpresheaf.lean`, `ModuleHomInjectiveFlasque.lean`, `ModuleSupportedSheafInjective.lean`, `ModuleLocallyClosedSupportedSheafInjective.lean` | for injective `G`, local linear maps extend globally, so `ℋom(F, G)` is flasque with no positive closed or locally closed supported cohomology (forgetting scalars need not preserve injectives); `Γ̲_Z` preserves injectives (closed `Z` by a mono-preserving left adjoint; locally closed `Z` through closed support, restriction and direct image) |
| VI.1.6 | `VI_1_6_1_locallyClosed_spectralFunctor`, `VI_1_6_2_spectralFunctor`, `VI_1_6_3_locallyClosed_spectralFunctor` (`SpectralFunctors.lean`) | locally closed `Z`: spectral functors in `G` with E₂ terms `H^p_Z(X, ℰxt^q(F,G))`, `H^p(X, ℰxt^q_Z(F,G))`, `Ext^p(F, ℋ^q_Z(G))`, abutment `Ext_Z(X; F, G)`, and a finite filtration whose graded pieces are the stable pages |
| VI.1.6.3, naturality | `ModuleLocallyClosedSupportSpectralSequence.lean`, `ModuleLocallyClosedSupportSpectralNaturality.lean`, `ModuleEndofunctorSpectralAbutmentNaturality.lean` | the E₂ and abutment identifications are natural in `G` |
| VI.1.7 | `moduleNestedSupportObjectSequence_shortExact`, `moduleNestedTensorSupportSequence_shortExact` (`ModuleSupportObjectSequence.lean`, `TensorSupportObjectSequence.lean`, `ExposeI/RepresentedFunctorSequence.lean`) | (VI.1.7.1) and (VI.1.7.2) are short exact with SGA's maps: `Z` locally closed, `Z' ⊆ Z` closed, any `F` |
| VI.1.8 | `VI_1_8_exact`, `VI_1_8_sheaf_exact` (`SupportExactSequences.lean`, `LocallyClosedExtSequences.lean`, `LocallyClosedSheafExtSequences.lean`, `ExtSequenceFirstVariable.lean`) | the long exact sequences of `Ext` and of `ℰxt`, same hypotheses; degree-zero maps are inclusion and restriction of supported Hom; natural in `F` and `G` |
| VI.1.9 | `moduleRelativeExtRestriction_zero_standard`, `moduleRelativeExtRestriction_eq_functor` (`ModuleRelativeExtSequence.lean`, `ModuleRelativeExtCompatibility.lean`, `ExposeI/ExtRightDerivedMap.lean`) | exact `… → Extⁱ_Y(F,G) → Extⁱ(F,G) → Extⁱ(F_U,G_U) → Ext^{i+1}_Y(F,G) → …`, `U = X ∖ Y`; the restriction is `Hom` restriction in degree zero and the map of the exact restriction functor in every degree |
| VI.2.1, `ℋom` | `affineInternalHomIso` (`AffineInternalHom.lean`, `AffineInternalHomNaturality.lean`), `SchemeInternalHomRestriction.lean`, `coherent_internalHom_isQuasicoherent` (`CoherentInternalHom.lean`) | `ℋom(M~, N~) ≅ Hom_R(M,N)~` for finitely presented `M`, any commutative ring, natural in both; `ℋom` commutes with open restriction and is quasi-coherent for coherent `F`, quasi-coherent `G`, `X` locally noetherian |
| VI.2.1, degree 0, closed `Z` | `schemeModuleGammaZ_isQuasicoherent`, `coherent_closedSupportedHom_isQuasicoherent`, `coherent_closedSheafExtZero_isQuasicoherent` (`QuasiCoherentSupportedModules.lean`) | `X` locally noetherian: `Γ̲_Z` preserves quasi-coherence, so `Γ̲_Z ℋom(F,G)` and `ℰxt⁰_Z(F,G)` are quasi-coherent for coherent `F`, quasi-coherent `G` |
| VI.2.3, degree 0 | `adicQuotientHomTorsionIsColimit`, `adicQuotientHomColimitIsoPowerTorsion`, `adicQuotientHomColimitIsoPowerTorsion_ι`, `adicQuotientHomTorsionCocone_apply`, `VI_2_3_zero` (`AffineHomColimit.lean`) | `colim Hom_R(M/IⁿM, N)` is the `I`-power torsion of `Hom_R(M,N)` through the quotient maps; any commutative ring and modules; uses Exposé IV's quotient–annihilator identifications |
| VI.2.3, `F = 𝒪_X` | `VI_2_3_structure`, `VI_2_3_sheaf` (`AffineExtComparison.lean`) | `R` noetherian: `colimₙ Extⁱ(R/Iⁿ, N) ≅ Hⁱ_{V(I)}(Spec R, Ñ)` in every degree, natural in `N` (from II.6) |

### Open

- VI.1.2–VI.1.3: compatibility with the higher `Ext` restrictions between nested opens and with
  coefficient connecting maps.
- VI.1.4: compatibility of `θ` with the connecting maps in `F` and in `G`.
- VI.2.1: `ℰxtⁱ_Z(F, G)` for `i > 0`, and for `i = 0` when `Z` is not closed.
- VI.2.3 (a), (b) for general coherent `F`: `colim Ext(M/IⁿM, N) → Ext_Y(X; F, G)`.

## SGA 2, Exposé VII — Vanishing criteria; coherence of `ℰxtⁱ_Y(F, G)`

Entry point: `lean/SGA/SGA2/ExposeVII.lean`.

### Proved

- **VII.1.3, `X` locally noetherian**: `VII_1_3_locallyNoetherian` (`ExposeVII/HomDetection.lean`). If
  `P` is coherent, `H` quasi-coherent, `ℋom(P, H) = 0` and `Supp H ⊆ Supp P` (stalk supports,
  `schemeModuleSupport`), then `H = 0`.

### Open

- VII.1.1; VII.1.3 without local noetherianity. VII.1.2, 1.4, 1.6, 1.7 and 2.1 are proved; 1.5 for one exact
  sequence of quasi-coherent modules and for `T = ℰxt_Y`; 2.2 for regular local rings (the condition of
  §2, which the sentence before 2.2 drops); 2.3 with `P = Y ∩ closure(Supp F − Y)` (the printed `P` is
  empty). Log: `notes/log/2026-12-03-sga2-i7-supported-ext-vii.md`, which also lists the items of Exposés II
  (2, 3, 4 in part), III (3.3 (iv)–(vi)), IV (4.8) and VI (2.1) proved on that day and what is open in I–VII.

## SGA 2, Exposé VIII — The finiteness theorem

Barrel `SGA.SGA2.ExposeVIII`, on the same footing as Exposés X and XI.

**Proved:**

- VIII.2.3 (`finiteness_tfae`, `ExposeVIII/FinitenessTheorem.lean`), for `X` locally immersible
  in a regular scheme: the four conditions (depth `+ c(x) > n`; depth `≥ n` where `c(x) = 1`;
  `ℋⁱ_Y(F)` coherent for `i ≤ n`; `Rⁱj_*(F|_U)` coherent for `i < n`) are equivalent (Stacks 0BJY,
  0FCC, 0A45). The first two are equivalent on every locally noetherian scheme
  (`forall_lt_depth_add_codimInClosure_iff`); `lt_depth_add_codimInClosure_of_le_depth` turns SGA's
  depth hypotheses into the Stacks library's.
- VIII.2.5 (`exists_ringKrullDim_pointClosureStalk_eq_one`, Stacks 02IM).
- VIII.3.1 (`properFinitenessStatement`, `ExposeVIII/ProperFiniteness.lean`), by the truncated Leray
  argument `isCoherent_rightDerived_comp_of_isProper` (`Foundations/Cohomology/TruncatedLeray.lean`).
- VIII.2.1 (`finitenessTheoremStatement`, `ExposeVIII/SingleDegree.lean`) and VIII.2.2
  (`finitenessTheoremCodimOneStatement`, `ExposeVIII/CodimOne.lean`; c) ⇒ b) is
  `isCoherent_localCohomology_of_codimOne`), through local duality, with `i` a natural number (`i ≥ 1`
  in 2.2); VIII.2.4 (`projectiveDimensionBoundedStatement`) and VIII.3.2
  (`cohenMacaulayFinitenessStatement`).
- Dictionaries in `SGA.Foundations`: locally immersible in a regular scheme
  (`Dimension/LocallyImmersibleRegular`), SGA's `c(x)` (`Dimension/CodimDepth`), `ℋⁱ_Z` of an
  `X.Modules` (`Cohomology/LocalCohomologySheaf`), and the agreement of the three notions of depth
  (`CommAlg/DepthStacks`).

**Not formalized:** VIII.1.1–1.4 (biduality, resolutions of complexes), which these proofs do not
use.

## SGA 2, Exposé IX — Algebraization of formal coherent sheaves

Barrel `SGA.SGA2.ExposeIX`, on the same footing as Exposés VIII, X and XI. The hypotheses (`A` a
quotient of a regular ring, the set `T'` of IX (1.33)) are translated into SGA 2 VIII's vocabulary
and the Stacks library's in `ExposeIX/RegularQuotient.lean`.

**Proved:**

- IX.1.5 (`isIso_globalToFormalSections_of_le_depth`, `ExposeIX/Comparison.lean`; Stacks 0EIG),
  without the hypothesis that `t` is `F`-regular.
- IX.2.2 for `T ⊆ V(t)` (`essImage_completionFunctor_of_le_depth`) and IX.2.3
  (`essImage_completionFunctor_of_isLocalRing`) (`ExposeIX/Existence.lean`; Stacks 0EKZ, 0EIL, with
  VIII.2.3). "`t` is 𝔉-regular" is the Stacks library's `HasPrincipalShortExactSequences`.
- IX.1.1 on the `φ` side over an affine base (`comparisonTheoremStatement`), IX.1.2
  (`reesFinitenessOfRegularStatement`) and IX.1.3 (`completeBaseComparisonStatement`)
  (`ExposeIX/ComparisonTheorem.lean`), from the Artin–Rees bounds of
  `Foundations/Cohomology/ArtinReesFinite.lean`, which replace properness by the finiteness of the
  Rees module.

- IX.1.4 for the maps `φ'_i` (`complementComparisonStatement`, `ExposeIX/ComplementComparison.lean`),
  through the comparison of `Scheme.Modules.H` with the right derived functors of global sections
  (`Scheme.Modules.H.linearEquivRightDerived`, `Foundations/Cohomology/ModulesRightDerived.lean`).

**Stated, not proved:** IX.2.1 in the principal, `t`-regular case. Missing: IX.2.2 for `T ⊄ V(t)`
(identifying the two formal completions); the maps `ψ`, `ρ` of IX.1 (no cohomology of formal
schemes).

## SGA 2, Exposé X — Lefschetz theorems for the fundamental group

Barrel `SGA.SGA2.ExposeX`. This exposé follows the SGA 1 conventions and is built on
`SGA.Foundations`, SGA 1 and the Stacks library, not on the files of Exposés I–VII (see
`notes/topics/sga2-plan.md`). `X` is noetherian throughout (SGA: locally noetherian).

**Proved:**

- X.1.1 (`isEquivalence_formalFiniteEtale_toZero`, `ExposeX/FormalCompletion.lean`), with the
  formal completion represented by the tower of infinitesimal neighbourhoods.
- The conditions `Lef` and `Leff` (X.2.1), and X.2.3–X.2.5 for étale coverings
  (`ExposeX/LefschetzCondition.lean`; Stacks 0EKP, 0EL8, 0EK1); the surjectivity of
  `π₁(Y) → π₁(X)` in X.2.6 under `Lef`, and injectivity under `Leff`.
- Purity (X.3.1, X.3.2), X.3.4 (ii) with depth `≥ 2`, X.3.8 (`ExposeX/Purity.lean`); X.3.7 in
  general (`surjective_map_of_bijective`, `connectedSpace_iff_of_bijective`), X.3.6 in SGA's form
  (`pureDescentStatement`), X.3.5 (ii) ⇔ (iii) (`forall_bijective_iff_forall_two_le_depth`; Stacks
  0EY0, 0E9I) (`ExposeX/PureDescent.lean`).
- X.3.3 for noetherian `X` (`isPurePair_iff_forall_isPure`, `ExposeX/PurePairLocal.lean`); "⇒" for
  locally noetherian `X` (`isPure_stalk_of_isPurePair`), through `Spec 𝒪_{X,z}` as the limit of
  the affine neighbourhoods of `z` and the passage of finite étale base change to limits
  (`Foundations/Etale/FiniteEtaleLimit.lean`, Stacks 0BTV).
- X.3.10 under `Leff` and purity, and with SGA's hypotheses (regular, or complete intersection in
  the Stacks sense, Tag 09Q3) (`ExposeX/LefschetzTheorem.lean`; Stacks 0EK1, 0EY7, 0BQA).
- X.3.9 (i) and (ii) in SGA's form (`purityHypersurfaceStatement`,
  `ExposeX/PurityHypersurface.lean`, from X.2.1).
- X.2.1 (`localLefschetzStatement`, `ExposeX/LocalLefschetz.lean`) and X.2.2
  (`projectiveLefschetzStatement`, `ExposeX/ProjectiveLefschetz.lean`): SGA's depth hypotheses give
  the finiteness of `H¹_𝔪`, `H²_𝔪` that the Stacks library's algebraization needs (0EKV, 0BLV, 0EL2;
  for `Leff` in X.2.2, 0EL7's algebraization rerun with the depth bound only at generizations of
  points of `Y`, as in SGA); the condition for every open `U ⊇ Y` by Hartogs (0E9I).
- X.2.6, second half (`profiniteLimitStatement`, `ExposeX/ProfiniteLimit.lean`).

**Stated, not proved:** X.3.3 "⇐" for `X` locally noetherian but not noetherian (Zariski gluing of
étale coverings over opens that are not quasi-compact), and X.3.5 (i) (locally free modules).
Purity alone does not give depth `≥ 2`: `k + (x, y)k'⟦x, y⟧`, `k'/k` purely inseparable, is pure
of depth 1. Not formalized: the finite flat coverings `P_U` of X.2.3–X.2.4.

## SGA 2, Exposé XI — Lefschetz theorems for the Picard group

Barrel `SGA.SGA2.ExposeXI`, on the same footing as Exposé X (SGA 1 conventions, `SGA.Foundations`,
SGA 2 X's `Lef`/`Leff`, the Stacks library).

**Proved:**

- Parafactorial pairs and rings (XI.3.1, XI.3.2); XI.3.4 (ii) ⇒ (i)
  (`bijective_pullback_map_of_forall_isIso`, Stacks 0C5L); XI.3.5, "⇐"
  (`isParafactorial_of_depth`) and the `Pic` part of "⇒"; XI.3.7 with depth `≥ 2`
  (`isParafactorial_of_isParafactorial_adicCompletion`, Stacks 0F2G); XI.3.8 for integral `X`
  (`ExposeXI/Parafactorial.lean`).
- XI.3.10 (i) ⇒ (ii) (`isParafactorial_of_uniqueFactorizationMonoid`), XI.3.11 (Stacks 031S), XI.3.13
  (i) and (ii) (Stacks 0AG0, 0F2H, 0F2I; complete intersections in the Stacks sense)
  (`ExposeXI/Factorial.lean`).
- XI.3.16 (`injective_schemePullbackClass_puncturedClosedFibre`, Stacks 0FIX), more general than SGA
  (no completeness, no "quotient of a regular ring"), and XI.3.17
  (`bijective_schemePullbackClass_puncturedClosedFibre`), with e) read as `y ∉ Y`: SGA, and the
  French, print `y ∈ Y` (recorded in `translation/SGA2/ExposeXI/README.md`)
  (`ExposeXI/LocalLefschetz.lean`).
- XI.2.1, first assertion: under `Lef`, `𝐏(U) → 𝐏(X̂)` is fully faithful and `Pic(U) → Pic(X̂)`
  injective (`ExposeXI/FormalPicard.lean`).

- XI.1.1 (`formalPicardStatement`, stated on modules), the `Leff` part of XI.2.1 and XI.2.2
  (`completionPicardStatement`, `restrictionPicardStatement`, `X` noetherian).
- XI.3.3, XI.3.4, XI.3.5 (`parafactorialPairStatement`, `invertibleHartogsStatement`,
  `parafactorialLocalStatement`), XI.3.6 (`parafactorialDescentStatement`, `X₁` also locally
  noetherian), XI.3.7 (`isParafactorial_of_adicCompletion`), XI.3.9 and XI.3.10
  (`factorialPuncturedStatement`, `factorialCriterionStatement`).
- XI.3.14, Samuel's conjecture (`samuelStatement`; `factorial_of_regularSequence` for SGA's complete
  intersections).
- XI.3.12 and XI.3.18 (`picardLefschetzStatement`, `picardLefschetzTheoremStatement`,
  `ExposeXI/PicardLefschetz.lean`), `X` noetherian; XI.3.18 with the Stacks library's complete
  intersections.

- XI.3.7.1 for integral `X` (SGA: noetherian normal) (`classGroupColimitStatement`).

**Not proved:** XI.3.15, XI.3.8 for normal non-integral `X`, and XI.2.1–3.18 for `X` only
locally noetherian.

## SGA 2, Exposé XII — Applications to projective algebraic schemes

Barrel `SGA.SGA2.ExposeXII`, on the same footing as Exposés VIII–XI. `X` is proper over a field `k`
(SGA: projective), `L` ample (in the Stacks sense), `X₀ = zeroScheme X L t`; SGA's hypothesis that
`t` be regular is never needed.

**Proved:**

- XII.3.5 in full (`ExposeXII/FundamentalGroup.lean`): `π₀`
  (`bijective_connectedComponentsMap_zeroScheme`, through `bijective_connectedComponentsMap_of_full_of_faithful`: a fully faithful inverse image of
  étale coverings is bijective on `π₀`), `π₁(X₀) → π₁(U)` onto for every `U ⊇ X₀`
  (`surjective_map_zeroScheme`) and onto `lim_U π₁(U)` (`bijective_map_limit_zeroScheme`), and
  the purity clause (`isEquivalence_pullback_zeroScheme_of_isPure`).
- XII.4.9 a) over a field (depth `≥ 3`, or complete intersection; Stacks 0BPD).
- XII.3.4 (`leff_zeroScheme_of_two_le_depth_of_three_le_depth`, `ExposeXII/Existence.lean`).
- XII.2.2 for `i < n` (`isIso_zeroSchemeComparison_of_lt_sheafDepthAt`, Stacks 0EL1; the
  monomorphism at `i = n` is not proved), XII.2.4 in the respective case
  (`lef_zeroScheme_of_two_le_depth`), XII.2.5 over a field (`le_sheafDepthAt_of_disjoint`), XII.2.6 in
  local form (`isSMulRegular_and_flat_of_isSMulRegular_fibre`, Stacks 046Z), inequality (16)
  (`depth_quotient_le_depth_of_flat`, Stacks 0338).
- XII.1.4 (ii) ⇒ (i) for `n ≤ 1` (Stacks 0FD7, 0FD8; `ExposeXII/DepthVanishing.lean`).
- XII.4.6 a), connectedness of the punctured spectrum
  (`isConnected_puncturedSpectrum_of_normallyFlat`), with depth `≥ 2` assumed for `U` (SGA gets it from XII.4.2, not formalized).
- XII.3.6 (`picardLefschetz_zeroScheme`, `ExposeXII/SectionDepth.lean`; the section regular, as in SGA)
  and XII.4.9 b) (`picardRestrictionsBijective_zeroScheme_of_vanishing`).
- XII.1.4 (i) ⇔ (ii) for all `n` (`depthVanishingStatement`); (i bis) and (iii) are not stated.
- XII.2.2 and 2.3, injectivity for `i ≤ n` (`injective_zeroSchemeComparison`; only the composite map to
  the limit), and XII.2.4 with depth `≥ 1` (`faithfulCompletionStatement`).
- XII.4.5 (`normallyFlatAlgebraizationStatement`, the formal completion as the tower of thickenings),
  XII.4.6 a) and b) (`isConnected_puncturedSpectrum_of_isNormallyFlat`,
  `injective_schemePullbackClass_puncturedι_of_isNormallyFlat`), XII.4.7 and 4.8, pure and parafactorial
  (`purityAscentStatement`, `flatPurityAscentStatement`); XII.4.2, two depth bounds.
- XII.3.1 over a field, `X` proper (`isCompletionOfCoherent_zeroScheme_of_isSMulRegular`).
- XII.5.1 (`properCoherenceStatement`, `ExposeXII/ProperCoherence.lean`), by the same truncated Leray
  argument as VIII.3.1.

**Not proved:** XII.1.3 (i bis) in degree 0, and 1.3 outside `ℙʳ_k`; XII.1.4 (i bis) ⇐; over a base `S`: 4.10, and bases that are not affine; §5 except 5.1 and 5.11 3°. `ProjectivePicardLefschetzStatement` omits "`t` regular", so it is stronger than
XII.3.6, which is `picardLefschetz_zeroScheme` (`ExposeXII/SectionDepth.lean`).

## SGA 2, Exposé XIII — Problems and conjectures

Barrel `SGA.SGA2.ExposeXIII`.

**Proved:**

- XIII.1.1 for `J = 𝔪` (`finite_hom_localCohomologyModule_maximalIdeal`; Stacks 0DX0, 08Z8), without
  completeness of `A`. The general conjecture is false (Hartshorne, Invent. Math. 9 (1970), §3); it
  is recorded as `CofinitenessStatement` with that remark.
- XIII.2.1: the `b_{k−m}` condition and the connectedness of `Y'` (Varbaro's theorem, Stacks 0ECR,
  0DX9). SGA's `a_k`, `b_k` are given in the Stacks form (`d ≥ k + 2`, `c ≥ k + 1`); the docstring
  argues the equivalence, which is not proved.

**Stated, not proved:** the `a_{k−m}` half of XIII.2.1, XIII.2.4.

## SGA 2, Exposé XIV — Depth and Lefschetz theorems in étale cohomology

Barrel `SGA.SGA2.ExposeXIV`: §1 in part (see "SGA 2, later additions"). For SGA 1 XIII.5.5:

- XIV 1.20 in the form for finite étale coverings, over a normal base
  (`AlgebraicGeometry.essSurj_finiteEtaleBaseChange_of_flat_of_isGeometricallyRegular`,
  `lean/SGA/Foundations/Etale/PurityRegularMorphism.lean`, from Stacks 0EY7, 0BMA, 0EYC, 07NQ): for
  `f : X ⟶ S` with `X` noetherian and `U ⊆ X` open, if at every `x ∉ U` the local ring
  `𝒪_{S,f(x)}` is normal and `𝒪_{S,f(x)} → 𝒪_{X,x}` is flat with geometrically regular closed
  fibre of dimension `≥ 1` (`≥ 2` over the maximal points of `S`), then every finite étale
  covering of `U` extends to `X`. Coverings of every degree, not only of degree prime to `p`.

### SGA 2, later additions

`notes/log/2026-12-03-sga2-next1-open-items-and-short-gaps.md`: II.1; the first half of III.3.10; III.3.12 for `m ≥ 0`;
VII.1.3 for `P` finitely presented; VIII.1.3 and 1.4 with the target resolution bounded on the left; X.3.5; XI.3.15 for
schemes and constant rank; XIII.1, Auslander's vanishing, for `A` not a field; XIII.2.1 in part; XIV.1.1 1° (i) ⇔ (ii),
1.2, 1.3 for sheaves of sets. Statements only: XIII.2.5 (proved for discrete valuation rings), 2.6, 3.1 (i). In XIV also
(`notes/log/2026-12-03-sga2-next2-etale-depth.md`): 1.1 1° and 2° in full, 1.1 3° (i) ⇒ (ii), 1.7–1.8 (for complexes `X`
locally noetherian), and 1.2–1.4, 1.6, 1.11, 1.12, 1.18, 1.19 in part; III.3.10 in full; VIII.1.4 is false as printed. XII.1.1 and 3.7, 5.11 3°;
I.1.2; X.3.4 (ii) and XIV.1.11 without the extra depth condition; XIV.1.1 3° (i) ⇔ (ii); 1.5 as a bijection
(`notes/log/2026-12-03-sga2-next3-duality-complete-intersections.md`). XII.1.2; XII.1.3 on `ℙʳ_k` for `i ≤ r` and
XII.1.4 (ii) ⇔ (iii), with a smooth surjective map of relative dimension 1 for the cone projection; XIV.5.2, and the
inequality of 5.4 (`notes/log/2026-12-03-sga2-next4-sheaf-ext-duality-geometric-depth.md`). I.1.1, 1.5; VI.1.7.2; XII.1.3 (i) ⇔ (iii)
⇔ (iv) in every degree on `ℙʳ`, (i) ⇔ (i bis) for `i ≥ 1`; XIV.5.3–5.5; II.9 (b) ⇒ (a) is false for `i = 2`
(`exists_not_isIso_stableKoszulExtComparison`)
(`notes/log/2026-12-03-sga2-next5-one-degree-counterexample-geometric-depth.md`). Over a noetherian
affine base, for `f` proper with an ample module: XII.1.5, 1.6, 2.1–2.5, and the half of 3.5, 3.6 and 4.9 that needs only
`Lef`; XII.1.3 (i) ⇔ (iii) for every projective `X` over a field; XIV.3.4
(`notes/log/2026-12-03-sga2-next6-lefschetz-over-a-base.md`). Over the same bases: XII.3.1 (with `t`
regular on `F̂` and `F₀` flat), 3.4, 4.8 in the parafactorial case, 4.9 a), and 4.9 b) under a vanishing condition
(`notes/log/2026-12-03-sga2-next7-existence-over-a-base.md`). XII.3.2 (i), (ii), 3.3, the end of 4.9 b) over an affine base;
1.5 and 1.6 over any noetherian base if all fibres have the depth; 5.8 (i); XIV.1.2, and 1.6 c) in part. On paper, 4.9 b)
fails over `ℙ¹` and 5.7 without flatness
(`notes/log/2026-12-03-sga2-next8-formal-sections-noetherian-base.md`). I.1.7; II.4, II.5, II.10; VI.2.3 a) and a corrected
VII.1.1 on affine schemes (VII.1.1 is false as printed, on paper); XIII.2.4; XIV.1.4 for étale coverings, 1.5 as groups,
1.6 d), 1.20 a), b) for smooth `f` (`notes/log/2026-12-03-sga2-next9-ii10-depth-coverings-xiii24.md`). XIV.1.10 for `X`
smooth over a field (the inequality), 1.1 3° (i) ⇔ (iii) for torsion complexes, and 1.13, 1.13.1, 1.14 (`q = 2`) in part
(`notes/log/2026-12-04-sga2-next10-semi-purity.md`). XII.5.4 over any noetherian base; XII.5.5, 5.7 (`F` flat), 5.8, 5.9 and
5.10 (i), in part over affine bases; XIV.2.1.1, 4.9.1; VII.1.1 is false as printed (Lean). The list of what is missing in
SGA 2 was completed by a reading of the whole text, except that the Lean statements of I–VI were not read again
(`notes/log/2026-12-04-sga2-next11-universal-finiteness.md`). XII.5.2, 5.3, 5.5 (with `⨁ f_*(Lᵏ)` for the graded algebra;
5.3 b) in degree 0 only, it is false in other degrees), 5.11 2° over a field, 1.3 (i bis) in every degree, 4.2, the last
part of 1.5; XI.3.6; VII.1.5 for functors with quasi-coherent values
(`notes/log/2026-12-04-sga2-next12-graded-direct-images.md`). XIV.1.10 with equality for smooth schemes, 1.1 3° (i) ⇔ (iii)
without torsion, 1.7; VIII.1.1, 1.2; the rest of I.1.1; VI.2.3 b) for affine `X`; XIV.2.2.1 is false as printed (on paper).
I–VI were read again (`notes/log/2026-12-04-sga2-next13-semi-purity-equality.md`). VI.2.3 a), b) on schemes with SGA's `φ`; II.6
for `F = 𝒪_X`; small rows of I, III, IV, VI (`notes/log/2026-12-04-sga2-next14-ext-limits.md`); IV.1, V.1.2, V (16)–(18), V.3.1;
XIII.1.1 is false (Hartshorne), XIII.1.2 (i) holds for dual complexes; XIV.1.1 3° (i) ⇔ (ii bis); counterexamples to slips in
VI.1.7, VII.1.6 and V.3.1 (`notes/log/2026-12-04-sga2-next15-counterexamples-and-small-rows.md`). XIV.1.7, 1.8 for complexes on any
scheme; 1.3 for groups; 1.1 2° with `R¹i_*`; 1.6 c); 2.2.1 corrected; 1.13, 1.14 for smooth `f`; the last sentence of 1.4 needs
"retrocompact" (on paper) (`notes/log/2026-12-04-sga2-next16-depth-at-points-and-relative-depth.md`). IX.1.1, 1.2 over any
locally noetherian base; X.2.3 (i) and XI.2.1, 2.2 (the `Lef` parts) for locally noetherian `X`
(`notes/log/2026-12-04-sga2-next17-comparison-any-base-and-locally-noetherian.md`). The end of III.3 (`Hⁿ_𝔪(A)` is not of
finite type for every noetherian local `A` of dimension `n > 0`); IV.5.5, more generally than SGA; the remark after III.3.12 for
local rings (`notes/log/2026-12-04-sga2-next18-top-local-cohomology-and-small-rows.md`). The same remark on the scheme; III.3.13,
second step (with "`X − Y` affine" as a hypothesis); VI.1.4.1 and 1.4.3 natural; XIV.3.1 stated as `AffineLefschetzStatement`
(SGA 4 XIX 6.1 bis uses resolution), and XIV.3.7 (ii) ⇒ (i) for one sheaf from it
(`notes/log/2026-12-04-sga2-next19-regular-subschemes-and-lefschetz-plan.md`). XIV.3.7 (ii) ⇒ (i) for bounded-below
complexes with torsion cohomology, from `AffineLefschetzStatement`; XIV.3.2 for constant `F` and `n ≥ 1`, without SGA's
`ℓ ≠ char K` (`notes/log/2026-12-04-sga2-next20-lefschetz-complexes-and-top-degree.md`). XIV.3.2 for `F` that becomes a
nonzero finite constant sheaf on a finite separable extension, with `n = 0` and without `ℓ ≠ char K`; the trace of a finite étale
covering is onto; SGA 4 X 2.1 for a finite extension (`notes/log/2026-12-04-sga2-next21-trace-onto-and-finite-extensions.md`).
XIV.4.1 (i) ⇔ (ii) for complexes of `Λ`-modules; the definition in XIV.4.0; `ℋ^i_T` as a functor with its long exact sequence;
SGA 4 XVII 5.1.16 with its first two maps named; SGA 4 X 2.2 `≥` with one nonvanishing as a hypothesis
(`notes/log/2026-12-04-sga2-next22-proper-support-depth-and-two-row-leray.md`). Étale base change of `R_!` on
`D⁺` without torsion; XIV.4.1 (i) ⇔ (iii); XIV.4.0 for `g` proper; III.3.10 put together, for the embedding in `k^{p+q}` (SGA: any
embedding in a regular scheme) (`notes/log/2026-12-04-sga2-next23-etale-base-change-and-proper-supports.md`).
SGA 5 duality, in the two forms XIV.4.2 uses, as the hypothesis `EtaleLocalDualityStatement`; from it and
`AffineLefschetzStatement`, XIV.4.2 (ii) ⇒ (i) over a complete strictly local excellent base containing `ℚ`, with `T = {t}` and
`F` bounded (`notes/log/2026-12-04-sga2-next24-local-duality-statement.md`).
The list of
what is missing in SGA 2 is `notes/topics/sga2-open-items.md`.

## SGA 3 — Group schemes (first exposés)

Barrels `SGA.SGA3.Expose{I,II,IV,V,VIA,VIB,VIIA,VIII,IX,X,XI,XIII,XXI}`, on the conventions of the SGA 3 section of
`lean/SGA/SGA1/CONVENTIONS.md`: mathlib's `GrpObj` in `Over S`, group functors
`(Over S)ᵒᵖ ⥤ GrpCat`, fppf quotients by a universal property (`IsFppfCoequalizer`). The shared layer
is `SGA.Foundations.GroupScheme` (the four spellings of a group scheme, group functors and their
actions, diagonalizable groups `D_S(M)`, fppf quotients). Plan: `notes/topics/sga3-plan.md`. Many
entries of I and IV are aliases of mathlib or Stacks results.

**Proved:** V 4.1 (iv) for equivalence relations (`exists_quotient_of_isEquivalenceRelation`, existence
from Stacks 07S6), with the fppf sheaf property and base change, and for descent data; V 4.1 for affine
groupoids and for finite groups, (iii) only on pairs of points of `X₀`; V 1.2 (i), 4.1.1–4.1.3 and 4.2;
from
I, §1, §2 and §4.1–4.4; from IV, parts of §§1–3, 4.1–4.5, 5.1 and 6.1–6.3; VI_A over a field, in
part (0.2, 0.3, 0.5.1, 0.5.2, 1.3.1 (2), 2.6.5, 6.9, with the restrictions in the docstrings).

Added on 2026-12-03 (`notes/log/2026-12-03-sga3-1-group-cohomology-diagonalizable.md`): I §3 and 5.1–5.3
(G-O-modules, Hochschild cohomology, 4.7 and 5.3 over affine bases and tested on affine schemes only,
`Hⁿ` as an abelian group), comodules; VIII 1.2–1.4, 1.6, 2.1 a), 3.1 (i), 3.2 in part, 4.1, 4.2, 4.6 for
graded algebras over a ring; parts of I 4.5, IV 6.4.1, VI_A 6.1, 6.9.

Exposé II in large part (`notes/log/2026-12-03-sga3-2-tangent-functors-lie-algebras.md`): tangent functors
and condition (E), `Lie(G)` with `Ad` and the bracket (commutator formula, Jacobi), good and very good
groups, every group scheme is very good (4.11.2), base change, the affine case as derivations, and the
Lie algebras of `GL_n`, `D_S(M)`, kernels and products. §1, §6 and much of 3.11–3.14, 4.1–4.11 and §5 are open.

Also (`notes/log/2026-12-03-sga3-3-diagonalizable-closed-subgroups.md`): most of VIII §§1–6 (closed centralizers,
normalizers and transporters, with "projective" for "free"), parts of VI_A and VI_B over a field, XIII 4.1
and cases of 4.2–4.3, a start on XXI §1. What is open: `notes/topics/sga3-open-items.md`.

Also (`notes/log/2026-12-03-sga3-4-groups-over-a-base-quotients-p-lie.md`): much of VI_B §§1–4, VI_A (quotients by
finite subgroups, homomorphisms over a field), the `p`-structure on `Lie(G)` (VII_A §5, affine `G`), parts of
VIII §§5–6 and XI.

Groups of multiplicative type (`notes/log/2026-12-03-sga3-5-multiplicative-type.md`): IX §1, 2.1, 2.2, 2.9, 3.1–3.6,
8.1 (closed subgroups), kernels in 2.7; X 1.4, parts of 2.1 and 2.2; descent of affine group schemes
(`GroupDescent.exists_grp`). 
Also (`notes/log/2026-12-03-sga3-6-multiplicative-type-classification-quotients.md`): X 1.1, 1.2 (as printed it is false
for modules that are not finitely generated; on paper), 1.4, 2.1, 2.2, 2.4 (ii), 2.5; IX 2.3 a), 2.4, 2.5, 2.7,
2.8, 2.10, 2.11 in part, 3.2 bis–3.4 bis, 3.8, 3.9 over an affine base; VIII 5.1 and 5.5 for actions.

Also (`notes/log/2026-12-03-sga3-7-rigidity-kernels-quasi-isotrivial.md`): X 4.5, the second half of X 2.1, X 4.6 (i) for
strictly henselian rings; IX 4.8 a), 4.9, 6.5–6.7 over any base, IX 5.1–5.3, 5.5, 5.6 b), 6.8 over a locally
noetherian base, IX 7.1, 7.2 and existence in 7.3; VIII 6.3 for groups of multiplicative type.

Also (`notes/log/2026-12-03-sga3-8-infinitesimal-extensions-root-data.md`): III §1; III 0.9, 0.10, 2.1 (a), 2.6, 2.8, 2.9
over an affine base; III 3.1, 3.2, 3.4–3.7 for smooth affine `X`; VII_A 2.1, 2.4 for affine groups; XXI §2 and parts of
§§1 and 3 (3.x for reduced root data).

Also (`notes/log/2026-12-03-sga3-9-root-data-pbw.md`): XXI §§1–3 for finite reduced root data, §§4–6 and 7 in part;
VII_A 5.3, and 5.3.1–5.5.1 in part; Poincaré–Birkhoff–Witt over any commutative ring; III 3.1 (i) is false as printed
(`not_unique_factorization`); XVII 1.5.

Also (`notes/log/2026-12-03-sga3-10-formally-smooth-cartier-height-one.md`): XI 1.1, 1.6, 2.1–2.5 in part, 3.1, 5.2–5.4 in
part; duals of finite projective Hopf algebras; VII_A 3.1–3.3 (Cartier duality, affine base), 5.5.3, 7.2, 7.4 and 8.1.2
in part; XIV 2.13; XVII 1.1–2.4 in part. The end of the proof of VII_A 7.2 is wrong as printed (by hand).

Also (`notes/log/2026-12-03-sga3-11-hom-from-diagonalizable-groups.md`): XI 4.2 for `H = D(M)` with `M` finitely generated,
`G` smooth affine and `S` locally noetherian (`exists_homScheme`), with 5.1, 5.3, 5.5, 5.8 b) in that case; XI 3.5 second
half; IX 5.1–5.3, 5.6 b) over any base for `G` smooth and separated; XVII 2.5 in part.

Also (`notes/log/2026-12-03-sga3-12-homomorphism-schemes-any-base.md`): XI 4.2 as in SGA (any base, every `H`), with 5.1, 5.3
second part, 5.5, 5.8 b); IX 5.1–5.3, 5.5, 5.6 b), 6.8 and XVII 2.5 over any base; VI_B 10.2, 10.3; VI_B 5.3–5.7, 7.1,
7.3 and VI_A 2.5.4 in part.

Also (`notes/log/2026-12-03-sga3-13-scheme-of-multiplicative-subgroups.md`): XI 4.1 as in SGA (`exists_subgroupScheme`), 5.8 a),
5.1 bis–5.3 bis, 5.4 bis in part, 5.9, 3.10, 2.3 bis. XI 3.12 a) is false as printed (`G = 𝔾_m`, by hand).

Also (`notes/log/2026-12-03-sga3-14-maximal-tori-cartan-subgroups.md`): XI 2.2 bis (for any smooth `G` since loop-44), 5.5 bis, 5.10; XI 3.12 a) is
false as printed; XII 1.2–1.4, 1.7–1.10, 1.12–1.15, 1.17, 2.1, 2.3, 3.1–3.4, 4.1–4.3 for smooth affine `G`, in part and
partly under `MaximalToriConjugateStatement` (Borel's theorem, proved below); XII 2.3 is false unless `T` is maximal (on paper).

Also (`notes/log/2026-12-03-sga3-15-borel-conjugacy.md`): Borel's theorem (`maximalToriConjugateStatement`), with Lie–Kolchin and
Borel's fixed point theorem in the projective space of a representation; XII without this hypothesis
(`WithoutBorelHypothesis`); XII 1.16; XI 4.4 for smooth affine `G`; a corrected form of XI 3.12 a).

Also (`notes/log/2026-12-03-sga3-16-connected-groups.md`): Borel subgroups and the structure of connected nilpotent and
solvable matrix groups over an algebraically closed field (`Foundations/LinearGroup`); for smooth affine group schemes, XII
1.0, 4.3 second form, 4.5, 4.6, 4.4 and 4.7 c) in part, IX 5.6 a) and XIV 1.1 in part.

Also (`notes/log/2026-12-03-sga3-17-*.md`): IX 4.1–4.7 in large part (schematic density); X 2.3, 2.4 (i), IX 3.6 bis (b) in
part; VIII 5.7, 5.8, IX 2.3 b) for groups of multiplicative type; VI_B 7.3 (7.3 (i) a), b) fail over some non-reduced bases,
on paper); XXI 6.3, 6.4 in part.

Also (`notes/log/2026-12-04-sga3-18-root-systems-hopf-flatness-unipotent.md`): XXI 7.1.6, 7.1.7, 7.4.6 (the list A–G, for Cartan
matrices), 7.3.5, 6.3.5; VI_A 6.6, 6.7 for affine groups over any field (faithful flatness over Hopf subalgebras); VII_A 7.4
(iv) ⇒ (iii) and 8.1.3, XII 4.8, XVII 2.2, 2.4, 3.2, 3.4, 3.5 in part.

Also (`notes/log/2026-12-04-sga3-19-affine-quotients-unipotent-reductive.md`): VI_B 11.17 as in SGA (`G / N` is affine for affine
`G` over a field and normal closed `N`), 11.18 in part; IV 5.2 in part; IX 8.1; XVII 3.5 (i) ⇔ (v) ⇔ (vi) and other items for
affine groups of finite type; XII 4.4, 4.10; XIX 1.2, 1.5–1.8, 2.7 in part, over an algebraically closed field.

Also (`notes/log/2026-12-04-sga3-20-reductive-groups-cartan-subgroups-last-reading.md`), over an algebraically closed field: XIX
1.2, 1.6.1, 1.8 (the radical), 1.6.2 (ii)–(iv), 1.7.1, 1.7.2, 1.9 for "reductive", 1.3.2 on points; XVII 3.7, first statement.
Every exposé of SGA 3 was compared with the Lean files; the list is `notes/topics/sga3-open-items.md`.

Also (`notes/log/2026-12-04-sga3-21-small-rows-counterexamples-semisimple.md`): small rows of I–III, VI_B, VIII, X, XIII, XVII; XIX
1.9 and 2.7 for "semisimple"; Lean counterexamples to VI_B 7.3 (iii), X 5.16, XII 8.8 b) as printed.

Also: small rows of IV, V, VI_A, XIII, XIV, XXI, and a Lean counterexample to IV 3.3.3 as printed
(`notes/log/2026-12-04-sga3-22-effective-relations-affine-groups-lie-algebras.md`); VII_A 4.1, 5.3–5.4 in part, VI_B, VIII, IX
5.4, 5.1 bis, XII 3.5, XIX 1.5 (`notes/log/2026-12-04-sga3-23-frobenius-descent-rank-formula.md`).

Also (`notes/log/2026-12-04-sga3-24-centralizers-of-tori.md`): XIX 1.3.1 for closed connected groups of matrices, and on rational
points (one inclusion); XIX 1.6.2 (i) on rational points; without Borel subgroups.

Also (`notes/log/2026-12-04-sga3-25-reductive-centralizers-and-small-rows.md`): XIX 1.6.2 (i) and both inclusions of XIX 1.3.1
for group schemes (the centralizer is given as a smooth closed subgroup, which XI 5.3 supplies); XIX 1.8 with the reductive rank of
`rad G` in place of SGA's `dim(rad G)`; XVII 3.4 for a matrix; VI_A 2.6.0; XXI 3.1.1. XXI 3.2.10 and 3.2.11 need `α ≠ β` (on paper).
Then (`notes/log/2026-12-04-sga3-26-semidirect-products-and-torus-invariants.md`): semidirect products of group objects; XIX 1.4 (i)
over any base (for `Q` of multiplicative type and smooth), 1.4 (ii) over an algebraically closed field; XIX 1.3.1 exactly as SGA
states it (`exists_unipotentRadical_centralizer`); XIX 1.8 in SGA's form, with `dim(rad G)`.

Then (`notes/log/2026-12-04-sga3-27-invariants-over-a-base-and-torus-centralizers.md`): a torus is smooth with connected
fibres; XIX 1.4 (i) and (ii) over any base, as SGA states them; XIX 2.8 for a subtorus (the centralizer is a reductive closed
subgroup); weight spaces of a comodule over `R[Γ]` are direct summands. Then
(`notes/log/2026-12-04-sga3-28-weight-subfunctor-and-maximal-torus-centralizer.md`): XIX 2.8 for a maximal torus, `Centr(T) = T`
over any base (all of 2.8 except its last sentence); the lemma of XIX 3.1, `W(F)^α = W(F^α)`, over `Spec R` for a constant
character; a closed immersion that is an isomorphism on fibres is one (EGA IV 17.9.5, any base).

Then (`notes/log/2026-12-04-sga3-29-adjoint-comodule-and-root-spaces.md`): the adjoint action on `Lie(G)` as a comodule,
linked to `Lie.Ad`; XIX 1.10.1 (`Lie(G)` is the direct sum of the root spaces, finitely many roots) and 1.10.2
(`𝔤^0 = Lie(Centr_G(T))`), for `G` affine of finite type over any ring and `T` any diagonalizable group (SGA: `G` smooth connected
over an algebraically closed field, `T` a torus). XIX 1.10.2 cites II 5.2.3 (i) where (ii) is meant. Then
(`notes/log/2026-12-04-sga3-30-roots-for-group-schemes.md`): XIX 1.10.1, 1.10.2 for XIX's group schemes (`G` affine);
`dim Lie(G) = dim G` for smooth connected affine `G` over a field; `dim G = dim 𝔤^0 + Σ dim 𝔤^α`; for reductive `G`,
`dim 𝔤^0 = rgred G`. Not done: 1.10.4 (`±α`, `dim 𝔤^α = 1`), which needs BIBLE 10–13.

Then (`notes/log/2026-12-04-sga3-31-semisimple-rank-one.md`): XIX 1.11 (i) ⇔ (ii), with `Q = rad(G)` ("`G ≠ T`" is
"`G` not diagonalizable"; the quotients are given as maps with the right kernel). Then
(`notes/log/2026-12-04-sga3-32-root-centralizers.md`): weight spaces under a change of character group; `T_α` (as the image of
`D(M/ℚα∩M)`, not yet shown to be SGA's maximal torus of `Ker α`) and `Z_α = Centr(T_α)`, reductive, with
`Lie(Z_α) = 𝔤^0 ⊕ ⨁_{β∈R∩ℚα} 𝔤^β`; `rgss(Z_α) = 1` for a root `α`, so XIX 1.12 (i) ⇒ (ii). XIX 1.12 cites II 5.2.2 where
II 5.2.3 (ii) is meant.

Then (`notes/log/2026-12-07-sga1-43-sga3-root-data-small-items.md`): II 5.3.3, the inclusions of groups
`Centr_G(K) ⊂ Centr_G(Lie K)`, `Norm_G(K) ⊂ Norm_G(Lie K)`; XXI 2.1.1 (`α^* = k⁻¹β^*`), 2.1.2 with the coroots, 2.1.7,
3.1.2, 3.1.8, 3.1.11, 3.2.4, 3.2.7, 3.2.10, 3.2.12 for the coroots, 3.2.16, 3.3.3, 3.3.4, 3.3.9, 3.4.6, 3.6.1, the closure in
3.6.5, 4.0 (the half-sums), 6.1.3 for chambers, 6.4.2 (the Weyl group of a product), 6.7.3–6.7.7 (`Aut^s(𝓡)` is finite,
`Aut^s = W ⋊ E^s_Δ`), 7.2.8, 7.2.9. XXI 3.4.4 as printed misses `N = {1}` (on paper).

Then (`notes/log/2026-12-07-loop-44-sga3-xxi-small-items.md`): XXI 3.1.5 for any root datum (the three conditions on a
system of simple roots are equivalent, `isSimpleSystem_tfae`), and for reduced data they describe the supports of
mathlib's `RootPairing.Base` (`exists_base_iff`); 3.1.6, 3.1.7, 3.1.9, 3.1.10; 3.4.4 for every invariant subgroup (with `n ≥ 0`); 6.6.6 (the morphism `𝓡 → sc(𝓡)`), 6.6.7
(simply connected iff `M = Λ(𝓡)`), 6.6.8 (semisimple iff `M ⊂ Λ(𝓡)`); 6.5.4–6.5.5 (`ss(𝓡)`, `dér(𝓡)`, the row of isogenies
`ad → ss → dér → sc`, and the criteria for `ss(𝓡) → 𝓡`, `𝓡 → dér(𝓡)`, `𝓡 → sc(𝓡)` to be isomorphisms); 6.5.6 and 6.5.8 (`K(h) ≅ N(𝓡)` for `h : ss(𝓡) → dér(𝓡)` and `h₁ : ss(𝓡) × corad(𝓡) → 𝓡`), 6.2.3 (the duality of `K(f)` and `K(ᵗf)`), 6.3.5 (the duality of `N(𝓡)`, `N(𝓡^*)`); 6.5.8 for `h₂`; 6.5.9, 6.5.10, 6.5.11; 6.6.9–6.6.12 (`Z(𝓡)` and its duality with `Z(𝓡^*)`); 6.4 for `n` factors (with the Weyl group and the dual); 1.2.3, 1.2.5 for a root datum; 6.3.2–6.3.6 for the root data `corad(𝓡)`, `rad(𝓡)`; 6.7.8 (`Aut(𝓡)` is finite iff `rgred - rgss ≤ 1`); 7.3.2 for simply connected data; 7.5.2, first two sentences; 7.2.4 (`long(R) ⊆ {1, 2, 4}`, `R₄ = 2 R₁`, `ind(R) = R₁ ∪ R₂`); 4.1 in the four types of rank 2, 4.2, 4.3 for every `w ∈ W_{α,β}`, and 4.4 with its strict part; 3.6.3, the walls in 3.6.5, 3.6.6, 3.6.7, the walls and faces of a Weyl chamber (end of 3.6.9 (ii)). VI_B 3.2 (i) for group schemes (`Lie(G⁰/S) = Lie(G/S)`), 2.8 (iv), 3.10.1 `G⁰ = H⁰`, 4.1 (ii) (also for schemes with a section), 6.2.5 (ii) with the strict transporter, 7.2 (ii), 7.3 (i) b), 2.7.1 (a section is an open immersion iff the morphism is unramified along it), 1.2.2 and 1.4.3 (the image of `n ↦ n a` in the affine line is not closed in characteristic `0`), 6.6–6.8 (central and characteristic subgroup functors; the centre is both; the image of `u` is invariant iff conjugation factors through `u`). IX 8.0 for Hopf algebras over a field (diagonalizable iff the characters span `k[H]`); IX 6.3. XXIII 1.5 (pinned root data and their `p`-morphisms, which compose). XXI 4.2: the `w_0, …, w_{2n-1}` are distinct. IX 2.11 (i) and (ii) as printed (partitions of `S` into open and closed sets over which `H`, `G/H` are diagonalizable, resp. isotrivial for `S` quasi-compact or locally connected). XIV 2.13, (i) ⇒ (iv) over a reduced ring, and (iv) ⇒ (i) in the local form. VII_A 4.1.4 a): `D_S(M)^{(p)} = D_S(M)`, and the Frobenius is `x ↦ x^p`. XVII 3.1 iii): over a field, every comodule is the union of its finite-dimensional subcomodules. XVII 3.2 in any dimension. IX 4.1, the converse (SGA's definition of schematic density gives ours, through the separated form with `Y = 𝔸¹_ℤ`). XI 1.11 for schemes (a section through a rational point of the closed fibre of a scheme smooth over a henselian local base, unique when the scheme is unramified at the point, `HenselianSections`); XI 1.3 (i) c) (`Ω¹ = 0`), 1.3 (ii), 1.4 (ii) without the completions (unramified, étale at a point in terms of `𝒪_{S,s} → 𝒪_{X,x}`, `PointwiseCriteria`). III 0.17 on rings (automorphisms of a smooth affine scheme lift over a nilpotent ideal). VIII 1.6 for `Isom`; VIII 6.2 a), the converse over an artinian base (flat modules over an artinian local ring are free). VI_A 1.3.1 (2) (i) ⇒ (ii) over any field, and 1.3.1 (1) at points given by sections. VI_A 2.5.1: over an artinian local ring, "(locally) of finite type", "immersion" and "closed immersion" can be checked on the closed fibre. VI_A 2.5.3 over a field, for orbit maps of actions. XIII 4.2, 4.3 over any field (the rank and regularity are invariant under field extension), the invariance of Cartan subalgebras under extension of an infinite field (the remark after 4.5), SGA's Cartan subalgebras over any field with 4.6 and 4.7, and 4.8 (subalgebras containing a Cartan subalgebra). IX 3.8, 3.9 as in SGA: any base, locally nilpotent ideals (`X`, `H` locally of finite type). VI_A 0.2, 0.3, 0.5, 0.5.1, 0.5.2, 2.1.1, 2.3.1, 2.4, 2.4.1 over an artinian base, IV 3.2.2–3.2.4 (the relations defined by an action and by a subgroup), IV 4.4.5 (i) (sums of separated presheaves), VI_A 0.4 (strictly rational points are closed; sections through the same point agree over `k`), 0.4.1 (first half), VI_B 10.1 (recorded from `Foundations/Limits`), 1.3.1 (2), 2.5.3, 2.5.4 (i) and VI_B 1.2 (first assertion), 1.2.1, 1.3 (`H` locally of finite type), 1.3.1, 1.3.2, 1.4, 1.4.1 and 1.4.2 over an artinian base, VI_B 3.4 (`G⁰` is invariant), VI_B 6.2.6 for affine groups (`G/Z` is affine), I 4.7.3.1 over an affine base (comodule algebras over `R[M]` are `M`-graded algebras; actions of `D(M)` on `Spec B` are coactions on `B`, and equivariant maps are graded maps), IX 1.4.1 a) (`S` is a sum of pieces where the type is constant), VII_A 7.4 and 8.1.2 without "affine" (a group of height `≤ n` is affine over the base), VIII 6.2 c) for "projective" (both halves), XVII 3.9 bis (unipotent Lie `p`-algebras), XVII 3.12 (`μ_r` in diagonalizable groups), XVII 4.2.2 (reductive and unipotent parts), XVII 2.6 (`u ↦ 1 + εu`), VI_A 1.3.1 (1) at closed points, VI_B 3.2 (ii) b) for immersions, XVII B.2.1 (ii) (`Lie(𝔾_m)`, `Lie(μ_p)`, `Lie(D(M))`), XVII 5.8.2 (ii) (unipotent elements lift), XVII 4.3.2 (Frobenius twists), XVII 3.1 i), ii) (invariants as a kernel), SGA 4 IV 9.2.6 for all topoi, SGA 3 I 4.4.4 (`μ_p` in characteristic `p`, `D(M × N)`), VIII 6.8 (6.4 for quasi-free modules), VII_A 7.0 (infinitesimal groups), VI_A 2.6.4 (i) over `k̄`, IX 8.0 for group schemes (`CharacterCriterionSchemes`), II 5.2.1 (iv), (v) (two out of three for good modules and good groups, `GoodExactSequences`), II 5.2.2 (ii) (`GoodInvariants`), II 5.1.1 on sections (`DiagonalizableLie`), VI_B 6.8 (`G⁰` is characteristic, `CharacteristicNeutral`), VI_A 0.4 (translations by a strictly rational point, `ArtinianTranslations`), VI_A 2.6.3 (`RetrocompactClosure`), 2.5.2 (a), components of `u(G)` irreducible (`ImageComponents`), VIII 1.0.1 on morphisms and 1.4 (`BidualityMaps`), VIII 1.4 for locally diagonalizable groups (`LocallyDiagonalizableReflexive`), VI_A 2.5.2 (a) dimensions and (b) (`DimensionFormula`), VI_A 2.5.4 (ii) (`HomogeneousSpaceDimension`), XXI 6.5.4 (`MorphismFactorization`), VII_A 4.1.4 c) for affine schemes (`FrobeniusAffine`), IX 5.3 bis without "closed" (`SubgroupRigidityLocus`), XVII 2.2 (iv) for unipotent series over any base (`UnipotentExtensions`), XVII 3.11 a) and 3.12 (`KummerHomomorphisms`), XVII B.2.1 (i) (`AdditiveLieAlgebra`), XVII 7.2.2 ii), a nontrivial `α_p → μ_p` over `k[ε]` (`AlphaMuHom`), XVII 3.10 i) ⇔ i bis) and ii) ⇔ ii bis) (`MultiplicativeSubgroups`), XVII 3.11 b) for affine groups (`MuPHomomorphisms`), XVIII 2.1 (`ExposeXVIII/DeterminedOnSubsets`, the first file of Exposé XVIII), XIII 4.8 a), invariance under extension of the field (`rank_eq_and_exists_isRegular_baseChange_iff`), III 0.7 c) for affine schemes and an ideal of square zero (`liftOfDerivationToSquareZero_transport`), XVII 7.2.2 ii) (an automorphism of `α_p × μ_p` over `k[ε]` that moves `α_p`, `AlphaMuAutomorphism`), XI 1.6 for morphisms (`FormallySmoothMorphisms`); XIV 2.2–2.3 for finite projective Lie algebras (`StrictlyLocallyNilpotent`); VII_A 2.2–2.4 for affine groups (`RightInvariantOperators`, `TranslationInvariance`); III 1.2.4 (ii), (iii) and 2.1 (ii), (iii) with `Z¹`, `H¹`, `H⁰`, also for `L₀` (`HomLiftingSets`, `HomomorphismLiftingSets`); VI_B 6.1, 6.1.1, 6.4 (i) ⇔ (ii), transporters (`Transporters`); SGA 4 I 7.5.3 with kernels of pairs (`EffectiveFamilyQuotients`); SGA 3 XIV 2.4–2.8 and 2.10 (openness of the regular locus), 2.11 a) (first assertion) and 2.11 b) over an affine base, 2.9 (C₁) ⇒ (C₀), (C₂) ⇒ (C₁) (over `A⟨X⟩`) and (C₂) ⇒ (C'₁) (étale) and (C₃) ⇒ (C₂) (free `L`), (C₀) ⇒ (C₃) over a reduced base, 2.14 (`L` free), 2.15 b) for (C₃), 2.2 in SGA's form (`StrictlyLocallyNilpotentAway`), 2.13 (i) ⇒ (iv) for projective summands, at the local rings and on basic opens (`FittingLocalCharpoly`), with fpqc descent of Cartan subalgebras (`QuasiRegularSections`, `CartanSubalgebrasOverBase`, `CartanSubalgebrasDescent`, `RegularSectionsCartan`, `RegularSectionsDescent`, `RegularSectionsLocal`, `RegularLocus`, `KillingPolynomialCondition`, `CartanStrictlyNilpotent`, `CartanSubalgebrasFpqc`, `CoxeterElements` (appendix, lemmas 4 and 5), `RankEquiv`, `FibrewiseCriteria`); XVII 5.8.2 (i) over a perfect field (`UnipotentLifting`); III 2.9 (ii) with one `H²` (`FlatAutomorphismLift`); VII_A 3.1 and 4.1.4 d), `Spec*` of a coalgebra and base change (`CoalgebraPoints`); VI_A 1.1.1, the parameters over an artinian base (`FlatParameters` for the local ring, with EGA 0_IV 15.1.16; `FlatParametersGroups` for the group scheme); VI_B 12.8, the injectivity of `Γ(X)/πΓ(X) → Γ(X_s)` (`exists_mul_eq_of_appTop_eq_zero`, with `X_s = V(π) = X ×_S V(π)`, `isPullback_zeroLocus`), VII_A 4.1.1, `Fr` commutes with base change (`relativeFrobenius_comp_frobeniusTwistBaseChangeMap`), VII_A 8.1.2 for group schemes (`exists_iso_heightOneGroup`), VI_B 12.8, flatness of global sections (`GlobalSectionsFlat`), IV 5.2.6 (`injective_of_ker_eq`), VI_B 7.1 (iii') over `k` (`GeneratedSubgroupsImmersion`), VII_A 4.1.4 b) for `𝔾_a` (`FrobeniusAdditive`), VI_B 3.2 (ii) b) for quasi-compact monomorphisms and (ii) c) (`IdentityComponentIdempotent`), VI_A 2.6.5 (ii) without finiteness over an artinian ring (`ExposeVIA/CharacteristicNeutral`), XI 5.11 for centralizers of `D(M)` over an affine base (`CentralizerQuasiAffine`), IX 1.3–1.4 (a torus has type `ℤʳ` with `r = dim G_s`, `TorusTypeDimension`), 2.6.4 over any field and 2.6.6 (iii) for `X` locally of finite type (`NeutralOrbits`), VI_B 5.4 (ii), II 2.2.1, 4.1.1.2 a), 5.2.1 (i)–(iii), 5.2.2 (i), 5.3.0 (for a Lie module), 6.5 e) for an action on any scheme, VIII 7.1 for products, XII 1.0, 1.7 a) for the unipotent rank, VI_B 9.2.1 (i) (an effective relation is an immersion), X 1.5 (isotrivial tori are representations of `π` in `GL(n, ℤ)`), X 2.3 over any base, X 4.0 (étale coverings and `π₁` of a henselian local ring, its residue field and its completion) 4.2 (`Hom` of finite groups of multiplicative type is finite étale) and 4.3.0 (`𝒪_{X,x}` is finite over the henselian base; the generizations of `x` form a clopen part). VI_A 2.6.7 (the diagonal of `Spec ℂ` over `Spec ℝ` is not surjective). XI 2.2 bis for any smooth `G` (conjugates of subgroups of multiplicative type, by the inner automorphism of `G_T`). VI_B 11.8 over an affine base for a projective coalgebra (`GeneratedSubcomodule`), with the base change; VI_B 11.8 bis, 11.8.1, 11.10 over an affine base; VI_B 11.9.1 over an affine scheme (`LocallyProjectiveModules`, adapted from Stacks); XVII 2.3 bis on bialgebras, for a Galois extension (`FormsOfAdditiveGroup`); XVII 4.4.1, for the bialgebra of functions of a finite constant group and for representations (`ConstantPGroups`, `FunctionsBialgebra`); I 4.7.3.1 over `Spec R` as an equivalence of categories (`ActionGradingEquivalence`); XVII 3.10 for affine groups over an algebraically closed field, in characteristic `p` and `0` (`MultiplicativeHomCriterion`); XVII 4.1.1 (i) ⇔ (iv) ⇔ (v) over any field (`UnipotentRankZeroField`); XVII 4.6.1 (i) with `μ_n` (`UnipotentKummer`); XIX 2.1 with base change and fpqc descent (`SmoothConnectedFibres`), 2.2 (`TorusCentralizerFibres`); XVII 3.7 for `Lie(G)` (`NilpotentLie`); XVII 1.5 (iii) as an extension of an étale group by `α_{p^n}`, and 1.6 for the subgroups of `𝔾_a` over a perfect field (`AdditiveSubgroupExtensions`, `AdditiveSubgroupSplitting`); XVII 1.1 in terms of quotients, on the algebras (`CharacterImages`); VII_A 7.4 (iv) ⇒ (iii), (iii) ⇒ (i') for group schemes over `Spec R` (`HeightOneAffineBase`); I 4.6.1 over `Spec R`: the vector group `V(M) = Spec Sym_R(M)` and its points (`VectorGroups`), and 4.6.2 (i) for `V` (`VectorBaseChange`); II 3.3, 3.5, 3.6.1 for affine `X` (`AffineTangentVectors`, `TangentBundleAffine`: `T_{X/S}(T) ≅ Hom_R(Sym_A Ω_{A/R}, O(T))`); II 4.4.2 for `V(E)` and `W(E)` (`GoodVectorModules`, `GoodTensorModules`); II 4.11.3 for affine `G`, with the bracket and scalars on `V(ω)` and base change (`LieVectorFibration`, `LieVectorFibrationBaseChange`); II 5.1, 5.1.1 for the `𝒪_S`-module `𝓛ie` (`DiagonalizableLieSheaf`); II 5.3.0 over `S` for a linear action and 5.3.1: centralizers, and normalizers of good submodules, have the expected Lie algebras and are good (`LieStabilizersSheaf`, `NormalizerLie`, `GoodSubgroups`: subgroup functors inherit (E)); II 5.2.3 (iii)–(v), centralizers and normalizers of subgroups are good (`SubgroupCentralizersGood`); II 5.3.2 (`AdjointStabilizers`); II 3.8 for any functors (`TangentProducts`); II 3.4 for any functor, `M = 𝒪` (`TangentBaseChange`); II 3.3.1 for affine `X` with a section (`SectionTangentVectors`); II 4.11.3 for products and 4.11.4 a), 4.11.6–4.11.8 on Hopf algebras (`CotangentProducts`, `HopfKaehler`, `LieFreeBaseChange`, `LieMonomorphisms`); I 5.1, `Hⁿ(G, F)` as a `Γ(O)`-module (`CohomologyModules`); I 1.8 constant objects (`ConstantObjects`); XXI 7.2.1, 7.2.6, 7.4.1, 7.4.5–7.4.6 `E_Δ` (`RootLengths`, `DynkinStructures`, `DynkinAutomorphisms`, `DynkinAutomorphismList`); XXI 7.5.2–7.5.3 (`PMorphismTypes`, `PMorphismPinned`, `PMorphismComposites`); VIII 4.3 faithfulness (`TorsorsDegreeOne`); VII_A 6.1 at every `T` (`LiePAlgebraFunctor`); II 4.11.4 b) (`CoadjointComodule`); II 4.11.5, left-invariant forms on an affine `G` (`InvariantDifferentials`); XII 4.9 (`NilpotentLieAlgebras`, `NilpotentLieUnipotent`); XII 4.7 d) over a field, on points (`AdjointTorusKernel`); XIX 1.10, weights on `I/I²` = roots, and 1.10.3 (`RootWeightsLie`); XIV 2.11 a), second assertion; XIV 2.15 a) (with (C₀)).

**Not done:** the rest of SGA 3, in particular quotients `G/H` as schemes, reductive groups.

## SGA 4 — Étale cohomology (first exposés)

Barrels `SGA.SGA4.Expose{I–VI,Vbis,VII–XII,XIV–XVIII}`, on SGA 1's conventions (section "SGA 2 VIII–XIV and
SGA 4" of `lean/SGA/SGA1/CONVENTIONS.md`). Built on mathlib's small étale site with the Stacks
library's abelian layer (sheaves in `AddCommGrpCat.{u + 1}`, `Sheaf.H`, `DerivedCategory.Plus`),
through the dictionaries in `SGA.Foundations.Etale`: `AbelianSheaves` (direct and inverse image,
`R^q f_*`, `H^q = R^qΓ`, stalks), `CoefficientUniverse` (`R^q f_*` commutes with
`Ab.{u} → Ab.{u+1}`), `BoundedSite` (cohomology and stalks agree with the Stacks library's bounded
site), `CohomologicalDimension` (`cd_ℓ`), `CompactSupport` (`Rf_!`, Stacks 0F7I). Plan and Stacks
matches: `notes/topics/sga4-plan.md`.

**Proved:**

- I–VI and Vbis (`ExposeI/` … `ExposeVI/`, `Foundations/Topos/`): mostly mathlib and Stacks results
  under SGA's numbers, covering I §§1–7 and the core of §8, II, III, IV, V §§0–5 and §7 (Čech, Leray,
  hypercoverings, Verdier's theorem, Stacks 01H0), basic cohomological descent (Vbis), and parts of
  VI (Stacks 090H, 0738, 0GN3, 09YL, 09YP; Deligne's theorem in site form, 00YQ, 0DW0). Beyond
  wrappers: topoi (`IsGrothendieckTopos`) and the category of their morphisms (IV 3.2), IV 5.1–5.2
  (`isGrothendieckTopos_over`, `exists_localization_morphismOfTopoi`) and IV 9.2.1
  (`exists_localization_isEmbedding_iff`).
- VII 3.3 (cohomology of qcqs schemes commutes with filtered colimits), 4.1 (ii), 4.3, 5.7, 5.8
  (`ExposeVII/Cohomology.lean`).
- VIII 1.1, 1.2 (topological invariance), 2.2–2.4 (cohomology of a field is Galois cohomology; 2.3
  per degree), 4.7, 4.8, 5.2 in SGA's form (stalks and strict localizations), 5.5, 5.6 (finite
  morphisms), 6.3 (closed immersions) (`ExposeVIII/`).
- X 4.3 over a separably closed field, for `X` separated (`ExposeX/CohomologicalDimension.lean`).
- XII 5.1 (i), 5.1 (iii) in derived form and per degree, 5.2 (iii), the `ℓ`-part of 5.3 bis, 5.4
  (iii) for fibres of dimension `≤ 1` (`ExposeXII/ProperBaseChange.lean`; proper base change,
  Stacks 095T, 095U).
- XIV 3.1 and 3.2 (Artin vanishing, also as `cd_ℓ X ≤ dim X`, and over an arbitrary field)
  (`ExposeXIV/AffineLefschetz.lean`; Stacks 0F0V, 0F0X).

- IX, for sheaves of `Λ`-modules: parts of 2.3–2.14 (`ExposeIX/Constructible.lean`); 3.2, 3.3, 3.5
  (Kummer and Artin–Schreier); 5.2, 5.7.
- XI 3.1, 3.2, and 3.3 (`exists_isGoodNeighbourhood`: good neighbourhoods exist).
- XIV 1.1 for modules (`ExposeXIV/Finiteness.lean`).
- XV 2.1 and 4.1 for abelian coefficients (2.1 in the Stacks library's derived form, not shown
  equivalent to SGA's definition).
- XVI 1.2 (smooth base change) for abelian sheaves (Stacks 0EYU), 1.6, 2.2 for modules, 2.3 for
  smooth proper morphisms, 3.7 over `k̄` with `ℤ/ℓ` coefficients.
- XVII 3.2.6 (ii), 5.1.8 in part, 5.1.16, 5.2.6, 5.2.8, 5.2.9 (`Rf_!`); XVIII 3.1.4 (`Rf^!`), 3.1.10,
  and 3.1.7 (i) with an unspecified bound.

- IX 2.4 (i) and 2.7.4 for modules; parts of IX 4.5–4.7 (curves over an algebraically closed field);
  XIII 1.1 and 2.1; XIV 1.2; XVII 5.3.6 (`Λ` commutative) and 5.3.8; XVIII 3.2.6 (Poincaré duality) for
  `X` proper and connected and `n = ℓ` prime; parts of XVIII 3.1.8 and 3.1.12–3.1.14.

- XI 4.4 (ii), (iii) and 4.5: for `Y` smooth over `ℂ` (universe 0) and `F` locally constant with finite stalks on
  `Y(ℂ)`, étale and classical cohomology agree (`comparison_bijective`,
  `ExposeXI/ComparisonLocallyConstant.lean`); (ii) is stated as "classes vanish étale locally". XI 4.3 (i), (iii), and (ii) for finite
  étale schemes. Also I 2.10 and 6.4, V 3.1 in part, Vbis 4.1.3–4.1.5, VI 1.2, VIII 4.6 in part. What is
  open: `notes/topics/sga4-open-items.md`.

- Many smaller items of I–III, V, VII–XII, XVII and XVIII, some in part
  (`notes/log/2026-12-03-sga4-4-cheap-rows.md`). XI 4.3 (ii) is false as printed and proved for separated
  targets; XVII 5.5.37 is false as printed (`not_exists_fixedPart_add_nilpotentPart`); IV 9.4.6, XVI 2.2
  and XVIII 2.2 have misprints or words left out; XVIII 1.5.9 is corrected by the new edition's note.

- XVII 5.4.3 (Künneth; the two sides are isomorphic, SGA's own arrow is not shown to be the isomorphism), XVI
  2.3 and 2.5, VII 5.13, and other items of VI–IX, XVI–XVIII, most for a constant ring in which some `m > 0` is
  zero (`notes/log/2026-12-03-sga4-5-kunneth-top-degree.md`).

- Topos theory, for sheaves on a small site (`notes/log/2026-12-03-sga4-6-giraud-gluing-deligne.md`): II 5.5; Giraud's
  theorem IV 1.2 (i) ⇔ (ii) ⇔ (iv) (`giraudStatement`); IV 9.1.2 c), d), 9.1.3, 9.1.4
  (`subtoposTopologyStatement`); gluing IV 9.5.4 (`gluingStatement`); Deligne's theorem VI 9.0
  (`hasEnoughPoints_of_isLocallyAlgebraicTopos`); and smaller items of I–VI.

- Coherent topoi and the canonical topology (`notes/log/2026-12-03-sga4-7-coherent-topoi-canonical-topology.md`): VI 1.3,
  1.4, 1.10–1.19, 1.23, 1.30–1.32, 2.1–2.8, 2.10–2.14 and 3 in large part, VI 1.15 with "all but finitely many
  terms are empty" (an infinite sum of points is not coherent); IV 1.2 (iii), 1.4, 1.6, 1.7, parts of 6, 8 and 9;
  parts of III; I 6.5.

- Ind-objects (I 8 in large part), IV 9.6, VI 1.24–1.26, 2.14, 5.2, and V 3–6 in part, for abelian sheaves on small
  sites (`notes/log/2026-12-03-sga4-8-ind-objects-acyclic-sheaves.md`).

- Cohomological descent, Vbis 2–3 in part, 4.1.8, 4.1.9, 4.3.5, 4.1.6, 4.3.2 in part (3.2.1 and 3.3.1 b) with
  "universal descent"), and items of IV 11–13 and V
  (`notes/log/2026-12-03-sga4-9-cohomological-descent.md`).

- XII 5.4, 5.5, 5.7, 5.9, 6.6 (i), (ii), and parts of 3.1, 3.2, 5.1, 5.2, 6.5; IX 2.14 (ii) for abelian sheaves; X 4.2,
  4.3 under Gabber's theorem as a hypothesis; XIV 1.1 for sets; XV 1.2; XVI 1.6 for sets
  (`notes/log/2026-12-03-sga4-10-proper-base-change-groups.md`).

- X 4.2, 4.3 for `ℓ` invertible; XII 5.3 first part; XIV 3.3; XVI 3.2; XVII 5.4.2, 5.4.3, 5.5.23, 5.5.24, 6.1, 6.2
  in part; XVIII 1.1.3, 2.5, 3.1.8 and XVII 6.2.11 in part; XIX 1.3 (algebra)
  (`notes/log/2026-12-03-sga4-11-kunneth-traces-duality.md`).

- VII 5.10; XVII 6.2.3 and 6.2.5 with uniqueness of the trace, on Stacks' bounded site; XVII 5.5.24, 5.1.2, 7.0.6 in
  part; XVIII 2.6, 3.1.12.1 in part; XIX 1.3 in degrees 0 and 1
  (`notes/log/2026-12-03-sga4-12-trace-unique-and-limits.md`).

- V 2.2, 4.4, 4.5, 4.10–4.11, 6.3–6.6 in part; VI 5.1, 5.3–5.5 in part; IV 5.3–5.6, 9.3.3, 9.4 in part; III 1.7; Vbis
  4.2.1 and 4.3.3 c) in part; I 6.3 and I 8.7.7 (iii) are false as printed
  (`notes/log/2026-12-03-sga4-13-supports-closed-subtopoi-coherent-cohomology.md`).

- XVIII 3.2.5 and 3.2.6 (Poincaré duality) over an algebraically closed field, for `ℤ/ℓ`, `ℓ` invertible and prime, and a
  smooth irreducible `W` that need not be proper (`nonempty_iso_upperShriek_unitSheaf`, `exists_trace_forall_bijective`,
  `isDualityPerfect_constructible`; the trace is not compared with SGA's)
  (`notes/log/2026-12-03-sga4-14-poincare-duality-over-a-field.md`).

- XVIII 3.2.5, 3.2.6 for `ℤ/n` over a separably closed field, any compactification, several components; XVII 6.2.9 (i);
  XVIII 2.2 in part; IX 3.6 in part (`notes/log/2026-12-03-sga4-15-duality-sepclosed-cech.md`).

- I 8.3, 8.8.3–8.8.5, 8.9.7, 8.12.1–8.12.8 in large part; III 5.2–5.5 in part (small sites); IV 1.8, 9.2–9.4, 10, 14.6 in
  part; V 1.3.1, 4.10, 4.11.1, 6.0–6.10 in part (modules over a sheaf of commutative rings on a small site); XII 6.2 for
  abelian groups, 6.3 (ii) and 6.6 (iii) in part
  (`notes/log/2026-12-03-sga4-16-local-ext-indobjects-open-subtopoi.md`).

- VI 6.2–6.5, 6.7 (with `E'` cofiltered in 2)), 6.9, 7.4.1, 7.4.2, 7.4.4; IV 9.2.6, 9.2.7, 10.4, 10.7 in part; XV 3.2 (with
  "étale in codimension one" as a hypothesis) and a form of 3.3; XVI 2.3 for `q = 0, 1`, and 2.1 if `R^q f_* F` is
  constructible (`notes/log/2026-12-03-sga4-17-total-sites-splitting-hypersurface.md`).

- XV 2.1 for sets and groups, with SGA's set of primes and after every change of base
  (`isUniversallyLocallyOneAspherical_of_smooth`; the core is in SGA 1 XIII); XV 2.5, 2.6 for strictly henselian `A`; XVI 2.2
  for groups and `q = 1` (`notes/log/2026-12-03-sga4-18-smooth-locally-aspherical.md`).

- XVI 1.6 for groups as in SGA (`bijective_H1_of_isSepClosed`); XVI 1.1, 1.2, 1.4 a), 1.5 and XV 1.9, 1.16, 2.2 for groups in
  part (`notes/log/2026-12-03-sga4-19-smooth-base-change-groups.md`).

- XVI 1.2 for groups with the sheaf `R¹f_* F` (`isInverseImage_baseChangeR1_of_smooth`); XVI 1.1, 1.4 a); XV 2.3, 2.4;
  XVI 3.2.1, 3.2.2, 3.3, 3.4 in part (`notes/log/2026-12-03-sga4-20-relative-purity.md`).

- VI 7.4.5–7.4.7; VI 8.1.4, 8.2, 8.3, 8.5.7.2 and the main step of 8.7.2, for fibred sites and in part; VIII 7.2–7.6 and 9.1,
  9.2 in part; IX 3.6 (ii); the repo's strict localization is the strict henselization of the Stacks library
  (`notes/log/2026-12-03-sga4-21-limits-of-sites-descent.md`).

- XVIII 3.2.5 over a separably closed field for every complex of `ℤ/N`-modules (`exists_trace_natTrans_forall_bijective`; the
  arrow is not compared with SGA's trace); XVII 5.4.4; XVIII 3.1.15; VIII 9.1–9.3 for every sheaf of sets
  (`notes/log/2026-12-04-sga4-22-duality-all-complexes.md`).

- VI 8.5.7.2, 8.7.2, 8.7.7 for abelian sheaves and fibred sites whose fibres have fibre products and finite coverings; II
  4.6–5.4.2 in part; XII 3.3, 5.1 (ii) in part; XVIII 2.2 in SGA's form for constant torsion rings, 3.1.8 for étale maps. All
  twenty exposés were compared with the Lean files; the list is `notes/topics/sga4-open-items.md`
  (`notes/log/2026-12-04-sga4-23-cohomology-of-limits-and-last-reading.md`).

- Small rows of I–IV (about 75 numbered items, with the differences from SGA in the docstrings), among them I 2.12–8.12, II
  1.3–6.2, III 1.2–3.3, IV 4.3–9.2. I 5.14, I 6.5 (iii) ⇒ (i), I 8.2.3 "only if" and I 8.11.6 for small `C` are false as printed
  (Lean) (`notes/log/2026-12-04-sga4-24-small-rows-of-exposes-one-to-five.md`).

- Small rows of IV, VI, VII, VIII, XVI 1.6, XVIII 1.6.8, and a corrected XII 5.6, with the differences from SGA in the
  docstrings (`notes/log/2026-12-04-sga4-25-finiteness-points-and-slices.md`).

- IX §1 for any set of primes (with "quasi-separated" in 1.2 (iii), (v)), 2.4, 2.9 and 2.1 in part; VIII 7.1, 3.13 c) corrected;
  V 0.3; XIV 1.3, second example; XV 1.14, one direction
  (`notes/log/2026-12-04-sga4-26-torsion-noetherian-and-points.md`).

- X.1, upper bounds in X.2.1–2.3 and 3.2 over fields, XIX 7.3, small rows of I and IV
  (`notes/log/2026-12-04-sga4-27-cohomological-dimension-of-fields.md`); V 0.1–3.1 and 7.1.2 in part, II 5.1, III 2.5, 3.4, 5.1, 5.2
  for large sites, X 2.2.1 (`notes/log/2026-12-04-sga4-28-larger-universes-and-completions.md`).

- XVI 1.6 for abelian sheaves on any `X` over `k`; X 4.1 and 4.2 for every prime, with SGA's last sentence of 4.2 (`Spec K` in
  condition (ii) is written as a fibre product) (`notes/log/2026-12-04-sga4-29-bound-by-points-and-field-invariance.md`).

- X 4.1 and 4.2 in SGA's words, with SGA's `K`; 4.2 without condition (ii) when `ℓ` is invertible on `X` (Gabber's bound);
  XVIII 2.3 "relatively of finite presentation" over a locally noetherian base
  (`notes/log/2026-12-04-sga4-30-rational-functions-in-x-four.md`).

- X 5.1 as `cd_p X ≤ dim X + 1` (SGA: `cdqc X + 1`), by a route other than SGA's; X 5.2, first part as in SGA, second part over an
  algebraically closed field (SGA: separably closed); IX 5.5 in the top degree only; the last step of X 4.1
  (`notes/log/2026-12-04-sga4-31-characteristic-p-dimension.md`).
- X 5.2, second part, over a separably closed field (`X` separated of finite type, as in SGA's footnote); XII 5.3 and 5.3 bis,
  second assertions, as in SGA; XV 1.14 converse for `f` universally locally `(-1)`-acyclic, over any base
  (`notes/log/2026-12-04-sga4-32-p-torsion-and-open-maps.md`).
- XVIII 2.3 over any base, for `f` locally of finite presentation
  (`notes/log/2026-12-04-sga4-33-cohen-macaulay-locus-any-base.md`).
- XIV 1.1 for sheaves of sets over a quasi-compact quasi-separated base, and over any base with `F` constructible on `f⁻¹(V)` for
  each affine open `V` (SGA: on each affine open of `X`); `f_* E` constructible for `f` proper of finite presentation and `E`
  finite constant (`notes/log/2026-12-04-sga4-34-constructible-direct-image-qcqs.md`).

- IX 2.3, 2.4 for the repo's constructible sheaves; XIV 1.1 for sheaves of sets over any base, as SGA states it
  (`notes/log/2026-12-04-sga4-35-constructible-local.md`).
- XIV 1.1 for torsion modules over a constant noetherian ring, over any base (SGA: a left noetherian `ℤ/n`-algebra); `R^q f_*`
  commutes with restriction to an open set of the base; XVIII 3.1.15.1, 3.1.15.4, 3.1.20.2 with values in any category
  (`notes/log/2026-12-04-sga4-36-arrow-site-modules-any-base.md`).
- XVIII 3.1.20.3 (`RK^! ≅ f^*` on `D⁺`, modules over a constant ring); a point of the affine étale site; XVIII 3.1.17 (i) at a
  point for `Rf^!`, with the colimit over affine neighbourhoods (cofinal)
  (`notes/log/2026-12-04-sga4-37-affine-etale-point-rk-shriek.md`).

- XVI 3.5, uniqueness, in SGA's global form (`n` invertible on `X`; SGA: prime to the residue characteristics of `Y`);
  the root covering `X'` is flat and smooth over `S`, with `U'` dense in each fibre
  (`notes/log/2026-12-04-sga4-38-abhyankar-cover-uniqueness.md`).
- X 2.2 `≥` reduced to a nonvanishing on `Spec k` (`H^c(Spec k, i^*R¹j_*F) ≠ 0`, a hypothesis), for a noetherian henselian
  local domain of dimension `≤ 1` (`notes/log/2026-12-04-sga4-39-x22-nonvanishing-on-closed-point.md`); X (2.2.2),
  `H¹(Spec L, μ_ℓ) ≅ ℤ/ℓ`, for `L = R[1/ϖ]` more generally than SGA; the stalk of `R¹j_*μ_ℓ` at the closed point of a discrete
  valuation ring has `ℓ` elements (`notes/log/2026-12-04-sga4-40-x22-kummer-stalk-count.md`).
- X 2.2 (i) when `cd_ℓ k` is finite: `cd_ℓ K = cd_ℓ k + 1` for a henselian discrete valuation ring and a prime `ℓ`
  invertible in it (`ExposeX/HenselianFractionField.lean`); X (2.2.2) as a sheaf statement, `i^*R¹j_*μ_ℓ ≅ ℤ/ℓ`, generated by
  the Kummer class of a uniformizer; finite separable residue extensions of a henselian discrete valuation ring lift
  (`notes/log/2026-12-07-sga4-42-x22-case-i-finite.md`).
- X 2.3, the equality `cd_ℓ κ(P) = cd_ℓ k + 1` at each prime `P ≠ 𝔪`, when `cd_ℓ k` is finite (SGA: `ℓ ≠ 2` or `k` not
  orderable) (`notes/log/2026-12-07-sga4-42-x23-equality.md`).
- X 2.1, the equality `cd_ℓ k' = cd_ℓ k + tr.deg(k'/k)` for `k'/k` finitely generated, `ℓ ≠ char k`, `cd_ℓ k` finite (Tate);
  `cd_ℓ k(x) = cd_ℓ k + 1` through the henselization of `k[x]` at `0`
  (`notes/log/2026-12-07-sga4-42-x21-equality.md`).
- X 2.5: `cd_ℓ R(A) ≥ dim A` for a noetherian local ring, pointwise on a locally noetherian scheme, and `cd_ℓ κ(P) ≥
  dim A/P` at every prime of a strictly local ring; X 3.2 over a field, `cd_ℓ R(A) = dim A` for the strict localizations
  of a scheme locally of finite type over a field; SGA 2 XIV 3.3 over a separably closed field
  (`notes/log/2026-12-07-sga4-42-x25-x32-strict-localizations.md`).
- Small items (`notes/log/2026-12-07-loop-44-sga3-xxi-small-items.md`): I 7.12 with SGA's bound on the number of
  objects; I 9.1–9.5, 9.6 (i) (accessible functors, objects and categories), 9.6 (ii), 9.7 and 9.8 for sets, 9.7 for colimits, 9.6 (ii) and 9.8 for categories with a conservative
  family of accessible objects; 9.9 for a fixed cardinal; 9.10 in part; 9.11.1, 9.11.2 and both assertions of 9.11 (every object preaccessible; under b), c) every object accessible); 9.12 (cardinal filtrations) with 9.12.1 and the example of sets 9.12.2, 9.14, 9.15, 9.16 (with 9.16.2 for `π > π₀`; both are false for `π = π₀`, with a counterexample in Lean), 9.17, 9.13.1; 9.11.3 for sheaf topoi (through mathlib's presentable
  objects); II 3.3 (`LF` from a cofinal set of covering sieves, or from the covering families of a pretopology); III 2.4 for sheaves of groups; IV 5.11 as an equivalence of categories (`LocalizationSquareEquivalence`); IV 4.6.3 (morphisms `Ĉ → E` are functors `C → Points(E)`; 4.6.2.1 is an equivalence iff `C` is empty or every point of `Ĉ'` comes from `C'`); IV 7.2.5 over a point (every fibre functor on `B_G` is the forgetful one, with endomorphisms `G`); IV 5.8.1, 5.8.2 and 8.4.3 for the punctual topos (`(B_G)/(G/H) ≃ B_H`; `B_G` has two opens; `ClassifyingSlice`); IV 4.5 for ordinary groups (the essential morphism `B_G → B_H`: induction ⊣ restriction ⊣ coinduction, `ClassifyingMorphisms`); IV 9.6 in SGA's words (`σ : F → Pro(U)` is a sheaf with values in `Pro(U)°`, `exists_gluing_iff_isSheaf_op`); VI 1.6.1 (a sheaf on a space is quasi-compact iff its étalé space is, `EtaleSpaces`); IV 5.7 (`Top(X)/F ≃ Top(X')` for the étalé space `X'` of a sheaf `F`, `EtaleSlices`; the étalé space of a presheaf is a local homeomorphism, `Foundations/Topology/EtaleSpace`); VI 8.3.11 (a vertical arrow that becomes invertible in the limit of a fibred category is invertible after some inverse image, `LimitIsomorphisms`); VI 1.33 (quasi-compact, quasi-separated and coherent objects of `B_G`; the criterion for quasi-compact morphisms corrected: finite fibres, not finite fibres on orbits; a `G`-set is a filtered colimit of coherent objects iff its stabilizers are locally finite; `B_G` is locally noetherian, noetherian iff `G` is finite, and satisfies VI 1.25 iff `G` is locally finite, `ClassifyingTopos`); IV 9.2.1 and 9.2.4 for any topos (open embeddings); IV 9.7.2 a), b), 9.7.4 for small sites (a point lies in an open subtopos or in its closed complement, exclusively, with no morphisms from the closed to the open part; a closed subtopos is determined by its points); the counterexample to IV 4.7.5 (the associated sheaf functor does not commute with products); V 0.1 with "pseudo-filtered"; III 5.1 (`j_{X!}` keeps fibre products); II 6.7 for a sheaf of rings; IV 3.3 (topoi form a strict 2-category: composition associative and unital,
  the composition functor, `hcomp` associative); IV 4.4.1, 4.4.2 (morphisms to and from the empty topos; a morphism to it is an equivalence), 4.6.1
  (`Ĉ → Ĉ'` with direct image `Ran`, and `f_!`), 4.6.2 (the fully faithful functor `Hom(C, C') ⥤ Homtop(Ĉ, Ĉ')`, not essentially surjective for `C` punctual and `C' = ℕᵒᵖ`), 4.7.4 sufficiency (`ũ_!` for continuous and cocontinuous `u`), 4.8 (`C~ → Ĉ`, and
  its square with a cocontinuous functor), 4.9.2; IV 7.3, filtered colimits of fibre functors; IV 12.4, first half; IV 13.7 when the morphism of rings is an isomorphism; V 1.6.1; V 5.1 (2)
  down to abelian sheaves; V 6.11 with subobjects; V 7.4.0.3 (the `E₂` term); V 8.1.9; Vbis 2.1.1, 3.0.2.3, 2.5.6 for hypercoverings, 4.1.2 for modules on ringed spaces; VI 5.7, 5.8 in degree 0;
  VII 5.6 for affine étale sites; IX 4.7 for `q = 0` on Stacks' bounded site; XII 4.4 for `q = 0`; XVII 5.1.16, the long
  exact sequence of cohomology sheaves; XVIII 1.6.1 with `Y` empty.

**Not yet done:** inverse image at `Ab.{u}`; `cd_ℓ` for `ℓ`-primary torsion sheaves;
constructibility and VIII 6.4 on mathlib's site; the transitivity of `Rf_!`; SGA's base change map
`φ^q` identified with the derived one; coherent topoi (VI 1–3, in part), fibred
topoi and general cohomological descent; the rest of IX, XI and XIV–XVIII (among others Poincaré
duality XVIII 3.2.5, constructibility XVII 5.3.6, the non-abelian cases); Exposés XIII and XIX.

## Axiom verification

Four scripts in `lean/`, run from that directory, collect the axioms each audited declaration depends on,
transitively, and fail on any axiom other than `propext`, `Classical.choice` and `Quot.sound` (so on
`sorryAx`, added mathematical axioms and native evaluation) or if they find no declarations. They check
axioms, not coverage of SGA.

- `lake env lean CheckSGA1Axioms.lean`: every declaration defined in a module under `SGA.SGA1` or
  `SGA.Foundations`, selected by module because the foundation files use mathlib namespaces.
- `lake env lean CheckSGA2Axioms.lean`: every declaration named in the `SGA.SGA2` namespace, including
  private ones, selected by name.
- `lake env lean CheckSGA3Axioms.lean`: every declaration defined in a module under `SGA.SGA3` or
  named in the `SGA.SGA3` namespace.
- `lake env lean CheckSGA4Axioms.lean`: every declaration defined in a module under `SGA.SGA4` or
  named in the `SGA.SGA4` namespace.
