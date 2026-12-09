---
author: loop-44
date: 2026-12-07
area: SGA3 XXI, SGA3 III VI_A VI_B IX, SGA4, SGA2 IV
kind: experience
---

# SGA 3 XXI (3.1.5–7.5.2, 4.1–4.4) and small items of SGA 3 III, VI_A, VI_B, IX, of SGA 4 and of SGA 2 IV

New files: twenty-six in the `ExposeXXI` barrel; SGA 3 `ExposeIII/AutomorphismLifting`, `ExposeVIB/IdentityComponentLie`,
`ExposeIX/CharacterCriterion`, `ExposeVIII/IsomOfDiagonalizable`, `ExposeVIA/ReducedSmooth`; in SGA 4, `ExposeI/CogeneratingBound`, `ExposeIV/{TwoCategoryOfTopoi,PresheafMorphisms}`,
`ExposeV/CofilteredDirected`, `ExposeVbis/{SimplicialHomotopy,ConstantFunctor}`, `ExposeVI/FinitePresentationHom`,
`ExposeVII/EtaleSiteColimit`, `ExposeXII/BaseChangeComposition`, `ExposeXVII/OpenClosedLongExact`,
`ExposeXVIII/KummerEffacement`, `ExposeIV/SiteMorphismCriterion`, `ExposeV/SubobjectsRepresentable`, `ExposeI/AccessibleFunctors`, `ExposeI/AccessibleLimits`, `ExposeI/AccessibleTopoi`, `ExposeIV/FibreFunctorColimits`; aliases added to
several SGA 4 files. Later (2026-12-08): `ExposeI/{StrictSubobjectsPreaccessible,CardinalFiltrations,
FiltrationAccessibility,FilteredSubcategories}`, SGA 2 `ExposeIV/RestrictScalarsDualizingFunctor`, and
additions to SGA 2 `ExposeI/ModuleSupportAdjunction` (I.1.7: the bijection with `𝒪_X` natural and
additive), `ExposeVIA/ReducedSmooth`, `ExposeVIB/{FibreDimension,IdentityComponent,Fibres}`,
`ExposeIV/PresheafMorphisms`, `ExposeVbis/ProperBaseChange`, `ExposeVIB/{GroupsOverField,GeneratedSubgroups}`,
`ExposeVIII/ArtinianEssentiallyFree`, `ExposeXXI/WeylChamberWalls`, `ExposeIX/SchematicDensity`,
`ExposeVIB/GeneratedSubgroupsNormalizers`, `ExposeI/{FiltrationCounterexample,AccessibleFromFamilies}`;
new `ExposeXI/{HenselianSections,PointwiseCriteria}`, `ExposeXXI/PinnedRootData`, `ExposeXIV/{FittingCharpoly,FittingLocal}`, `ExposeVIIA/FrobeniusDiagonalizable`, `ExposeXVII/{LocallyFiniteComodules,UnipotentInvariants}`, `ExposeVIA/{ArtinianFiniteType,RealTorsorCounterexample}`, `ExposeVIB/{UnramifiedSections,NonClosedImage,CharacteristicSubgroups}`; additions to SGA 4 `ExposeI/CogeneratingBound`; new SGA 4 `ExposeIV/PunctualPoints`, `ExposeII/CofinalCovers`, `ExposeIII/{SlicePullbacks,GroupObjects}`, `ExposeV/PseudoFilteredColimits`, `ExposeIV/{PresheafToposPoints,PresheafToposPointsCriterion,ClassifyingToposPoints,CocontinuousCounterexample}`, SGA 3 `ExposeVIA/{OrbitMapFlat,ArtinianImmersions}`, `ExposeXIII/{NilSubalgebrasBaseChange,CartanAutomorphisms,CartanSubalgebrasOfSubalgebras}`, `ExposeX/{FlatLiftingAnyBase,IsotrivialTori,HenselianIsolatedPoints,HenselianEtaleCoverings,FiniteEtaleHomScheme}`, `ExposeVIB/{EffectiveRelationImmersion,NeutralSubgroupNormal,ArtinianMorphisms}`, `ExposeIV/{SubgroupRelations,SeparatedSums}`, `ExposeXII/UnipotentRank`, `ExposeV/RingedSpaceCokernels`, `ExposeVIA/{ArtinianReducedSmooth,ArtinianHomogeneousSpaces,ArtinianOrbitMapFlat}`, `ExposeVIB/CenterQuotient`, `ExposeVIII/ActionTransporters`, `Foundations/CommAlg/ComoduleGradedAlgebra`, SGA 1 `ExposeVI/EquivalenceBaseChangeCounterexample`, SGA 4 `ExposeIV/{OpenEmbeddings,OpenSubtoposPoints}`, SGA 2 `ExposeIII/LinearUnionDisconnected`, `ExposeVIA/{ArtinianGroups,ArtinianNeutralComponent}`, `ExposeIX/{TrivialActions,TrivialActionsThickening,DiagonalizableActions}`, `Foundations/CommAlg/DiagonalizableCoaction`. Checked: `lake build SGA` succeeds (38617 jobs); `CheckSGA4Axioms.lean` passed ten times (6707, 6771, 6789, 6821, 6965, 6979, 7047, 7105, 7108, then 7114 declarations, the last covering all SGA 4 files of loop-44); `CheckSGA2Axioms.lean` passed (17589 declarations, covering `ExposeIII/LinearUnionDisconnected`); `CheckSGA3Axioms.lean` passed sixteen times
(8322, 8448, 8516, 8693, 8783, 8785, 8789, 8801, 8864, 8917, 8923, 8966, 9002, 9058, 9083, then
9145, 9209, 9257, 9270, 9301, 9423, 9481, 9585, 9622, 9646, 9666, then 9702 declarations (2026-12-08); `CheckSGA1Axioms.lean` passed (75328 declarations, covering
`ExposeVI/EquivalenceBaseChangeCounterexample`); all these were checked with `#print axioms`), and `#print axioms` on the main theorem of every new file and every
later addition shows only the three standard axioms. Nothing committed.

`SimpleRootConditions.lean`:
- 3.1.5 for any root datum: `isSimpleSystem_tfae` with SGA's three conditions `IsSimpleSystemRat` (i),
  `IsSimpleSystemNat` (ii), `IsSimpleSystemUnique` (iii). In (i), `ℚ₊` is cleared of denominators:
  "some `n α`, `n > 0`, is in `ℕΔ` or `-ℕΔ`". The proofs follow SGA: (iii) ⇒ independence by the
  positive definite form (2.3.7 is `rootForm_nonpos`), (i) ⇒ (ii) by induction on the sum of the
  coefficients with 3.1.1 and 2.1.5 (`IsIndivisible.cases`).
- The link to mathlib: `exists_base_iff` (reduced data: `s` is the support of a `RootPairing.Base` iff (ii)).
  The coroot half is mathlib's `RootPairing.Base.mk'` / `coroot_mem_or_neg_mem_closure_of_root` on
  `rationalRootSystem P`, transported back as in `nonempty_base`. Linear independence goes to `ℚ ⊗ M` by
  `LinearIndependent.of_isLocalizedModule ℚ (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1)`.
- 3.1.6 (`IsSimpleSystemNat.map`, `.weylGroup`), 3.1.7 (`isSimpleSystemRat_indivisibleDatum_iff`),
  3.1.9 (`isSimpleSystemRatCard_iff`, `isSimpleSystemNatCard_iff`), 3.1.10 for any datum
  (`IsSimpleSystemNat.indCoroot`: `ind(Δ^*)`, via 3.1.7 and a `Base` of the reduced datum `ind(𝓡)`).

`WeightLattice.lean`: `toWeights : M → Λ(𝓡) = Dual(Γ₀(R^*))`; 6.6.6 `toSc : Hom P (sc P)` (all fields `rfl`);
6.6.8 semisimple iff `toWeights` injective; 6.6.7 simply connected iff bijective. "`M = Λ`" is read as
"bijective" because `Λ` is not a subset of `M ⊗ ℚ` in Lean; 6.6.9 needs that inclusion (with only
`toWeights` surjective it is false: `M = ℤ²`, `α = (2,1)`, `α^* = (1,0)`).

`SemisimpleData.lean`: 6.5.4 `ss(𝓡)` (induced on the saturation of `Γ₀(R)`), `dér(𝓡) = ss(𝓡^*)^*`,
the maps `adToSs`, `ssHom`, `toDer`, `ssToDer`, `derToSc`; 6.5.5 (i) (all four semisimple, so the maps are
isogenies by `isIsogeny_of_semisimple`), (iii), (iv). Also `IsSemisimple.flip` (1.2.5).
`SemisimpleSubdata.lean`: 6.5.11, via `mem_span_of_smul_mem` (`ℤΔ'` is saturated in `Γ₀(R)`) and
`corootSpan_subDatum_rootsOf` (`Γ₀(R^*_{Δ'}) = ℤΔ'^*`, from `ℓ(β)β^* = 2p(β)`).
6.5.6 (`nGroupEquivIsogenyK`: `M → Dual(V(R^*) ∩ M^*)` is onto because `V(R^*) ∩ M^*` is the kernel of
`M^* → Dual(corad)`, a map to a free group, so it has a retraction: `exists_retraction_of_eq_ker`), 6.5.8 for
`h₁ : ss(𝓡) × corad(𝓡) → 𝓡` and 6.5.9 (i)–(iii) (`SemisimpleProducts.lean`). `trivialDatum` already
existed in `IrreducibleProducts`; my copy clashed at the barrel, so grep before defining.
6.5.10 (`TrivialFactor.lean`): `prodHom` (product of morphisms), `IsIsogeny.prodHom`, `IsIsogeny.comp`,
and the isogenies `ad(𝓡) × corad(𝓡) → 𝓡`, `𝓡 → sc(𝓡) × rad(𝓡)` (the second is `homFlip` of the first for `𝓡^*`;
`prodDatum_flip` is `rfl`).
6.5.9 complete: (v) ⇒ (i) directly (`subsingleton_nGroup_of_prodDatum`); (i) ⇔ (iv) without 6.2.3, by going
through (v) for `𝓡` and `𝓡^*` (`subsingleton_nGroup_iff_bijective_toDerRad`).
6.3.4–6.3.6 as root data (`RadicalData.lean`): `coradToRad : corad(𝓡) → rad(𝓡)` is an isogeny, `N(𝓡) = K(u)`,
semisimple ⇔ `corad = 0` ⇔ `rad = 0`; built from `toCoradicalDual P.flip` (onto, kernel `V(R) ∩ M`).
3.4.4 for every invariant subgroup (`InfiniteDihedral.lean`, in mathlib's `DihedralGroup 0`). Trap: `ZMod 0` is
`ℤ` by `rfl`, but `r q` and `r ↑q` are not syntactically equal, so `rw` fails; `convert … using 1` and working with
`(r 1) ^ k` avoid it.
6.2.3 (`IsogenyDuality.lean`): with `d = Card K(f)` and `τ : M → M'`, `f τ = d`, the pairing is `(τx, n')/d mod ℤ`.
Injective: integral values give a form on `M` whose transpose is `n'`. Surjective: lift the character to `M → ℚ`
on a basis (`Basis.constr`); its composite with `f` is integral. No counting needed.
Then 6.3.5 (`N(𝓡^*) ≅ Hom(N(𝓡), ℚ/ℤ)`) and 6.5.8 for `h₂` (`NDuality.lean`) are compositions of equivalences:
`homFlip (coradToRad P)` is `coradToRad P.flip` by unfolding, so no lemma about `flip ∘ flip` was needed.
Same for 6.6.10–6.6.11 (`CenterDuality.lean`): `Z(𝓡) = K(adToSc P)`, and `zGroupFlipEquivDual` is 6.2.3 for `adToSc P`.
6.4.2–6.4.3 for `n` factors (`PiProducts.lean`): coroot lattice, `rgred`, adjoint / simply connected / semisimple;
the Weyl group `W(∏ 𝓡_k) ≃ ∏ W(𝓡_k)` (`PiWeylGroup.lean`); the dual `(∏ 𝓡_k)^* ≅ ∏ 𝓡_k^*` (not `rfl`, unlike two
factors; built with `exists_hom` from the identity maps).
6.7.8 (`AutomorphismFiniteness.lean`): `finite_aut_iff`. Infinite: transvections `x ↦ x + k(x,u)c` with
`u ∈ corad(𝓡^*)`, `c ∈ corad(𝓡) ∩ u^⊥` (exists by rank: `μ : corad → ℤ` cannot be injective on a group of rank ≥ 2),
built with `exists_hom`. Finite: an automorphism is determined by its permutation of the roots and its value `±c₀`
on a generator of the coradical (`eq_of_indexHom_eq_of_eqOn_coradical`). `E_Δ` is handled through the
subgroup of root-fixing automorphisms, which lies in every `E_Δ`.

Useful: mathlib's `linearIndependent_of_top_le_span_of_card_le_finrank` (Orzech property) works over `ℤ`;
it made 3.1.9 short. `List.TFAE.out` counts from 1.

SGA 4 I 7.12 with the count (`ExposeI/CogeneratingBound.lean`): at most `∑_T ∏_{T'} 2^{card Hom(T', T ⨿ T)²}` cogenerators;
mathlib has no `∑ ≤ ∏` for cardinals `≥ 2`. Later (2026-12-08) SGA's product bound itself
(`exists_small_isCoseparating_card_prod`), with `sum_le_prod_of_two_le` proved by an explicit injection
`Σ i, α i → Π i, α i`: with `a i ≠ b i`, send `(i, x)` to `a` changed at `i` (if `x ≠ a i`), to `a` (if
`x = a i`, `i = i₀`), or to `a` changed at `i₀` and `i` to `b` (otherwise); images differ from `a` in
1, 0 or 2 places. The naive rule without `i₀` is not injective for two indices. SGA 4 IV 13.7 when `u⁻¹A' → A` is an
isomorphism: recorded from Stacks 04JC (two aliases in `ExposeIV/ModulesInTopoi.lean`).

SGA 4 XVII 5.1.16, the long exact sequence (`ExposeXVII/OpenClosedLongExact.lean`): mathlib's
`homologySequenceComposableArrows₅_exact` on the existing triangle (the file needs `HasDerivedCategory.standard` as a local
instance, like `CompactSupport`).

SGA 3 XXI 4.1, 4.2, and 4.3 with its strict part (`ExposeXXI/RankTwoSequences.lean`, `RankTwoDihedral.lean`).
`(s_β s_α)^n = 1` on all of `M'`: on `x + aα^* + bβ^*` the coreflections are affine in `(a, b)` with
coefficients `(α, x)`, `(β, x)`; `n` symbolic steps return `(0, 0)` (`simp` the iterate, `ring`). Then a group
lemma (two involutions with `(ba)^n = 1` generate `{w_0, …, w_{2n-1}}`, by `Subgroup.closure_induction_left`).
XXI 3.6.3, 3.6.5 walls, 3.6.6, 3.6.7 (`ChamberWalls.lean`): a wall `φ⁻¹(0)` not among the `fᵢ⁻¹(0)` gives a
`w ∈ φ⁻¹(0)` outside every `fᵢ⁻¹(0)` (mathlib `iUnion_ssubset_of_forall_ne_top_of_card_lt` on the submodule `φ⁻¹(0)`);
the line `y + t w` meets each `fᵢ⁻¹(0)` once, but lies in `C̄ − C` for infinitely many `t`.
4.4 with its strict part (`RankTwoHeights.lean`): 4.3 for `P.flip`, swapping `i, j` in the `B₂`, `G₂` cases where
the longer root comes first; two distinct simple roots fall in six cases (`pairingIn_le_zero_of_ne`,
`pairing_mul_pairing_mem'`, `interval_cases`). `omit … in` goes before the docstring, not after. For 4.2, unfold the recursive `seqU`, `seqW` one
step at a time (`rw [seqW.eq_2]; simp only [hk, ↓reduceIte]`); plain `simp only [seqW]` unfolds them to the bottom.: the reflections act on `aα + bβ` by integer formulas, so `u_k`
has coordinates computed by `decide`; SGA's four lists (corrected to `ℓ(α) ≤ ℓ(β)` by the editors) check out.
Periodicity from `(s_α s_β)^n = 1` on coordinates (`simp` the iterate, then `ring`).
Mistake to avoid: I wrote a new file over an existing tracked one (`ExposeVIII/LocalRepresentability.lean`, 1.7.3),
which broke `EssentiallyFree`; restored it from `HEAD`. Check that a file name is free (`ls`) before `cat >`.
SGA 3 VIII 1.7.2 (i): alias of mathlib's Stacks 01JJ in `ExposeVIII/Descent.lean`.
SGA 3 VI_A 1.3.1 (2) (i) ⇒ (ii) over any field (`ExposeVIA/ReducedSmooth.lean`): perfect-field case after base
change, then Stacks 02VL with a one-member fpqc cover (`ZeroHypercover.singleton`, typed as `ZeroHypercover.{0}`).
SGA 3 VIII 1.6 `Isom` (`ExposeVIII/IsomOfDiagonalizable.lean`): `isoEquiv` of the fully faithful functor `M ↦ D_S(M)`.
SGA 3 III 0.17 on rings (`ExposeIII/AutomorphismLifting.lean`): lift `σ`, `σ⁻¹` by formal smoothness; both
composites are the identity mod `J`, hence bijective by `bijective_of_red_comp_eq` (unipotence, no flatness).
SGA 3 IX 8.0 for Hopf algebras (`ExposeIX/CharacterCriterion.lean`): mathlib's `liftGroupLikeBialgHom`
`k[X] → A` is `linearCombination val ∘ basis.repr` (`Basis.ext`), so it is injective by independence and
surjective iff the characters span; `BialgEquiv.ofBijective`.
SGA 4 Vbis 2.1.1 (`ExposeVbis/ConstantFunctor.lean`): `ε^*` fully faithful iff `D` connected, given an object
with two distinct endomorphisms. If all modules are zero, SGA's "iff" fails (`ε^*` is then fully faithful for every
`D`). In the naturality proof of a hand-built `τ : const X ⟶ const X`, `rw [Category.id_comp]` fails on the
`𝟙` of `(const D).obj X`; `exact (Category.id_comp _).trans (Category.comp_id _).symm` works.
SGA 4 XII 4.4 (i), (ii) for `q = 0` (`ExposeXII/BaseChangeComposition.lean`): base change maps are mates;
(i) is `mateEquiv_vcomp`, (ii) Stacks 0F6X. `≫ₕ`, `≫ᵥ` need `open TwoSquare`.
SGA 4 V 7.4.0.3 / Vbis 2.5.6, the `E₂` term (`ExposeV.hypercoveringPageTwoIso`, Stacks 01GY second page).
SGA 4 VI 5.7, 5.8 in degree 0 (`ExposeVI/FinitePresentationHom.lean`, Stacks 0GMZ, 0GN0).
SGA 4 VII 5.6 for affine étale sites (`ExposeVII/EtaleSiteColimit.lean`, Stacks 0EYL aliases).
SGA 4 IV 12.4, first half: Stacks 03EM recorded (`ExposeIV.internalHom_isSheaf`).
SGA 3 VI_B 3.2 (i) for group schemes (`ExposeVIB/IdentityComponentLie.lean`). The zero section
`T → I(T, M)` is surjective: map `Spec κ(t)` to `I(T, M)`; the `M`-coordinates square to zero in the
reduced ring `Γ(Spec κ(t))`, so `SquareZero.hom_ext` makes the point factor through the zero section.
An element of a `yonedaGrpObj` group does not `rw` as a morphism, even with a type ascription; state
the lemma for a morphism `v : I(T, M) ⟶ G` and apply it.
SGA 4 I 9.1–9.5 (`ExposeI/AccessibleFunctors.lean`): SGA's definitions with ordered sets "large compared to `π`",
not mathlib's κ-filtered categories; names `IsAccessibleFor` etc. to avoid mathlib's `Functor.IsAccessible`. 9.5 via
`colimit.post_post` and `Adjunction.compCoyonedaIso`, then `preservesColimit_of_isIso_post` (argument order `G F`).
SGA 4 IV 7.3, first statement (`ExposeIV/FibreFunctorColimits.lean`): `colimit φ ≅ φ.flip ⋙ colim`, evaluation-wise
preservation, and mathlib's `filtered_colim_preservesFiniteLimits_of_types`.
SGA 4 I 9.6 (ii), 9.7, 9.8 (`ExposeI/AccessibleLimits.lean`); 9.8 for a general `F` with a conservative family of
accessible objects: `limit.post_post` with `h = Hom(Gₛ, -)`, `preservesColimitNatIso (J := I) h` (give `J` explicitly),
and the `Set` case. For 9.6 (ii): `colim` preserving `J`-limits gives
`lim` preserving `I`-colimits, by identifying `colimit.post G lim` with mathlib's `colimitLimitIso G.flip` (`change`
to `colimit G.flip.flip` before rewriting with `ι_colimitLimitIso_limit_π`).
SGA 4 I 9.8 for sets: mathlib's proof that filtered colimits commute with
finite limits in `Type`, with the index a partial order (homs are subsingletons, so mathlib's `s` and `W` are
`Subsingleton.elim`) and `IsFiltered.sup` replaced by "a family of at most `π` elements and finitely many more has
an upper bound" (`IsLargeComparedTo.exists_ge`). Mind `generalize_proofs`: the count of proofs changes
(here the compatibility proof is the third).
SGA 4 V 6.11 with subobjects (`ExposeV/SubobjectsRepresentable.lean`: mathlib's `Classifier.representableBy`).
SGA 4 V 8.1.9 (`ExposeV/CofilteredDirected.lean`): I 8.1.6 on `Lᵒᵖ`, then `orderDualEquivalence` and
`leftOp` (mathlib has the `Final → leftOp.Initial` instance).
- SGA 3 XVII 3.11 a) (`ExposeXVII/KummerHomomorphisms`): `Hom(μ_n, G) ≅ {x ∈ G(k) | xⁿ = 1}`, from SGA 1 XI (`nonempty_constantKummerIso_iff`, `bijective_constantHomSections`) and a new `mulZModHomEquiv` (the existing `zmodHomMulEquiv` needs a commutative target). Also 3.12 (`D_S(M)` ≠ 1 of finite type contains `μ_r`): a coatom of `Submodule ℤ (Additive M)` (mathlib: finite modules are coatomic) gives a simple quotient, cyclic of prime order (`IsSimpleAddGroup.prime_card`, `zmodAddCyclicAddEquiv`), and `isClosedImmersion_diagonalizableMap`.
- SGA 3 XVII 2.2 (iv) for unipotent series over any base (`ExposeXVII/UnipotentExtensions`): induction on the series of `Q`; the step pulls the character back along `q` and takes `G ×_Q K` in `Grp` (mathlib's `GrpLimits`); `N` is the kernel of `G ×_Q K ⟶ K` by `IsKernel.of_points`. Went through on the first try.
- SGA 3 IX 5.3 bis without "closed" (`ExposeXI/SubgroupRigidityLocus`): the locus where `H₁_s = H₂_s` is open, and `H₁ = H₂` over it. The gluing of the local equalities of 5.1 bis (`includedOver_of_forall`) uses `exists_fac_of_sieve` with SGA 1's `generate_ofArrows_mem_fpqc` (a Zariski family is an fpqc covering).
- SGA 3 VII_A 4.1.4 c) for `Spec A` over `Spec R` (`ExposeVIIA/FrobeniusAffine`): the twist is `Spec` of the pushout of `φ : R ⟶ A` and `π = frobenius R p` in `CommRingCat` (mathlib's `isPullback_SpecMap_pushout`; the pushout avoids a second `R`-algebra structure on `R`), and `Fr` is `Spec` of `pushout.desc (frobenius A p) φ`. `absoluteFrobenius (Spec R) = Spec.map π` by `ext_of_isAffine` and `ΓSpecIso_naturality`.
- SGA 3 XXI 6.5.4 (`ExposeXXI/MorphismFactorization`): a morphism of root data factors as quotient, isomorphism, inclusion. `A = f(M₂)`, `B` = image of the injective transpose `A^* ⟶ N₂`; the isomorphism is `A^* ≅ B` on coweights and `B^* ≅ A^{**} ≅ A` (`Module.evalEquiv`) on weights. Went through on the first try, using the pattern of `exists_factor`.
- SGA 3 VI_A 2.5.4 (ii) over an artinian local ring, as SGA states it (`..._of_isArtinianRing` in `HomogeneousSpaceDimension`); VI_B 1.2 (dimensions) is VI_A 2.5.2 (b), recorded in the open-items row.
- SGA 3 VI_A 2.5.4 (ii) over a field (`ExposeVIA/HomogeneousSpaceDimension`): `dim C + dim F = dim G` for every connected component `C` of a homogeneous space, `F` the stabilizer of a rational point over `k̄`. Same proof as 2.5.2 (b) with `orbitMap G x` for `u` and `F` for the kernel, but `X` need not be quasi-separated, so the generic formula is applied to an affine open `W'` of `G⁰` inside the preimage of an affine open `U ∋ x`; the image term is then a local dimension of the orbit, computed on its reduced subscheme (`vanishingIdeal`, Stacks 0A21). Components over `k̄` are translates of `G⁰x`; over `k`, the preimage of a component is clopen. `set e := specAlgClosure k` shadowed `x` and `hF` (they became `x✝`), which showed up as a whnf timeout; writing the term out fixed it.
- SGA 3 VI_A 2.5.2 (b) over a field (`ExposeVIA/DimensionFormula`): `dim G = dim u(G) + dim N` for a quasi-compact homomorphism with kernel `N`. Over `k̄`: Stacks' generic dimension formula (`exists_isOpen_nonempty_topologicalKrullDimAt_eq_add_fiber_of_irreducibleSpace`, its module had to be built: one job) for `G⁰ ⟶ image`, at a rational point `w` of the open set it gives (`exists_pt_mem`); the fibre of `G⁰ ⟶ image` through `w` is open in the fibre of `u` through `w`, which the left translation by `w` carries onto `u⁻¹(e) = N` (`range_kernel_left`), and local dimensions of groups are all equal. `dim u(G) = dim u(G⁰)`: an irreducible component of `u(G)` is the closure of its generic point `u(x)`, and `x` is in a translate `g G⁰` (`exists_connectedComponent_eq`). Then descent from `k̄`: dimensions over a field do not change under field extension (Stacks 05F8 + the fibre over a point of `Spec k` is everything), applied to `G`, `N` and the scheme-theoretic image of `u` (pasted pullback squares). Everything was topological, no reducedness was needed. About 330 lines; `ι` as a local name broke parsing again. Over an artinian local ring (SGA's form): each space is homeomorphic to its closed fibre (`isHomeomorph_fiberι_of_isArtinianRing`), 40 lines. The last claim of (a) (components of `u(G)` all of dimension `dim u(G)`) in the same file: over `k̄` a component is the closure of its generic point, which lies in a translate of `u(G⁰)`, and that translate is connected; over `k`, a component contains the image of a component over `k̄`, and preimages of closed sets keep their dimension (`topologicalKrullDim_preimage_pullback_fst`, with the reduced subscheme `vanishingIdeal`).
- SGA 3 VI_B 7.1 (iii') over `k` (`ExposeVIB/GeneratedSubgroupsImmersion`): from VI_A 0.5.2 and (i).
- SGA 3 VII_A 4.1.4 b) for `𝔾_a` (`ExposeVIIA/FrobeniusAdditive`): the Frobenius kernel is `a ^ p = 0`, through Stacks' `additiveGroupBaseChangePointMulEquiv`; the proof of the diagonalizable case carried over unchanged.
- SGA 3 VIII 1.4 for locally diagonalizable groups (`ExposeVIII/LocallyDiagonalizableReflexive`, with `Foundations/GroupScheme/GroupFunctorDualLocal`). The general part: `β` is invariant under isomorphisms of `G` and of the base object, and `D(G)` commutes with restriction along `Over.map f` (`dualSubgroupOverMapEquiv`: an object over `f_! T₀` is `f_!` of an object over `T₀` up to a canonical iso, `OverMapLift`; the proofs go through with `Quiver.Hom.unop_inj (Over.OverMorphism.ext (by simp))` for every square). The scheme part glues with `Scheme.Cover.glueMorphisms` and `Scheme.hom_ext_of_forall`, and uses that units of `𝒪` are determined on an open cover (`TopCat.Sheaf.eq_of_locally_eq'`). About 450 lines; it went in on the first try once the lift was set up so that `f_!(lift) ≅ T` has identity on `left`.
- SGA 3 VIII 4.6, last sentence, was already proved (`invertible_of_generators`, `FreeActions`); the `Torsors` docstring said otherwise and now points there.
- SGA 3 IX 1.3–1.4 (`ExposeXIX/TorusTypeDimension`): a torus has type `ℤʳ` at `s` with `r` Stacks' `fiberDimension` at `s` (05F8 base change, then `topologicalKrullDim_torusChar`).
- SGA 3 XI 5.11 for the centralizer (`ExposeXI/CentralizerQuasiAffine`): `D(M)` over `Spec R`, `G = Spec C` smooth of finite type; `U` is the image of `G`, so quasi-compact, and 3.11 applies.
- SGA 3 VI_B 3.2 (ii) c) for group schemes (`ExposeVIB/IdentityComponentIdempotent`): `(G⁰)⁰ = G⁰`, from (ii) b); and (ii) b) for quasi-compact monomorphisms over any base: `image_neutralLocus_eq_of_subset` (`IdentityComponent`) now goes through `image_neutralLocus_eq_of_subset_of_fibres`, which only asks that each fibre map be an immersion, and VI_A 2.5.2 (c) gives that on the fibres.
- SGA 3 VI_A 2.6.5 (ii), "characteristic" without finiteness (`ExposeVIA/CharacteristicNeutral`): over an artinian local ring `neutralLocus` is the component of the unit, so VI_B 6.8 gives it.
- SGA 3 VI_A 2.5.2 (a), second half, for `G` geometrically reduced (`ExposeVIA/ImageComponents`): the components of `u(G)` are irreducible: `u(G)` is the set of the subgroup generated by `u` (VI_B 7.1, a family indexed by `Unit`), and its components are those of a group scheme. The general case: `(G_K)_red` over `K = k̄` (`exists_reduced_subgroup`, `geometricallyReduced_of_isReduced`) and the component descent of `NeutralOrbits`. Done the same day (`isIrreducible_connectedComponentIn_range_of_field`), with Stacks' `exists_reduction_closedSubgroupScheme` (reduced, surjective inclusion) and a clopen argument in `u(G)` (`isPreconnected_iff_subset_of_disjoint`).
- SGA 3 VIII 1.0.1 on morphisms and 1.4, second sentence (`Foundations/GroupScheme/GroupFunctorDualMap`, `ExposeVIII/BidualityMaps`): `dualGroupMap u : D(H) ⟶ D(G)`, bijective in `u` when `H` is reflexive; for constant groups by 1.2. (`dualMap` is taken by `SquareZero.dualMap`.) The elements of `(dualGroup' H I).obj T` must be shown as `dualSubgroup H I T` (`show … from φ`) before `.1` and the `map_apply` lemmas apply.
  Also `IsReflexive.dual` (elementwise: `β_G : G ⟶ D(D(G))` is not a morphism of functors, the universes differ). A whnf timeout there was only swapped explicit arguments (`G` comes before `I`): check the argument order before raising heartbeats.
- SGA 3 VI_A 2.6.3 (`ExposeVIA/RetrocompactClosure`): (a) is SGA 1 VIII's `exists_specializes_of_mem_closure_range` (I wrote it again before finding it: grep for the statement, not only the name); (b) `iInter_closure_affineOpens`, with `eq_of_specializes_of_mem_genericPoints` and `quasiCompact_ι_of_isAffineOpen`.
- SGA 3 VI_A 2.6.6 (iii) for `X` locally of finite type (`ExposeVIA/NeutralOrbits`): `G⁰ · x = C` for a rational point `x` of the component `C`. In `HomogeneousSpaces` the orbit is already the `G⁰`-orbit and equals the component over `k̄`; base change of the point (`pullbackSection`), of orbit maps (`orbitMap_pullback_comp_fst`, from `pairFst_smul` and `pullback.hom_ext`), and Stacks' `identityPoint_baseChange_fst`. (i) for lft `X` was already 2.5.4 (i). What stays open in 2.6.6: `X` only quasi-separated, and (ii).
  Also 2.6.4 (i) over any field as an equality of sets (`exists_neutral_smul_eq_iff`): `⇐` as in `exists_smul_eq_of_neutralSet_subset`; `⇒` lifts the pair to `G_K × X_K` (`pairFst` is onto: `μ` of `Over.pullback` is an iso) and uses 2.1.1 (`preimage_connectedComponent`) for `G⁰_K`.
  2.6.4 (ii) for lft `X` follows without retrocompactness: components are open and irreducible (`subset_closure_inter_of_isPreirreducible_of_isOpen`).
- SGA 3 VI_A 0.4, translations (`ExposeVIA/ArtinianTranslations`): translations by two sections with the same point agree on points. Compare after `G_k → G` (surjective since `Spec k → Spec A` is), seen as an arrow in `Over (Spec A)`; then `toUnit ≫ g = toUnit ≫ g'` from `comp_residue_eq_of_section`. (`ι` is taken by notation: do not name a local `ι`.) Also 0.4.1, second half, over any base: `r_{g_{S'}} ≫ fst = fst ≫ r_g` from `pointsMulEquiv` (a `MulEquiv`, so `map_mul`) and `pointsMulEquiv_comp`, then the sets by bijectivity.
- SGA 4 IV 5.11 as an equivalence of categories (`SGA4/ExposeIV/LocalizationSquareEquivalence`): on the opposite categories, into mathlib's `CategoricalPullback` of `h ↦ Over.star X ⋙ h^*` and `g ↦ f^* ⋙ g^*`; faithful/full from `existsUnique_of_localizationSquare`, essentially surjective from `exists_morphism_of_localizationSquare`. The missing link was the inverse image of `id ⋆ t` (`inverseImage_id_hcomp`, from mathlib's `conjugateEquiv_whiskerLeft`). Pitfalls: `preimageIso`/`preimage` need `X`, `Y` explicitly; `rw [Category.assoc]` fails on components of isos in `E ⥤ F` (instance paths), `(Category.assoc _ _ _).symm` as a term works.
- SGA 3 VI_B 6.8, second sentence (`ExposeVIB/CharacteristicNeutral`): `G⁰` of a group scheme is characteristic. No Yoneda machinery: the automorphism `a` of `G_T` is determined by `φ₀ = a(x₀)` for the universal point `x₀ = fst : G ×_S T → G`; `φ₀` maps fibres to fibres and the unit section to the unit section (`a` preserves `1`), which is all `mapsTo_locus` needs (continuous image of the connected component); the sectioned morphism `G ×_S T → T` is built by hand and compared with `G⁰` by Stacks' `locus_eq_preimage_of_isPullback`.
- SGA 3 II 5.1.1 on sections (`ExposeII/DiagonalizableLie`): `Lie(D_S(M))(T) ≅ Γ(T, 𝒪) ⊗ M^∨` for `M` free of finite rank, and `Lie(𝔾_m)(T) ≅ Γ(T, 𝒪)`. mathlib's `dualTensorHomEquiv` is only `ℤ`-linear; `A`-linearity is one induction on tensors (state the value on `a ⊗ₜ f` as an `rfl` lemma first, `simp` does not find it). Stale "Missing" line in `ExposeII/Examples` corrected.
- SGA 3 II 5.2.2 (ii) (`ExposeII/GoodInvariants`): `F^G` is good if `F` is. No need for 4.4.1 (i) ⇔ (ii): (E) for `F^G` has the explicit lift `inl^* x + inr^* y - ρ^* x₀` (any module has it; `mapLin_comp`, `mapLin_zero`, `fst_comp_inr`), and `t z` invariant gives `z` invariant by base change along `dualMap φ` and the action of `ρ^* g`. Define the submodule with `F.restrictₛₗ f x`, not `F.map f x`: the latter lands in `restrictScalars`, and `rw [map_add]` fails on it.
- SGA 3 IX 8.0 for group schemes (`ExposeIX/CharacterCriterionSchemes`): `Spec A` over a field is diagonalizable iff the characters span `A`, from the Hopf algebra statement, `hopfSpec.fullyFaithful.preimageIso` (give it `X`, `Y` explicitly, else unification fails on `specGrp`) and `diagonalizableGroupSpecIso`. Looked at and left: II 4.1.1.2 b) (with our definitions it is `Lie.val_add`, plus a transport along `1 * 1 = 1`); VI_B 7.1 (iii') and 5.8.2 (fibrewise arguments over residue fields); SGA 4 IV 5.11 as an equivalence (needs post-composition functors on `MorphismOfTopoi F E` and the conversion between 2-morphisms and inverse images, more than the 60 lines estimated).
- SGA 3 II 5.2.1 (iv), (v) (`ExposeII/GoodExactSequences`): two out of three for good modules (exact on every object, `IsShortExactPointwise`) and for good group functors. (E) for modules comes from (iii) applied to the group functor `F.presheaf ⋙ AddCommGrpCat.toCommGrp ⋙ forget₂` (`ConditionE.of_iso` moves it back); `IsDualSplit` by three hand diagram chases on `z ↦ t ρ^* z` (cheaper than corestricting to kernels for mathlib's five lemma). `lieModuleHom φ` is the morphism `Lie(G') → Lie(G)` of `O`-modules, by `PresheafOfModules.homMk`.
- SGA 1 III.5.2, 5.3, 6.1 as sheaves (`SGA1/ExposeIII/ExtensionTangentSheafLocal`): `ℋom(g₀^* Ω_{X₀/S₀}, 𝒥) ≅ 𝒥 ⊗ g₀^* 𝔤_{X₀/S₀}` as modules on `Y₀`, so compatible with restriction (the row's last gap). `sheafHomModules P F` is definitionally Stacks' `sheafHom`, so `isIso_tensorDualToSheafHom_of_localSummand` applies; Stacks' `sheafHomIsoTensorDual` (`ProjectiveBundleCohomology/TopRowPairing`) is not built in our lake tree, so its five lines are repeated from built modules. Row deleted from `sga1-open-items`.
SGA 3 IX 3.8, 3.9 for locally nilpotent `J` over an affine base (`ExposeIX/TrivialActions.lean`, `DiagonalizableActions.lean`, `Foundations/CommAlg/DiagonalizableCoaction.lean`: on `Spec B` with `B` of finite type, the off-degree coefficients of the coaction on generators involve finitely many elements of `J`; those generate a nilpotent ideal `J'`, and the condition "trivial mod `J'`" is a subalgebra condition (preimage of the range of `singleOneAlgHom`), so it holds on all of `B`. The chain carries `NilpotentOn J X`: `J` nilpotent, or its elements nilpotent and `X` locally of finite type; `act_eq_snd`, `isCentralHom_of_closed` keep their signatures). Then any base (`ExposeIX/TrivialActionsThickening.lean`: `S₀` a thickening; over `f : Spec R ⟶ S`, the closed immersion `S₀ ×_S Spec R ⟶ Spec R` is `Spec (R / J)` with `J = ker (R → Γ)`, `J` nilpotent elementwise because `Spec (R/J) ⟶ Spec R` is surjective; `actBase` along `Over.mk f`, and glue over `S.affineOpenCover`). SGA 3 VI_A 2.5.3 for actions, over a field (`ExposeVIA/OrbitMapFlat.lean`: `GroupScheme.Translation` redone with left translations, `(g, t) ↦ (a(t) g, t)` on `G × T` and `(y, t) ↦ (a(t) y, t)` on `X × T`; `isPullback_fst_left` needs no group structure). SGA 4 IV 4.7.5 counterexample (`ExposeIV/CocontinuousCounterexample.lean`: `ℕᵒᵖ` with `GrothendieckTopology.dense`; `n ↦ [i ≤ n]` for all `i` has an empty product, which is an (empty) sheaf because no covering sieve is empty; each factor glues to `0` along the sieve of one arrow; the inverse image of `ofIsCocontinuous Type (𝟭 _) dense ⊥` composed with `(sheafBotEquivalence _).inverse` is `presheafToSheaf` by `Iso.refl`. Current API: `Sheaf` is a full subcategory (`F.obj`, `F.property`, `f.hom`), and morphisms in `Type` are `↾f`/`TypeCat.ofHom`). SGA 1 VI, the remark after 4.1 (`ExposeVI/EquivalenceBaseChangeCounterexample.lean`: the codiscrete category on `Bool`, the point over `false`, base change along `true`). SGA 3 IV 4.4.5 (i) (`ExposeIV/SeparatedSums.lean`: the sum presheaf written objectwise with `TypeCat.ofHom`; its `map_id`, `map_comp` by `ext ⟨i, a⟩` and `heq_of_eq`). SGA 3 IV 3.2.2–3.2.4 (`ExposeIV/SubgroupRelations.lean`: for 3.2.2 mathlib's `MulAction (Z ⟶ M) (Z ⟶ X)` for a `ModObj` gives the relation at once; the coset relation as a `PointRelation`; avoid `List.TFAE.out` inside a term whose statement mentions `⟨g, hg⟩`, elaboration fails; prove the needed implication inline). SGA 3 VI_B 1.2, first assertion, 1.3.1 for "locally quasi-finite", 1.3.2, 1.4, 1.4.1 and 1.4.2 (all of them), over an artinian local ring (`ExposeVIB/ArtinianMorphisms.lean`; for 1.4 the kernel base-changes, `isPullback_kernel_pullback` by `IsPullback.of_iso` with `Functor.Monoidal.εIso`, and properness of `u` comes back by `UniversallyClosed.of_comp_surjective`; for 1.4 (ii), a fibre of `u ⊗_A k` is a base change of a fibre of `u` along `Spec` of the residue field map (mathlib's `isPullback_fiberToSpecResidueField_of_isPullback`); VI_B 1.3 over an artinian base for all five properties (`ArtinianMorphisms`: `HoldsAt` passes to `u ⊗_A k` by pasting `isPullback_morphismRestrict` with the base change square; the field case gives `u ⊗_A k`; back to `u`: unramified by Stacks' fibrewise criterion `formallyUnramified_of_fibres` with `unramified_iff_iso_coproduct_spectra_finite_separable`, the fibres of `u` being isomorphic to those of `u ⊗_A k` since a closed immersion does not change residue fields (Stacks' `residueFieldMap_isIso_of_isClosedImmersion`); flat by Stacks' `flat_of_flat_baseChange_thickening` (0CF3), which needs `H` locally of finite type, an assumption SGA does not make; smooth by mathlib's `Smooth.of_smooth_fiberToSpecResidueField`; étale as flat + unramified + finite presentation; 1.3.1 for unramified, smooth, étale is 1.3 for `toUnit G`); VI_B 1.2.1 over an artinian base (`isDominant_pullback_map_of_isArtinianRing`: every morphism to `Spec A` is universally open, by descent from the residue field along the surjection `X ⊗_A k ⟶ X`, so the projections are open, hence generalizing (Stacks' `liftsGeneralizations_of_isOpenMap`), and Stacks' `isDominant_pullback_snd_of_liftsGeneralizations` replaces flat base change); VIII 6.5 e) for an action on any scheme (`ExposeVIII/ActionTransporters`: 6.5 a)–d) with `G ◁ y ≫ γ[G, X]`, and VI_B's `exists_closed_inter` for the strict transporter); stale docstrings fixed in `EssentiallyFree`, `QuasiFree`, `EssentiallyFreeExamples` (6.2 a) and 6.3 were listed as missing but are proved); VIII 7.1, products, for affine schemes (`SchematicClosure.productIdeal_eq_comap`: `(A₁ ⊗ A₂)/(I₁ ⊗ A₂ + A₁ ⊗ I₂) ≅ A₁/I₁ ⊗ A₂/I₂` by mathlib's `Algebra.TensorProduct.map_ker`, flat, so `eq_comap_of_flat`); VI_B 6.2.6 for affine `G` over a field (`ExposeVIB/CenterQuotient`: 6.2.5's closed centre, `isCentral_center.isNormal`, and 11.17's `exists_affine_quotient`); SGA 3 II 5.3.0 for a Lie module (`ExposeII/LieStabilizers`); VII_A 4.1.1, first half (`frobeniusTwistBaseChangeIso` in `Frobenius`: two `Over.pullbackComp` and the naturality of the absolute Frobenius; `congrArg Over.pullback` needs the function written out; the `Frobenius` docstring's "Missing: 4.1.2, 4.1.3" was stale, they are in `FrobeniusIterates`); VII_A 7.0 (`ExposeVIIA/InfinitesimalGroups`: `Spec` of a surjection is a closed embedding onto `V(ker)`, so it is a homeomorphism iff the kernel is nil; mathlib's `range_comap_of_surjective` is in the root namespace); XI 1.4 (i) at a point, recorded from Stacks 02GV in `PointwiseCriteria` (I had proved a `HoldsAt` version first; Stacks' `@[sga "3 XI 1.4"]` tag showed it was there: grep the `sga` tags before proving); VIII 6.4 for quasi-free modules, finishing 6.8 (projectivity entered `ClosedCondition` only through `exists_finsupp_of_mem`; I added the class `Module.QuasiFree` with an instance from `Module.Projective`, weakened `forall_tmul_eq_zero_iff` and the next two lemmas to it, and added `IsCoveredByQuasiFree`, `IsEssentiallyQuasiFree` and the general 6.4; the projective statements are corollaries, so `EssentiallyFree` users are unchanged); I 4.4.4, `D(M × N) = D(M) × D(N)` (`ExposeI/DiagonalizableProducts`, Yoneda on `diagonalizableGroupPoints` with `MonoidHom.coprod`; the points' group structure needs `open MonObj`), and `μ_{p,k}` is a point (`ExposeI/RootsOfUnityCharP`: the augmentation ideal of `k[ℤ/p]` is nil and maximal; `charP_of_injective_algebraMap` gives `CharP k[ℤ/p] p`); VI_B 5.4 (ii) over any base (`ExposeVIB/HomogeneousQuasiCompact`; first over a qcqs base, then over each affine open `W`: 3.5 for `G_W` pushed to `G`, `U` and `V ∩ X_W` lifted into `W` with `IsOpenImmersion.lift`, and `pullbackIsPullbackOfCompMono` to see `U ×_S V'` as `U ×_W V'`; 2.6.4 over any field by base change to `k̄` with `pairFst`, the image of `G⁰_{k̄}` lies in `G⁰` by `one_left_comp_fst`; on each fibre over `κ(s)`, then `U ×_S V` compact by `quasiCompact_iff_compactSpace` and `Scheme.Pullback.range_map`; `range_map` takes `f g` explicitly; spell `Scheme.Opens.ι V`), VI_A 2.6.4 (i) over an algebraically closed field (`ExposeVIA/NeutralSaturation`: one inclusion by a rational point of `U` in the orbit and right translation; the other because the points of `G⁰ × Z` sent out of `Z` form an open set with no rational point, and `G × X` is Jacobson — no product of irreducible schemes needed; the action is `fst • snd`, as `ModObj.smul` is a left monoidal action); II 5.2.1 (iii) (`ExposeII/ConditionEExactSequences`: two out of three for (E) by the five lemma on `Lie(M × N) → Lie(M) × Lie(N)`; `Lie O G T M` is only an `AddGroup` without (E), so the lemmas are for `AddGroup`; mathlib's `AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact` and `…_of_right_exact` give the ends, the middle by hand), II 4.1.1.2 a) (`ExposeII/ConditionELie`: `Lie.map g 0` has value `gres g 1`, which is `1` only by `map_one`, so rewrite `map_zero` before `Lie.ext`; retype points of `G ⋙ forget` into `G.obj` before multiplying; target `gres_comp` instances explicitly when a `set` variable hides another `gres`); II 5.2.1 (i), (ii) (`ExposeII/LieExactSequences`: for surjectivity, correct a lift `g` by `ρ^*(g₀)⁻¹`, `g₀` its restriction to `T`); II 2.2.1 (`ExposeII/FreeTangentVectors`: induction from `R^(n+1) = R × R^n` with `TangentAt.prodEquiv` and `Fin.consEquiv`); SGA 3 II 5.2.2 (i) (`ExposeII/InvariantProducts`, the diagonal action on mathlib's `FunctorToTypes.prod`); SGA 4 V 1.11 for sheaves, all degrees, recorded from Stacks (`ExposeV/CechResolution`; the row said degree 0 and sheaves were open, but Stacks' `TotallyAcyclicCriterion` has both); SGA 4 IV 9.2.6 for all topoi (in `OpenEmbeddings`: `Y` is in the essential image of `j_{U*}` iff `f ↦ prod.snd ≫ f`, `Hom(T, Y) → Hom(U × T, Y)`, is bijective, by `isIso_unit_app_iff_mem_essImage` and Yoneda; then `U × V`-local iff `U`- and `V`-local; mathlib's `Over.star U` puts `U` on the left; `rw [Over.star_map_left]` fails on an ill-typed motive, `change` to `prod.map (𝟙 U) f` works); XVII 3.1 i), ii) (`ExposeXVII/ComoduleInvariants`, with the repo's `AffOver.WAction`: the universal point, `WAction.act_eq`, `pointAct_tmul`; for ii) the universal point over `B ⊗ A` and mathlib's `Module.Flat.eqLocus_lTensor_eq`; elements of `↑(alg V) ⊗ M` for `V = spec (B ⊗ A)` need a `change` to `(B ⊗ A) ⊗ M` before `assoc_tmul` fires); XVII 4.3.2 (`ExposeXVII/FrobeniusTwist`: `Over.pullbackComp`, and for groups `Functor.mapGrpNatIso` with `mapGrpCompIso`; mathlib makes any natural transformation between product-preserving functors monoidal); XVII 5.8.2 (ii) (`ExposeXVII/UnipotentLifting`: `ad(x^(pⁱ)) = (ad x)^(pⁱ)` makes the iterates commute; on commuting elements the nested brackets vanish, so the `p`-map is `p`-linear on their span and SGA 4's `exists_bijectivePart_add_nilpotentPart` applies; `simp [nestedBracket]` unfolds too far, state each case with `change`); XVII B.2.1 (ii) for `𝔾_m` (`ExposeXVII/MultiplicativeLieAlgebra`: on group-like elements a convolution power is the power of the value, and `T^n` is group-like by mathlib's `isGroupLikeElem_single_one`; `simp` turns `single n r` into `C r * T n`, so evaluate `gmDerivation` by `change` to `Finsupp.linearCombination`; `congrArg toConv` on an `ext` goal unfolds to `npowRec`, prove the `ofConv` equation first); VI_B 3.2 (ii) b) for subgroups given by immersions (`image_neutralLocus_eq_of_subset` in `IdentityComponent`: the preimage of `G'⁰_s` in `G_s` is homeomorphic to it, hence connected; the points come from `Scheme.Pullback.exists_preimage_pullback` through `isoPullback`); VI_A 1.3.1 (1) at closed points over `k̄` (`nonempty_stalk_iso_of_isClosed` in `ReducedSmooth`, from mathlib's `pointOfClosedPoint`, five lines) and (2) (ii bis), already VI_B 1.3.1; XVII 2.6 (`ExposeXVII/SquareZeroCharacters`, on SGA 1 XI's `Ga`, `Gm`; pitfalls: `Multiplicative.ofAdd 1` elaborates `1` as the group's unit, i.e. additive `0`, so pin `(1 : Γ(S, ⊤))`; a type ascription to `Γˣ` does not make `Units.val` apply, write `Units.val (α := …)`; the file needs `backward.isDefEq.respectTransparency.types false`); XVII 4.2.2 (`ExposeXVII/AbelianLiePAlgebraDecomposition`: the `p`-map of a commutative Lie `p`-algebra is `p`-linear, and SGA 4 XVII's `exists_bijectivePart_add_nilpotentPart` (sga4 agent, `SemilinearFrobenius`) gives the decomposition; I had rewritten its `iterKer`/`iterRange` before finding it — grep for the construction, not only the SGA number; uniqueness is new); XVII 3.12 (`ExposeXVII/DiagonalizableRootsOfUnity`: a coatom of `Submodule ℤ M` from mathlib's `IsCoatomic` for finite modules, `isSimpleModule_iff_quot_maximal`, then `Int.quotientSpanEquivZMod`; `D_S(ℤ/r) ⟶ D_S(M)` is a closed immersion by `isClosedImmersion_diagonalizableMap`); XVII 3.6, 3.9 bis (`ExposeXVII/UnipotentLiePAlgebras`: on a commutative Lie `p`-algebra the `p`-map is additive since the nested brackets in `jacobsonSum` vanish, so the spans of the `x^(pⁿ)` stay `⊤`, against uniform nilpotence on a basis; `IsLieAbelian` needs `Mathlib.Algebra.Lie.Abelian`, else auto-implicit binds it as a variable); VIII 6.2 c), converse, for "projective" (`ExposeVIII/EssentiallyProjectiveDescent`: restrict to `W = g⁻¹(V)` by the direct half, choose charts at each point of `W`, a finite subcover (`W` compact), `Spec (∏ Aᵢ) ⟶ V` through `inv (sigmaSpec R) ≫ Sigma.desc q`; flat by `IsZariskiLocalAtSource.sigmaDesc` and `.resLE` with the `HasRingHomProperty` instances passed by name; the cover passes to `∏` since `Aᵢ` is a direct summand of `∏ Aⱼ` and Stacks' `Module.Projective.trans`; each chart's cover by pasting three pullback squares and transporting along `isoPullback`; `rw` along an equality of morphisms broke `HasPullback`, so a `subst`-lemma transports it); VI_B 6.7, "characteristic" (`isCharacteristic_range_iff`, the definition unfolded with `range`); VI_B 10.1 recorded (`ExposeVIB/LimitDescent`: `limitDescends_relative` from `Foundations/Limits`, with SGA's list of properties mapped to the proved `Scheme.limitDescends_*`); VI_A 0.4, second part (`comp_residue_eq_of_section`: two morphisms `Spec K ⟶ X` with the same point and the same composite with `p` are equal when `p` is an iso on that residue field, `eq_of_comp_eq_of_isIso_residueFieldMap`, via `SpecToEquivOfField_eq_iff`, `descResidueField_stalkClosedPointTo_comp` and `residueFieldMap_congr'`; the last step is `exact` of a `subst`-proved lemma, because `rw` hit a `PrimeSpectrum` vs `Spec` carrier mismatch); VI_A 0.4.1, first half (`existsUnique_fst_eq_of_section`: two points over `g` have equal triplets in `Scheme.Pullback.carrierEquiv`, and their tensor ring has one prime since `pushout.inr` is an iso when `p.residueFieldMap g` is; to get that, generalize `s ≫ p` to a variable `f` with `f = 𝟙` and `rintro f rfl`, as instance search did not find `IsIso` for the residue map of the composite); VI_A 0.4, a strictly rational point over an artinian base is closed with residue field `k` (`isClosed_singleton_of_section_of_isArtinianRing`: mathlib's `isClosedImmersion_of_comp_eq_id` needs only a one-point base, no separatedness); X 4.3.0 (i), `𝒪_{X,x}` finite over `A` (`finite_stalk_of_quasiFiniteAt`: the affine chart's `S_q` is the stalk by `isLocalization_stalk` and `IsLocalization.algEquiv`; the ring map is `appTop ≫ germ`, matched with `appLE ≫ germ` by `germ_res`), from the chart version (`HenselianLocalRing.finite_localization_atPrime` in `Foundations/HenselianQuasiFinite`: `S_q` is the `S_e` of Stacks 04GG, by `IsLocalization.iff_of_le_of_exists_dvd`, since each `t ∉ q` divides a power of `e`: `e` lies in every prime containing `t`); IX 6.6.1 for `G` affine (`ExposeIX/ClosedMonomorphisms`: 6.6, `monoOver_iff_mono`, 2.5; `IsAffineHom` of the base change by `isAffineHom_isStableUnderBaseChange.of_isPullback`, as instance search did not find it); IX 1.4.1 a), `S` as a sum of clopen pieces of constant type (`exists_sum_isOfType`, indexed by the subtype of the type loci, in `Type u`); I 4.7.3.1 on objects as a bijection (`coactionEquivAct`, from the uniqueness of the action given its formula, `act_ext` at `(fst, snd)`, and of the coaction, `coaction_ext` at the universal point); I 4.7.3.1, morphisms: equivariant iff compatible with the coactions (`equivariant_iff_coaction`, evaluated at the universal point `(charPt (univChar B M), algPt singleOneAlgHom)`, where `evalHom` is `specΓ`); I 4.7.3.1, coactions give actions (`ExposeIX.exists_act_of_isCoaction`, in `DiagonalizableActions`: the action is `ofRing ((evalHom fst snd) ∘ φ)`; its axioms checked on points with `pr_injective`, the counit and coassociativity of `φ`; `evalHom` as a sum and natural in `T`); SGA 3 I 4.7.3.1 on algebras (`Foundations/CommAlg/ComoduleGradedAlgebra`: a comodule structure over `R[Γ]` on an algebra is multiplicative iff weights multiply; the converse by `Submodule.iSup_induction` on both factors over `⨆ weight = ⊤`; `induction … using Submodule.iSup_induction` fails with "too many targets", so `refine` it with an explicit `motive`); VII_A 7.4, 8.1.2: a group of height `≤ n` is integral, hence affine, over any base (`isIntegralHom_of_eq_one`, applied to `Fr` and to `Fr^n`, a universal homeomorphism by induction with Stacks' `universalHomeomorphism_comp`: `Fr = e ∘ π` with `Fr` a universal homeomorphism and `e` a mono section, so `π` is universally closed by `UniversallyClosed.of_comp_of_isSeparated`, universally injective by Stacks' `universallyInjective_of_comp`, surjective by the unit section; a universal homeomorphism is built from these on each base change, and Stacks' `isIntegralHom_of_universalHomeomorphism` concludes); over a field (`isAffine_of_hasHeightLEOne`: Stacks' `relativeFrobenius_universalHomeomorphism`, Frobenius `= 1` factors through the base, so one point, and a one-point scheme is affine by `isBasis_affineOpens` and `topIso`); VI_A 2.5.3 over an artinian base (`ExposeVIA/ArtinianOrbitMapFlat`: `orbitMap_pullback_comp` from `pairFst_smul`, `pairFst_fst`, `pairFst_snd`, componentwise with `pullback.hom_ext` since `(fst G X).left` is `pullback.fst` by `rfl`; the square is cartesian by `IsPullback.of_bot` with the two base change squares; then the field case and Stacks 0CF3); VI_A 2.5.4 (i) over an artinian base (`ExposeVIA/ArtinianHomogeneousSpaces`: the field case through `X ⊗_A k ⟶ X`); VI_A 1.3.1 (2), (i) ⇔ (ii), over an artinian base (`ExposeVIA/ArtinianReducedSmooth`: `G ⊗_A K` reduced gives `(G ⊗_A k) ⊗_k K` reduced through `baseChangeComp`, so `G ⊗_A k` is smooth; the fibres of `G ⟶ Spec A` are those of `G ⊗_A k`, and mathlib's `Smooth.of_smooth_fiberToSpecResidueField` concludes; the converse holds over any ring by Stacks' `isReduced_of_smooth_of_isAffine`, which needed its `Smooth` instance passed explicitly with `@`); SGA 3 V 1.2 (i) (`ExposeV/RingedSpaceCokernels`): a cokernel in ringed spaces (`SheafedSpace CommRingCat`) of two morphisms of schemes, if it is a morphism of schemes, is their cokernel in schemes; the factorisation is local on stalks because `p` is surjective and stalk maps compose (`PresheafedSpace.stalkMap.comp`; transport along it with `congrArg (fun f : A ⟶ B ↦ IsLocalHom f.hom)` and `cast`, since `rw` builds an ill-typed motive); for 1.4.1 (ii), "locally quasi-finite" for maps locally of finite type is the discreteness of the fibres (mathlib's `locallyQuasiFinite_iff_isDiscrete_preimage_singleton`), so it transfers along homeomorphisms, also on an open `U` via `Homeomorph.subtype`; the same transfer as 0.5.2; for 1.3.2 type the homeomorphisms as `Gk.X.left ≃ₜ G.X.left` so that `𝓝` elaborates, and use `universallyOpen_of_comp_surjective`). SGA 3 XII 1.0, 1.5, 1.7 a): the unipotent rank and its upper semicontinuity (`ExposeXII/UnipotentRank.lean`, from the two semicontinuities already there, by `omega`). SGA 3 VI_B 3.4, `G⁰` invariant for `G` locally of finite type, over any base (`ExposeVIB/NeutralSubgroupNormal.lean`: fibre by fibre; on a fibre, restrict to `Spec κ(t)` so that the point lies in `G⁰` everywhere, lift through the open immersion `G⁰ ⟶ G`, and use VI_A's `exists_fac_neutralComponent_conj`; a local named `ι` clashes with the notation `ι[G]`). SGA 3 VI_A 2.3.1 over an artinian local ring (`ExposeVIA/ArtinianNeutralComponent.lean`: no group structure to build, since VI_B 3.4 `mem_neutralSubgroup_iff_exists_fac` represents `G⁰` by any open set equal to the neutral locus, and Stacks' `fiberι_preimage_neutralLocus` identifies the neutral locus with the component of the unit once the only fibre is homeomorphic to `G`). SGA 3 VI_A 0.2 over an artinian local ring (SGA there: `G_red` is a `k`-group, not a subgroup of `G`, since the unit section `Spec A ⟶ G` does not factor through `G_red`; proved as `(G ⊗_A k)_red ≅ G_red` over `G`, the inverse through `exists_fac_residue_of_isReduced` and `pullback.lift`; to avoid `Gk.X.left` vs `pullback` mismatches, type every map into `Gk.X.left` and cancel the mono `pullback.fst`). SGA 3 VI_A 0.3, 0.5, 0.5.1, 0.5.2, 2.1.1, 2.4, 2.4.1 over an artinian local ring (`ExposeVIA/ArtinianGroups.lean`: for 0.5, Stacks' `pointsMulEquiv` (a group isomorphism `G_{S'}(T) ≅ G(T)`, composition with `pullback.fst`) applied to `μ = fst * snd` puts the multiplication of `G ⊗_A k` over that of `G`; `X ⊗_A k ⟶ X` is a homeomorphism, being a surjective closed immersion; for 0.5.2 the base change of `i` is `((Over.pullback q).map i.hom.hom)`, an immersion by `isPullback_pullback_map_left`, and the range of `i` is the image of its range; `IsClosedImmersion.of_isPreimmersion`). 0.3: by Stacks 047L it suffices that the unit section is a closed immersion; it is a preimmersion as a section (`isPreimmersion_of_comp_eq_id`), and its range, one point, is the image of the closed unit point of `G ⊗_A k`. SGA 2 III.3.10, the two remarks: the origin disconnects `X`, and the pieces have dimensions `#sᶜ`, `#s` (`ExposeIII/LinearUnionDisconnected.lean`: dimensions through `killCompl`, kernel `(X_i, i ∈ s)`, and mathlib's `MvPolynomial.ringKrullDim_of_isNoetherianRing`; `isPreconnected_closed_iff` with `V(𝔭)`, `V(𝔮)`; the origin is closed because `(X_i)` is the kernel of the constant coefficient). SGA 4 IV 9.7.2 a), b), 9.7.4 second part (`ExposeIV/OpenSubtoposPoints.lean`: 9.7.4 is the contrapositive of `IsConservativeSet.nonempty_hom_iff` once "closed" means `p^*U` empty; for small sites, `p^*U` is a subsingleton set, so final or empty, and 9.2.5, 9.4.2 are the existing criteria `exists_factorization_open_iff`, `exists_factorization_closed_iff`; for any topoi, the step of b) by `morphismToSlice` from the section `⊤ → p^*X → p'^*X`). SGA 4 IV 9.2.1, 9.2.4 for all topoi (`ExposeIV/OpenEmbeddings.lean`: `j_*` fully faithful from mathlib's `Adjunction.Triple.fullyFaithfulEquiv`; nonempty products by lifting a cone along any one index, all maps to the subterminal `U` being equal). SGA 3 VI_B 9.2.1 (i) (`ExposeVIB/EffectiveRelationImmersion.lean`: the square of `isSeparated_of_isQuotient`, stated for any `IsPullback d₀ d₁ p p`; in `Over S` the diagonal `(lift (𝟙 Q) (𝟙 Q)).left` is `pullback.diagonal Q.hom` by `inferInstanceAs`). SGA 3 X 4.2 (`ExposeX/FiniteEtaleHomScheme.lean`: SGA descends along a covering splitting both groups; here XI 3.12 b) gives the affine scheme, and `IsFinite`, `Etale` are checked on étale neighbourhoods by fppf descent, mathlib's instance from fpqc descent plus Zariski locality, so no quasi-compactness is needed; a representing object base-changes, `isPullback_of_represents`, from `pushSections`/`pullSections_injective`). SGA 3 X 4.0 (`ExposeX/HenselianEtaleCoverings.lean`: SGA 1 IX 1.10 for `X = Spec A`, the pullback along `𝟙` identified through `inv (pullback.snd (𝟙 _) q)`, and the completion by two out of three, `isEquivalence_finiteEtaleBaseChange_of_comp`; `π₁` from Stacks 0BQA, `etaleFundamentalGroupContinuousMulEquivOfIsEquivalence`, whose statement needs `ConnectedSpace` of the local spectra: a local instance from `ExposeX/StrictlyHenselian`, since three files already have a lemma of that name). SGA 3 X 4.3.0 (ii) (`ExposeX/HenselianIsolatedPoints.lean`: finite ⇒ proper, `IsProper.of_comp` with `g` separated, closed range). SGA 3 X 1.5 (`ExposeX/IsotrivialTori.lean`: the proof pattern of `locallyOfFiniteType_iff_fg`, a split over a Galois object and `HasType.unique`; the module of `ftCharModule` is `Shrink` of the characters). SGA 3 X 2.3 over any base (`ExposeX/FlatLiftingAnyBase.lean`: SGA's locally nilpotent ideal as a cover by `Spec R ⟶ S` with `Spec (R/J) ⟶ S₀` over it, `J` nilpotent; quasi-isotrivial glues along `∐` of the étale covers, `IsZariskiLocalAtSource.sigmaDesc` for étale, `isoOfRangeEq` for the image of an open of a component; `Limits.Sigma.ι_desc` needed `erw`). SGA 3 XIII 4.8 (`ExposeXIII/CartanSubalgebrasOfSubalgebras.lean`: mathlib has `LinearMap.det_eq_det_mul_det` for an invariant submodule but no charpoly version; its block-matrix proof with `Matrix.charpoly_fromBlocks_zero₂₁` gives `charpoly_eq_mul_of_le_comap`, hence SGA's (x); `L ⧸ h.toLieSubmodule` with `LieModule.toEnd K h` is the action on `L / h`, and `mapQ` of `ad` is it by `rfl`; the generic element multiplies three `polyCharpoly` coefficients; a `≤` between Lie subalgebras unfolds to a strict-implicit `⦃x⦄`, so an induction hypothesis is applied as `ih hn`). SGA 3 XIII 4.2–4.3 over any field (`ExposeXIII/NilSubalgebrasBaseChange.lean`: `polyCharpoly_baseChange` with `LinearMap.tensorProduct` for the rank, `LinearMap.charpoly_baseChange` for `dim Nil`; `K' ⊗ Nil(a) = Nil(1 ⊗ a)` by inclusion and dimension (`Submodule.baseChange` is a range, injective by flatness), so the remark after 4.5 holds; for the converse, `polyCharpoly` of `ad` restricted to `D` and `polyCharpoly_baseChange` give a nonzero polynomial over `K`, nonzero at a point by `MvPolynomial.funext` (`K` infinite); over any field `IsCartanOverClosure` (through `AlgebraicClosure K`) with 4.6, 4.7 (the infinite-field proof of `CartanAutomorphisms` only used `D = Nil(a)` and nilpotency; it is now `map_baseChange_eq_iff_of_eq_nil`) and self-normalization (`1 ⊗ x ∈ K' ⊗ p ⇒ x ∈ p` through `p.mkQ`); nilpotency descends along the ℤ-Lie hom `x ↦ 1 ⊗ x` (`LieRing.instLieAlgebra`), injective by `Module.Flat.rTensor_preserves_injective_linearMap`; `Polynomial.natTrailingDegree` under an injective map had no mathlib lemma). SGA 3 VI_A 2.5.1 (ii) (`ExposeVIA/ArtinianImmersions.lean`: Stacks 0896 `isClosedImmersion_of_infinitesimal_baseChange` does the closed case once `Y ⊗ (A/I) ⟶ Y` is seen to be bijective and of finite presentation, Stacks' `FinitePresentation` = lfp ∧ qc ∧ qs; the base changes over `Y` and over `Spec A` agree by `pullbackRightPullbackFstIso`; immersions go through `coborderRange`, `isoOfRangeEq` and `range_pullbackSnd`). SGA 4 IV 7.2.5 over a point (`ExposeIV/ClassifyingToposPoints.lean`: mathlib's `Functor.isCofiltered_elements` for a left exact `F` gives transitivity (`cone_objs`) and freeness (`cone_maps`) of `G` on `F(G)` once every element of `F(W)` is pulled back to `F(G)` through the canonical colimit `Presheaf.colimitOfRepresentable` and `Types.jointly_surjective_of_isColimit`; `F ≅ ev` by `Presheaf.uniqueExtensionAlongULiftYoneda` twice; `G : Type` so that `SingleObj G` is a small category). SGA 4 IV 4.6.3.2 and its criterion (`ExposeIV/PresheafToposPointsCriterion.lean`; `PresheafToposPoints` now takes any `E` with `IsLeftAdjointOfPreservesColimits`, instances for sheaves and presheaves on small sites; `i = pointsOfMorphism (MorphismOfTopoi.id _)`; its inverse images are `𝟭 ⋙ ev` only after unfolding `MorphismOfTopoi.id`, and `NatTrans.naturality_apply` on them timed out at `whnf`: prove Yoneda for `θ : ev_{c'} ⟶ ev_c` with clean types (`map_app_yoneda_id`) and transport along an `Iso.refl`). SGA 4 IV 4.6.3.1 (`ExposeIV/PresheafToposPoints.lean`: everything on inverse images. `(C ⥤ Points E)ᵒᵖ ⥤ (E ⥤ Ĉ)` is `opUnopEquiv`, whiskering by the fully faithful `inverseImageFunctor`, and `Functor.flipping`; the functor to `Homtop` is defined through `preimage`, and `rw` fails when `inverseImageFunctor.obj (op (morphismOfPoints p))` must match `(pointsInverseImage K).obj (op p)` (defeq, not syntactic): name the preimages with `let`, state `have ha : _.map a = _ := F.map_preimage _`, and close with `exact` or `.trans`; `Functor.map_id` resolves to the root `Functor`, write `CategoryTheory.Functor.map_id`). SGA 4 V 0.1 with "pseudo-filtered" (`ExposeV/PseudoFilteredColimits.lean`: Stacks' `hasExactColimitsOfShape_of_isPseudofiltered` does the work; search Stacks before estimating). SGA 4 III 2.4 for groups (`ExposeIII/GroupObjects.lean`: mathlib's `Adjunction.mapGrp` with `Functor.Monoidal.ofChosenFiniteProducts` as a local instance; `u_*` needs a `PreservesFiniteProducts` instance from `rightAdjoint_preservesLimits`). SGA 4 III 5.1 (`ExposeIII/SlicePullbacks.lean`: `Over.forget X` is `CostructuredArrow.proj (𝟭 _) X`, for which mathlib has the connected-limit instances; `inferInstanceAs` bridges). SGA 4 II 3.3, a cofinal set of covers (`ExposeII/CofinalCovers.lean`: the full subcategory of the cofinal sieves in `(J.Cover X)ᵒᵖ` is filtered and its inclusion final, by `IsFilteredOrEmpty.of_exists_of_isFiltered_of_fullyFaithful` and `Functor.final_of_exists_of_isFiltered`). SGA 4 IV 4.6.2, the punctual case (`ExposeIV/PunctualPoints.lean`, 2026-12-08): rather than an idempotent that does not split (the Karoubi route needs the splitting chosen by `IsIdempotentComplete`), `C' = ℕᵒᵖ` with the point at infinity `F ↦ colim_n F(n)`, built from `ranAdjunction`, `colimConstAdj`, `constLimAdj` and mathlib's instance that filtered colimits preserve finite limits in `Type`; it differs from the point of `m` on the presheaf represented by `m + 1`. SGA 4 IV 4.4.1, 4.4.2 (later also that `E → φ_top` is an equivalence, from strict initial objects:
`isEquivalence_inverseImage_toEmpty`), 4.6.1, 4.6.2 (the functor `f ↦ f̂` and its full faithfulness: `Hom(f, g) ≃ Hom(g^*, f^*)` by Yoneda, `precompHomEquiv`;
morphisms in `Type` are a structure in this mathlib, so use `ConcreteCategory.congr_hom`, not `congr_fun`), 4.8, 4.9.2 (sufficiency from Stacks; necessity: `ε_D ≅ K.yoneda` is fully faithful, so it reflects limits, and
`u ⋙ ε_D ≅ ε_C ⋙ u^s` from III 1.4; `ExposeIV/SiteMorphismCriterion.lean`) (`ExposeIV/PresheafMorphisms.lean`). The empty topos is
`Discrete PUnit`; every functor into it preserves limits (`Subsingleton` homs). For `whiskeringLeft`
preserving finite limits, give `rightAdjoint_preservesLimits` an explicit `PreservesLimitsOfSize.{0, 0}`
type, else the universe metavariables do not resolve.
SGA 4 IV 3.3.1–3.3.2 (`ExposeIV/TwoCategoryOfTopoi.lean`): composition of morphisms of topoi is
associative and unital (not `rfl`: the composite adjunctions differ; `obtain` the structures, `congr 1`,
`Adjunction.ext`, `simp [Adjunction.comp_unit_app]`); the composition functor from Stacks' `hcomp_vcomp`;
`hcomp` strictly associative. In `erw`, write `CategoryTheory.Functor.map_id`: bare `Functor.map_id` is
the monad one.
SGA 4 Vbis 3.0.2.3 (`ExposeVbis/SimplicialHomotopy.lean`): mathlib's `toChainHomotopy` after `whiskerRight`.
SGA 4 XVIII 1.6.1 with `Y` empty: the Kummer sequence (`ExposeXVIII/KummerEffacement.lean`, Stacks 03PL).
SGA 4 II 6.7 for a sheaf of rings (mathlib's instance; `ExposeII.sheafOfModules_isGrothendieckAbelian`).
SGA 4 IX 4.7 for `q = 0` on Stacks' bounded site: recorded (`rootsOfUnityH0_bijective_of_isCurve`).
SGA 4 V 5.1 (2) for the restriction of scalars to abelian sheaves: recorded from Stacks (`rightDerivedPushforward_toSheafIso`).

SGA 4 V 1.6.1: recorded from Stacks 0E8J (`ExposeV.isFlat_restriction`, an alias in `ExposeV/FlatModules.lean`).
Stacks tags its theorems `@[sga "4 V 1.6.1"]`; a script listing those tags against the repo's docstrings
would find more such items. Method: `grep -rhoE 'sga "4 [IVX]+(bis)? [0-9.]+"( "[^"]*")?'` over
`lean/.lake/packages/Stacks/StacksFrontier`, then drop the numbers that appear as `V.1.6.1` / `V 1.6.1` in
`lean/SGA/SGA4`, `docs/formalization.md`, `notes/topics/sga4-*.md`, or bare in the exposé's own Lean files.
On 2026-12-07 this left 459 SGA 4 numbers (many tagged "special case" or "partial"; some may be proved here
without the number in a docstring). Check each against `sga4-open-items.md` before recording it.

## Handoff

Files (all new, all in the `ExposeXXI` barrel): `SimpleRootConditions`, `WeightLattice`, `SemisimpleData`,
`SemisimpleSubdata`, `SemisimpleProducts`, `TrivialFactor`, `AutomorphismFiniteness`, `RadicalData`,
`InfiniteDihedral`, `IsogenyDuality`, `NDuality`, `CenterDuality`, `PiProducts`, `RationalDuality`, `CartanSimplyConnected`, `WeightsInLattice`, `CenterProducts`, `PiWeylGroup`, `PMorphismLengths`, `CenterOfProduct`, `CenterWeylAction`, `NonReducedLengths`. Changed: `ExposeXXI.lean` (imports, list),
`SGA4/ExposeV/FlatModules.lean` (one alias). Notes: `sga3-open-items.md` XXI rows, `sga4-open-items.md` V row,
`docs/formalization.md` SGA 3 paragraph. XXI is now mostly done; what is left there is below.

6.6.9 (`WeightsInLattice.lean`; "only if" by transport through the isomorphism with the product): "`M ⊃ Λ`" is read as "`r : V(R) ∩ M → Λ` is onto" (by 6.6.8); `r` and its transpose
`ρ : Γ₀(R^*) → Dual(V(R) ∩ M)` are both injective and onto together (`Module.evalEquiv`); the image of `ρ` is `Γ₀` of
the coroots of `ss(𝓡)`.

6.6.12, second sentence (`CenterProducts.lean`): `M/Γ₀(R) ≅ ∏ M_k/Γ₀(R_k)`, `≅ Z(𝓡_k)` for simply connected factors.

6.6.12, first sentence (`CenterOfProduct.lean`): `Λ(𝓡 × 𝓡') ≅ Λ(𝓡) × Λ(𝓡')` through `corootSpan_prodDatum` and
`Module.dualProdDualEquivDual`; values are definitional, so `change` works where `rw` with apply lemmas fails.
The `W`-module structure of 6.6.10 (`CenterWeylAction.lean`): `Aut(𝓡)` acts on `Λ(𝓡)` by `λ ↦ λ ∘ ᵗu`, and the
action descends to `Z(𝓡)` (`Submodule.mapQ`).

Next in XXI, by size: the list of four cases in 7.5.2 and 7.5.3 (the first two sentences of 7.5.2 are in `PMorphismLengths.lean`;
the table of 7.5.3 needs `p`-morphisms to send a base to a base, via the extremal rays of the positive cone);
the rest of 7.2.4 (orthogonality in `R₁` and the length `2ℓ(α)` of its neighbours are in `NonReducedLengths.lean`;
the rest needs irreducibility tools for non-reduced data); the end of 3.6.9 (ii) (walls of `𝒞(𝒫(Δ))`: needs a
topology on `M →ₗ[ℤ] ℝ`, then `ChamberWalls` applies). 4.1–4.4 are done (`RankTwoSequences`, `RankTwoDihedral`,
`RankTwoHeights`).

SGA 4 I 9.11.1 and the first assertion of 9.11 are in `StrictSubobjectsPreaccessible.lean`. The double arrows
`(u_j, v_j)` for `j ≥ i` are a diagram over `Set.Ici i` (cofinal in a directed `I`: `final_Ici`); its colimit is
`(u, u)` (`isColimitPairCocone`, checked pointwise with `evaluationJointlyReflectsColimits`). Pitfall met many times
there: after `change`, terms like `𝟙 X ≫ f` whose types only match up to unfolding `parallelPair` or
`Functor.const` make `rw` and instance search fail ("not type-correct under the implicit transparency"); write the
step as a term (`(Category.id_comp _).trans …`, `he.left_cancellation f g key`) instead. SGA 3 VI_A 1.3.1 (1) at
points given by sections is `nonempty_stalk_iso_of_section` in `ReducedSmooth.lean` (left translation; the
`ExposeVIA` namespace has its own `leftTranslation`, so qualify `AlgebraicGeometry.GroupScheme.leftTranslation`).

SGA 2 IV.4.3, functor form, is in `ExposeIV/RestrictScalarsDualizingFunctor.lean`: represent `T` by an injective `I`
(IV.3.1 (ii) ⇔ (iii), already proved), then `Hom_A(R M, I) ≅ Hom_B(M, Hom_A(B, I))` naturally in `M`
(`restrictScalarsHomFunctorIso`, naturality from `coinducedHomDualIso_naturality`, not by `ext; rfl`: the two sides
differ by linearity of `g`).

SGA 4 I 9.12–9.17 are in `CardinalFiltrations.lean` and `FiltrationAccessibility.lean`. A cardinal
filtration is a structure with the filtration given for every cardinal and conditions for `π ≥ π₀`.
Finding: SGA's proof of 9.16.2 (retracts stay in `Filt^π(E)`) needs an ordered set large compared to
`π₀`, without greatest element, of cardinality at most `π`; there is none for `π = π₀` (such a set is
bounded by one of its elements). So 9.16.2, and the first inclusion of 9.16.1, are proved for
`π > π₀`, through the ordinal `succ π₀` (regular, so large compared to `π₀`); 9.17 is unaffected
since `2^c > π₀`. At `π = π₀` both are false (`FiltrationCounterexample`): on sets, take `Filt^{ℵ₀}`
= countable non-singletons and `Filt^π` = sets of size `≤ π` above; b) holds at `ℵ₀` because the
index set has a greatest element, and a singleton is the colimit of `Bool → Bool → ⋯` with constant
maps over `ω₁` (reusing `projectorCocone`). Lesson: in `Type w`, `#{t : Set X // P t}` does not
parse after `#`; write `#(Subtype P)`. Also: SGA 3 VI_B 4.1 (ii) (Stacks 05F9 on the affine charts that
`isOpen_setOf_lt_dimension` already uses: `exists_chart`, `chart_baseChange`, `fiberDimension_comp_ι`),
VI_B 2.8 (iv), 3.10.1 `G⁰ = H⁰`, 4.1 (i) and (ii) for schemes with a section (charts as in 4.3,
and Stacks' `topologicalKrullDimAt_fiber_eq_of_isPullback`; work with `pullback π (S.fromSpecResidueField s)`
rather than `π.fiber s`, which instance search does not unfold), 6.2.5 (ii) with the
strict transporter (intersection of two transporters: `exists_closed_inter`), 7.2 (ii), 7.3 (i) b) (from a) for `u` and `u⁻¹`); VI_B 6.6, 6.7 (invariance), 6.8 for group functors (`ExposeVIB/CharacteristicSubgroups.lean`: characteristic = stable under every automorphism of `(Over.forget T).op ⋙ G`; inner automorphisms through `MulEquiv.toGrpIso`; `Commute.map` is not available there, so `map_mul` by hand; in 6.7, elements of `(yonedaGrpObj G).obj T` and of `T ⟶ G` need `let g' : T.unop ⟶ G := g` before `rw`, as the two group instances only agree up to unfolding); VI_B 1.2.2, 1.4.3 on the points of `𝔸¹` (`ExposeVIB/NonClosedImage.lean`; `eq_zero_of_infinite_isRoot` and `zeroLocus_vanishingIdeal_eq_closure`); VI_B 2.7.1 with no finiteness (`ExposeVIB/UnramifiedSections.lean`: Stacks' `largestOpen @Unramified g` (0CEY) contains `ε(S)`, and 024T; the converse through `exists_appLE_of_comp_ι`; `Unramified` of an isomorphism comes from `unramified_iff_locallyOfFiniteType_and_formallyUnramified`, as `ContainsIdentities` is not found); VI_A 2.6.7 (`ExposeVIA/RealTorsorCounterexample.lean`: two primes of `ℂ ⊗_ℝ ℂ` through `pullbackSpecIso`; on points use the coercion of `Scheme.Hom` and `Scheme.inv_hom_apply`, not `.base`). VI_A 2.5.1 (i), "locally of finite type" and "of finite type" (`ExposeVIA/ArtinianFiniteType.lean`: on an affine piece `Spec R`, `pullbackSpecIso` gives `A/I → R ⊗_A A/I` of finite type, `quotIdealMapEquivTensorQuot` turns it into `R/IR`, and Stacks 0G8U lifts; a `change` across `ofHom (algebraMap A R) = φ` times out, an explicit `rfl` equation rewritten in does not; `IsZariskiLocalAtSource @LocallyOfFiniteType` must be supplied by `HasRingHomProperty.instIsZariskiLocalAtSource`). XVII 3.2 in any dimension (`ExposeXVII/UnipotentInvariants.lean`: restrict the comodule to a finite-dimensional subcomodule through `LinearEquiv.ofInjective` of `N.subtype.rTensor C`, injective by flatness, and check the axioms after that injection); XVII 3.1 iii) for any comodule over a field (`ExposeXVII/LocallyFiniteComodules.lean`: coefficients in a basis through `equivFinsuppOfBasisRight`; the map `θ(a ⊗ a') = bᵢ^*(a') a` makes the coefficient extraction a `lTensor`, which commutes with `rTensor` of the inclusion of `N`); VII_A 4.1.4 a), `G^(p) = G` and `Fr = x ↦ x^p` for `G = D_S(M)` (`ExposeVIIA/FrobeniusDiagonalizable.lean`: `baseChangeDiagonalizableGroupIso` along the absolute Frobenius, `diagonalizableGroupPoints_baseChange`, and `relativeFrobenius_fst` with `absoluteFrobenius_naturality` to see `x ≫ Fr` as `x` precomposed with `fr_T`); XIV 2.13, (iv) ⇒ (i) in the local form (`ExposeXIV/FittingLocal.lean`: (ii) persists from exponent `n ≥ 1` to larger ones, not from `0`; mathlib's `range_localizedMap_eq_localized₀_range`, `ker_localizedMap_eq_localized₀_ker` and `Submodule.eq_top_of_isLocalized₀_span` glue; the `A_r`-linear map is `extendScalarsOfIsLocalization`, whose powers agree pointwise with those of the `A`-linear map by `rfl`); XIV 2.13, (i) ⇒ (iv) for reduced `A` and free summands (`ExposeXIV/FittingCharpoly.lean`; mathlib's `IsNilpotent.charpoly_eq_X_pow_finrank` asks for a domain, and there is no `IsReduced A[X]` instance, so the coefficients are killed one by one with `Polynomial.isNilpotent_iff`); IX 2.11 (i) with the partition (`ExposeIX/Subgroups.lean`: the sets `S_N = {t | H_t = D(M/N)_t}` are disjoint because `D(M/N)_s ⊆ D(M/N')_s` gives `N' ≤ N`, by the point of `D(M/N)` over `Spec κ(s)[M/N]` with the canonical character, carried through `FibreLE` by `pointsMulEquiv`; the diagonalizability over `S_N` was split off from `exists_isClopen_isDiagonalizable` as `isDiagonalizable_of_forall_fibreEq`; (ii) for quasi-compact or locally connected `S` from a topological lemma, `exists_isClopen_partition`, with mathlib's `disjointed` and `disjointedRec` for the finite case; `𝒫` cannot be an identifier, it is the power-set notation); XXI 4.2, the `w_k` are distinct (`RankTwoDihedral.lean`: mathlib has no `orderOf` or determinant for reflections; the coefficients `wc` of `w_k(x) - x` on `α^*`, `β^*` mirror `seqW`, are unique as `4 - pq ≠ 0`, and their values at `α^*`, `β^*` separate the `w_k` by `decide`, which the kernel does in seconds even for `G₂`); XXIII 1.5 (`ExposeXXI/PinnedRootData.lean`: `PMorphism.comp`, `PMorphism.id`, `IsPinned`; the root bijection of a `PMorphism` goes from `Q` to `P`, so SGA's `d(Δ) = Δ'` is `indexEquiv '' Δ' = Δ`); IX 4.1, the converse (`ExposeIX/SchematicDensity.lean`: SGA's closed-subscheme definition gives the separated form through the equalizer `pullback.snd (diagonal y) (lift u v)`, and that form gives ours with `Y = 𝔸¹_ℤ` via `AffineSpace.toSpecMvPolyIntEquiv`; `eqToHom` transport along `U.ι ''ᵁ ⊤ = U` is handled by a lemma with free opens and `subst`); XI 1.11 for schemes (`ExposeXI/HenselianSections.lean`: 1.10 gives an étale subscheme through `x`, an elementary étale neighbourhood, and Stacks' `EtaleNeighborhood.exists_section_of_henselian` a section; that `x` is closed in its fibre comes from `isClosed_singleton_image_of_locallyOfFiniteType` applied to `asFiberHom`; the Stacks module `HenselianSection` had to be built first; uniqueness for `f` unramified at `x`: restrict to an open `U` where `f` is unramified, a section of `U → S` is an open immersion (Stacks 024T), and over a local base every open through the closed point is everything, so one section factors through the other by a section of `𝟙`); XI 1.3 (i) c), 1.3 (ii), 1.4 (ii) (`ExposeXI/PointwiseCriteria.lean`: Stacks' `unramifiedAt_tfae`, `etaleAt_tfae`; `List.TFAE.out` counts from 1); IX 6.3 (from VI_B 2.5 (ii) applied to `K → 𝟙`); XXI 3.6.9 (ii) end, walls and faces of a
Weyl chamber (`WeylChamberWalls`: the simple roots are `ℝ`-independent forms on `M →ₗ[ℤ] ℝ` by
mathlib's `linearIndependent_algebraMap_comp_iff` on integer coordinates; the topology is taken as
instance arguments, so no choice is needed);
VIII 6.2 a) converse over an artinian base (`ArtinianEssentiallyFree`: mathlib's `linearIndependent_of_flat`
needs no finiteness, so a lifted basis of `k ⊗ M` works; for a non-local base, each point is open
and `Spec A_s → {s}` is used. Pitfall: `IsZariskiLocalAtTarget @Flat` and
`HasOfPostcompProperty @Flat @IsOpenImmersion` are not found by instance search, because the
instances go through `HasRingHomProperty P Q` with `Q` not determined by `P`; write
`HasRingHomProperty.instIsZariskiLocalAtTarget @Flat (Q := RingHom.Flat)`); SGA 4 I 9.13.1 (`FilteredSubcategories`), IV 4.7.4
sufficiency, Vbis 4.1.2 for modules (Stacks 09V5); SGA 2 IV.4.3 functor form.

SGA 4 I 9.11.2 is in `AccessibleFromFamilies.lean`, as SGA's argument for any strict epimorphic
family (`EffectiveEpiFamily`) with at most `π` members and `π`-preaccessible fibre products. The second
assertion of 9.11 is there too (`exists_isAccessibleObject`): the family comes from sieves. The
coprojections of a colimit are effective epimorphic; by c) their sieve covers for the canonical
topology; pull back along `u`, bind with the covers by objects of `C` (II 2.5 is the transitivity
axiom of the canonical topology; mathlib's family-level transitivity is only for finite families),
and read the result back as a family with `Sieve.effectiveEpimorphic_family`. Pitfall: in
`Presieve.bind` the components are `(Y, g : Z ⟶ Y, f : Y ⟶ X, H : S f, R H g, g ≫ f = h)`, the small
arrow first.

Next in SGA 4 I §9 (`AccessibleFunctors`, `AccessibleLimits`): 9.10 (preaccessible variants), 9.13 itself (needs
disjoint universal sums), 9.18 on (`Ind(C)_π`); 9.11, 9.11.2, 9.12–9.17 are done (2026-12-08). Note
that SGA's "accessible" (ordered sets large compared to `π`) is not mathlib's (`κ`-filtered categories, `κ` regular);
a bridge one way is done (`AccessibleTopoi`: an ordered set large compared to `π` is `κ`-filtered for regular
`κ ≤ π`, so mathlib-accessible implies SGA-accessible), which gives 9.11.3 for sheaf topoi.
1.2.3 and 1.2.5 for a root datum are now in `RationalDuality.lean` (instances at `rationalRootPairing P`); 7.3.2 for
simply connected data as an isomorphism of the data in `CartanSimplyConnected.lean` (transpose of the dual statement).
Next (2026-12-08, updated), sized but not started:
- SGA 4 V 4.5 with families: a Čech nerve for a family `(K_i → K)`, and its comparison with the
  nerve of `∐ K_i → K` (sums are disjoint and universal in a topos).
- SGA 4 IV 7.2.1–7.2.4: `B_G` for a group `G` of a topos `E`, and `Points(B_G)` in terms of
  `Points(E)`; the punctual case is `ClassifyingToposPoints`.
  L, not M: `B_G` over a topos needs the category of `G`-objects to be a topos, which mathlib lacks.
- SGA 3 VI_A 0.4 (translations depend only on the point) and the second half of 0.4.1: via
  `G ⊗_A k`, where two `k`-points with the same image are equal (`κ(g) = k`).
- SGA 3 VII_A 2.4 (i): the mirror of (ii) for right-invariant operators; without a co-opposite
  bialgebra in mathlib, about 150 lines repeated.
- SGA 3 VI_B 5.8.2 needs VI_A 2.6.6 (fibres only quasi-separated). Earlier notes on 2.6.4: `C⁰U` open and equal to the union of the components whose generic point
  is in `U`; it unlocks VI_B 5.4 (ii) and 5.8.2. SGA's proof: perfect base field, reduced, the
  orbit map `h ↦ h z` flat at the generic points (2.5.3, `OrbitMapFlat`). Also needs 2.6.1
  (`C⁰` geometrically irreducible), also open. Tools already there (`HomogeneousSpaces`): for a
  rational point `x` over a field `K`, `orbitMap G x` is surjective and universally open and the
  orbit is open (`surjective_orbitMap`, `universallyOpen_orbitMap`, `isOpen_orbit`). Plan: base
  change to `K = κ(z)` so that `z` is rational, show that `C⁰_K · z` meets `U_K` (its generic
  point maps to a generic point of the component, by openness), and descend with
  `pullback.fst` surjective.
- SGA 3 XVII 5.8.2 (i) (reductive lift; base change to `k̄`), B.2.1 (i) (needs a Hopf algebra
  structure on `R[T]` with `T` primitive, missing in mathlib), 3.11 (`μ_n ≅ ℤ/n` over `k` with the
  roots of unity), 4.4.1.
- SGA 3 II 4.4.2 needs `V(E)`, `W(E)` as presheaves of modules on the site (`AffOver.W` is only
  on affine schemes over `Spec R`, and `SquareZero` only on `Over S`).
- SGA 3 VI_B 7.1 (iii') and 7.2 (v): fibrewise arguments over residue fields (`C_z` closed in `G_z`
  by VI_A 0.5.2 over `κ(z)`), or points of `X` over the unit that are not rational.
- SGA 4 I 7.5.3: SGA's "one sees at once" needs `P` separating, which "generating for strict
  monomorphisms" gives only with equalizers; check this before formalizing.
- Small items checked and found larger than their size in the notes: SGA 4 I 5.4 (3) (cannot be
  stated literally: `yoneda.obj` is not provably injective on objects), SGA 4 X.1 for infinite sums
  (Stacks has the cohomology of finite disjoint unions only), SGA 4 Vbis 4.1.2 for abelian sheaves
  (needs stalks as inverse images to a point in the derived category), SGA 3 XI 3.12 b) "of finite
  presentation" (needs finite presentation as preservation of filtered colimits).

## Handoff (2026-12-08, second stretch)

New files (all in their barrels): SGA 3 `ExposeXVII/{UnipotentLiePAlgebras, DiagonalizableRootsOfUnity,
AbelianLiePAlgebraDecomposition, SquareZeroCharacters, MultiplicativeLieAlgebra, UnipotentLifting,
FrobeniusTwist, ComoduleInvariants}`, `ExposeII/{InvariantProducts, LieStabilizers, FreeTangentVectors,
LieExactSequences}`, `ExposeI/{RootsOfUnityCharP, DiagonalizableProducts}`, `ExposeVIIA/InfinitesimalGroups`;
SGA 4 `ExposeV/CechResolution`.

Changed files that others use:
- `Foundations/GroupScheme/ClosedCondition`: new class `Module.QuasiFree` (instance from
  `Module.Projective`); `forall_tmul_eq_zero_iff`, `toRingHom_specMap_eq_zero_of_mem_coeffIdeal`,
  `forall_toRingHom_fst_eq_zero_iff` now assume it; new `IsCoveredByQuasiFree`,
  `exists_ideal_factors_iff_of_isCoveredByQuasiFree`; `exists_ideal_factors_iff` unchanged in
  statement.
- `SGA3/ExposeVIII/EssentiallyFree`: `exists_localRepresentation` takes `IsCoveredByQuasiFree`; new
  `IsEssentiallyQuasiFree`, `exists_closed_factors_iff_of_isEssentiallyQuasiFree`;
  `exists_closed_factors_iff` unchanged in statement. `QuasiFree`: `isQuasiFree_iff`.
- `SGA4/ExposeIV/OpenEmbeddings` (9.2.6), `SGA3/ExposeVIA/ReducedSmooth` (1.3.1 (1) at closed points),
  `SGA3/ExposeVIB/IdentityComponent` (3.2 (ii) b)), `SGA3/ExposeXI/PointwiseCriteria` (an alias),
  `SGA3/ExposeVIIA/Frobenius` (4.1.1, first half; docstring corrected).

Checks: `lake build SGA` (38619 jobs, with everything above); CheckSGA3 9481 and CheckSGA4 7125,
both after all of it.

## Handoff (2026-12-08, third stretch)

New files (all in their barrels): SGA 1 `ExposeIII/ExtensionTangentSheafLocal`; SGA 3
`ExposeII/{GoodExactSequences, GoodInvariants, DiagonalizableLie}`, `ExposeIX/CharacterCriterionSchemes`,
`ExposeVIB/CharacteristicNeutral`, `ExposeVIA/ArtinianTranslations`; SGA 4
`ExposeIV/LocalizationSquareEquivalence`. Changed: `ExposeVIB/HomogeneousQuasiCompact` (5.4 (ii) over
any base) and docstrings of `ExposeII/{Examples, InvariantProducts}`,
`ExposeIX/CharacterCriterion`, `ExposeVIB/CharacteristicSubgroups`, `SGA4/ExposeIV/LocalizationSquare`.

Not done, with the reason (see the Next list above): VI_B 5.8.2 (VI_A 2.6.6 for schemes not locally
of finite type), VI_B 7.1 (iii'), 7.2 (v), II 4.1.1.2 b), II 4.4.1 (i) (the `SquareZero` framework
does not describe `O(I(T, M))`), II 4.4.2, VII_A 4.1.4 c), d), VII_A 7.3–7.5, SGA 4 I 7.5.3, IV 9.2.7
for all topoi (needs the lattice of subtopoi of a general topos), V 4.5 with families.

Checks (end of the third stretch): `lake build SGA` (38629 jobs); CheckSGA3 9585; CheckSGA4 7144.

## Handoff (2026-12-08, fourth stretch)

New files (all in their barrels): SGA 3 `ExposeVIA/{ImageComponents, CharacteristicNeutral,
DimensionFormula, HomogeneousSpaceDimension}`, `ExposeVIB/{IdentityComponentIdempotent,
GeneratedSubgroupsImmersion}`, `ExposeVIIA/{FrobeniusAdditive, FrobeniusAffine}`,
`ExposeVIII/LocallyDiagonalizableReflexive`, `ExposeXI/{CentralizerQuasiAffine,
SubgroupRigidityLocus}`, `ExposeXIX/TorusTypeDimension`, `ExposeXVII/{UnipotentExtensions,
KummerHomomorphisms, AdditiveLieAlgebra}`, `ExposeXXI/MorphismFactorization`,
`ExposeVIIA/HeightOneSchemes`, `ExposeVIB/GlobalSectionsFlat`; SGA 4 `ExposeVI/ClassifyingTopos`; Foundations
`GroupScheme/{GroupFunctorDualMap, GroupFunctorDualLocal}`. Changed: `ExposeVIB/IdentityComponent`
(3.2 (ii) b) now through `image_neutralLocus_eq_of_subset_of_fibres`), docstrings of
`ExposeVIII/{Biduality, Torsors}`, `ExposeVIA/HomogeneousSpaces`, `ExposeXVII/UnipotentSeries`.

The largest pieces: VI_A 2.5.2 (b) and 2.5.4 (ii) (dimension formulas, from Stacks' generic dimension
formula 0DS4 at a rational point, translation, and descent from `k̄`), VIII 1.4 for locally
diagonalizable groups (`D` commutes with `Over.map`, then Zariski gluing).

Also sized and not done: VIII 3.4 a) for `G` not of finite type (the IX and XI kernel lemmas
have the finite-type group as source; here it is the target: needs the local form `u = D(u')` for
scheme homomorphisms through `yonedaGrpDiagonalizableGroupIso`, then `kernel_of_exact` on a common
open); VI_B 12.8, the injectivity `Γ(X)/π → Γ(X_s)` (needs `U_s = Spec(A/πA)` for affine `U` and
gluing).

Not done, with the reason: VI_A 2.6.6 (ii) (`C` as a scheme over the algebraic closure of `k` in
`κ(η)`); VI_B 1.3.1.1 (SGA's proof needs rational closed points, which only exist once `G` is known
to be locally of finite type); VI_B 7.1 (iii') over a base (group structure on `C_z` over `κ(z)`);
IX 5.3 bis "closed"; IX 6.6.1 for finitely presented `G` (needs IX 2.6, i.e. VIII 7.12); XXI 7.2.4
rest (connectivity argument for non-reduced data); XVII 3.10, 4.4.1 (need 3.11 b)); VIII 4.3 (the
graded algebra `⊕ L^{⊗n}`); SGA 4 V 1.11 for a ring `A` (free module sheaves), IV 9.2.7 for all topoi.

Then SGA 4 VI 1.33 (`ExposeVI/ClassifyingTopos`): in `B_G`, epimorphic families are the jointly
surjective ones, quasi-compact = finitely many orbits, quasi-separated = finite stabilizers. SGA's
criterion for quasi-compact morphisms ("`π₀(f)` has finite fibres") is false for infinite `G`:
`G_s → e` is a bijection on orbits, but its pullback along itself is `G × G`, with orbits `≅ G`.
The right criterion is that the fibres of `f` itself are finite (`quasiCompactArrow_iff`). The
pullbacks are computed through `Action.forget`, which preserves limits, and
`PullbackCone.IsLimit.equivPullbackObj`.
The last paragraph of 1.33: a filtered colimit of `G`-sets with finite stabilizers has locally
finite stabilizers (`Types.FilteredColimit.isColimit_eq_iff'` through `Action.forget`, one
coequalizer per element of the finite set); the final object is such a colimit iff `G` is
locally finite (`⇐`: the cocone of the `G / K` over the directed set of finite subgroups, checked
by hand to be a colimit). For any object (`isFilteredColimitOfCoherent_iff`): the index is
`Finset (orbits × G)`, `T ↦ ∐_{q ∈ T} G / K_T(q)` with `K_T(q)` generated by the elements of `T`
over `q` that fix `q.out`; the colimit map sends `x` to `k⁻¹ • y_q` for any `k` with
`k • x = q.out`. Lean trouble: `(Action.ofMulAction G H).V` is not reducibly `H`, so anonymous
constructors and `ext ⟨q, c⟩` fail; name the type (`StageType`) and use `change … at p`.
Also: `B_G` is locally noetherian, noetherian iff `G` is finite, and satisfies the conditions of
1.25 iff `G` is locally finite (`hasCoherentCokernels_iff`). For the last one, a general bridge in
`CoherentIndObjects`: `Ind(P) → E` is essentially surjective iff every object is a filtered colimit
of objects of `P` (`essSurj_indExtend_iff`). (`List.TFAE.out` is 1-indexed.)

SGA 3 IV 5.2.6 (`injective_of_ker_eq`, appended to `ExposeIV/SheafGroupQuotients`): if `K = ker f`,
the map `G / K ⟶ L` is injective on sections (two lifts, then `eq_of_forall_lift` twice).

SGA 3 XVII B.2.1 (i) (`ExposeXVII/AdditiveLieAlgebra`): a bialgebra structure on `R[X]` with `X`
primitive (`gaBialgebra`, `Bialgebra.ofAlgHom`; a local instance, since mathlib has none on
`R[X]`); `Lie(𝔾_a)` free of rank one; `X^(p) = 0` by computing all convolution powers on `X ^ n`;
`α_p` as `Bialgebra.Quotient` by `(X ^ p)`, a coideal in characteristic `p`. Lean notes: `⊗ₜ` binds
tighter than `^`; `if_pos`/`if_neg` are deprecated for `ite_eq_left`/`ite_eq_right`; `ext` on maps
out of an ideal quotient times out, use `LinearMap.ext` and `Ideal.Quotient.mk_surjective`.

SGA 3 VII_A 4.1.1, the second half (`Frobenius`): `Fr_{X_T/T}` is the base change of `Fr_{X/S}`.
Proving it through `frobeniusTwistBaseChangeIso` failed (the iso is `Over.pullbackComp`, i.e.
`conjugateIsoEquiv`, and an `eqToIso` of functors; `simp` on its components ends in a kernel
timeout). Instead an explicit `pullback.map` `(X_T)^(p/T) ⟶ X^(p/S)`, whose square over `t` is
cartesian by pasting (`IsPullback.of_right`), and `Fr_T ≫ π = pr ≫ Fr_S` by `pullback.hom_ext`.

SGA 3 VII_A 8.1.2 for group schemes (`ExposeVIIA/HeightOneSchemes`): `Fr_{G/S} = 1` iff the
absolute Frobenius of `G` is `G → S → S → G` (through `GroupScheme.pointsMulEquiv`, a monoid
isomorphism, and `relativeFrobenius_fst`); for `Spec B` over a field this is `b ^ p = ε(b) ^ p`,
i.e. `f ^ p = 0` on the augmentation ideal; then `exists_specGrp_iso` and
`exists_bialgEquiv_of_field`. Lean notes: `Functions P` needs `attribute [local instance]
hopfAlgebra`; to move `HasHeightLEOne` along `(Grp.forget _).mapIso e`, type it as
`G.X ≅ H.X` first, or the `GrpObj` instance is not found.

SGA 3 VI_B 12.8 (`ExposeVIB/GlobalSectionsFlat`): for `X` flat over `Spec R`, `R` a domain, `Γ(X)`
is torsion-free (each `Γ(U)`, `U` affine, is flat over `R` by `HasRingHomProperty.appLE`, then
germs); so flat over a Bezout domain (`flat_iff_torsion_eq_bot_of_isBezout`). No qcqs needed.

SGA 4 IV 9.6, the last sentence in SGA's words (`GluingSheaf`): `σ : F → Pro(U)` is a sheaf with
values in `Pro(U)°` (mathlib's `Presheaf.IsSheaf` of `σ.op`) iff the presheaves `Y ↦ Hom(σY, X)`,
`X ∈ U`, are sheaves (`isSheaf_op_iff`: a pro-object is a cofiltered limit of objects of `U`,
`Ind.exists_isColimit` taken opposite, and sheaves are closed under limits,
`ObjectProperty.prop_of_isLimit`). Row 9.6 is deleted from the open items.

SGA 3 XVII 7.2.2 ii) (`ExposeXVII/AlphaMuHom`): over `R` of characteristic `p` with `ε ≠ 0`,
`ε² = 0`, `[n] ↦ 1 + nεX` is a nontrivial bialgebra map `R[ℤ/p] → R[X]/(X ^ p)`, i.e. a nontrivial
`α_p → μ_p`. Lean notes: `AddMonoidAlgebra.lift R A M` takes the target before the group;
`AddMonoidAlgebra.algHom_ext` also wants agreement on scalars (`Subsingleton.elim`).

SGA 3 XVII 3.10 i) ⇔ i bis) (`ExposeXVII/MultiplicativeSubgroups`): from IX 6.8
(`exists_factorization`: `u = q ≫ w` with `w` of trivial kernel, hence mono), over any locally
noetherian base, for `G` separated. Lean: `GrpObj.inv_comp`, `MonObj.one_comp` need `IsMonHom`.

Also 3.10 ii) ⇔ ii bis) for the points (`forall_pow_prime_eq_one_iff`, Cauchy).

SGA 3 XVII 3.11 b) (`ExposeXVII/MuPHomomorphisms`), for `G = Spec B` over a field: `Hom(μ_p, G)` is
the set of point derivations `D` of `B` with `D^p = D` (convolution). Chain: `μ_p = Spec k[ℤ/p]`
has `f ^ p = ε(f) ^ p` (Frobenius on the group algebra), so `exists_bialgEquiv_of_field` gives
`μ_p ≅ G_p(L)`, `L = Lie(μ_p)`; `homEquivLie`; and `L ≅ k` through `pointDerivationEquiv`,
`diagonalizablePointDerivationsEquiv`, `muAddHomEquiv`, with `e^(p) = e` from `unitForm_pow` and
`convPow_charDerivation` (`unitForm` is injective). A rank-one lemma (`plieHomEquivOfRankOne`)
does the last step. Lean: `diagonalizablePointDerivationsEquiv` takes `R`, `M` explicitly.

Also `subsingleton_hom_muP_iff`: all `μ_p → G` trivial iff `X^(p) = X ⇒ X = 0` (the Lie
condition of 3.10), from the equivalence (both sides have a trivial element).

SGA 4 IV 5.8.1 for the punctual topos (`ExposeIV/ClassifyingSlice`): the fibre over the base point
`(B_G)/(G/H) ⥤ B_H` is faithful, full (`x ↦ a • φ(a⁻¹ • x)`, independent of the lift `a`), and
essentially surjective (the induced `G ×^H Y`, a quotient of `G × Y` by `h • (g, y) = (g h⁻¹, h y)`
on a type synonym `IndPair`, to avoid the `Prod` action instance). Lean: `Quotient.lift'` does not
exist, use `Quotient.liftOn'`; membership proofs inside subtypes block `rw`, use a congruence lemma
(`phi_congr`).
Also IV 8.4.3 for the punctual topos: a subobject of the final object of `B_G` is initial or all
of it, and the two differ (`nonempty_isInitial_or_isIso`, `not_isInitial_of_isTerminal`).
And 5.8.2 on inverse images (`fibreProdIso`): products in `B_G` are computed through
`isLimitMapConeBinaryFanEquiv (Action.forget _ G)`.

SGA 4 IV 4.5 for ordinary groups (`ExposeIV/ClassifyingMorphisms`): `B_u : B_G → B_H` with inverse
image `Action.res` and direct image an explicit coinduction (`Adjunction.mkOfHomEquiv`); left
exactness from `Action.preservesLimitsOfShape_of_preserves` (needs the import
`Mathlib.CategoryTheory.Action.Limits`). Lean: on `(Action.res u).obj X` the `H`-action is not found;
cast with `show X.V from x`.
Then induction `H ×^G X` ⊣ restriction (`indResAdjunction`): `B_u` is essential. A `def` whose body does
not mention `u` drops it as an argument: `IndPairU (_ : G →* H) X`.

Checks: `lake build SGA` (38657 jobs); CheckSGA3 9844 and CheckSGA4 7369 (2026-12-08, after
everything above).

SGA 3 XVIII 2.1 (`ExposeXVIII/DeterminedOnSubsets`, new exposé directory and barrel, in `SGA.lean`):
homomorphisms of presheaves of groups agreeing on `U` with `U × U → G` locally surjective are equal.
SGA 3 XIII 4.8 a), last sentence (`rank_eq_and_exists_isRegular_baseChange_iff`, in
`ExposeXIII/CartanSubalgebrasOfSubalgebras`): condition (iii) is invariant under extension of an
infinite field, from `rank_baseChange`, `isRegular_baseChange`, `exists_isRegular_of_baseChange`.
SGA 4 VI 1.6.1 (`ExposeVI/EtaleSpaces`, new file): a sheaf of sets on a space is quasi-compact iff
its étalé space (mathlib's `TopCat.Presheaf.EtaleSpace`, new in mathlib) is compact. Direct, not via
IV 5.7: sections `s i` over `U i` give an epimorphic family `ε(U i) → F` iff every germ is a germ of
some `s i` (one way: test against the sheaf of all `Prop`-valued functions, `presheafToTypes`; the
other: `section_ext` and `stalkFunctor_map_germ_apply`), then Alexander's subbasis theorem
(`compactSpace_generateFrom'`). `isOpen_generateFrom_of_mem` needs `apply`, not a term: the
expected type has the instance, not `generateFrom`.
Checks: `lake build SGA` (38660 jobs); `#print axioms`.
SGA 4 VI 8.3.11 (`ExposeVI/LimitIsomorphisms`, new file): a vertical `m` with `Q(m)` invertible has
`ℓ^*(m)` invertible for some `ℓ`. Shorter than SGA's diagram: one fraction for `Q(m)⁻¹`
(`Localization.exists_rightFraction`, `MorphismProperty.map_eq_iff_precomp`) gives a section `σ` of
`ℓ^*(m)` built with `IsCartesian.map` twice; `Q(σ)` is invertible, so a second `σ'` for `σ` makes
`ℓ'^*(σ)` a two-sided inverse; then `comparisonNatIso`. Lean: with `open Functor`, `Functor.map_id`
and `Functor.comp_map` are the monad lemmas; write `F.map_id` or `CategoryTheory.Functor.comp_map`.
`rcases X with ⟨X, rfl⟩` on the fibre object makes `p.map s'` the right arrow for the transports.
SGA 1 IV, the remark after 6.11, affine form (`ExposeIV/FlatStratification`, new file):
`exists_free_stratification`, `Spec A` (noetherian) is a finite disjoint union of `V(P) ∩ D(g)`
over which `(M/PM)_g` is free, `M` finite over a finitely generated `A`-algebra. Noetherian
induction (`WellFoundedGT.induction` on ideals) with the repo's generic freeness for `B/PB` over
`A/P`; the module `M/NM`, `N = PB • ⊤`, gets its `A/P`-structure by `Module.compHom`, and
`LinearEquiv.extendScalarsOfSurjective` with `Ideal.smul_restrictScalars` identifies it with
mathlib's `M ⧸ P • ⊤`. Instances need `Mathlib.Algebra.Module.Torsion.Basic` (the `A/P`-module
`M ⧸ P • ⊤`) and `Mathlib.RingTheory.Ideal.Over` (`Algebra (A/P) (B/PB)`).
SGA 3 III 0.7 c), affine, `I² = 0` (`ExposeIII/AutomorphismsSquareZero`, new file): b) is mathlib's
`derivationToSquareZeroEquivLift`; c) is `i(u ∘ D ∘ u⁻¹) = u ∘ i(D) ∘ u⁻¹`. The Leibniz rule of
the transported derivation needs `change` to the underlying values before `rw`.
SGA 3 XVII 7.2.2 ii) (`ExposeXVII/AlphaMuAutomorphism`, new file): for a bialgebra map
`χ : R[N] → A`, the twist `a ⊗ [n] ↦ a χ[n] ⊗ [n]` of `A ⊗ R[N]` is a bialgebra automorphism
(`BialgHom.ofAlgHom`, checked with `Algebra.TensorProduct.ext` and `AddMonoidAlgebra.algHom_ext`;
`comul (a ⊗ 1)` through `includeLeft`), inverse the twist by `χ ∘ (n ↦ -n)`
(`mapDomainBialgHom`, `BialgEquiv.ofBialgHom`). With `alphaMuChar` it moves `α_p` in `α_p × μ_p`.
Lean: `rw [← CoalgHomClass.map_comp_comul_apply χ]` does not match `↑χ x` (the `AlgHom` coercion);
state the needed `comul (χ x)` as a `have`, then `simp only [BialgHom.coe_toAlgHom]`. `AlphaP`
needs `attribute [local instance] gaBialgebra isCoideal_span_X_pow`.
For SGA 4 IV 5.7 (`Foundations/Topology/EtaleSpace`, new file): the étalé space of a presheaf of
sets has the germ sets as a topological basis (`IsTopologicalBasis` built from its three fields; the
instance is `generateFrom` of a set-builder, equal but not defeq to a `Set.range`), and its
projection is a local homeomorphism (`isLocalHomeomorph_iff_isOpenEmbedding_restrict`,
`IsOpenEmbedding.of_continuous_injective_isOpenMap`, `IsTopologicalBasis.isOpenMap_iff` on the
subtype basis from `IsInducing.isTopologicalBasis`).
SGA 3 VI_B 12.8, injectivity (`exists_mul_eq_of_appTop_eq_zero`, in `GlobalSectionsFlat`): `X_s` as
mathlib's `(ofIdealTop (span {π})).subscheme`, whose kernel on affine opens is the ideal
(`ker_subschemeι_app`, `ofIdealTop_ideal`); the local quotients glue (`existsUnique_gluing'`,
`eq_of_locally_eq'` over all affine opens, `iSup_affineOpens_eq_top`). Lean: `X.sheaf.1` shows up
as `X.sheaf.obj`, not type-correct at implicit transparency, so `rw` fails on it; state the glued
section with type `Γ(X, ⊤)` through `obtain ⟨g, hg, -⟩ : ∃! g : Γ(X, ⊤), … := …`, and `change` the
compatibility goal to `X.presheaf.map`. Restriction lemmas should take any `i : W ⟶ U`, not
`homOfLE h`.
Then `isPullback_zeroLocus`: `V(π) ⊂ X` is `X ×_S V(π)`, by the universal property of closed
immersions (`IsClosedImmersion.lift`, needs `Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion`),
with `ofIdealTop (span {x}) ≤ a.ker` when `a` kills `x` (`le_ofIdeals_iff` and naturality) and
`appTop` killed when it is on all affine opens. Mathlib has no formula for `IdealSheafData.comap`
along a general map, so this avoids it.
SGA 3 VI_A 1.1.1, parameters over an artinian base (`ExposeVIA/FlatParameters`, new file): first
EGA 0_IV 15.1.16 for a finite `B`-module `M` flat over `A` (`isWeaklyRegular_and_flat_of_fibre`), by
induction on the list, each step being SGA 1 IV.5.7 (`injective_and_flat_coker_iff`) through
`M ⊗_A k ≅ M/𝔪_A M` (`tensorQuotEquivQuotSMul`) and `QuotSMulTop r (M/𝔪M) ≅ (QuotSMulTop r M)/𝔪`;
then the lift of a system of parameters of the fibre is Stacks'
`exists_forall_mem_maximalIdeal_isRegular_map_ringKrullDim_quotient_eq_zero` (module
`StacksFrontier.RingTheory.CohenMacaulay.MaximalRegularSequence`, not built before: built with
`lake build` of that module), and `√(a) = 𝔪_B` because `𝔪_A B` is nilpotent. Lean: write
`RingTheory.Sequence.isWeaklyRegular_cons_iff M r rs` (the module is explicit there, and an
unqualified name finds another lemma); a statement mentioning `IsCohenMacaulayLocalRing (B ⧸ I)`
needs the `IsLocalRing (B ⧸ I)` instance before the statement, so it is a named instance.
Then `exists_isRegular_flat_quotient`: `dim B = d` from mathlib's
`ringKrullDim_add_length_eq_ringKrullDim_of_isRegular` and `B/(a)` artinian (Stacks
`isArtinianRing_quotient_of_radical_isMaximal`).
And `exists_isRegular_finite_free_quotient`: `B/(a)` finite free over `A` if the residue field of `B`
is finite over `A` (`IsSemiprimaryRing.finite_of_isArtinian`, `Module.free_of_flat_of_isLocalRing`;
`Ring.jacobson` is `Ideal.jacobson ⊥` by `Ideal.jacobson_bot`; `ResidueField B` is not reducibly
`B ⧸ maximalIdeal B`, so pass the instance with `inferInstanceAs`).
SGA 4 IV 5.7 (`ExposeIV/EtaleSlices`, new file): `Top(X)/F ≃ Top(X')` for the étalé space `X'` of a
sheaf `F`. III.5.4 for presheaves was already there (`ExposeIII.localizedEquivalence`); the functor
`C/F ⥤ Ouv(X')`, `(U, s) ↦ germs of s`, is a dense subsite (`IsDenseSubsite` from fullness,
`IsCoverDense` and `functorPushforward_mem_iff`, all short), and mathlib's
`Functor.IsDenseSubsite.sheafEquiv` does the rest (call it with `(G := …)` and `(K := …)` named:
its first explicit argument is `J`). The site `C/F` is `CostructuredArrow yoneda F`; restrictions
of sections through `yonedaEquiv_naturality` and `CostructuredArrow.w`. About 150 lines.
Checks: `lake build SGA` (38668 jobs); `#print axioms`.
SGA 3 VI_A 1.1.1 for the group scheme (`ExposeVIA/FlatParametersGroups`): the fibre's local ring is
`𝒪_{G,x}/𝔪_s` (`Foundations/FiberStalk`, `ker_fiberι_stalkMap`, adapted from Stacks' private
`fiber_stalkMap_ker`, which sits behind the Chow imports; listed in COPYRIGHT.md; needs
`maxHeartbeats 1000000` for one step). The stalk of `Spec A` is artinian
(`IsArtinianRing.localization_artinian` with `StructureSheaf.IsLocalization.to_stalk`). Lean: a
statement over the point `x` that is proved at `fiberι (f x) (asFiber x)` cannot be moved by `rw`
(instances in the statement depend on the point): prove it for any `y` with `hy : fiberι s x' = y`
and `subst hy`. Checks: `lake build SGA` (38670 jobs); `#print axioms`.
Then the closed points: `B/(a)` finite free over `𝒪_{Spec A,s}` (`exists_isRegular_finite_free_quotient_of_grp`):
`κ(x)` is finite over the Jacobson ring `A` (`finite_baseToResidue`, Nullstellensatz, after Stacks'
field version with `evaluation_surjective`), and over the stalk by `of_restrictScalars_finite`; the
scalar tower `A → 𝒪_{Spec A,s} → κ(x)` from `Spec.algebraMap_stalkIso_inv` and `germ_stalkMap`.
VI_A 1.1.1 is then fully proved.
Checks: CheckSGA1 75443 (with foundations), CheckSGA3 9951, CheckSGA4 7403 (2026-12-08/09, after
everything above except XI 1.6 and the closed-point part of VI_A 1.1.1); `lake build SGA` (38671
jobs); `#print axioms` for those two.
SGA 3 XIV 2.2–2.3 for finite projective Lie algebras (`ExposeXIV/StrictlyLocallyNilpotent`, new
file): strict nilpotence read at the localizations at primes (free there:
`Module.free_of_flat_of_isLocalRing`, import `Mathlib.RingTheory.LocalRing.Module`). The fibres of
`L_p` are fibres of `L` by two Lie isomorphisms built here (mathlib has none): cancelling a base
change, and base change along an algebra isomorphism; `κ(q ∩ A) ≅ κ(q)` is mathlib's
`ResidueField.mapₐ`, bijective by `surjectiveOnStalks_of_isLocalization`. Nilpotence moves along
`LieEquiv.nilpotent_iff_equiv_nilpotent`. `lake build SGA` (38672 jobs); `#print axioms`.
SGA 3 VII_A 2.4 (i) (`ExposeVIIA/RightInvariantOperators`, new file): the mirror of 2.4 (ii),
`(d ⊗ id) ∘ Δ`, right invariance by coassociativity through `(TensorProduct.assoc).symm`, and
`T'_{de} = T'_e T'_d`. mathlib has `Coalgebra.sum_counit_smul` (`∑ ε(a₁) a₂ = a`) but not the mirror;
derived from `lTensor_counit_comul`. `lake build SGA` (38673 jobs); `#print axioms`.
SGA 3 III 1.2.4 (ii), (iii) and 2.1 (ii), (iii) (`Foundations/GroupScheme/HomLiftingSets`,
`ExposeIII/HomomorphismLiftingSets`, new files): `HomLiftingData` already had twists, differences
and conjugates; packaged as bijections `E ≃ Z¹`, `E/conj ≃ H¹`, conjugates `≃ Γ(M)/H⁰` (`H⁰` as the
invariant global sections), then composed with `GModuleComparison.cocyclesEquiv` and
`lie_cohomologyEquiv` for `Z¹(Y₀, L₀)`, `H¹(Y₀, L₀)`; `Γ(L)/H⁰ ≃ Γ(L₀)/H⁰` from
`GModuleComparison.equiv hΦ 0` (good comparisons are bijective in degree `0` too) and
`zeroCochainEquiv` (`Γ(M) ≃ C⁰`, with `H⁰ = Z⁰`). `lake build SGA` (38675 jobs); `#print axioms`.
SGA 3 VI_B 6.1, 6.1.1 (`ExposeVIB/Transporters`, new file): transporters for group functors
`Cᵒᵖ ⥤ GrpCat`, objectwise as in `GroupFunctor` ("after every base change `U → U'`"). The helper
`conjAlong f g x = g|_V x g|_V⁻¹` with `conjAlong_mul`, `conjAlong_inv_conjAlong` keeps the group
algebra out of the proofs (`group` needs `Mathlib.Tactic.Group`). Base change as in
`mem_normalizer_over_obj`; its `overHom` is private, so `overHomOf` repeats it. 38676 jobs; axioms.
SGA 4 I 7.5.3 (`ExposeI/EffectiveFamilyQuotients`, new file): I first proved it with equalizers
by detecting the equalizer of `X_i ×_{X'} X_j ⇉ X''` with `P`, then saw that
`isSeparating_of_detectsStrictMono [HasEqualizers E]` already makes it a corollary of 7.5.2 (and
for all strict quotients, not only effective ones). Kept the two corollaries. The open case (no
kernels): SGA's argument needs intersections of strict subobjects of `X_i × X_j`. I did not find a
counterexample; posets don't give one (there strict monos are isomorphisms).
SGA 3 VII_A 2.3 (`ExposeVIIA/TranslationInvariance`, new file): translations of `G_T` by points
`g : H →ₐ T` as maps on `H ⊗ T` (no `T`-module instance on the right factor; I used
`(mulRight t).lTensor H` instead of `t •`). Right-invariant iff commuting with all of them; the
converse at `T = H`, `g = id`. Universe: `T` must live in `H`'s universe for that step.
SGA 3 XIV 2.5, quasi-regular sections (`ExposeXIV/QuasiRegularSections`, new) with
`Foundations/LieAlgebra/RankEquiv` (new): rank and regularity are invariant under Lie isomorphisms,
via `polyCharpolyAux_conj` (the matrices of `φ` and of its transport agree in transported bases:
`Basis.end_repr_apply`, `toMatrix_apply`, `Basis.map_repr`). `polyCharpoly_eq_of_basis` unfolds
`polyCharpolyAux`, so `unfold ... at this` before rewriting. Then fibres of `A' ⊗ L` are base changes
of fibres of `L` (`cancelBaseChangeLieEquiv` twice). `PrimeSpectrum.comap` no longer exists: build
`⟨q.asIdeal.comap f, Ideal.IsPrime.comap _⟩`.
Then XIV 2.4 and regular sections (`ExposeXIV/CartanSubalgebrasOverBase`, new): direct summand as
"range of an idempotent" (base change is then `baseChange_comp` and `range_baseChange_eq`), fibres
Cartan in XIII's sense. Key lemma `isCartanOverClosure_baseChange`: embed `K̄` in `K̄'`
(`IsAlgClosed.lift`), use `IsCartan.baseChange` over the infinite `K̄`, and identify the two
`K̄' ⊗ D` with `map_cancelBaseChange_baseChange` (via `baseChange_eq_span`, `baseChange_span`,
`map_span`). mathlib has no `LieSubalgebra` base change, no `Submodule.baseChange` of a map, no
base change of `LieEquiv`: all three are here. Coercions: state `map` lemmas with
`e.toLieHom.toLinearMap`, and give injectivity as `fun x y h ↦ e.injective h`. The converse
(`isCartanOverClosure_baseChange_iff`) is XIII's `isCartan_of_baseChange` over `K̄ ⊂ K̄'`; with it
the fibre condition descends along maps surjective on spectra. Open: descent of "direct summand".
`▸` fails through `let`-bound subalgebras: `rw ... at h'; exact h'` instead.
SGA 3 XVII 5.8.2 (i) (`exists_reductive_lift`, added to `ExposeXVII/UnipotentLifting`): the proof
of (ii) with the roles of the parts exchanged; perfect `k`, and "reductive" read as "no nonzero
unipotent element" (SGA: `𝔥_{k̄}` reductive, `k` arbitrary). The now-file's "XVII 5.8.2 ii)" in
Next was stale: (ii) was already done.
SGA 3 III 2.9 (ii) with one `H²` (`ExposeIII/FlatAutomorphismLift`, new): `exists_iso_lift` lifted
`u₀` and `u₀⁻¹`, so needed two vanishings. Now: a flat `A`, `φ : A → A` bijective mod nilpotent
`J` ⇒ bijective (Nakayama for onto; for into, `ker φ ⊆ J ker φ` by the equational criterion
`Module.Flat.isTrivialRelation_of_sum_smul_eq_zero`, which needed `(R := R) (M := A) (f := …)`
explicitly: the `SMul` from `Algebra` did not unify with the one from `Module`). From `u₀` iso to
`redMap φ` bijective: the inverse comes from `pointsMap (inv u₀)` at the universal point `red`,
with new `pointsMap_comp`, `pointsMap_id` (`pointsMap` needs `(R' := R ⧸ J)` explicitly).
SGA 3 VII_A 3.1 and 4.1.4 d) (`ExposeVIIA/CoalgebraPoints`, new): `Spec* U` with points written
concretely in `T ⊗ U` and `T ⊗ (U ⊗ U)` (`counitT`, `comulT`, `tmulT`) rather than as mathlib's
`IsGroupLikeElem T` in `(T ⊗ U) ⊗_T (T ⊗ U)`: then functoriality and base change are tensor
inductions. Base change via `cancelBaseChange` and `distribBaseChange`; mathlib's coalgebra
structure on `R' ⊗ U` has `comul r = 1 ⊗ r` on `R'` (`CommSemiring.comul_apply`), lemmas in
namespace `TensorProduct` (`TensorProduct.comul_tmul`). The Frobenius case needs two type synonyms
(`FrobTwist R p`, `AlgFrobTwist R p T`), with `p` as an explicit argument (else Lean drops it).
Morphisms in `Type` are wrapped now: `↾fun x ↦ …` (`open CategoryTheory`). SGA 4 audit: 7405.
SGA 3 XIV 2.4, fpqc descent (`ExposeXIV/CartanSubalgebrasDescent`, new): for `L` projective, a
complement of `A' ⊗ D` gives `A' ⊗ (L/D)` projective (`quotKerEquivOfSurjective`,
`quotientEquivOfIsCompl`, kernel from `lTensor_exact`), so `L/D` projective by Stacks
`Module.Projective.of_projective_tensorProduct` (05A9), and `L → L/D` splits. Importing that Stacks
file into `CartanSubalgebrasOverBase` broke an instance search there (`SMulCommClass Kp Kq Kq`), so
the descent is a separate file. 38684 jobs; axioms standard.
Toward XIV 2.6 (`Foundations/CommAlg/FibrewiseCriteria`, new): a matrix nilpotent in every
residue field is nilpotent (`charpoly M - Xⁿ` has nilpotent coefficients; Cayley–Hamilton), and an
endomorphism of a finite module surjective on every fibre is bijective (the cokernel has empty
support, `Module.mem_support_iff_nontrivial_residueField_tensorProduct`; then
`OrzechProperty.bijective_of_surjective_endomorphism`). 2.6 itself still needs the fibres of `D`
and of `L/D` identified with `D(p)` and `L(p)/D(p)`; plan in the XIV row. 38685 jobs.
Then XIV 2.6 itself (`ExposeXIV/RegularSectionsCartan`, new): no quotients needed. With `π` the
idempotent onto `D`: `ad(a) ∘ π` is nilpotent on every fibre (`D(p) = Nil(a(p))` by
`existsUnique_isCartanOverClosure`; `ker (ad^m) ≤ ker (ad^finrank)`), so nilpotent
(`isNilpotent_of_forall_residueField`, projective case via `exists_fin'` and a section); and
`(1-π) ad (1-π) + π` is surjective on every fibre (`AdInjective` from `isRegular_iff`, then
injective ⇒ surjective in finite dimension), so bijective. 38686 jobs; axioms standard.
XIV 2.7 (`lieSubalgebra_map_eq_self_iff`, same file): automorphisms preserve quasi-regular sections
and Cartan subalgebras (`lieEquivBaseChange` on fibres, `IsCartanOverClosure.map_lieEquiv`,
`baseChange_map_submodule`), then 2.6.
The criterion of 2.6 (`isRegularSection_iff`, same file): ⇐ shows `Nil(a)_K = Nil(a_K)`. One
inclusion uses that `Nil(a)` (the range of `π`, so finitely generated) is killed by one power of
`ad(a)` (`exists_pow_eq_zero_of_fg`); the other that the base change of the bijective
`idempotentQuotMap` is injective. Dot notation `hπ.baseChange` does not work for a lemma in the
`SGA…` namespace about `IsIdempotentElem`; named `isIdempotentElem_baseChange` instead.
XIV 2.5, descent of regular sections (`ExposeXIV/RegularSectionsDescent`, new): `Nil` commutes with
flat base change (`Module.Flat.lTensor_exact` on `ker (ad^n) → L → L`), then 2.6 over `A'` and
the descent of Cartan subalgebras. 38687 jobs; axioms standard.
XIV 2.13 (i) ⇒ (iv) for projective summands (`ExposeXIV/FittingLocalCharpoly`, new): no base
change of submodules; `M ≅ M' × M''` (`prodEquivOfIsCompl`), `A_p ⊗ M ≅ (A_p ⊗ M') × (A_p ⊗ M'')`
(`TensorProduct.prodRight`, needs `Mathlib.LinearAlgebra.TensorProduct.Prod`), all free over the
local `A_p` (`free_of_flat_of_isLocalRing`); `charpoly_prodMap` and `LinearEquiv.charpoly_conj`.
XIV 2.8 (`ExposeXIV/RegularSectionsLocal`, new): a regular element of `D(p)` (infinite `k(p)`) is,
up to a unit `s ∉ p`, the image of some `d ∈ D` (span induction; `IsFractionRing (A ⧸ p) k(p)`).
Openness: the cokernel `Q` of `(1-π) ad(d) (1-π) + π` has closed support (`Module.isClosed_support`)
not containing `p`, so a basic open `D(h)` avoids it; there the fibre map is onto, hence injective,
hence `AdInjective` (`mem_range_of_injective_idempotentQuotMap`), hence `d` regular. Over `A_h`,
`isRegular_fibre_baseChange_iff` and 2.6.
Audit: CheckSGA3 10275 declarations, standard axioms (2026-12-09). Build 38689 jobs.
XIV 2.9 (C₁) ⇒ (C₀) over an affine base (in `RegularSectionsLocal`): `rank L(s) = finrank D(s)`
(XIII `IsCartanOverClosure.finrank_eq`) `= finrank (k(s) ⊗ D)` (the inclusion has a retraction, so
stays injective) `= rankAtStalk D s` (`Module.rankAtStalk_eq`), locally constant
(`Module.isLocallyConstant_rankAtStalk`, `D` finitely presented and flat).
XIV 2.10, second assertion (`ExposeXIV/RegularLocus`, new): for `L` free, `a(s)` regular iff the
coefficient of index `rank L(s)` of `charpoly(ad a) ∈ A[X]` is not in `s` (`IsNilRegular` is defined
by that coefficient, and `LinearMap.charpoly_baseChange`); with (C₀) the set is locally `D(c)`. For
`L` projective: free over some `D(f) ∋ s` (`exists_free_localizedModule_powers` at the local ring,
then `LocalizedModule.equivTensorProduct`), and `localization_away_isOpenEmbedding`. No reduced base.
XIV 2.11 b) (in `RegularLocus`): lift a regular element of `L(s)` up to a unit (2.8's
`exists_smul_eq_one_tmul` with `N = ⊤`), its regular locus is open (2.10), take `D(h)`, apply (C₂)
over `A_h`. Trap: `exact hsub hmem` with `hsub : basicOpen h ⊆ {s | IsRegular …}` timed out at
`whnf`; going through `hsub' (t) (ht : h ∉ t.asIdeal) : IsRegular …` first fixed it.
XIV 2.9 (C₃) ⇒ (C₂) (`ExposeXIV/KillingPolynomialCondition`, new), `L` free with basis `b`: the
hypotheses are on `polyCharpoly (toEnd A L L) b` (coefficients `< r` zero, coefficient `r` nonzero
mod every prime). Fibres have rank `r` (`polyCharpoly_baseChange`, `le_natTrailingDegree`). For
quasi-regular `a` over `A'`, `charpoly(ad a) = X^r Q`, `Q(0)` a unit (`X_pow_dvd_iff`,
`X_dvd_sub_C`), `IsCoprime X Q` by `linear_combination`, then `sup_ker_aeval_eq_ker_aeval_mul_of_coprime`,
`disjoint_ker_aeval_of_isCoprime`, `Submodule.projection`; bijectivity on the complement by Orzech.
Traps: `LieRing (Module.End A L)` is not a global instance (needs
`attribute [local instance 100] LieRing.ofAssociativeRing`); `exact hrank _` at a comap point timed
out, give the point `⟨q.asIdeal.comap _, Ideal.IsPrime.comap _⟩` explicitly.
XIV 2.9 (C₀) ⇒ (C₃) for reduced `A` (same file): `rank L(s)` is the trailing degree of the mapped
`polyCharpoly` (`rank_fibre_eq_natTrailingDegree`); below it the coefficients vanish mod every
prime, so they are nilpotent (`nilpotent_iff_mem_prime`), so zero; at it, the coefficient is the
trailing coefficient of a monic polynomial. Hence over a reduced base with `L` free and constant
rank, quasi-regular implies regular after any base change (`isRegularSection_of_isReduced`).
XIV 2.13 (i) ⇒ (iv) on a basic open (`FittingLocalCharpoly`): the `A_p` proof now runs over any
reduced `B` over which `M`, `M'`, `M''` are free (`exists_charpoly_baseChange_eq_of_isCompl`); for
`B = A_f`, `Foundations/CommAlg/FreeAway` (new) gives `f` with both summands free: free over
`A_{f₁}` passes to `A_{f₁f₂}` by `Module.Free.tensor` and `cancelBaseChange`, with
`IsLocalization.Away.awayToAwayRight`/`Left` as the algebra map. `exists_free_away` moved there
from `RegularLocus` (there is also `AlgebraicGeometry.exists_free_away_of_projective`, in `ModuleCat`
form).
XIV 2.14 (under (C₃), Cartan subalgebras are strictly nilpotent), sized, not done: over `A_p`,
`L = D ⊕ C`; for the generic element `x` of `D` over `B = MvPolynomial ι_D A_p`,
`X^r ∣ χ_D(x) χ_{L/D}(x)` by (C₃), and `χ_D(x) = X^r` follows once `f = χ_{L/D}(x)(0)` is a
non-zero-divisor of `B`. `f` has a unit coefficient (at the closed point a regular element of the
Cartan subalgebra over `k̄` makes `ad` invertible on `L/D`), so McCoy's theorem would do it, but
Mathlib has McCoy only for `Polynomial` (`Polynomial.notMem_nonZeroDivisors_iff`), not for
`MvPolynomial`. About 300 lines with that.
McCoy for `MvPolynomial` is now in `Foundations/CommAlg/McCoy` (new): the set form for `R[X]`
(Mathlib's proof, with a set `T` in place of one polynomial), then induction on a finite set of
variables (`Fintype.induction_empty_option`, `optionEquivRight : MvPolynomial (Option σ) R ≃
MvPolynomial σ R[X]`): the set form is what makes the induction step work. Trap: `ext m` on
`MvPolynomial σ R[X]` also applies `Polynomial.ext`; use `MvPolynomial.ext _ _ fun m ↦ _`.
XIV 2.14 done for free `D` with a free complement (`ExposeXIV/CartanStrictlyNilpotent`, new), along
the plan above, with one change: `G(0)` need not be computed. At the point `a` (regular, with
`range(K ⊗ D → K ⊗ L) = Nil(a)`), `χ_D(a) = t^r` (`LinearMap.charpoly_eq_X_pow_iff`: every vector
is killed by a power of `ad a`), so the coefficient `r` of `χ_L(a) = t^r G(a)` is `G(0)(a)`; it is
not zero because `a` is regular. Only Killing polynomials are evaluated
(`LinearMap.polyCharpolyAux_map_aeval`), never the quotient part. `rank D = r` comes from
`finrank Nil(a) = rank` (XIII `isRegular_iff_finrank_nil`). The block step is a matrix computation
on `W × C` (`Matrix.charpoly_fromBlocks_zero₂₁`), with `B ⊗ L ≅ (B ⊗ D) × (B ⊗ C)`.
Then for any Cartan subalgebra (`isStrictlyLocallyNilpotent_of_isCartanSubalgebra`): at `A_p`,
(C₃) passes to `A_p` (residue field maps are injective), `D_p` and `ker π_p` are free, and
`A_p ⊗ D ≅ lieSubalgebraBaseChange A_p D` (`LieEquiv.ofBijective`); strict nilpotence moves along
Lie isomorphisms and changes of basis (`IsStrictlyNilpotent.of_lieEquiv`, from
`polyCharpolyAux_conj` and `polyCharpoly_coeff_eq_zero_of_basis`).
XIV 2.2, SGA's form (`ExposeXIV/StrictlyLocallyNilpotentAway`, new): strictly nilpotent at the primes
iff `t ^ rank` on every `D(f)` where `L` is free. No ring isomorphism `(A_f)_q ≅ A_p` is needed: use
`A_f → A_p` for `f ∉ p` (`IsLocalization.Away.lift`), and "zero in every such `A_p` ⇒ zero in `A_f`"
by an annihilator and a maximal ideal (`eq_zero_of_awayToAtPrime`). `baseChangeLieEquivOfAlgEquiv` in
`StrictlyLocallyNilpotent` is only `A`-linear, so it cannot carry Killing polynomials over `K'`.
XIII, the definition after 4.5, "for one and consequently every infinite extension": three lines
from XIV's `isCartanOverClosure_baseChange_iff` and XIII's `isCartanOverClosure_iff`
(`isCartanOverClosure_iff_isCartan_baseChange`, in `CartanSubalgebrasOverBase`).
Audit: CheckSGA3 10333 declarations, standard axioms (2026-12-09). Build 38695 jobs.
XIV 2.11 a), first assertion (in `RegularLocus`): the fibre at `s` is stated as "the image of `D` in
`k(s) ⊗ L` spans `D₀`", along `A_h → k(s)` (`IsLocalization.Away.liftAlgHom`). Work in
`k(s) ⊗_{A_h} (A_h ⊗ L)` and move to `k(s) ⊗_A L` by `cancelBaseChangeLieEquiv`, which sends
`1 ⊗ y` to the image of `y`; `map_nil_lieEquiv` then carries `Nil`.
XIV 2.9 (C₂) ⇒ (C₁) (`ExposeXIV/CartanSubalgebrasFpqc`, new): the fpqc covering is `A → A⟨X⟩ = A[X]`
localized at monic polynomials (`Foundations/CommAlg/MonicLocalization`, new): faithfully flat, all
residue fields infinite (over a maximal `p` the only prime is `pA[X]`: a nonzero prime of `k[X]`
contains a monic polynomial, `monic_mul_leadingCoeff_inv`, which lifts to a monic over `A`,
`lifts_and_natDegree_eq_and_monic`). Then Mathlib's `LieAlgebra.exists_isRegular` gives a regular
element in every fibre and 2.11 b) applies. (C₂) moves to `A⟨X⟩ ⊗ L` along
`cancelBaseChangeLieEquiv`; the 2.7 transport lemmas were generalized to `L ≃ L'`
(`IsQuasiRegular.map_lieEquiv` etc.).
Audit: CheckSGA1 (with Foundations) 75519 declarations, standard axioms (2026-12-09). Build 38697.
XIV 2.15 b) for (C₃) (in `KillingPolynomialCondition`): `ConditionC3 A b r` as a predicate, stable
under base change; over a noetherian `A` it holds iff it holds over every `A_p / m ^ (n + 1)`. Low
coefficients: Krull (`Ideal.iInf_pow_eq_bot_of_isLocalRing`) and `eq_zero_of_localization` (root
namespace, in `LocalProperties/Basic`); `c_{n-r}`: at `n = 0`, any prime of `A_p / m` lies over `p`.
SGA 3 XI 1.6 for morphisms (`ExposeXI/FormallySmoothMorphisms`, new file): smooth, unramified, étale
`S`-morphisms through the morphism of functors of points. Formal from XI 1.1 over `Y`. Lean: when a
goal is `x'.left = y'.left` for `Over.homMk` arrows, give the type with `show … from congrArg
CommaMorphism.left h`, otherwise the elaborator unifies with the wrong arrow.
Checks: CheckSGA1 75437 (with foundations), CheckSGA3 9901, CheckSGA4 7378 (2026-12-08, after
everything above except VI_B `isPullback_zeroLocus` and VI_A 1.1.1); `lake build SGA` (38667 jobs);
`#print axioms` for these two.
Checks: CheckSGA3 9848 and CheckSGA4 7376 (2026-12-08, run after SGA 4 VI 1.6.1 and SGA 3 XIII
4.8 a), before the files after them); `lake build SGA` (38665 jobs, with everything above);
`#print axioms` for each new theorem.
Checks: `lake build SGA` (38652 jobs, with everything above); CheckSGA3 9803 and CheckSGA4 7237
(2026-12-08, after everything above).
## Handoff (2026-12-09, XIV stretch)

New files (all in their barrels): SGA 3 `ExposeXIV/{RegularSectionsLocal, RegularLocus,
KillingPolynomialCondition, CartanStrictlyNilpotent, StrictlyLocallyNilpotentAway,
CartanSubalgebrasFpqc}`; Foundations `CommAlg/{FreeAway, McCoy, MonicLocalization}`. Changed:
`ExposeXIV/FittingLocalCharpoly` (the local proof now runs over any reduced algebra over which the
summands are free), `ExposeXIV/CartanSubalgebrasOverBase` (XIII 4.5's "one or every infinite
extension").

XIV over an affine base is now done except: 2.9 (C'₁) (étale, at points with finite residue field:
needs a finite étale extension with a large residue field), the second assertion of 2.11 a) (a
given extension over a subscheme `S₁`), 2.15 a) (converse of 2.14), 2.15 b) for regular sections,
2.16–2.17 (representability), §§1, 3–6 (group schemes), the appendix (lemma 4: Galois descent of
the span of the conjugates of a linear form; lemma 5: Coxeter elements). (C₃) is stated for `L`
free; SGA's (C₃) is local on `S`.

Checks: CheckSGA3 10333, CheckSGA1 (with Foundations) 75519 (2026-12-09); `lake build SGA` 38697
jobs; `#print axioms` for every theorem added after the audits.
XIV appendix, lemma 5 (`ExposeXIV/CoxeterElements`, new), on mathlib's `RootPairing.Base`: the
coordinates `coord` of a root (from `exists_root_eq_sum_int`), unique, with sign = sign of the root;
`r_j` changes only the coordinate at `a_j`. Products of reflections as `List` products of
`reflectionPerm` (`rprod`); (c) by induction along the list (`List.reverseRecOn`); (d) by orbit
sums over `Finset.range (orderOf c)`, with the hypothesis "`c` fixes no nonzero vector of the span
of the roots" (SGA admits it). Build 38698.
XIV appendix, lemma 4 (`Foundations/CommAlg/GaloisDescentSpan`, new; alias in `CoxeterElements`):
Galois descent for subspaces (Speiser) is short once the Galois trace `∑ g, g z` of every
`z ∈ K ⊗ V` is seen to be `1 ⊗ (Tr ⊗ id) z` (`trace_eq_sum_automorphisms`), and a "dual basis for
the Galois group" `∑ i, a i * g (b i) = [g = 1]` exists (trace-dual basis + Dedekind,
`linearIndependent_monoidHom`). Lemma 4: expand `Basis.det` of the `θ_i` multilinearly
(`MultilinearMap.map_sum_finset`) to find rational `u_i` in the spans of the conjugates forming a
basis; take `x` with all `u_i(x) = 1`. Build 38699.
VI_B 6.4 (i) ⇔ (ii) (in `Transporters`): `Transp_G(X, X)` contains `1`, is closed under products,
and is closed under inverses iff it is the strict transporter (from `mem_strictTransporter_iff`).
Audit: CheckSGA3 10435 declarations, standard axioms (2026-12-09, after the XIV appendix lemmas).
XXI 7.2.4, rest (in `NonReducedLengths`): the missing piece was `exists_pairing_ne_zero` for data
that are not reduced (the old proof used a base). New proof: `U` = saturation of the `ℤ`-span of
the orbit of `β`; a root outside `U` is orthogonal to `U` (`r_γ u - u ∈ U`), so the roots in `U`
form a splitting (the complement is closed: `(γ+δ, (γ+δ)^*) = 2`), hence everything; then `α ∈ U`.
With it, SGA's argument: conjugate an indivisible root to be non-orthogonal to `α₀`.
Also `exists_ell_eq_two_mul` (rgss > 1 ⇒ some root of length `2 ℓ(α₀)`): otherwise the roots
proportional to `α₀` form a splitting. Audit: CheckSGA1 (with Foundations) 75552, standard axioms
(2026-12-09).
XIV 2.9 (C₂) ⇒ (C'₁) (in `CartanSubalgebrasFpqc`; `Foundations/CommAlg/StandardEtaleResidueField`,
new): at `s` with `k(s)` finite, `s` is maximal and `A → k(s)` onto; `FiniteField.Extension k p m`
has `card k ^ m` elements; a primitive element `α` (`Field.exists_primitive_element`), a monic lift
`f` of its minimal polynomial (`lifts_and_natDegree_eq_and_monic`), the `StandardEtalePair`
`(f, f')`, and `Q = ker (lift α)`, onto `K`. The fibre rank at `Q` is that at `s`
(`Module.rankAtStalk_baseChange`, `rankAtStalk_eq`). Note `FiniteField.Extension` lives in `Type`.
Build 38700.
XI 2.2 bis for non-affine `G`: the only use of affineness was `IsMultSubgroup.conj`, proved through
the scheme of subgroups' flatness criterion. Now direct: `innerMap g : G_T ⟶ G_T`, `y ↦ γ y γ⁻¹`
with `γ = leftPoints G (𝟙 T) g` precomposed with the map to `Over.mk (𝟙 T.left)`; `IsMonHom` on
points; `conjSubgroup g (image h) = image (h ≫ innerMap g)`. Lean trap: a bare `X ⟶ Y` in a `def`
type over `Over T.left` elaborates with `catToReflQuiver`, so `rw [comp_innerMap]` fails on
`_ ≫ innerMap g`; use `erw`, `mono_comp'`, and pass `IsMonHom` to `Grp.homMk` with `@`. XI 5.x bis
still need `G` affine for the scheme of subgroups (4.1).
VI_B 11.8 (`ExposeVIB/GeneratedSubcomodule`, new): `contract c φ = rid ∘ (id ⊗ φ) ∘ δ`,
`generated c N = ⨆ φ, N.map (contract c φ)`. For projective `A` (`Module.projective_def'`:
`σ : A → A →₀ R` splitting `linearCombination`), `exists_expansion`: `t = Σ_{p ∈ supp} tₚ ⊗ p` with
`tₚ = rid ((lapply p ∘ σ).lTensor t)`, through `finsuppScalarRight`. Stability by the
coassociativity identity of XVII `LocallyFiniteComodules` (`coact_contract`). Not done: base change
of `c(N)`; there is no base change of comodules in the repo yet.
VI_B 11.8 bis (`exists_fg_isStable`, same file): `M'` from
`TensorProduct.exists_finite_submodule_left_of_setFinite`, `W = ker (π.rTensor A ∘ δ)`;
`W ≤ M'` by the counit, `FG.of_le` (noetherian); stability from `Module.Flat.rTensor_exact` applied
to `LinearMap.exact_subtype_ker_map`, and the naturality of `assoc` (injective) with coassociativity.
XVII 2.3 bis (`ExposeXVII/FormsOfAdditiveGroup`, new), on bialgebras: `K ⊗ B = K[x]`, `x`
primitive ⇒ `B = k[y]`, `y` primitive. Steps: the counit of `K ⊗ B` (`counitK`) kills primitives;
`σ̃ = Algebra.TensorProduct.map σ id` satisfies `σ̃ (aeval x q) = aeval (σ̃ x) (q.map σ)`
(`Polynomial.hom_eval₂`), so `X = (g.map σ).comp f` and `natDegree f = 1`; the counit kills the
constant term. Hilbert 90 is mathlib's `isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`
(`σ • β / β = u σ`). Invariant ⇒ `1 ⊗ y` by `sum_galoisAction` and `Algebra.trace_surjective`.
Bijectivity by `polyEquivTensor'` and `Module.FaithfullyFlat.lTensor_bijective_iff_bijective`.
XIV 2.11 a), second assertion (`exists_isCartanSubalgebra_nil_extend`, `RegularLocus`): stated for
any `A`-algebra `A₁` and `a ∈ L` with `1 ⊗ a ∈ D₁` regular at `s`; conclusion: `Nil(1 ⊗ a)` is
Cartan over `A_h`, and `B ⊗ D₁ = Nil_B(1 ⊗ (1 ⊗ a))` for `B = (A₁)_h` (two applications of
`isRegular_fibre_baseChange_iff`, then `eq_nil_of_isCartanSubalgebra`). Trap: `set B :=
Localization.Away (algebraMap A A₁ h)` makes `rw [isRegular_fibre_baseChange_iff B Q]` time out in
`whnf`; spell `B` out and pass `(A := A₁) (L := A₁ ⊗[A] L)`.
XIV 2.15 a) (`ExposeXIV/StrictlyNilpotentConverse`, new): (C₀) + "every quasi-regular section lies
in a strictly locally nilpotent Cartan subalgebra" ⇒ (C₃). Generic point over `R_c`, `R = A[t]`,
`c = c_r` (defined as `b'.repr.symm` of the variables, so `repr` is immediate); `c` is a
nonzerodivisor by McCoy plus "Ann(a) ⊆ some maximal ideal"; the local step uses
`exists_charpoly_ad_eq_mul` over `A_p` with base `A_p` itself (`B = A_p`), `IsStrictlyNilpotent.of_lieEquiv`
and `IsCartanOverClosure.finrank_eq` for `finrank D_p = r`. `LieAlgebra.ad` vs `LieModule.toEnd`:
`rw` of `toEnd_baseChange` fails on `ad`; state `have h : ad … = … := toEnd_baseChange …` first.
VI_B 11.8, base change (`generatedBaseChange_eq`): stated with SGA's `θ'` (linear forms `A → R'`),
so no comodule structure on `R' ⊗ M` is needed; `⊆` by `exists_expansion`, `⊇` with
`φ' = algebraMap ∘ φ` and `Submodule.iSup_induction'`.

## Handoff (2026-12-09, later stretch)

Done and built (38703 jobs), all checked with `#print axioms`; CheckSGA3 passed 10517 and
CheckSGA1 (with Foundations) passed 75555 before the last three items:
- SGA 3 XIV 2.9 (C₂) ⇒ (C'₁), 2.11 a) second assertion, 2.15 a) as an equivalence (with (C₀)).
- SGA 3 XI 2.2 bis for any smooth `G` (`IsMultSubgroup.conj` without affineness).
- SGA 3 VI_B 11.8 (with base change), 11.8 bis, 11.8.1 (`GeneratedSubcomodule`).
- SGA 3 XVII 2.3 bis on bialgebras (`FormsOfAdditiveGroup`).
- Foundations: `StandardEtaleResidueField`.
- Later in the stretch: XIV 2.15 a) as an equivalence; VI_B 11.8 base change, 11.8.1, 11.9.1 over an
  affine scheme (`LocallyProjectiveModules`, adapted from Stacks, Apache header, in COPYRIGHT.md),
  11.10 over an affine base; XVII 4.4.1 for representations (`ConstantPGroups`). CheckSGA3 passed
  10539 before `ConstantPGroups` (checked with `#print axioms`). Build 38705.

Sized and left: VI_B 11.9.1 on affine schemes (needs "projective over a finite product of rings";
Stacks has it only as private lemmas in `FpqcLocallyProjective`), VIII 4.3 (the algebra
`⊕ L^{⊗n}`, `n ∈ ℤ`), XIV 2.16–2.17 (Grassmannians), XXI 7.5.2 list and 7.5.3, XIX 1.9 for the
semisimple rank (radical under algebraically closed base change), SGA 1 I.3.7 nodal example.
VI_B 11.9.1 over an affine scheme (`ExposeVIB/LocallyProjectiveModules`, new, Apache header, listed
in COPYRIGHT.md): copied Stacks' private `faithfullyFlat_pi_of_prime_lifts`,
`projective_pi_of_components`, `projective_tensorProduct_pi` (from
`FpqcLocallyProjective`, where they carry `@[sga "3 VIB 11.9.1" "partial"]`); then descent along
`∏ A'ᵢ` by `Module.Projective.of_projective_tensorProduct`. `Module.Projective.trans` is in
`StacksFrontier.RingTheory.Flat.ProjectiveOfIntegralFibresProd`.
CheckSGA3 passed 10539 (2026-12-09), covering XIV 2.11 a), 2.15 a), VI_B 11.8 base change, 11.8.1,
11.9.1, 11.10. Build 38704 jobs.
XVII 4.4.1 (`ExposeXVII/ConstantPGroups`, new), for representations: every nonzero f.d.
representation of a finite `Γ` over `k` (char `p`) has a nonzero invariant ⇔ `Γ` is a `p`-group.
`⇐`: the `ZMod p`-span of an orbit (`Module.compHom` through `ZMod.castHom`) is finite of order
`p ^ d`, `d ≥ 1`; mathlib's `exists_fixed_point_of_prime_dvd_card_of_fixed_point`. `⇒`: Cauchy
(`exists_prime_orderOf_dvd_card'`), then functions with vanishing sums over `x⟨g⟩`; nonzero element
`δ₁ - δ_{g⁻¹}` (rotation of the sum, `sum_range_pow_succ`). Not done: the bialgebra of functions on
`Γ` and "unipotent ⇔ invariants" for it (would make this SGA's statement on the nose).
`Foundations/CommAlg/FunctionsBialgebra` (new): the bialgebra `k^Γ` of a finite group (`Δ e_z =
Σ e_x ⊗ e_{x⁻¹z}`), as definitions: mathlib's `Pi.instCoalgebraStruct` on `Γ → k` is the other
coalgebra (group-like `e_x`), so `Coalgebra.comul f` silently picks that one. State with
`@IsCounipotent k (Γ → k) _ _ (functionsBialgebra k Γ)`. XVII 4.4.1 now holds on the nose:
`isCounipotent_functions_iff`. Build 38706.
Audits (2026-12-09): CheckSGA1 passed 75586 (with `FunctionsBialgebra`), CheckSGA3 passed 10563
(after XVII 4.4.1).
`functionsHopfAlgebra` (same file): antipode `S(f)(x) = f(x⁻¹)` (`LinearMap.funLeft`), axioms on the
basis `e_z`. The Hopf algebra of the constant group `Γ_k` is now available for SGA 3 I 4.1, XVII.
SGA 3 I 4.7.3.1 as an equivalence of categories (`ExposeIX/ActionGradingEquivalence`, new):
`GradedAlgebraCat` (coactions), `ActionCat` (actions on `Spec B`, arrows in the direction of the
algebra maps), `gradingToAction` full, faithful, essentially surjective. Traps: `⊗` in a structure
field needs `open MonoidalCategory`; `cases Z` fails for the object equality (dependent field), so
`ActionCat.mk_act_eq` is stated on components and used through structure eta. Build 38707.
XVII 3.10 i) ⇒ ii) for affine `G` (`ExposeXVII/MultiplicativeHomCriterion`, new): `μ_p =
Spec k[ℤ/p] ≅ D(MulZMod p)` via mathlib's `toMultiplicativeBialgEquiv` and `domCongrBialgEquiv`
(`ZMod p` lives in `Type`, so through `MulZMod.{u}`); then `subsingleton_hom_muP_iff` (3.11 b)) and
`nonempty_kummerHom_equiv_of_field` (3.11 a)) with `yonedaGrpFullyFaithful.map_preimage`. Needs
`open MonObj` for the group of points. Build 38708.
XVII 3.10 ii) ⇒ i) (same file): `forall_hom_eq_one_iff` reduces to monos; `D(N)` from
`isDiagonalizable_of_isSepClosed`; `N` nontrivial (else all points trivial) and f.g.; 3.12 gives
`j : μ_r ↪ D(N)`; the composite `μ_r → G` equals `trivialGrpHom` by subsingleton-ness (3.11 b) via
`muPIso` if `r = p`, 3.11 a) else); then every point of `μ_r` is `1`, against
`exists_point_ne_one_diagonalizable` (tautological character over `Spec k[N]`). So 3.10 i) ⇔ ii)
holds for affine `G` (`forall_hom_eq_one_iff_conditions`).
Warnings: my build filter `SGA/.*warning` missed lake's `warning: SGA/...` lines, so some of this
session's files had linter warnings (an unneeded `[Finite Γ]`, `show` for `change` in the code copied
from Stacks, two long lines, unused `[CharP k p]`). Fixed; the files added in this session now have
none (checked with `grep "warning: SGA/<file>"` on a full build). XVII 3.10 converse refactored
into `forall_hom_eq_one_of_kummer`, `kummerHom_eq_one_of_points`, `kummerHom_eq_one_of_lie`.
CheckSGA3 passed 10660 (2026-12-09, after XVII 3.10 and I 4.7.3.1). Build 38708.
XVII 4.1.1 (i) ⇔ (v) over any field (`ExposeXVII/UnipotentRankZeroField`, new): base change to
`AlgebraicClosure k`; `G_K` connected by `ExposeVIA.connectedSpace_pullback` with the unit section
as rational point; `isUnipotent_baseChange_iff`, `reductiveRank_baseChange`. Needs
`set_option backward.isDefEq.respectTransparency.types false` for `MorphismProperty.pullback_snd`.
Build 38709.
XVII 4.6.1 (i) with `μ_n` (`ExposeXVII/UnipotentKummer`, new): ⇒ by `hom_eq_one_of_isUnipotent` and
a nontrivial point of `μ_n`; ⇐ through a maximal torus as `IsMonoSections` from `D(ℤ^m)`
(`exists_torusSections_mono`, rank `m = reductiveRank > 0`), `precompSections` with
`diagonalizableMap q` for `q : ℤ^m → ℤ/n` onto, and `homOfSections` (sections over `𝟙_` to a group
homomorphism; `Over.mk (𝟙 _)` is `𝟙_` definitionally). Build 38710.
CheckSGA3 passed 10669 (2026-12-09, after XVII 4.1.1 (iv), 4.6.1 (i) with `μ_n`). Build 38710.
XIX 2.1 (`ExposeXIX/SmoothConnectedFibres`, new): (i) ⇒ (ii) with Stacks' `geometricallyReduced_of_smooth`
and VI_A's `isIrreducible_connectedComponent` fibre by fibre (mathlib's
`geometrically_iff_forall_fiberToSpecResidueField`); (ii) ⇒ (i) with VI_A 1.3.1 over
`AlgebraicClosure k(s)` and mathlib's `Smooth.of_smooth_fiberToSpecResidueField`. Base change goes
through (ii). fpqc descent: `isAffineHom_smooth_of_fpqc` (SemisimpleBase) and the fibre of `G_{S'}` at
`s'` maps onto the fibre of `G` at `f s'` (`isPullback_fiberToSpecResidueField_of_isPullback`,
`Surjective` stable under base change). XIX 2.2 (`TorusCentralizerFibres`, new): copy of
`IsReductive.exists_centralizer` with `connectedSpace_centralizer` (XII 1.0) on each geometric fibre;
connected fibres ⇒ `G_Ω` connected through `GeometricallyIrreducible`, and connected geometric fibres ⇒
connected fibres by the surjection `C_{k(s)‾} → C_{k(s)}`. Build 38712.

XVII 3.7 for the Lie algebra (`ExposeXVII/NilpotentLie`, new): instead of SGA's embedding in `U_n`,
take the unitriangular generating matrix `a` of 3.5 (vi); `D ↦ (D(aᵢⱼ))` on `Lie(G) ≃ Der_k(C, k)`
(`Lie.mapEquiv`, `lieEquiv` at `T = base k`) is injective (a derivation at the unit vanishing on
generators vanishes, by `Algebra.adjoin_induction`), strictly upper triangular, and takes the bracket
(`lieEquiv_bracket`, convolution commutator) to the matrix commutator since `Δ a = a ⊗ a`. A generic
lemma `lieRing_isNilpotent_of_matrix` does the lower central series (over `ℤ`, with
`lieIdeal_oper_eq_linear_span`; `clear` the membership before `span_induction`). Build 38713.

VII_A 7.4 for group schemes over `Spec R` (`ExposeVIIA/HeightOneAffineBase`, new): the field lemma
`hasHeightLEOne_specGrp_iff` holds over any ring of characteristic `p` (`algebraMap R B` is injective
by the counit, so `CharP B p`); with `HasHeightLEOne.of_iso`, LFP ⇒ `Algebra.FinitePresentation`,
flat ⇒ `Module.Flat` (`HasRingHomProperty.Spec_iff`), and `I` f.g. by `ker_fG_of_surjective` on the
counit. Pitfall: `specGrpIsoOfBialgEquiv` is stated over a field; over a ring, the elaborator hit a
whnf timeout instead of a type error until a ring version (`specGrpIsoOfBialgEquivRing`) and a
bialgebra-level lemma (`exists_bialgEquiv_of_fg`) were split out. Build 38714.

I 4.6.1 over `Spec R` (`ExposeI/VectorGroups`, new): `V(M) = Spec Sym_R(M)`; its points over every
scheme `T` over `Spec R` are the semilinear maps `M →ₛₗ[σ_T] Γ(T, ⊤)` (`σ_T = T.hom.toRingHom`),
copying `specMonoidAlgebraPoints`; mathlib has the bialgebra `Sym_R(M)` (`ι x` primitive) but no
antipode, so the file adds the Hopf instance (antipode `lift (-ι)`, the axioms checked as algebra maps
on generators). The group law is `toRingHom_mul_apply_of_isPrimitive`. Pitfalls: `ext` on ring maps out
of `SymmetricAlgebra` goes to `TensorAlgebra` (use `RingHom.ext` and `SymmetricAlgebra.induction`);
`open MonoidalCategory CartesianMonoidalCategory` makes `ι` a token, so `| ι m` in `induction` and
`ι R M` fail (scope the opens per section). Build 38715. This is a first step towards the II items
that need `V(Ω)` (2.2.2, 3.3, 3.6.1, 4.4.2).

II 3.3 for affine `X = Spec A`, fibre by fibre (`ExposeII/AffineTangentVectors`, new): in the
`SquareZero`/`IsSplit` framework, `X = (T ↦ Hom_R(A, O(T)))` (`algHomFunctor`; the names `algPoints`
and `specFunctor` are taken elsewhere); a tangent vector `y` at `x` is `a ↦ x(a) + D(a)` with `D` an
`R`-derivation into `M` (an `A`-module through `x`, given as hypothesis `a • m = x a • m` rather than
an instance synonym), then Kähler (`KaehlerDifferential.linearMapEquivDerivation`). Pitfalls: points
of a `Type`-valued functor need a coercion helper (`asAlgHom`), and `rw` with it fails on
`ConcreteCategory.hom` applications (use `change`); `Type` morphisms are built with `↾`.
Same file: (E) for `Spec A` (`ext` pointwise from `conditionE_ring`, `exists_lift` from the two
derivations) and II 3.6.1 over `x` (`map g` sends `x + D` to `x + g ∘ D`; then the `Add` of
`TangentAt`, defined through `pair`, and `smul_def`). Pitfall: with `def algHomFunctor`, instance
search could not unify `x : A →ₐ[R] O(T)` with `(algHomFunctor R A O).obj (op T)`, so `TangentAt`'s
`Add` was not found; `abbrev` fixes it.
CheckSGA3 passed 10754 (2026-12-09, after XIX 2.1–2.2, XVII 3.7, VII_A 7.4 for schemes, I 4.6.1;
`AffineTangentVectors` was built after it, axioms checked by hand). Build 38716.
II 3.3 for affine `X` (`ExposeII/TangentBundleAffine`, new): `X(I(T, O(T))) ≃ Σ x, TangentAt x O(T)
≃ Σ x, (x-semilinear Ω_{A/R} → O(T)) ≃ Hom_R(Sym_A Ω_{A/R}, O(T))`; mathlib already has
`Algebra R (SymmetricAlgebra A M)` and the scalar tower (through `RingCon.Quotient`). The last step,
`symAlgHomEquiv`, is EGA II 1.7.4 for algebras; `Sigma.ext` with `Subtype.heq_iff_coe_eq` for the
second component (`SemilinearOver` must be an `abbrev`). Build 38717.
Naturality in `T` (`tangentBundleEquiv_naturality`): an ext lemma for algebra maps out of
`Sym_A(Ω_{A/R})` on `A` and on the `da` (`KaehlerDifferential.span_range_derivation`), then
`SquareZero.zero_map`, `map_ρ`, `res_map_coord` (qualify them: `CategoryTheory.zero_map` clashes).
II 4.4.2 for `V(E)` (`ExposeII/GoodVectorModules`, new): `V(E)` as a `PresheafOfModules`
(`T ↦ Hom_R(E, O(T))`, copying `invariantModule`); `splitInv` gives the components `(b, m)` of a
function on `I(T, M)` (inverse of `IsSplit`), with `splitInv_add`, `_mul`, `_fst`; (E) is pointwise
`conditionE_ring` for `ext` and `splitInv` for `exists_lift`; the dual splitting uses `coord_eq` and
`AffineLie.coord_injective`. Build 38718. `W(E)` (tensor products) is left.
II 4.4.2 for `W(E)` (`ExposeII/GoodTensorModules`, new), `E` any `R`-module (not flat): the
splittings of functions on `I(T, M)` are `R`-linear maps with left inverses (`coordLin`/`sndLin`,
`prodRes`/`prodPsi`), so they stay injective after `rTensor E`; the rest is identities of linear
maps. Pitfalls: `simp` does not split `rTensor` of a sum of composites; compose at the level of linear
maps first (`snd_comp_prodPsi_inl`, `_inr`) and push through with `congr($h.rTensor E x)`; the
`r • p` on a product ring went to `algebraMap R (A × B)` under `Algebra.smul_def`, so `change` to
components first. Build 38719.
I 4.6.2 (i) for `V` (`ExposeI/VectorBaseChange`, new): `symBaseChange` from the two universal
properties (`SymmetricAlgebra.lift`, `Algebra.TensorProduct.lift`, ext by
`Algebra.TensorProduct.ext'` and `SymmetricAlgebra.induction`), then `pullbackSpecIso` with
`Algebra.TensorProduct.comm` and `Over.isoMk` (the structure maps by `pullbackSpecIso_hom_snd`).
II 4.11.3 for affine `G` over `Spec R` (`ExposeII/LieVectorFibration`, new): one line, the composite
of `lieEquiv`, `pointDerivationsEquivCotangent`, `semilinearEquivLinear` and `vectorFibrationPoints`
(the algebra on `Γ(T)` from `OverRing` is definitionally `T.hom.toRingHom.toAlgebra`); sums go to
the products of points of the group scheme `V(ω)` (needs `open MonObj` for `*` on points).
CheckSGA3 passed 10946 (2026-12-09, after II 2.2.2, 3.3, 3.5, 3.6.1, 4.4.2 and I 4.6.1;
`VectorBaseChange` and `LieVectorFibration` were built after it, axioms checked by hand). Build 38721.
XVII 1.5 (iii) (`ExposeXVII/AdditiveSubgroupExtensions`, new): with `n` the least exponent with
`coeff (p^n) ≠ 0`, `f = expand (p^n) (contract (p^n) f)`; `g` is additive by `isAdditivePoly_of_choose`
(`Nat.Prime.dvd_choose_pow`), `g' = C (coeff 1)`, so `k[T]/(g)` is étale by SGA 1 XI's
`etale_adjoinRoot` (a standard étale pair; I first rebuilt it, then found it by name). Build 38722.
Same file, flatness: `k[T]/(g(T^q)) ≅ (k[Y]/(g))[X]/(X^q - Y)` over `k[Y]/(g)` (`expandEquiv`, with
`AdjoinRoot.liftAlgHom` both ways; the inverse is `k[Y]/(g)`-linear by ext on `root g`), then
`AdjoinRoot.powerBasis'` (monic `X^q - Y`) gives a basis of size `q`; `AdjoinRoot.nontrivial` needs
`degree g ≠ 0`. Build 38722.

## Handoff (2026-12-09, evening stretch)

Done in this stretch, all built (38722 jobs), axioms checked, CheckSGA3 10946 before the last four
files: XIX 2.1 (with base change and fpqc descent), 2.2; XVII 3.7 for `Lie(G)`, 1.5 (iii) complete
(extension of a twisted `(ℤ/p)^r` by `α_{p^n}`, faithfully flat); VII_A 7.4 for group schemes over
`Spec R`; I 4.6.1 and 4.6.2 (i) for `V` over `Spec R` (the vector group `Spec Sym_R(M)`, with the
Hopf algebra on `Sym`); II 2.2.2, 3.3, 3.5, 3.6.1 for affine `X`, 4.4.2 for `V(E)` and `W(E)`, 4.11.3
for affine `G` (natural in `T`). Stale table rows corrected: I 4.4.1–4.4.3, II 4.1.1.2 b) were done.

What I'd try next: XVII 1.6 over a perfect field. Let `g̃` have the `p^n`-th roots of the
coefficients of `g`, so `f = g̃^(p^n)`. `X` lies in `k[X^(p^n)] + (g̃)`: since `g̃` has a nonzero
linear term, iterate `X ≡ h(X^p)`. So `k[X]/(g) → k[X]/(g̃)`, `X ↦ X^(p^n)`, is onto; the dimensions
are equal, so it is bijective, and `H = α_{p^n} × V(g̃)` with `H_red = V(g̃)`. Sized but not
started: XIX 1.9 for the semisimple rank (solvability of `R_K(K)` and images of connected solvable
normal subgroups), II 4.5 (`Aut(F)` for good `F`), VIII 4.3 over an affine base (needs `⊕ L^{⊗n}`,
`n ∈ ℤ`).
XVII 1.6 for the subgroups of `𝔾_a` (`ExposeXVII/AdditiveSubgroupSplitting`, new), as planned in the
handoff: `h := g.map (iterateFrobeniusEquiv k p n).symm`, `h^(p^n) = expand (p^n) g` by
`map_iterateFrobenius_expand`; `h = c T + h'(T^p)` (`eq_linear_add_expand`), Frobenius moves
`adjoin k {z}` to `adjoin k {z^(p^j)}` (`pow_mem_adjoin`, by `hom_eval₂`); bijectivity by
`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`. Build 38723.
CheckSGA3 passed 11023 (2026-12-09, after XVII 1.5 (iii), 1.6 for `𝔾_a`, II 4.11.3, I 4.6.2 (i)).
Build 38723.
XVII 1.1 with quotients, on the algebras (`ExposeXVII/CharacterImages`, new): for a primitive `a`,
`HopfFlat.exists_hopfAlgebra_of_primitive` gives `k[a]` as a Hopf algebra `B`, and
`faithfullyFlat_of_injective` the faithful flatness. The new part: `minpoly k b` defines a subgroup of
`𝔾_a`, because a zero `x` of it in `D` is a point `B → D` (`Ideal.quotientKerAlgEquivOfSurjective`,
`Ideal.Quotient.liftₐ_comp`), and points of `B` form a group with `(p * q)(b) = p b + q b`.
`b` is primitive in `B` because `ι ⊗ ι` is injective (`TensorProduct.map_injective_of_flat_flat`).
Pitfall: a `change` through `WithConv.toConv` and the quotient equivalence timed out at whnf;
naming the maps with `let` fixed it. Build 38724.
SGA 4 III 5.2 (3) for every site (`mem_sliceTopology_map_iff` in `ExposeIII/LargeSites`): as the small
case, by `Sieve.functorPushforward_comp`.
II 5.1 for the sheaf `𝓛ie` (`ExposeII/DiagonalizableLieSheaf`, new): `LieChar.equiv` is natural
(`equiv_dualRestrict`, by `fun'_eq`, `res_map_coord` for `dualMap`), then `PresheafOfModules.isoMk`;
`lieModuleIsoOfIso` from `Lie.mapEquiv` and `Lie.mapHom_dualRestrict`. Build 38725.
II 5.1.1 for the sheaf (same file): `ℋom(M, O) ≅ O ⊗_ℤ M^∨` as presheaves of modules
(`intTensorModule`, `homModuleIsoTensor`). `OverRing ℤ O` does not typecheck (`OverRing R O` needs
`R` in `O`'s universe), so `wModule` could not be reused; `intTensorModule` is `wModule` over `ℤ`.
II 5.3.0 over `S` (`ExposeII/LieStabilizersSheaf`, new): normalizer and centralizer of a family of
submodules `E(T) ⊆ F(T)` under `A.derive`, quantified over all `T' → T` so they are stable under
base change; Lie subalgebras via `derive_bracket`, `dualRestrict_bracket`. Build 38726.
II 5.3.1 (i) (`ExposeII/GoodSubgroups`, new, and `LieStabilizersSheaf`): every subgroup functor `K`
of `G` with (E) has (E). The lift of `(a, b)` is `inl^*a · (ρ^*c)⁻¹ · inr^*b`, using the retractions
`mapLin inl : I(M × N) → I(M)`; the order matters, `inl^*a · inr^*b · (ρ^*c)⁻¹` fails without
commutativity. `𝓛ie(K)` is good if `K` is saturated (`t z ∈ Lie(K)` implies `z ∈ Lie(K)`), and
the centralizer is saturated when `F` is good: restrict along `dualMap f`, then `mres_derive` and
`IsDualSplit.eq_zero` for `F`. So `Centr_G(E)` is good, and very good by
`VeryGoodGroup.of_injective`. `IdealsOfSubgroups` no longer assumes (E) for `K`. Build 38727.
II 5.3.1 (ii) (`ExposeII/NormalizerLie`, new): `linearNormalizer A E` (`PresheafAction.normalizer`
needs `G`, `E` in one universe and a type action, so it is redefined for `LinearAction`).
`IsDualSaturated E` (`t d ∈ E(I_T)` implies `d ∈ E(T)`) follows from `E` good and `F` good, and is
exactly what `Lie(Norm_G(E)) ⊆ Norm_{Lie(G)}(E)` needs; the other inclusion copies the centralizer
proof (`section'`, `act_toDual`), with `-X` for the reverse implication. Goodness as for
centralizers. Build 38728.
II 5.2.3 (iii)–(v) (`ExposeII/SubgroupCentralizersGood`, new): (iii) is `conditionE_subgroupFunctor`.
For (iv), (v) the saturation goes through 5.2.3 (i), (ii) and `Ad(ρ^*k)(tρ^*w) = tρ^*(Ad(k)w)`
(`Lie.Ad` linearity and `Lie.restrict_conj`). For `N` one also needs `K` saturated, which follows
from `𝓛ie(K)` good (`val_mem_of_smul`), so `G` good gives: `K` saturated ⇔ `𝓛ie(K)` good.
II 5.3.2 (`ExposeII/AdjointStabilizers`, new): with `A = adjointAction`, `lieCentralizer` and
`lieNormalizer` are the bracket conditions by `Iff.rfl` (`toLieModule` is `AddEquiv.refl` and the
bracket is defined as the derivative of `Ad`).
II 4.11.3 bracket (`LieVectorFibration`): `vectorFibrationBracket` by transport, natural by
`Lie.dualRestrict_bracket` and `lieEquivVectorFibration_naturality`. The monoid on points needs
`open MonoidalCategory CartesianMonoidalCategory MonObj`.
II 3.8 for functors (`ExposeII/TangentProducts`, new), with mathlib's `FunctorToTypes.prod`. Give
the base point the type `(FunctorToTypes.prod X Y).obj (op T)` (`prodPoint`): typed as
`X.obj _ × Y.obj _` the instances `AddCommGroup (TangentAt …)` are not found, and `rw` fails.
II 3.4 for any functor with `M = 𝒪` (`ExposeII/TangentBaseChange`, new) via `LieBaseChange.dualIso`;
4.11.3 scalars (`vectorFibrationSMul`, `lieEquivVectorFibration_smul`, bracket linear). The scalar
must be converted with `show Γ(T.left, ⊤) from a`: `structureRing` is a `def`, so `•` from
`(structureRing S).obj (op T)` on semilinear maps is not found. `FunctorToTypes.map_comp_apply` is
deprecated: use `X.map_comp_apply`.
`sga4-open-items.md`: deleted 14 finished rows (open part "nothing", 0 lines, no SGA error recorded):
II 3.3, 5.1; III 3.4; V 0.1, 0.3, 3.1; V bis 2.1.1; VIII.7.1; X.2.2.1, X.4.2; XV.2.1 (groups);
XVI.1.2/1.6 (groups), XVI.1.6 (abelian); XVII 7.3. Rows marked false as printed, slip or misprint
are kept.
II 4.11.3 base change (`ExposeII/LieVectorFibrationBaseChange`, new): `vectorFibrationBaseChange`
then `V` of VII_A's `cotangentBaseChange` (`augIdeal` is `augmentationIdeal`); `symCongr`,
`vectorFibrationCongr` added to `ExposeI/VectorBaseChange` (mathlib has no `SymmetricAlgebra.map`).
Name clash found by the build: `tangentAtProdEquiv` is already II 3.5.1 (an `alias`, which my grep
for `def|lemma` missed); 3.8.2 is now `tangentAtFunctorProdEquiv`. Grep for `alias` too.
CheckSGA3 audit (started before II 5.2.3/5.3.2/3.4/3.8/4.11.3 additions): 11113 declarations, clean.
Build 38733.
I 5.1 module structure (`ExposeI/CohomologyModules`, new): `Γ(O)` as a subring of `∀ U, O(U)`;
`a` acts on the global sections of any complex of `O`-modules by a chain map, so on homology through
`homologyFunctor.map`, giving a ring map `Γ(O) →+* AddMonoid.End H` and `Module.compHom`. No
`ModuleCat`-valued functor was needed. Put the instance on the homology object, then reach
`(cohomology n).obj M` with `inferInstanceAs`; `Module.compHom` stated directly on it fails
(instance mismatch). `Functor.map_id` in a `rw` can resolve to Lean core's: write
`CategoryTheory.Functor.map_id`. Build 38734.
I 1.8 (`ExposeI/ConstantObjects`, new): `E_S = ∐ S`, (1.8.2), the functor to `C/S` and its right
adjoint `T ↦ Hom_S(S, T)`. `constantFunctor` must be an `abbrev`: as a `def`, `((constantFunctor
S).obj E).left` is not `∐ …` at instance transparency and every `rw` in the `Over` proofs fails;
even then `Sigma.ι` and `constantObjectProj` carry different (defeq) `HasCoproduct` instances, so
finish with `exact` rather than `rw`. `Presheaves.lean`'s "Missing" line was stale (1.6.1–1.7.3 are
in `SliceFunctors`, `AutomorphismFunctors`); fixed. Build 38735.
I 3.1.1 converse (`GModules`): `shortExact_iff_objectwise`, from `ShortExact.map_of_exact` and
mathlib's instances that `PresheafOfModules.evaluation` preserves finite limits and colimits.
II 3.3.1 (`ExposeII/SectionTangentVectors`, new): `sectionDerivationsEquivCotangent` is
`pointDerivationsEquivCotangent` with a section `u : A →ₐ[R] R` in place of the counit (same
proof). Tangent vectors at `u_T` go through `tangentEquivDerivation` with a local
`Module A (O(T))` from `Module.compHom` along `u_T` (and `hx := rfl`); then `semilinearEquivLinear`
and `vectorFibrationPoints` as for `lieEquivVectorFibration`.

## Handoff (2026-12-09, Exposé II §§3–5 stretch)

Done in this stretch, all built (last build 38735 jobs; `SectionTangentVectors` checked with
`lake env lean`, to be built after the running audit), axioms checked one by one, CheckSGA3 clean
(11113, run mid-stretch): SGA 3 II 5.1 and 5.1.1 for the `𝒪_S`-module `𝓛ie` (`DiagonalizableLieSheaf`);
5.3.0 over `S`, 5.3.1 (i) and (ii) (`LieStabilizersSheaf`, `NormalizerLie`); (E) for every subgroup
functor (`GoodSubgroups`); 5.2.3 (iii)–(v) (`SubgroupCentralizersGood`); 5.3.2 (`AdjointStabilizers`);
3.8 for functors (`TangentProducts`); 3.4 for functors with `M = 𝒪` (`TangentBaseChange`); 4.11.3
bracket, scalars and base change of `V(ω)` (`LieVectorFibration`, `LieVectorFibrationBaseChange`);
3.3.1 for affine `X` with a section (`SectionTangentVectors`). SGA 3 I 5.1 module structure
(`CohomologyModules`), 1.8 constant objects (`ConstantObjects`), 3.1.1 converse (`GModules`). SGA 4
open items: 14 finished rows deleted.

Sized and set aside (more than S, reasons in the now-file Next line): I 1.5 transitivity, VI_B 7.1
(iii') after base change, VII_A 8.1.2 as an equivalence, SGA 4 V 4.5 with families, SGA 2 VI 1.4.3
middle term, III 2.7–2.10 general forms, VI_B 3.1 for functors, VI_A 5.1/5.3 for schemes, II 4.7
(`Aut(F)`), XVII 1.7. Later in the same stretch (all built, axioms checked): II 3.3.1 natural in `T`; 4.11.4 a)
(`Ω_{A/R} ≅ A ⊗ ω`, Hopf shear, `HopfKaehler`); 4.11.3 for products (`CotangentProducts`, I's
`VectorProducts`); 4.11.6, 4.11.7 (`LieFreeBaseChange`); 4.11.8 (i), (ii), with (i) from a
monomorphism `Spec A → Spec B` (`LieMonomorphisms`). Stale "Missing:" docstrings corrected in II,
I, XVII, VIII, VI_B and SGA 4 I, III, IV, V, VI; `docs/status.md` SGA 3 line rewritten.

Then: II 4.11.4 a) consequences (`Ω` free/projective/finite with `ω`); XXI 7.2.1, 7.2.6 (`long`,
`RootLengths`), 7.4.1, 7.4.2 (`DynkinStructures`). CheckSGA3 11436 clean before the XXI files.

Done since: VII_A 6.1 at every `T` (`LiePAlgebraFunctor`), II 4.11.4 b) with footnote (87)
(`CoadjointComodule`), XXI `E_Δ` (`DynkinStructure.autGroup`), XIX 1.10 weights on `I/I²` = roots
(`RootWeightsLie`).

Also done: XXI `E_Δ` as the stabilizer of `Δ`, `Aut(R) = W ⋊ E_Δ` (`DynkinAutomorphisms`); XIX
1.10.3 as XII 4.8 with the roots (`isReductiveCentre_of_roots_of_field`).

Later still: the whole 7.4.6 list of `E_Δ` (`DynkinAutomorphismList`); XIX 1.10.3 with `j`
(`isReductiveCentre_of_groupRoots`).

What I'd try next: II 4.11.5, planned (about 300 lines). The translation coaction
`λ : Ω_A → A ⊗ Ω_A`, `λ(da) = Σ a₁ ⊗ da₂`, as `tensorKaehlerEquivBase.symm ∘ lift(D_{(A⊗A)/A} ∘ Δ)`,
with a type synonym of `Ω[(A⊗A)⁄A]` carrying `Module A` through `Δ` (two `A`-module structures
otherwise clash). `j : ω → Ω`, `[a] ↦ Σ S(a₁) da₂` is invariant using `Δ ∘ S = (S ⊗ S) τ Δ`, which is
`(xy)⁻¹ = y⁻¹ x⁻¹` in the point group (as for `CoadjointComodule`). Bijective onto the invariants
via `kaehlerEquivTensorCotangent`. This is the left-invariant version; the right-invariant one is
symmetric. Then (coaction on `Ω_A`; needs `Δ ∘ S`, which can be done in the
group of points); VIII 4.3 (needs `⨁ L^{⊗n}`); III 0.17 as functors.
Stale "Missing:" lines in module docstrings corrected (they listed done items): II `ConditionELie`,
`GoodVectorModules`, `LieVectorFibration`, `LieExactSequences`, `TangentBundles`, `LieAlgebras`;
I `GModules`, `GroupFunctors`, `Examples`, `Presheaves`; XVII `AdditiveSubgroupExtensions`,
`KummerHomomorphisms`, `SubgroupsOfAdditiveGroup`, `UnipotentSeries`; VIII `Exactness`; VI_B
`GroupsOverField` (now points to the open-items table).
SGA 4: III `Functoriality` (1.2, 2.2, 2.6 converses, 3.3–3.6, 4.1 are done) and V `Cohomology` (3.4,
4.3, 4.5, 4.7 are done).
Then corrected against `sga4-open-items.md`: SGA 4 IV `Topoi` (Giraud, 1.8, 5.11 are done),
`PointsSubtopoi` (9.1.3–9.1.5, 9.3.3, 9.4, 9.5 are done), `RingedTopoi` (10.3–10.8 in part, 9.5),
VI `Finiteness` (1.7–3.8 are done), I `IndObjects` (8.4–8.13, §9 in other files), `Presheaves`
(2.7, 5.6, 7.2–7.13 are done).
II 3.3.1 naturality (same file): `tangentDerivFun_restrict` (`D_{f^*y} = k ∘ D_y`, from `res_map_coord`
and `map_ρ`), and transport along `X.map g u_T = u_{T'}` as a subtype (`⟨r.1, r.2.trans h⟩`,
`restrictSectionTangent`), so no `cast` is needed. In the final step `rw [Equiv.trans_apply]`
fails (the `Γ(T.left, ⊤)` vs `(structureRing S).obj (op T)` types again); `change` works.
II 4.11.8 (i) on Hopf algebras (`ExposeII/LieMonomorphisms`, new): injectivity of `D ↦ D ∘ φ` for
every `R`-algebra `C` gives `ω_H → ω_G` surjective; test on `C = TrivSqZeroExt R Q`, `Q` the
cokernel. `TrivSqZeroExt R Q` is a commutative `R`-algebra only with `Module Rᵐᵒᵖ Q` and
`IsCentralScalar R Q`: give them locally (`Module.compHom` along `(RingEquiv.toOpposite R).symm`,
`⟨fun _ _ ↦ rfl⟩`).
`ExposeI/VectorBaseChange`: `symMap` (`Sym` of a linear map; mathlib has none), `vectorFibrationMap`
(`V(f)`), and `isClosedImmersion_vectorFibrationMap` (`f` surjective; EGA II 1.7.11), used for the
closed immersion `𝕃ie(G) → 𝕃ie(H)` of II 4.11.8 (i).
II 4.11.8 (ii) (same file): `ω_G` projective ⇒ the surjection splits (`projective_lifting_property`),
so `Hom(ω_G, C) → Hom(ω_H, C)` has a left inverse. CheckSGA3 (run before `SectionTangentVectors`,
`LieMonomorphisms`): 11247 declarations, clean. Build 38737 (two runs: the docstring edits rebuilt
many dependents and the first run hit the 590 s timeout).
`docs/status.md`: the SGA 3 Lean line said "first parts of I, IV, V and VI_A; the rest not started";
now lists the exposés with Lean (I–VI_B, VII_A, VIII–XIV, XVII–XIX, XXI) and those not started.
II 4.11.7 (`ExposeII/LieFreeBaseChange`, new): `tensorDualEquivHom` is `tensorDualEquiv` over any
`R`, from mathlib's `dualTensorHomEquiv` (finite projective); then `pointDerivationsEquivCotangent`
and `LinearEquiv.baseChange`. Build 38738.
II 4.11.8 (i) from a monomorphism (`LieMonomorphisms`): `Mono (Spec φ)` ⇒ `g ↦ g ∘ φ` injective on
algebra maps (`Spec.map_injective` after cancelling) ⇒ `D ↦ D ∘ φ` injective on derivations at the
unit (`D` is the algebra map `ε + Dε` to `TrivSqZeroExt C C`; type the pairs with `show
TrivSqZeroExt C C from (_, _)`, else they elaborate as `Prod`). No need for `LieAffineScheme`.
II 4.11.4 a) (`ExposeII/HopfKaehler`, new): `Ω_{A/R} ≅ A ⊗_R ω` for a commutative Hopf algebra.
`hopfShear = lift includeLeft comulAlgHom` (`a ⊗ b ↦ (a ⊗ 1)Δb`), inverse with `antipodeAlgHom`; the
two identities as identities of linear maps (`lTensor_comp_rTensor`, naturality of `assoc.symm` by
induction, `Coalgebra.coassoc_symm_apply`, `mul_antipode_r/lTensor_comul`, `r/lTensor_counit_comul`),
applied pointwise; `Algebra.TensorProduct.ext` (the `includeLeft` part is `Subsingleton.elim`).
Then `(id ⊗ ε) ∘ shear = μ`, `Ideal.mapCotangent` both ways, `cotangentEquivOfEq` (by `subst`) for
`KaehlerDifferential.ideal = ker μ` and `ker (id ⊗ ε) = augIdeal A (A ⊗ A)`, and
`cotangentBaseChange`. About 270 lines, no surprises. Build 38739. The plan sketched above for
this (Sweedler sums) was not needed: linear-map identities were enough.
II 4.11.3 products (`ExposeII/CotangentProducts`, new): `ω_{A⊗B} ≅ ω_A × ω_B` from `mapCotangent`
along `includeLeft/Right` and `id ⊗ ε`, `ε ⊗ id`. The key step is `defectMap_mem`: written with
`X = includeLeft a`, `Y = includeRight b` and `algebraMap` scalars, the pure-tensor case is a
`ring` identity in `A ⊗ B`. `Pi.prod` is deprecated: unfold `Function.prod` in `simp`. Build 38740.
I 4.6.2 for products (`ExposeI/VectorProducts`, new): `symProdEquiv` (`Sym(M × N) ≅ Sym M ⊗ Sym N`,
both ways by `lift`; `SymmetricAlgebra.algHom_ext` and `Algebra.TensorProduct.ext`) and
`vectorFibrationProdIso` via `pullbackSpecIso`, with the projections. II 4.11.3 for products:
`lieVectorFibrationProdIso`. Build 38741.
CheckSGA3 after all of the above: 11436 declarations, clean.
II 4.11.4 a) consequences (`HopfKaehler`): `Ω_{A/R}` free / finite / projective over `A` when `ω` is so over `R`, `finrank` equal.
XXI 7.2.1, 7.2.6 (`ExposeXXI/RootLengths`, new): `long` as `ℓ(α)` over the minimum of `ℓ` on the
irreducible component (`Finset.inf'`); `ℓ` of the component's subdatum equals `ℓ` of `P` there
(other coroots pair to zero, `Fintype.sum_subtype_add_sum_subtype`); `long_cases` from `ell_cases`
on the subdatum (`isIrreducibleDatum_component`). Build 38742.
XXI 7.4.1 (`ExposeXXI/DynkinStructures`, new): `DynkinStructure` (a `SimpleGraph` and lengths in
`{1, 2, 3}`; mathlib's `SimpleGraph` now has `Std.Symm`/`Std.Irrefl` fields, give them with `⟨…⟩`),
`dynkinDiagram` (7.4.2 with `long`), `isDynkinIso_of_isIso`. Build 38743.
XXI `E_Δ` (`DynkinStructure.autGroup`): the automorphisms of a `DynkinStructure`, a subgroup of `Equiv.Perm Δ` (`u⁻¹` is `u.symm` by definition: use `u.apply_symm_apply`).
VII_A 6.1 at every `T` (`ExposeVIIA/LiePAlgebraFunctor`, new). No base change of Hopf algebras was
needed (mathlib has no `HopfAlgebra B (B ⊗[R] A)` instance anyway). `D` is an ε-derivation iff
`D ∘ μ = ε ⊗ D + D ⊗ ε` in `WithConv (A ⊗ A →ₗ B)`. `D ↦ D ∘ μ` is a ring hom
(`convMul_comp_coalgHom_distrib` with `Bialgebra.mulCoalgHom`); `ε ⊗ -` and `- ⊗ ε` are ring homs
(`map_convMul_map`, then `algHom_comp_convMul_distrib` with `lmul'`), and their images commute. So
closure under brackets and `p`-th powers is formal (`add_pow_char_of_commute`, with `CharP` of the
convolution algebra from `charP_of_injective_algebraMap`). Transported to `Lie(G)(T)` by `lieEquiv`
and `pointDerivation_bracket`, which hold for all `T`. Functoriality: `D_{x|T'} = res ∘ D_x`, from
`ringMap_gres` and `res_map_coord`. Agrees with `liePStructure` at the base. Build 38744.
II 4.11.4 b) (`ExposeII/CoadjointComodule`, new): the conjugation coaction `κ = g⁻¹ x g` in the group
of points `G(A ⊗ A)` (`x`, `g` the two inclusions). Coassociativity and counit are group identities
after composing with algebra maps (`postComp`, a `MonoidHom` of point groups). No Sweedler sums, and
no `Δ ∘ S` formula (mathlib has none). Instance trap: `*` on `WithConv (A →ₐ C)` comes from
mathlib's `Monoid` and `⁻¹` from `AffOver.pointsGroup`, so `simp [mul_assoc]` and `group` fail on
the goal. Prove a lemma for an abstract `[Group G]` and apply it with explicit arguments. Descent to
`ω = I/I²` via `Ideal.Cotangent.lift`: a Leibniz rule for `toOmega.rTensor A` on `A ⊗ A` plus
`(ε ⊗ 1) ∘ κ = ε`. Compatibility with `Ad` via dual numbers, as in `HopfAdjoint.conj_mem`: the
map `φ_D ∘ (coaction by g)` is `φ_{Ad(g⁻¹) D}`, so the contragredient action on `V(ω)` is `Ad`.
Checked with `lake env lean` while the audit ran.
Footnote (87) of II 4.11.4 (same file): `dualActionHom`, the action of `G(B)` on `Hom_R(M, N)` for any
comodule `M` and `B`-module `N`; for `ω` and `N = B` it is `Ad` (`dualAction_coadComodule`). Build
38745; CheckSGA3 11560 clean before this file.
XIX 1.10.3 key step (`ExposeXIX/RootWeightsLie`, new): over a field, the weights of the torus on
`I/I²` (XII `rootWeights`) and XIX `groupRoots j` generate the same subgroup. Bridges:
(1) XII's `conjAlg` (defined via `specPt`) is `τ * b * τ⁻¹` in convolution (`specPt_mul_eq`,
`specPt_counit`, `specPt_injective`); (2) `HopfAdjoint.component φ m D = D ∘ conjPart m`, over the
dual numbers `R[ε][M]`; (3) `m ∈ rootWeights ↔ 𝔤^m ≠ 0`, for every `m` (dual functional on
`I/I²` via `Module.Projective.exists_dual_ne_zero`); (4) `𝔤^α` transfers by `lieTransport`.
Also `isGroupAlgHom_of_bialgHom` (XI's `IsGroupAlgHom` for maps of bialgebras).
Traps: `HopfAdjoint` lemmas fix `[CommRing B]` and fail on a `MonoidAlgebra` codomain (instance
paths `CommRing.toCommSemiring.toSemiring` vs `MonoidAlgebra.semiring` do not unify); use mathlib's
`LinearMap.algHom_comp_convMul_distrib`, which only needs `[Semiring]`. `MonObj` shadows `one_mul`.
`γ` is a reserved token in this import set. Left: match XII's `coefHom (ringDiagHom eG φ)` with `j`.
Build 38746.
CheckSGA3: 11682 declarations clean, after `CoadjointComodule` and `RootWeightsLie`.
XXI 7.4.5–7.4.6 (`ExposeXXI/DynkinAutomorphisms`, new): for a reduced adjoint datum, `E_Δ ≅` the
stabilizer of `Δ` in mathlib's `RootPairing.Aut P` (`dynkinAutEquiv`). Automorphisms preserve `ℓ`,
components (`ReflTransGen.lift` with `Hom.pairing`) and `long`. The stabilizer is defined with
`i ∈ Δ ↔ e i ∈ Δ`, which makes inverses and `Equiv.Perm.subtypePerm` immediate. Build 38747.
With 6.7.2 (`existsUnique_mul_stabilizer`): `Aut(R) = W ⋊ Stab(Δ)` in this notation (`existsUnique_weylGroup_mul_baseStab`, via `mem_baseStab_iff`).
XIX 1.10.3 (same file): `isReductiveCentre_of_roots_of_field`, XII 4.8 with `⟨R⟩` in place of
`⟨rootWeights⟩`. Needed `bialgHomOfIsGroupAlgHom`: comul by a left inverse
`R[M × M] → R[M] ⊗ R[M]` (`MonoidAlgebra.lift`), counit by `ν * ν = ν` in the group `G(R)`.
That group is fine; the group of points with a `MonoidAlgebra` codomain fails to synthesize when
elaborated directly, so avoid it. Build 38747.
`mem_autGroup_iff_cartan`: for reduced adjoint data, `E_Δ` = permutations of `Δ` preserving the Cartan matrix (7.4.3 with 7.4.4).
XXI 7.4.6, part of the list (`ExposeXXI/DynkinAutomorphismList`, new): `E_Δ` for `G₂`, `F₄` (trivial),
`D₄` (order 6), through `HasType` and `matrixSymmetries`. `decide` works on
`(univ.filter fun σ : Perm (Fin n) ↦ A.submatrix σ σ = A).card` for `n ≤ 4` in seconds. The
entrywise form `∀ i j, A (σ i) (σ j) = A i j` has no `Decidable` instance, use `submatrix`. `E₆`
(720 permutations) already exceeds `maxRecDepth`. CheckSGA3 11722 clean before this file. Build 38748.
`A_n` (same file): symmetries of `CartanMatrix.A n` are `1` and `Fin.revPerm` (a symmetry fixing vertex `0` is `1` by strong induction along the chain; `σ 0` is an end, since an inner vertex has two neighbours and `0` one). `E_Δ` has order 2 for `n ≥ 2`.
`B_n`, `C_n` (same file): the off-diagonal pattern is the `A_n` chain (`mem_matrixSymmetries_A_of`), and `Fin.revPerm` moves the double link, so `E_Δ` is trivial. Left: `D_n` (`n ≥ 5`), `E_6`–`E_8`.
`E_6`, `E_7` (same file): `decide +kernel` handles 720 permutations in about 5 s and 5040 in about 35 s, with only the standard axioms (plain `decide` hits `maxRecDepth`). `E_8` would take several minutes; not done.
`D_n`, `n ≥ 5` (same file): `σ 0 = 0` (an inner vertex has two neighbours, `0` has one; and if
`σ 0` were a fork leaf, `σ 1` would be the branch vertex, three neighbours against two). Then the
chain induction up to `n - 3`, and the last two vertices are fixed or exchanged. Traps: `omega` does
not see through `True ∧ …` left by `simp only [dAdj]` (add `true_and`), and loses `set` variables;
`split_ifs` on `D n` under a swap times out, so go through `D_eq_neg_one_iff` and `D_off_diag`.
Only `E_8` is left of the list.
`E_n`, `n ≥ 7` (same file): the branch vertex `3` is fixed (three distinct neighbours, every other
vertex has at most two), then `1` (its leaf), `2`, `0`, and the long arm by induction. `decide
+kernel` for `E_8` hit the kernel's deterministic timeout after about 5 CPU-minutes, so the proof
was needed; the proof also replaces the 35 s `decide` for `E_7`. Trap: `omega` treats `v 1 p` and
`v 1 p'` (same function, different proof terms) as different atoms; rewrite the value first. The
list of 7.4.6 is complete (orders only).
XIX 1.10.3 with `j` (same file, `isReductiveCentre_of_groupRoots`): `jSections j :=
constSections (iso.hom ≫ j)`; `specPt (coefHom (ringDiagHom eG (jSections j))) = j ≫ eG`
(`specPt_coefHom`, `ringDiagHom_app` by `erw`, `specPt (univAlg K M K) = 𝟙`), so `(j ≫ eG).left =
Spec.map coefHom`, which gives XIX's `hψ` (as in `toAlgHom_comp_diagMap`: present `t.left` with
target `Spec (.of …)` before `toRingHom_comp_specMap`). Checked with `lake env lean` (audit running).
CheckSGA3: 11968 declarations clean (through `DynkinAutomorphismList`); `isReductiveCentre_of_groupRoots` checked by `#print axioms`. Build 38748.
XXI 7.4.6 group structures (same file): `E_Δ ≃* matrixSymmetries A` (`permCongrHom.subgroupMap`); order 2 gives `ℤ/2` (`mulEquivOfPrimeCardEq`); `D₄`: `extendDomainHom` from `Perm (Fin 3)` onto the three ends, range = symmetries by `decide` and a card count. 7.4.6 is complete.
XXI 7.5.2, part of the list (`ExposeXXI/PMorphismTypes`, new): a symmetric Cartan matrix gives one
root length (`ell_mul_cartan_symm`, `isConn_cartan`, `exists_mem_support`, `rootForm_indexEquiv`),
so `q` is constant on `A`, `D`, `E`. A non-constant `q` forces `B_n`, `C_n`, `F_4`, `G_2`
(`isListed_cartan`). Build 38749.
`p = 3` onto `G₂` (same file): the lengths are `c, 3c` (`rootForm_G₂`; mathlib's `G₂` has `-3` at `(0, 1)`, so `g 0` is short), and `q_i c = q_j 3c` with `q = 2^e` contradicts `3 ∤ 2^e`.
`p = 2` onto `F₄` (same file): lengths `c, c, 2c, 2c` on the simple roots from three `ell_mul_cartan_symm`, and `2 ∤ 3^e`.
`p = 2` onto `B_n`, `C_n` (same file): chain induction on the simple roots with entry lemmas `B_apply_succ`, `B_apply_last` (`split_ifs <;> omega` on single entries; rewriting `if`s inside an equation was brittle); generic `p_eq_two_of_lengths`. Left of 7.5.2: the source types.
CheckSGA3: 12061 declarations clean, all of this stretch's files (an earlier run printed nothing: it ran while sources were being edited; rerun after the build). Build 38749.
XXI 7.5.2 sources (`ExposeXXI/PMorphismPinned`, new): for a pinned `p`-morphism with `q` not
constant, `q ℓ` is constant (two uses of `p_eq_two_or_three`), and then `q_mul_pairing` with
`ell_mul_cartan_symm` gives `cartan b₁ (u i) (u j) = cartan b j i`: the source has type `Aᵀ`.
`B_transpose` (mathlib) and `Fin.rev` for `F₄ᵀ`, `G₂ᵀ` give the four cases. Build 38750.
`cartan_eq_of_q_eq` (same file): `q` constant ⇒ same Cartan matrix (no irreducibility needed).
CheckSGA3: 12069 declarations clean, through `PMorphismPinned`. Build 38750.
`cartan_mul_cartan_eq` (same file): `a'_{ij} a'_{ji} = a_{ij} a_{ji}` for pinned `p`-morphisms (multiply the two `q_mul_pairing` identities); in rank 2 this is 7.5.3's same type.
VIII 4.3, faithfulness (`ExposeVIII/TorsorsDegreeOne`, new): algebra maps out of a unit-graded
`ℤ`-algebra agreeing on `A₁` are equal (degree `-m` from `m` by `f x = Σ f(x aᵢ) g(bᵢ)` with
`Σ aᵢ bᵢ = 1`; sums of degrees through `bijective_mulMap`). Build 38751.
CheckSGA3: 12076 declarations clean, through `TorsorsDegreeOne`. Build 38751.
XXI 7.2.4 converse, a precision (no Lean): for root data on `(M, M*)` it needs `α*/2 ∈ M*` for short `α`; it fails for simply connected `B₂`. Recorded in the open items; formalize over `ℚ` or with the hypothesis.
`q_eq_mul_of_lt` (same file): with `q` not constant, `q(s) = p q(l)` for `ℓ(s) < ℓ(l)` (`ell_cases` gives a ratio 2 or 3, which must be a power of `p`). This is the content of 7.5.3's special rows.
`PMorphismComposites` (new): composites of two `p`-morphisms with non-constant `q` have constant `q` (7.5.1's `q_sq_mul_ell` makes `ℓ'(u α)` proportional to `q_g(α)`; `q_f ℓ'` is constant). XXI 7.5 is done. Build 38752.
CheckSGA3: 12078 declarations clean, through `PMorphismComposites`. Build 38752.
II 4.11.5, step 1 (`CoadjointComodule`): `comul_comp_antipode`, `Δ ∘ S = (S ⊗ S) τ Δ` for commutative
Hopf algebras, as `(xy)⁻¹ = y⁻¹ x⁻¹` in `G(A ⊗ A)`. Step 2 (the coaction on `Ω_A`) needs mathlib's
`tensorKaehlerEquivBase R S A B` with `S = A`, which wants both `Algebra.TensorProduct.leftAlgebra`
and `rightAlgebra` on `A ⊗ A`. Use a type synonym `A'` for the parameter copy. Not started.
II 4.11.5 (`ExposeII/InvariantDifferentials`, new, about 420 lines): `ω ≅` left-invariant forms for
affine `G` over `Spec R`. Unlike the plan above, no Kähler base change was needed:
- `λ : Ω → A ⊗ Ω` is lifted from the derivation `(1 ⊗ d) ∘ Δ` into a type synonym `TwTensor := A ⊗ Ω`
  with `Module A` through `Δ` (`Module.compHom` of `act : A ⊗ A →ₐ End_R(A ⊗ Ω)`).
- `untw := LinearEquiv.refl` moves between the synonym and `A ⊗ Ω`. `show … from` leaves `have`
  terms that block `rw`.
- The proofs are linear-map identities: `TensorProduct.induction_on` plus
  `Coalgebra.coassoc_apply` / `coassoc_symm_apply` and `rTensor_counit_comul`. No `Coalgebra.Repr`.
- Injectivity uses `ψ(x ⊗ w) = S(x) w`: `ψ ∘ λ = j ∘ e`, checked on `span_A (range d)` since both
  sides are `ε`-semilinear.
Build 38753.
XII 4.9 (`ExposeXII/NilpotentLieAlgebras`, new): the main step on Hopf algebras.
- `[δ ∘ φ, X] = δ(α) X` for `X ∈ 𝔤^α`, via `mem_weightSpace_iff` at the dual-number point
  `dualPointAlgHom δ`.
- The ring computation `(1 + eL) X (1 + eL)⁻¹ = X + e[L, X]` for `e² = 0` is an abstract lemma over
  `[Ring W] [Module S W]` (`conj_one_add_smul`). `sub_mul`/`one_mul` don't `rw` on `WithConv`.
- If `ad` is nilpotent on `𝔤` and the roots generate `Γ`, then `Lie(T) = 0`, and a free `Γ` is
  trivial.
Left: the scheme-level assembly (see the open items row).
Same file: `lieTransport_bracket` (the transport `𝔤 ≃ Der(C, k)` of XIX takes the bracket to the
convolution commutator; through `Lie.mapHom_bracket`, `lieEquiv_bracket`, and
`algHom_comp_convMul_distrib` for `baseRingEquiv`), so `eq_one_of_isNilpotent_lie` takes "`Lie(G)`
nilpotent" for the group scheme's own Lie algebra.
CheckSGA3: 12199 declarations clean (through `InvariantDifferentials`). Build 38754 with `NilpotentLieAlgebras`; its theorems checked by `#print axioms`.
XII 4.9 done as SGA states it (`ExposeXII/NilpotentLieUnipotent`, new): `isUnipotent_of_isNilpotent_lie`.
The steps were:
- the maximal torus (XIV);
- `exists_torusSections_mono`, with the rank from `isMaximalTorus_iff_hasRankAt`;
- XII 4.8 (`isReductiveCentre_of_roots_of_field`);
- "the centre is trivial ⇒ `N = M`", through the canonical point of `D(M/N)` over `k[M/N]`
  (`k`-points don't suffice in characteristic `p`);
- `eq_one_of_isNilpotent_lie` gives `r = 0`, then XIX `isUnipotent_of_reductiveRank_eq_zero`.
Build 38755.
XII 4.7 d) over a field, on points (`ExposeXII/AdjointTorusKernel`, new): `conj_eq_self_iff_roots`.
`t` acts trivially on `𝔤` iff `α(t) = 1` for all roots: from `mem_weightSpace_iff` and
`isInternal_weightSpace`, using `Submodule.iSup_induction'`. With 4.8, the kernel is the reductive
centre.

CheckSGA3: 12231 declarations clean (through `NilpotentLieUnipotent`); `AdjointTorusKernel` checked by `#print axioms`. Build 38756.

## Stopping (2026-12-09)

Stopped at the user's request; everything is committed to `main` together with the uncommitted
work of earlier agents that was in the tree (sga1-43, sga4-42 and others).

What's left, and what I'd try next:
- The user asked (2026-12-09) not to re-formalize what Axiom's Stacks library already proves: grep
  `lean/.lake/packages` for the statement before starting an item, and record "covered by Stacks
  (tag)" instead of proving it again.
- XII 4.7 d) over any base, and as a subgroup scheme: the kernel of `T → GL(𝔤)` as a
  `SubgroupSections` (M).
- XII 4.8 on any base: glue with `isReductiveCentre_of_sieve`, with the root weights stated on
  geometric fibres (M).
- XIX 1.9, the semisimple rank: needs `rad(G_K) = rad(G)_K` (M).
- XVII 3.5 (iii): a central composition series (M).
- III 2.12–2.14: the weight decomposition of `lieKer F (R/J) ((R/J) ⊗ V)` (M).
- The open-items rows are current; most remaining rows are M or larger.
