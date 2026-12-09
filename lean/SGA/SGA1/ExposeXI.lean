/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.Geometry
import SGA.SGA1.ExposeXI.NonabelianCohomology
import SGA.SGA1.ExposeXI.CohomologySequence
import SGA.SGA1.ExposeXI.PrincipalCovering
import SGA.SGA1.ExposeXI.Kummer
import SGA.SGA1.ExposeXI.KummerSequence
import SGA.SGA1.ExposeXI.KummerTorsor
import SGA.SGA1.ExposeXI.ArtinSchreier
import SGA.SGA1.ExposeXI.AbelianH1
import SGA.SGA1.ExposeXI.GroupSheaves
import SGA.SGA1.ExposeXI.KummerCohomology
import SGA.SGA1.ExposeXI.ArtinSchreierCohomology
import SGA.SGA1.ExposeXI.PrincipalBundle
import SGA.SGA1.ExposeXI.GroupSchemeSequence
import SGA.SGA1.ExposeXI.ZariskiComparison
import SGA.SGA1.ExposeXI.PicardComparison
import SGA.SGA1.ExposeXI.FundamentalGroupCohomology
import SGA.SGA1.ExposeXI.AffineSheaves
import SGA.SGA1.ExposeXI.AdditiveTorsors
import SGA.SGA1.ExposeXI.MultiplicativeTorsors
import SGA.SGA1.ExposeXI.Representability
import SGA.SGA1.ExposeXI.AssociatedBundle
import SGA.SGA1.ExposeXI.KummerCovering
import SGA.SGA1.ExposeXI.TwistedPrincipal
import SGA.SGA1.ExposeXI.GeneralLinearTorsors
import SGA.SGA1.ExposeXI.FiniteEtaleGroups
import SGA.SGA1.ExposeXI.ContractedProduct
import SGA.SGA1.ExposeXI.ArtinSchreierScheme
import SGA.SGA1.ExposeXI.AbelianFundamentalGroup
import SGA.SGA1.ExposeXI.LatticeIndex
import SGA.SGA1.ExposeXI.EtaleDiscriminant
import SGA.SGA1.ExposeXI.ProjectiveLineAlgebra
import SGA.SGA1.ExposeXI.ProjectiveLine
import SGA.SGA1.ExposeXI.SimplyConnectedProduct
import SGA.SGA1.ExposeXI.ProjectiveLinePower
import SGA.SGA1.ExposeXI.BirationalTransfer
import SGA.SGA1.ExposeXI.GenericLine
import SGA.SGA1.ExposeXI.ProjectiveSpace
import SGA.SGA1.ExposeXI.ProjectiveSpaceSimplyConnected
import SGA.SGA1.ExposeXI.RationalVarieties
import SGA.SGA1.ExposeXI.UnirationalVarieties
import SGA.SGA1.ExposeXI.BirationalInvariance
import SGA.SGA1.ExposeXI.RamifiedLattice
import SGA.SGA1.ExposeXI.TameDiscriminant
import SGA.SGA1.ExposeXI.TameCovering
import SGA.SGA1.ExposeXI.TameGaloisCovering
import SGA.SGA1.ExposeXI.SerreLang
import SGA.SGA1.ExposeXI.AbelianVariety
import SGA.SGA1.ExposeXI.AbelianVarietyCovering
import SGA.SGA1.ExposeXI.AbelianVarietyIsogeny
import SGA.SGA1.ExposeXI.AbelianVarietyMulN
import SGA.SGA1.ExposeXI.AbelianVarietyQuotient
import SGA.SGA1.ExposeXI.MultiplicativeGroupCovering
import SGA.SGA1.ExposeXI.MultiplicativeGroupCoveringCompositum
import SGA.SGA1.ExposeXI.MultiplicativeGroupCoveringField
import SGA.SGA1.ExposeXI.MultiplicativeGroupCoveringKummer
import SGA.SGA1.ExposeXI.SerreUnirational
import SGA.SGA1.ExposeXI.TateModule
import SGA.SGA1.ExposeXI.TateModuleFunctoriality
import SGA.SGA1.ExposeXI.TateModulePrimary
import SGA.SGA1.ExposeXI.TateModulePrimeToP
import SGA.SGA1.ExposeXI.TateModuleProduct
import SGA.SGA1.ExposeXI.UnirationalCovers
import SGA.SGA1.ExposeXI.UnirationalCoversGalois
import SGA.SGA1.ExposeXI.UnirationalCoversParametrization
import SGA.SGA1.ExposeXI.UnirationalCurves
import SGA.SGA1.ExposeXI.UnirationalForms
import SGA.SGA1.ExposeXI.UnirationalFormsAlgebra
import SGA.SGA1.ExposeXI.UnirationalFormsZero

import SGA.SGA1.ExposeXI.AbelianVarietyCube
import SGA.SGA1.ExposeXI.AbelianVarietyCubeOpenness
import SGA.SGA1.ExposeXI.AbelianVarietyKernel
import SGA.SGA1.ExposeXI.HodgeLefschetz
import SGA.SGA1.ExposeXI.HodgeLefschetzAlgebra
import SGA.SGA1.ExposeXI.HodgeLefschetzDescent
import SGA.SGA1.ExposeXI.HodgeLefschetzDescentAlgebra
import SGA.SGA1.ExposeXI.HodgeLefschetzSpread
import SGA.SGA1.ExposeXI.HodgeSymmetryComplex
import SGA.SGA1.ExposeXI.SerreUnirationalProjective
import SGA.SGA1.ExposeXI.MulNIsogeny
import SGA.SGA1.ExposeXI.AbelianVarietyExtensionLifting
import SGA.SGA1.ExposeXI.AbelianVarietyExtension
import SGA.SGA1.ExposeXI.AbelianVarietyExtensionClasses
import SGA.SGA1.ExposeXI.GeneralLinearLocallyFreeFrames
import SGA.SGA1.ExposeXI.GeneralLinearLocallyFreeAssociated
import SGA.SGA1.ExposeXI.GeneralLinearLocallyFree
import SGA.SGA1.ExposeXI.GeneralLinearLocallyFreeStacks
import SGA.SGA1.ExposeXI.RootsOfUnityTorsorScheme
import SGA.SGA1.ExposeXI.RootsOfUnityCharacters
import SGA.SGA1.ExposeXI.SymplecticForms
import SGA.SGA1.ExposeXI.AdditiveExtensions
import SGA.SGA1.ExposeXI.FormGroup
import SGA.SGA1.ExposeXI.SymplecticTorsors
import SGA.SGA1.ExposeXI.OrthogonalTorsors
import SGA.SGA1.ExposeXI.PrincipalH1Group
import SGA.SGA1.ExposeXI.BaerSum
import SGA.SGA1.ExposeXI.IsogenyQuotient
import SGA.SGA1.ExposeXI.ArtinSchreierWittAlgebra
import SGA.SGA1.ExposeXI.ArtinSchreierWitt
import SGA.SGA1.ExposeXI.ConstantGroupTorsors
import SGA.SGA1.ExposeXI.ArtinSchreierWittCoverings
import SGA.SGA1.ExposeXI.AlphaTorsors
import SGA.SGA1.ExposeXI.WittTorsors
import SGA.SGA1.ExposeXI.SimplyConnectedFibres
import SGA.SGA1.ExposeXI.ProjectiveSpaceFamily
import SGA.SGA1.ExposeXI.ConeAlgebra
import SGA.SGA1.ExposeXI.ConeFibre
import SGA.SGA1.ExposeXI.ConeLift
import SGA.SGA1.ExposeXI.ConeCover
import SGA.SGA1.ExposeXI.ConeSimplyConnected
import SGA.SGA1.ExposeXI.ConeBlowupAlgebra
import SGA.SGA1.ExposeXI.ConeBlowup
import SGA.SGA1.ExposeXI.ConeVertexFibre
import SGA.SGA1.ExposeXI.ConeNormal
import SGA.SGA1.ExposeXI.ConeSpecialization
import SGA.SGA1.ExposeXI.FreeProductQuotient
import SGA.SGA1.ExposeXI.FreeProductFibres
import SGA.SGA1.ExposeXI.KummerAction
import SGA.SGA1.ExposeXI.ZariskiExample
import SGA.SGA1.ExposeXI.ZariskiExampleLine
import SGA.SGA1.ExposeXI.ConeDegeneration
import SGA.SGA1.ExposeXI.FermatHypersurface
import SGA.SGA1.ExposeXI.FermatHypersurfaceSmooth
import SGA.SGA1.ExposeXI.UnirationalCharts
import SGA.SGA1.ExposeXI.UnirationalChartsExistence
import SGA.SGA1.ExposeXI.UnirationalCochains
import SGA.SGA1.ExposeXI.UnirationalCocycles
import SGA.SGA1.ExposeXI.UnirationalContradiction
import SGA.SGA1.ExposeXI.UnirationalCoordinates
import SGA.SGA1.ExposeXI.UnirationalCore
import SGA.SGA1.ExposeXI.UnirationalDifferentialForms
import SGA.SGA1.ExposeXI.UnirationalDlogCocycle
import SGA.SGA1.ExposeXI.UnirationalFamily
import SGA.SGA1.ExposeXI.UnirationalFlag
import SGA.SGA1.ExposeXI.UnirationalFlagTrace
import SGA.SGA1.ExposeXI.UnirationalFormTrace
import SGA.SGA1.ExposeXI.UnirationalPairing
import SGA.SGA1.ExposeXI.UnirationalPlaces
import SGA.SGA1.ExposeXI.UnirationalPositivity
import SGA.SGA1.ExposeXI.UnirationalResidue
import SGA.SGA1.ExposeXI.UnirationalSectionData
import SGA.SGA1.ExposeXI.UnirationalSections
import SGA.SGA1.ExposeXI.UnirationalSimplyConnected
import SGA.SGA1.ExposeXI.ValuationDeterminant
import SGA.SGA1.ExposeXI.FermatDegeneration
import SGA.SGA1.ExposeXI.SymmetricPower
import SGA.SGA1.ExposeXI.JacobianFundamentalGroup
import SGA.SGA1.ExposeXI.PlaneDegeneration
import SGA.SGA1.ExposeXI.CuspidalCubic
import SGA.SGA1.ExposeXI.UnionSimplyConnected
import SGA.SGA1.ExposeXI.ConicAndLine
import SGA.SGA1.ExposeXI.ProjectiveLinePowerMap
import SGA.SGA1.ExposeXI.ZariskiExampleProjectiveLine
import SGA.SGA1.ExposeXI.AbelianVarietyRigidity
import SGA.SGA1.ExposeXI.BundleOver
import SGA.SGA1.ExposeXI.PrimitiveBundle
import SGA.SGA1.ExposeXI.AbelianVarietyExtensionGeneral
import SGA.SGA1.ExposeXI.BundleRepresentability
import SGA.SGA1.ExposeXI.AbelianVarietyPrimitive
import SGA.SGA1.ExposeXI.TorsorPoints
import SGA.SGA1.ExposeXI.MultiplicativeLineBundle
import SGA.SGA1.ExposeXI.CartierDualTorsors
import SGA.SGA1.ExposeXI.CartierDualPicard
import SGA.SGA1.ExposeXI.CartierDualSurjective
import SGA.SGA1.ExposeXI.CartierDualSplitting
import SGA.SGA1.ExposeXI.FiniteSchemeLineBundle
import SGA.SGA1.ExposeXI.CartierDualFormula
import SGA.SGA1.ExposeXI.CartierDualPairing
import SGA.SGA1.ExposeXI.AbelianVarietyCartierDual
import SGA.SGA1.ExposeXI.KummerExamples
import SGA.SGA1.ExposeXI.KummerGroupScheme
import SGA.SGA1.ExposeXI.FactorialPicard
import SGA.SGA1.ExposeXI.FiniteEtaleGroupsFunctorial
import SGA.SGA1.ExposeXI.H1Product
import SGA.SGA1.ExposeXI.LocallyTrivialSequence
import SGA.SGA1.ExposeXI.FpqcCohomology
import SGA.SGA1.ExposeXI.FiniteCoverExample
import SGA.SGA1.ExposeXI.FiniteCoverNotExact
import SGA.SGA1.ExposeXI.AssociatedBundleBaseChange
import SGA.SGA1.ExposeXI.RepresentabilityGeneral
import SGA.SGA1.ExposeXI.QuasiProjectiveBundles
import SGA.SGA1.ExposeXI.FpqcCoboundary
import SGA.SGA1.ExposeXI.CurveJacobianFundamentalGroup
import SGA.SGA1.ExposeXI.ExtensionGroupLaw
import SGA.SGA1.ExposeXI.QuotientOfFullDegree
import SGA.SGA1.ExposeXI.ProjectiveConeChart
import SGA.SGA1.ExposeXI.ProjectiveConeBlowup
import SGA.SGA1.ExposeXI.ProjectiveConeCounterexample
import SGA.SGA1.ExposeXI.PencilBlowup
import SGA.SGA1.ExposeXI.SerreSurfacePoint
import SGA.SGA1.ExposeXI.SerreSurfaceChart
import SGA.SGA1.ExposeXI.SerreSurfaceParameters
import SGA.SGA1.ExposeXI.ProjectiveConePushforward
import SGA.SGA1.ExposeXI.SerreSurfaceQuotient
import SGA.SGA1.ExposeXI.SerreSurfaceBlowup
import SGA.SGA1.ExposeXI.SerreSurfacePencil
import SGA.SGA1.ExposeXI.SerreSurfaceNearMap
import SGA.SGA1.ExposeXI.SerreSurfaceOffMap
import SGA.SGA1.ExposeXI.SerreSurfaceGlue
import SGA.SGA1.ExposeXI.SerreSurfaceMap
/-!
# SGA 1, Exposé XI — Examples and complements

English translation: `translation/SGA1/ExposeXI/` (repo root).
This module is the barrel for the Lean formalization of the exposé.

* §1–§3 (projective spaces, unirational and abelian varieties, cones): statements, with
  `π₁ = 0` expressed through finite étale covers and "`π₁` finite" through the fundamental group
  of Exposé V, and the formal Eckmann–Hilton argument (`Geometry`). XI.1.1: `π₁(ℙʳ_k) = 1` for
  `k` algebraically closed and every `r` (`ProjectiveSpaceSimplyConnected`), by the Riemann–Roch
  inequality for a pair of lattices over `F[t]`, `F[t⁻¹]` (`LatticeIndex`,
  `ProjectiveLineAlgebra`) and the constancy of discriminants of étale algebras
  (`EtaleDiscriminant`), applied to `ℙ¹` (`ProjectiveLine`) and to the generic line through a
  point of `ℙʳ` (`GenericLine`, `IndexedProjectiveSpace`); products of simply connected schemes, the
  powers `(ℙ¹)ʳ` and products of projective spaces (`SimplyConnectedProduct`,
  `ProjectiveLinePower`). XI.1.2: a proper normal rational variety is simply connected
  (`RationalVarieties`); XI.1.3: a proper normal unirational variety has finite fundamental group
  (`UnirationalVarieties`, with the parametrization `ℙʳ ⇢ X` and its extension in
  `UnirationalCoversParametrization`); both from purity X.3.3 and XI.1.1. For a given birational
  map between regular varieties, the same follows from X.3.4 (`BirationalTransfer`,
  `BirationalInvariance`).
* XI.1.4 (Serre), for `X` projective as in SGA: `serreUnirationalProjectiveStatement`
  (`UnirationalSimplyConnected`), without Hodge theory. For `X` proper it is only conditional:
  `serreUnirationalSimplyConnectedStatement_of_hodgeSymmetryZero`
  (`SerreUnirational`) proves it from Hodge symmetry `h^{0,q} = h^{q,0}`
  (`HodgeSymmetryZeroStatement`, transcendental), its only open input. The other steps of Serre's
  proof are proved: a proper unirational variety in characteristic `0` has no nonzero regular
  `q`-forms, `q > 0`, without smoothness (`regularForms_eq_bot_of_isUnirational`,
  `UnirationalForms`, `UnirationalFormsAlgebra`); an integral finite étale covering of a
  unirational variety is unirational (`isUnirational_of_isFinite_of_etale`, `UnirationalCovers`);
  `χ(𝒪)` is multiplicative in finite étale coverings (`eulerCharFiniteEtaleStatement`, in
  `SGA.Foundations.Cohomology`). In every characteristic: unirational curves are simply connected,
  by Lüroth (`UnirationalCurves`); `#π₁(X)` divides the separable degree of any unirational
  parametrization, so `X` is simply connected when the parametrization is purely inseparable
  (`natCard_etaleFundamentalGroup_dvd_finSepDegree`, `isSimplyConnected_of_isPurelyInseparable`,
  `UnirationalCoversGalois`). The case `q = 0` of Hodge symmetry holds
  (`finrankH_unit_zero_eq_finrank_regularForms_zero`, `UnirationalFormsZero`).
* §2 (abelian varieties): XI.2, the fundamental group of a proper connected reduced monoid scheme
  (e.g. an abelian variety) over an algebraically closed field is commutative, by X.1.7
  (`AbelianFundamentalGroup`). The key step of XI.2.1 (Serre–Lang): every connected étale
  covering of an abelian variety is dominated by multiplication by some `n > 0`, since `n_A`
  induces `σ ↦ σⁿ` on the commutative group `π₁(A)` (`SerreLang`). XI.2.1 itself,
  `π₁(A) ≅ T(A) = lim_n K_n`, is `AbelianVarietyFundamentalGroupStatement` (`TateModule`, with
  `K_n` and `T(A)` in `AbelianVariety`), and its `ℓ`-primary clause is
  `AbelianVarietyPrimaryComponentStatement` (`TateModulePrimary`). The canonical map
  `T(A) → π₁(A, 0)` exists in every characteristic (`tateModuleToFundamentalGroup`). XI.2.1 is
  proved in characteristic `0` (`exists_tateModule_equiv_of_charZero`, `AbelianVarietyMulN`:
  `n_A` is étale for `n` invertible in `k`) and from SGA's cited fact that every `n_A` is an
  isogeny (`abelianVarietyFundamentalGroupStatement_of_mulNIsogeny`, `AbelianVarietyIsogeny`,
  `AbelianVarietyQuotient`: the étale covering `A ⟶ A / K_n`, descended along the radicial
  `A / K_n ⟶ A` by IX.4.10); its `ℓ`-primary clause is proved for every prime `ℓ ≠ char k`
  (`abelianVarietyPrimaryComponent_of_natCast_ne_zero`, `TateModulePrimeToP`). SGA's
  `T(A) = ∏_ℓ T_ℓ(A)` (`tateModuleEquivPi`) and the equivalence of the two parts of XI.2.1 are in
  `TateModuleProduct`, so in characteristic `p > 0` XI.2.1 for `A` is equivalent to its
  `p`-primary clause (`abelianVarietyFundamentalGroupConclusion_iff_primaryComponent_charP`). The
  functoriality in `A` (SGA's remark after XI.2.1) is in `TateModuleFunctoriality`. XI.2 before
  XI.2.1, connected case: a connected étale covering `A' ⟶ A` pointed over the origin has a unique
  group law with the marked point as origin making it a homomorphism
  (`existsUnique_grpObj_coveringOver`, `AbelianVarietyCovering`), and is an isogeny
  (`isFinite_coveringHom`, `surjective_coveringHom`); SGA's "every isogeny is a quotient of some
  `n_A`" holds for these coverings when the `n_A` are surjective
  (`exists_surjective_isMonHom_comp_eq_mulN`), in particular in characteristic `0`
  (`exists_surjective_isMonHom_comp_eq_mulN_of_charZero`). In every characteristic
  (`MulNIsogeny`, from Axiom's Stacks library: the theorem of the cube, Stacks 0BFG and 03RP):
  `n_A` is an isogeny for every `n > 0` (`mulNIsogenyStatement`), hence XI.2.1 and its
  `ℓ`-primary clause for every prime `ℓ` (`abelianVarietyFundamentalGroupStatement`,
  `abelianVarietyPrimaryComponentStatement`) and the quotient statement for connected étale
  coverings (`exists_surjective_isMonHom_coveringOver_comp_eq_mulN`); Weil's results on `K_n` and
  `T_ℓ(A)` recalled after XI.2.1 (`nonempty_torsionPoints_addEquiv`,
  `nonempty_tateModuleAt_linearEquiv`, `exists_torsionPoints_char_pow_addEquiv`). XI.2,
  disconnected principal coverings, for an ordinary finite commutative group `G`
  (`AbelianVarietyExtensionLifting`: lifting along a morphism of bases, V.6.1 for coverings of a
  connected scheme; `AbelianVarietyExtension`, `AbelianVarietyExtensionClasses`): a pointed
  principal covering has a unique group structure with the marked point as origin for which
  `A' ⟶ A` is a homomorphism and `G` acts by translations
  (`existsUnique_grpObj_principalCovering`; SGA leaves the last condition implicit, and without
  it the uniqueness fails for disconnected `A'`), and `Ext(A, G) → H¹(A, G)` is a bijection of
  sets (`extEquivPrincipalH1`).
* For XIII.2.12 (`g = 0`, `n = 1`): the lattice method for coverings of `ℙ¹` étale over `𝔸¹` and
  tamely ramified at `∞` (`RamifiedLattice`, `TameDiscriminant`, `TameCovering`), and the
  triviality of Galois coverings of `𝔸¹` of degree prime to `p` (`TameGaloisCovering`). For
  XIII.2.12 (`g = 0`, `n = 2`): a connected Galois covering of `𝔾_m` of degree prime to `p`, over
  an algebraically closed field, has cyclic group (`isCyclic_algEquiv_of_laurent`,
  `MultiplicativeGroupCovering`), by Abhyankar's lemma X.3.6 along the Kummer covering `z ↦ zᵈ`
  and the case `n = 1`, without Riemann existence (`MultiplicativeGroupCoveringKummer`,
  `MultiplicativeGroupCoveringField`, `MultiplicativeGroupCoveringCompositum`).
* §4 (principal homogeneous bundles): XI.4.1–XI.4.3 over an arbitrary base (`PrincipalBundle`);
  XI.4.4–XI.4.5 for group schemes and sheaves of groups, with the homomorphism properties of `∂`
  and of `H¹` (`GroupSchemeSequence`, `AbelianH1`); XI.4.7, locally trivial bundles and Zariski
  cohomology (`ZariskiComparison`); the group-theoretic sequence of XI.4.5/XI.4.9
  (`NonabelianCohomology`); representability of fpqc sheaves locally represented by affine
  schemes, by VIII.2.1 and Zariski gluing (`Representability`), hence of torsors under affine
  groups (footnote 296) and the associated bundles `P^(H)` (`AssociatedBundle`) and `E^(P)`
  (`ContractedProduct`).
* §5: `(*)` for constant groups, `H¹(S, 𝒢) ≅ Hom(π₁, 𝒢)/conj` (`FundamentalGroupCohomology`,
  group-theoretic side in `NonabelianCohomology`), for a finite `π₁`-group in a Galois category
  (`TwistedPrincipal`), and for a finite étale group scheme `G`,
  `H¹(S, G) ≅ H¹(π₁(S, s̄), G(s̄))` (`FiniteEtaleGroups`); XI.5.1 and
  XI.5.3 for `𝔾_a`, `𝔾_m` (Hilbert 90) and `GL_n` (`AdditiveTorsors`, `MultiplicativeTorsors`,
  `GeneralLinearTorsors`, `PicardComparison`), with the reduction to a faithfully flat affine
  covering in `AffineSheaves`; affine principal coverings (`PrincipalCovering`). After XI.5.3,
  `H¹(S, GL(n)_S)` is in bijection with the set of isomorphism classes of locally free Modules of
  rank `n` (`h1GLnEquivLocallyFree`, `GeneralLinearLocallyFree`, through torsors of frames,
  `GeneralLinearLocallyFreeFrames`, and associated Modules, `GeneralLinearLocallyFreeAssociated`;
  with the Stacks library's `IsFiniteLocallyFreeOfRank`, `h1GLnEquivFiniteLocallyFreeOfRank`,
  `GeneralLinearLocallyFreeStacks`).
* §6 over affine bases: `Kummer`, `KummerSequence`, `KummerTorsor` (Kummer coverings are torsors
  under the Hopf algebra `R[ℤ/n]`), `ArtinSchreier`; over an arbitrary base, in fpqc cohomology:
  the sheaves `𝔾_a`, `𝔾_m` (`GroupSheaves`), exactness of the Kummer and Artin–Schreier sequences
  and XI.6.4–6.6, XI.6.8–6.10 (`KummerCohomology`, `ArtinSchreierCohomology`,
  `CohomologySequence`), with `Pic(S)` in `PicardComparison`; over an affine base, `∂ a` is the
  class of the Kummer covering `Spec Γ(S)[T]/(Tⁿ - a)` (`KummerCovering`); `(ℤ/p)_S` is the
  constant group scheme `ℤ/p = Spec Γ(S)[T]/(Tᵖ - T)` and, for `S` connected and affine,
  `Γ(S)/℘Γ(S) ≅ Hom_cont(π₁(S), ℤ/p)` (`ArtinSchreierScheme`).

Open (stated; see `lean/SGA/Foundations/README.md`): XI.1.4 for `X` proper but not projective, which is stronger
than SGA (`SerreUnirationalSimplyConnectedStatement`). It follows from step 2 of Serre's proof
(`UnirationalStructureSheafVanishingStatement`;
`serreUnirationalSimplyConnectedStatement_of_vanishing`), itself a consequence of
`HodgeSymmetryZeroStatement` for `q ≥ 1`. Not formalized: the group structures in XI.2's
`Ext(A, G) ≅ H¹(A, G)`, and Serre's theorem for `G` a commutative group scheme of finite type;
the identification of `H¹(S, 𝔾_a)` with the extensions of `𝒪_S` by itself after XI.5.3; SGA's
"every isogeny is a quotient of some `n_A`" for isogenies that are not étale.
-/
