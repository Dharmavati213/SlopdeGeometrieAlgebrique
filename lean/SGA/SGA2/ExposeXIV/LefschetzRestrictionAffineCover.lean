/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.LocalDualityAffineCover
import SGA.SGA2.ExposeXIV.ProperSupportDepthEtale

/-!
# SGA 2 XIV.4.4 over a complete strictly local base

* `subsingleton_supported_of_hasEtaleDepthComplex`: if `K` has `T`-depth `≥ n`, then `H^k_T(S, K) = 0` for `k < n`.
* `bijective_closedRestrictionMap_of_hasEtaleDepthComplex`: XIV.4.1, (i) ⇒ (iii), for `S' = S` itself.
* `bijective_closedRestrictionMap_of_affine_cover`: XIV.4.4 over a complete strictly local base, with `T = {t}`, from
  4.3 (`hasEtaleDepthComplex_derivedLowerShriek_of_affine_cover`) and 4.1.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated IsLocalRing

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-- If `K` has `T`-depth `≥ n` (`T` the complement of `V`), then `H^k_T(S, K) = 0` for `k < n`. -/
theorem subsingleton_supported_of_hasEtaleDepthComplex {S : Scheme.{u}} {V : S.Opens} {K : EtaleDerived S}
    {n : ℤ} (h : HasEtaleDepthComplex V K n) (k : ℤ) (hk : k < n) :
    Subsingleton (etaleDerivedCohomology.{u, 0} S k ((supportedDerived V).obj K)) := by
  have hM : DerivedCategory.TStructure.t.IsGE ((supportedDerived V).obj K) n :=
    (DerivedCategory.isGE_iff _ n).2 ((hasEtaleDepthComplex_iff_isZero_supportedCohomologySheaf V K n).1 h)
  have hZ : DerivedCategory.TStructure.t.IsLE (etaleConstantIntegers.{u, 0} S k) k := isLE_etaleConstantIntegers S k
  exact ⟨fun x y ↦ by
    rw [DerivedCategory.TStructure.t.zero_of_isLE_of_isGE x k n hk hZ hM,
      DerivedCategory.TStructure.t.zero_of_isLE_of_isGE y k n hk hZ hM]⟩

/-- A scheme covered by finitely many affine opens is quasi-compact. -/
theorem compactSpace_of_affine_cover {U : Scheme.{u}} {c : ℕ} (V : Fin (c + 1) → U.Opens)
    (hV : ∀ k, IsAffineOpen (V k)) (hcov : ⨆ k, V k = ⊤) : CompactSpace U := by
  refine ⟨?_⟩
  have : (Set.univ : Set U) = ⋃ k, (V k : Set U) := by
    rw [← TopologicalSpace.Opens.coe_iSup, hcov, TopologicalSpace.Opens.coe_top]
  rw [this]
  exact isCompact_iUnion fun k ↦ (hV k).isCompact

/-- **XIV.4.1, (i) ⇒ (iii), for `S' = S`.** If `R_!f(G|_U)` has `T`-depth `≥ N`, then the canonical map
`H^k_{Z!}(X/S, G) ⟶ H^k_{Z∩Y!}(Y/S, j^* G)` is bijective for `k < N - 1` and injective for `k = N - 1`. Here
`Z = g⁻¹(T)`, and `R_!` is computed through the compactification `c` of `g` and the one it induces on `U`. -/
theorem bijective_closedRestrictionMap_of_hasEtaleDepthComplex (Λ : Type) [Ring Λ] {X S U Y : Scheme.{u}}
    {g : X ⟶ S} [QuasiCompact g] (c : CompactificationOf (Over.mk g)) {i : U ⟶ X} [IsOpenImmersion i]
    {j : Y ⟶ X} [IsClosedImmersion j] (hij : Set.range i.base = (Set.range j.base)ᶜ)
    (G : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X)) (V : S.Opens) (N : ℤ)
    (h : HasEtaleDepthComplex V ((plusToEtaleDerived Λ S).obj ((derivedLowerShriek.{u, 0} (i ≫ g)
      (c.restrictOpen i) Λ).obj ((etaleModuleRestriction.{u, 0} Λ i).mapDerivedCategoryPlus.obj G))) N) :
    (∀ k < N - 1, Function.Bijective (fun x : properSupportedCohomology Λ c V G k ↦
        x ≫ (supportedDerived V).map (closedRestrictionMap Λ c j G))) ∧
      Function.Injective (fun x : properSupportedCohomology Λ c V G (N - 1) ↦
        x ≫ (supportedDerived V).map (closedRestrictionMap Λ c j G)) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_derivedLowerShriek_openClosed_maps Λ c hij G
  have hT' := (supportedDerived V).map_distinguished _ ((plusToEtaleDerived Λ S).map_distinguished _ hT)
  exact (forall_subsingleton_etaleDerivedCohomology_iff _ hT' N).1 fun k hk ↦
    subsingleton_supported_of_hasEtaleDepthComplex h k hk

/-- **SGA 2 XIV.4.4, over a complete strictly local base**, from the affine Lefschetz theorem XIV.3.1
(`AffineLefschetzStatement`, from SGA 4 XIX, which uses resolution of singularities) and SGA 5 duality
(`EtaleLocalDualityStatement`). Let `S = Spec A` be complete, strictly local, excellent, of characteristic zero, with
closed point `t`. Let `g : X ⟶ S` be separated of finite type, `U` an open of `X` (the open immersion `i`) that is a
union of `c + 1` affine opens, `Y` a closed subscheme (`j`) with underlying set `X - U`, `m` a power of a prime and `G`
a complex of sheaves of `ℤ/mℤ`-modules on `X`. Suppose `prof_u(G) ≥ n - δ_t(u)` at every point `u` of `U`. Then the
canonical map `H^k_{g⁻¹(t)!}(X/S, G) ⟶ H^k_{(g⁻¹(t) ∩ Y)!}(Y/S, j^* G)` is bijective for `k < n - c - 1` and injective
for `k = n - c - 1`.

How this differs from SGA: SGA takes any excellent `S` of characteristic zero and any closed `T`; here `S` is complete
and strictly local and `T = {t}` (SGA's proof of 4.2 and 4.3 reduces to this case by 4.2.1, which is not formalized).
SGA asks `G` to be bounded below with constructible cohomology; here `G|_U` is asked to be bounded with constructible
cohomology (SGA reduces to bounded complexes by truncation). `R_!g` is computed through a compactification `cX` of
`g`, and `R_!` on `U` and `Y` through the ones it induces (Stacks' `derivedLowerShriek`). -/
theorem bijective_closedRestrictionMap_of_affine_cover (hL : AffineLefschetzStatement.{u})
    (hD : EtaleLocalDualityStatement.{u}) (A : CommRingCat.{u}) [IsNoetherianRing A]
    [StrictlyHenselianLocalRing A] [Algebra ℚ A] (hAc : IsAdicComplete (maximalIdeal A) A)
    (hA : IsExcellent A) {X U Y : Scheme.{u}} {g : X ⟶ Spec A} [IsSeparated g] [LocallyOfFiniteType g]
    [QuasiCompact g] (cX : CompactificationOf (Over.mk g)) {i : U ⟶ X} [IsOpenImmersion i]
    {j : Y ⟶ X} [IsClosedImmersion j] (hij : Set.range i.base = (Set.range j.base)ᶜ)
    (m : ℕ) (hm : IsPrimePow m) (G : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod m) X))
    (hG : IsBoundedConstructible m ((etaleModuleRestriction.{u, 0} (ZMod m) i).mapDerivedCategoryPlus.obj G))
    (B : BigEtaleSite.{u}) (hU : B.Contains U) (n : ℤ)
    (hii : ∀ (x : U) (d : ℕ), pointDelta (i ≫ g) x = d →
      HasEtaleDepthComplexAtPoint B hU ((plusToEtaleDerived (ZMod m) U).obj
        ((etaleModuleRestriction.{u, 0} (ZMod m) i).mapDerivedCategoryPlus.obj G)) x (n - d))
    (c : ℕ) (V : Fin (c + 1) → U.Opens) (hV : ∀ k, IsAffineOpen (V k)) (hcov : ⨆ k, V k = ⊤) :
    (∀ k < n - c - 1, Function.Bijective (fun x : properSupportedCohomology (ZMod m) cX (puncturedSpec A) G k ↦
        x ≫ (supportedDerived (puncturedSpec A)).map (closedRestrictionMap (ZMod m) cX j G))) ∧
      Function.Injective (fun x : properSupportedCohomology (ZMod m) cX (puncturedSpec A) G (n - c - 1) ↦
        x ≫ (supportedDerived (puncturedSpec A)).map (closedRestrictionMap (ZMod m) cX j G)) := by
  have : CompactSpace U := compactSpace_of_affine_cover V hV hcov
  have : QuasiCompact (i ≫ g) := (quasiCompact_iff_compactSpace (i ≫ g)).2 this
  have : Mono i := IsOpenImmersion.mono i
  have : IsSeparated i := IsSeparated.isSeparated_of_mono (f := i)
  have : IsSeparated (i ≫ g) := MorphismProperty.comp_mem _ i g ‹_› ‹_›
  have : LocallyOfFiniteType i :=
    HasRingHomProperty.of_isOpenImmersion (P := @LocallyOfFiniteType) (f := i) fun R _ ↦ RingHom.FiniteType.id R
  have : LocallyOfFiniteType (i ≫ g) := MorphismProperty.comp_mem _ i g ‹_› ‹_›
  have h43 := hasEtaleDepthComplex_derivedLowerShriek_of_affine_cover hL hD A hAc hA (i ≫ g) m hm _ hG B hU n hii
    c V hV hcov (cX.restrictOpen i)
  exact bijective_closedRestrictionMap_of_hasEtaleDepthComplex (ZMod m) cX hij G (puncturedSpec A) (n - c) h43

end SGA.SGA2.ExposeXIV
