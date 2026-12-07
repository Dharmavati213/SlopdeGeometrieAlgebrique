/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Duality/PoincareDualityFibrationStepProof.lean
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Duality/DenseOpenSmoothDuality.lean
-- They were changed for this repository.
import SGA.SGA4.ExposeXVIII.PoincareDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.AffineLineNagata
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing

/-!
# SGA 4, Exposé XVIII, 3.2.5 and 3.2.6: Poincaré duality on a smooth variety, constructible sheaves

Let `k` be algebraically closed, `ℓ` a prime invertible in `k`, and `W` a smooth irreducible variety of
dimension `e` over `k`, not necessarily proper. Let `j : W → X` be a compactification, so that
`H^i_c(W, F) = H^i(X, j_! F) = Ext^i_X(ℤ/ℓ, j_! F)`. We prove that the pairing
`H^i_c(W, F) × Ext^{2e - i}_W(F, ℤ/ℓ) → H^{2e}_c(W, ℤ/ℓ) → ℤ/ℓ` is perfect for every constructible
sheaf `F` of `ℤ/ℓ`-modules on `W`, where the last map is any injective map (there is one, by
`topCohomologyPointClass`).

The proof is an induction on the dimension, from three results of the Stacks library: duality for lisse
sheaves (`lisseDualityOfUnitInput`), purity (`Purity.localPurity`) and the step
`isDualityPerfect_of_dense_open_of_smooth`.

The differences with SGA are in the docstrings. `j_!` is fully faithful on `Ext`, so
`Ext^q_X(j_! F, j_! ℤ/ℓ) = Ext^q_W(F, ℤ/ℓ)`.
-/

universe u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] moduleCat_hasLimitsOfSize isClosedImmersion_restrictOpen_closedSpaceι
  preservesFiniteColimits_restrictOpen_closedSpaceι

attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k]

/-- Stacks' `UnitPoincareDualityUpTo` (duality for the constant sheaf, every dimension, every injective
trace) holds for `ℓ` invertible in `k`. -/
theorem unitPoincareDualityUpTo (hℓ : IsUnit (ℓ : k)) (d : ℕ) : UnitPoincareDualityUpTo ℓ k d := by
  intro e _ W f _ _ _ jc hdim t ht
  exact isDualityPerfect_unitSheaf_of_isGoodTrace ℓ (Purity.localPurity (k := k) (ℓ := ℓ) hℓ)
    (poincareDualityCore_of_isAlgClosed ℓ k hℓ) e f jc hdim t
    (isGoodTraceAux_of_injective hℓ (topCohomologyPointClass ℓ k hℓ) e e W f jc t ht)

/-- XVIII.3.2.6, `n = ℓ` prime: let `W` be smooth irreducible of dimension `d` over `k`, `j : W → X`
a compactification of dimension at most `d`, and `t : H^{2d}_c(W, ℤ/ℓ) → ℤ/ℓ` injective. For every
locally constant sheaf `F` of `ℤ/ℓ`-modules of finite type on `W`, the pairing
`H^i_c(W, F) × Ext^{2d - i}_X(j_! F, j_! ℤ/ℓ) → H^{2d}_c(W, ℤ/ℓ) → ℤ/ℓ` is perfect.

SGA: `W` need not be irreducible, `n` need not be prime, and the second group is written
`H^{2d - i}(W, F^∨(d))`. -/
theorem isDualityPerfect_lisse (hℓ : IsUnit (ℓ : k)) (d : ℕ) {W : Scheme.{u}}
    (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f] [TopologicalSpace.NoetherianSpace W]
    [IrreducibleSpace W] (jc : CompactificationOf (Over.mk f))
    (hdim : topologicalKrullDim jc.space ≤ d)
    (t : Ext (unitSheaf (X := jc.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj (unitSheaf (X := W) ℓ))
        (2 * d) →+ ZMod ℓ) (ht : Function.Injective t) (F : EtaleModules.{u, 0} (ZMod ℓ) W)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) W.smallEtaleTopology F) :
    Ext.IsDualityPerfect (unitSheaf (X := jc.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj (unitSheaf (X := W) ℓ))
      (2 * d) t ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj F) :=
  lisseDualityOfUnitInput ℓ k hℓ d (unitPoincareDualityUpTo ℓ hℓ d) W f jc hdim t ht F hF

/-- A constructible sheaf on an irreducible reduced scheme is locally constant on a dense open part. -/
theorem exists_dense_opens_isFiniteTypeLocallyConstant {W : Scheme.{u}} [IrreducibleSpace W]
    [IsReduced W] (L : EtaleModules.{u, 0} (ZMod ℓ) W) (hL : IsConstructibleEtaleModule (ZMod ℓ) L) :
    ∃ W₀ : W.Opens, Dense (W₀ : Set W) ∧
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) W₀.toScheme.smallEtaleTopology
        ((etaleModuleRestriction.{u, 0} (ZMod ℓ) W₀.ι).obj L) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let B := BigEtaleSite.containing W
  have hW : B.Contains W := BigEtaleSite.contains_containing W
  have hL' : IsBigSiteConstructibleEtaleModule B (B.obj W hW) (ZMod ℓ) L := hL
  have hred : IsReduced (B.obj W hW).obj := ‹IsReduced W›
  have hη : genericPoint W ∈ genericPoints W := by
    show closure {genericPoint W} ∈ irreducibleComponents W
    rw [genericPoint_closure, irreducibleComponents_eq_singleton]
    rfl
  obtain ⟨O, o, ho, hηO, hc⟩ :=
    exists_isOpenImmersion_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule B
      (B.obj W hW) L hL' hη
  let o' : O.obj ⟶ W := B.inclusion.map o
  have ho' : IsOpenImmersion o' := ho
  have hc' : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) O.obj.smallEtaleTopology
      ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) o').obj L) := hc
  have hne : (o'.opensRange : Set W).Nonempty := ⟨_, hηO⟩
  refine ⟨o'.opensRange, o'.opensRange.isOpen.dense hne, ?_⟩
  have h1 := Stacks.EtaleCohomology.isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom
    o'.isoOpensRange.inv (ZMod ℓ) _ hc'
  have h2 : etaleModuleInverseImage.{u, 0} (ZMod ℓ) (o'.isoOpensRange.inv ≫ o') =
      etaleModuleInverseImage.{u, 0} (ZMod ℓ) o'.opensRange.ι := by
    congr 1
    simp
  refine Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ _ ?_ h1
  exact ((etaleModuleInverseImageCompIso.{u, 0} (ZMod ℓ) o'.isoOpensRange.inv o').app L).symm ≪≫
    (eqToIso h2).app L ≪≫
    (etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod ℓ) o'.opensRange.ι).app L

/-- For `L` locally constant of finite type, `Ext^q_X(j_! L, j_! M) = Ext^q_W(L, M)` is zero for
`q > 2 dim W`. -/
theorem subsingleton_ext_extensionByZero_lisse {W : Scheme.{u}} (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [IsSeparated f] [CompactSpace W] (jc : CompactificationOf (Over.mk f))
    (e : ℕ) (hdim : topologicalKrullDim W ≤ e) (L M : EtaleModules.{u, 0} (ZMod ℓ) W)
    (hL : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) W.smallEtaleTopology L) (q : ℕ)
    (hq : 2 * e < q) :
    Subsingleton (Ext ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj L)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj M) q) := by
  have := cohomologicalDimensionInput_of_isAlgClosed ℓ k W f e hdim L M hL q hq
  exact (bijective_mapExactFunctor_extensionByZero f jc ℓ M L q).surjective.subsingleton

omit [IsAlgClosed k] in
/-- The map `j_! U_! U^* B → j_! B` is bijective on `Ext(j_! U_! U^* A, -)`. -/
theorem bijective_comp_extensionByZero_counit {W : Scheme.{u}} (p : W ⟶ Spec (.of k))
    (jc : CompactificationOf (Over.mk p)) (U : W.Opens) (A B : EtaleModules.{u, 0} (ZMod ℓ) W)
    (n : ℕ) :
    Function.Bijective (fun y : Ext ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
        ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj A))
        ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
          ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj B)) n =>
      y.comp (Ext.mk₀ ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).map
        ((etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) U.ι).counit.app B))) (add_zero n)) := by
  let Φ := etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion
  let A' := (etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj A
  let B' := (etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj B
  let ε : B' ⟶ B := (etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) U.ι).counit.app B
  have := isIso_etaleModuleRestriction_map_counit (ZMod ℓ) U.ι B
  have hW := Purity.bijective_comp_mk₀_of_isIso_restriction (ZMod ℓ) U
    ((etaleModuleRestriction.{u, 0} (ZMod ℓ) U.ι).obj A) ε n
  have h₁ := bijective_mapExactFunctor_extensionByZero p jc ℓ B' A' n
  have h₂ := bijective_mapExactFunctor_extensionByZero p jc ℓ B A' n
  have hsq : (fun y : Ext (Φ.obj A') (Φ.obj B') n => y.comp (Ext.mk₀ (Φ.map ε)) (add_zero n)) ∘
      (fun e : Ext A' B' n => (e.mapExactFunctor Φ : Ext _ _ n)) =
      (fun e : Ext A' B n => (e.mapExactFunctor Φ : Ext _ _ n)) ∘
        (fun w : Ext A' B' n => w.comp (Ext.mk₀ ε) (add_zero n)) := by
    funext y
    simp only [Function.comp_apply]
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [← Function.Bijective.of_comp_iff _ h₁, hsq]
  exact h₂.comp hW

/-- Duality, and the vanishing above `2e`, for `j_! U_! (L|U)`, where `U ⊆ W` is a dense open part,
`U ≠ W`, on which `L` is locally constant. -/
theorem isDualityPerfect_extensionByZero_dense_open (hℓ : IsUnit (ℓ : k)) (e : ℕ) {W : Scheme.{u}}
    (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension e f] [TopologicalSpace.NoetherianSpace W]
    [IrreducibleSpace W] (jc : CompactificationOf (Over.mk f))
    (hdim : topologicalKrullDim jc.space ≤ e)
    (t : Ext (unitSheaf (X := jc.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj (unitSheaf (X := W) ℓ))
        (2 * e) →+ ZMod ℓ) (ht : Function.Injective t) (U : W.Opens) (hU : Dense (U : Set W))
    (hU' : U ≠ ⊤) (L : EtaleModules.{u, 0} (ZMod ℓ) W)
    (hL : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) U.toScheme.smallEtaleTopology
        ((etaleModuleRestriction.{u, 0} (ZMod ℓ) U.ι).obj L)) :
    Ext.IsDualityPerfect (unitSheaf (X := jc.space) ℓ)
        ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj (unitSheaf (X := W) ℓ))
        (2 * e) t ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
          ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj L)) ∧
      ∀ q, 2 * e < q → Subsingleton (Ext ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ)
        jc.immersion).obj ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj L))
        ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj (unitSheaf (X := W) ℓ)) q) := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth e f
  have : IsSeparated f := by
    rw [← CompactificationOf.immersion_toBase jc]; infer_instance
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : CompactSpace U.toScheme := inferInstance
  have : CompactSpace jc.space := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := jc.toBase) Set.univ isOpen_univ
      isCompact_univ⟩
  have : IsLocallyNoetherian jc.space := LocallyOfFiniteType.isLocallyNoetherian jc.toBase
  have : IsNoetherian jc.space := ⟨⟩
  have hne : Nonempty W := (‹IrreducibleSpace W›).toNonempty
  have : IrreducibleSpace U.toScheme := by
    obtain ⟨x, hx⟩ := hU.nonempty
    exact Subtype.irreducibleSpace ⟨⟨x, hx⟩,
      (IrreducibleSpace.isIrreducible_univ W).2.open_subset U.isOpen (Set.subset_univ _)⟩
  have : SmoothOfRelativeDimension e (U.ι ≫ f) := by
    rw [← zero_add e]; infer_instance
  -- the complement of `U` has dimension less than `e`
  obtain ⟨Zc, iC, hiC, hrange⟩ := exists_isClosedImmersion_range_eq ((U : Set W)ᶜ)
    U.isOpen.isClosed_compl
  have hint : interior ((U : Set W)ᶜ) = ∅ := by
    rw [interior_compl, hU.closure_eq, Set.compl_univ]
  have hdimW : topologicalKrullDim W ≤ (e : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field e f).le
  have hlt := topologicalKrullDim_lt_of_isClosed_of_interior_eq_empty U.isOpen.isClosed_compl
    hint hdimW iC.isEmbedding.isInducing hrange.le
  have hZne : Nonempty Zc := by
    have : ((U : Set W)ᶜ).Nonempty := by
      rw [Set.nonempty_compl]
      exact fun h => hU' (TopologicalSpace.Opens.ext h)
    rw [← hrange] at this
    obtain ⟨_, z, -⟩ := this
    exact ⟨z⟩
  obtain ⟨d, hd⟩ : ∃ d, e = d + 1 := by
    refine ⟨e - 1, ?_⟩
    have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim Zc := Order.krullDim_nonneg
    have h1 : ((0 : ℕ) : WithBot ℕ∞) < (e : WithBot ℕ∞) := lt_of_le_of_lt (by exact_mod_cast h0) hlt
    have h2 : 0 < e := by exact_mod_cast h1
    omega
  have hdimZ : topologicalKrullDim Zc ≤ (d : WithBot ℕ∞) := by
    rcases hZ : topologicalKrullDim Zc with _ | y
    · exact bot_le
    · rw [hZ, hd] at hlt
      have h0 : (y : WithBot ℕ∞) < ((d + 1 : ℕ) : WithBot ℕ∞) := hlt
      have h1 : y < (d : ℕ∞) + 1 := by exact_mod_cast WithBot.coe_lt_coe.1 h0
      exact WithBot.coe_le_coe.2 (Order.le_of_lt_add_one h1)
  have hiU : Set.range U.ι.base = (Set.range iC.base)ᶜ := by
    rw [hrange, compl_compl, Scheme.Opens.range_ι]
  have hbij := bijective_ext_extensionByZero_counit_of_closed jc U iC hiU d hdimZ
    (unitSheaf (X := W) ℓ) (2 * e) (by omega)
  let eU : unitSheaf (X := U.toScheme) ℓ ≅
      (etaleModuleRestriction.{u, 0} (ZMod ℓ) U.ι).obj (unitSheaf (X := W) ℓ) :=
    ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) U.ι).app
        (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))).symm ≪≫
      (etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod ℓ) U.ι).app (unitSheaf (X := W) ℓ)
  let ψ : (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) (U.ι ≫ jc.immersion)).obj
        (unitSheaf (X := U.toScheme) ℓ) ≅
      (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
        ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj
          (unitSheaf (X := W) ℓ)) :=
    (etaleModuleExtensionByZeroCompIso (ZMod ℓ) U.ι jc.immersion).app _ ≪≫
      (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).mapIso
        ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) U.ι).mapIso eU)
  let eL : (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) (U.ι ≫ jc.immersion)).obj
        ((etaleModuleRestriction.{u, 0} (ZMod ℓ) U.ι).obj L) ≅
      (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
        ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj L) :=
    (etaleModuleExtensionByZeroCompIso (ZMod ℓ) U.ι jc.immersion).app _
  let φ := (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).map
    ((etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) U.ι).counit.app (unitSheaf (X := W) ℓ))
  have hφ := bijective_comp_extensionByZero_counit ℓ f jc U L (unitSheaf (X := W) ℓ)
  let t₁ := Ext.pullbackTrace t φ
  let t₂ := Ext.pullbackTrace t₁ ψ.hom
  have hψ := fun n : ℕ => Stacks.ExtAdjunction.postcomp_mk₀_bijective_of_isIso
    (X := (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
      ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj L)) ψ.hom n
  have ht₂ : Function.Injective t₂ := fun _ _ hab =>
    (Stacks.ExtAdjunction.postcomp_mk₀_bijective_of_isIso ψ.hom (2 * e)).1
      (hbij.1 (ht hab))
  have hlisse := isDualityPerfect_lisse ℓ hℓ e (U.ι ≫ f) (jc.restrictOpen U.ι) hdim t₂ ht₂ _ hL
  refine ⟨?_, fun q hq => ?_⟩
  · have h₁ : Ext.IsDualityPerfect (unitSheaf (X := jc.space) ℓ)
        ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) (U.ι ≫ jc.immersion)).obj
          (unitSheaf (X := U.toScheme) ℓ))
        (2 * e) t₂ ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
          ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj L)) :=
      Ext.isDualityPerfect_of_iso eL hlisse
    exact (Ext.isDualityPerfect_pullbackTrace_iff t φ _ hφ).1
      ((Ext.isDualityPerfect_pullbackTrace_iff t₁ ψ.hom _ hψ).1 h₁)
  · have hdimU : topologicalKrullDim U.toScheme ≤ (e : WithBot ℕ∞) :=
      (topologicalKrullDim_le_of_etale U.ι).trans hdimW
    have := subsingleton_ext_extensionByZero_lisse ℓ (U.ι ≫ f) (jc.restrictOpen U.ι) e hdimU _
      (unitSheaf (X := U.toScheme) ℓ) hL q hq
    have : Subsingleton (Ext ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
        ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj L))
        ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
          ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj
            (unitSheaf (X := W) ℓ))) q) :=
      Stacks.CohomologyVanishing.subsingleton_ext_of_iso_source eL q
        (Stacks.CohomologyVanishing.subsingleton_ext_of_iso_target ψ q this)
    exact (hφ q).surjective.subsingleton

/-- XVIII.3.2.5, over an algebraically closed field `k`, with coefficients `ℤ/ℓ`, for constructible
sheaves. Let `W` be smooth irreducible of dimension `e` over `k`, `j : W → X` a compactification of
dimension at most `e`, and `t : H^{2e}_c(W, ℤ/ℓ) → ℤ/ℓ` injective. For every constructible sheaf `L` of
`ℤ/ℓ`-modules on `W`:

* the pairing `H^i_c(W, L) × Ext^{2e - i}_X(j_! L, j_! ℤ/ℓ) → H^{2e}_c(W, ℤ/ℓ) → ℤ/ℓ` is perfect;
* `Ext^q_X(j_! L, j_! ℤ/ℓ) = 0` for `q > 2e`.

Here `Ext^q_X(j_! L, j_! ℤ/ℓ) = Ext^q_W(L, ℤ/ℓ)`. -/
theorem isDualityPerfect_constructible (hℓ : IsUnit (ℓ : k)) :
    ∀ (e : ℕ) (W : Scheme.{u}) (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension e f]
      [TopologicalSpace.NoetherianSpace W] [IrreducibleSpace W]
      (jc : CompactificationOf (Over.mk f)), topologicalKrullDim jc.space ≤ e →
      ∀ (t : Ext (unitSheaf (X := jc.space) ℓ)
        ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj (unitSheaf (X := W) ℓ))
          (2 * e) →+ ZMod ℓ), Function.Injective t →
      ∀ (L : EtaleModules.{u, 0} (ZMod ℓ) W), IsConstructibleEtaleModule (ZMod ℓ) L →
      Ext.IsDualityPerfect (unitSheaf (X := jc.space) ℓ)
          ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj (unitSheaf (X := W) ℓ))
          (2 * e) t ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj L) ∧
        ∀ q, 2 * e < q → Subsingleton (Ext
          ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj L)
          ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
            (unitSheaf (X := W) ℓ)) q) := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih => ?_
  intro W f _ _ _ jc hdim t ht L hL
  have hp : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hp.ne_zero⟩
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth e f
  have : IsReduced W := isReduced_of_smooth_of_isAffine f
  have : IsSeparated f := by
    rw [← CompactificationOf.immersion_toBase jc]; infer_instance
  obtain ⟨W₀, hW₀, hL₀⟩ := exists_dense_opens_isFiniteTypeLocallyConstant ℓ L hL
  have hpurity := Purity.localPurity (k := k) (ℓ := ℓ) hℓ
  have hne : Nonempty W := (‹IrreducibleSpace W›).toNonempty
  have hdimW : topologicalKrullDim W ≤ (e : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field e f).le
  by_cases htop : W₀ = ⊤
  · have hL' : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) W.smallEtaleTopology L := by
      subst htop
      have h1 := Stacks.EtaleCohomology.isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom
        W.topIso.inv (ZMod ℓ) _ hL₀
      refine Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ _ ?_ h1
      have h2 : etaleModuleInverseImage.{u, 0} (ZMod ℓ) (W.topIso.inv ≫ (⊤ : W.Opens).ι) =
          etaleModuleInverseImage.{u, 0} (ZMod ℓ) (𝟙 W) := by
        congr 1
        simp
      exact (etaleModuleInverseImage.{u, 0} (ZMod ℓ) W.topIso.inv).mapIso
          ((etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod ℓ) (⊤ : W.Opens).ι).symm.app L) ≪≫
        ((etaleModuleInverseImageCompIso.{u, 0} (ZMod ℓ) W.topIso.inv (⊤ : W.Opens).ι).app L).symm ≪≫
        (eqToIso h2).app L ≪≫ (etaleModuleInverseImageIdIso.{u, 0} (ZMod ℓ) W).app L
    exact ⟨isDualityPerfect_lisse ℓ hℓ e f jc hdim t ht L hL',
      subsingleton_ext_extensionByZero_lisse ℓ f jc e hdimW L _ hL'⟩
  refine isDualityPerfect_of_dense_open_of_smooth f jc L t W₀ hW₀ hpurity
    (fun M => subsingleton_ext_unitSheaf_of_proper jc.toBase e hdim _ _ (by omega))
    (isDualityPerfect_extensionByZero_dense_open ℓ hℓ e f jc hdim t ht W₀ hW₀ htop L hL₀) ?_
  intro N T n _ i _ _ e' c hc hc0 _ _ γ hγ
  have : TopologicalSpace.NoetherianSpace T := (i ≫ n).isEmbedding.isInducing.noetherianSpace
  have hdimT := topologicalKrullDim_restrictClosed_space_le f jc n i e'
  have ht' := injective_stratumTrace hpurity (topCohomologyPointClass ℓ k hℓ) f jc t ht n i e' c
    hc γ hγ
  obtain ⟨hPD, hCD⟩ := ih e' (by omega) T (i ≫ n ≫ f) ((jc.restrictOpen n).restrictClosed i) hdimT _
    ht' ((etaleModuleRestriction.{u, 0} (ZMod ℓ) (𝟙 T)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (i ≫ n)).obj L))
    (isConstructibleEtaleModule_etaleModuleRestriction (ZMod ℓ) (𝟙 T) _
      (isConstructibleEtaleModule_etaleModuleInverseImage (ZMod ℓ) (i ≫ n) L hL))
  exact ⟨fun q hq => subsingleton_ext_unitSheaf_of_proper
      ((jc.restrictOpen n).restrictClosed i).toBase e' hdimT _ q hq, hPD, hCD⟩

end SGA.SGA4.ExposeXVIII
