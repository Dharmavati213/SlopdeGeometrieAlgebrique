/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.Applications
import SGA.Foundations.Dimension.StalkSupport
import StacksFrontier.Topology.Dimension.CatenaryAdditive

/-!
# SGA 2, Exposé VIII, 3.2: the finiteness theorem for Cohen–Macaulay modules

This file proves `CohenMacaulayFinitenessStatement` (SGA 2 VIII.3.2). By the finiteness theorem
([Stacks, Tag 0BJY]), `R^p i_* F` is coherent for `p < n` if and only if
`depth F_x + codim({z}‾, {x}‾) > n` whenever `x ∈ Supp F`, `z ∉ U` and `x ⤳ z`.

* At the generic point `s` of a component of the closure of `Supp F`, `depth F_s = dim F_s = 0`, so
  this condition at `s` says `c(s) > n`.
* Conversely, let `x ∈ Supp F` and choose a component with generic point `s ⤳ x`. Then
  `depth F_x = dim F_x ≥ codim({x}‾, {s}‾)`. As `X` is catenary, this number plus
  `codim({z}‾, {x}‾)` is `codim({z}‾, {s}‾) ≥ c(s) > n`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open TopologicalSpace.IrreducibleCloseds (closureSingleton)
open IrreducibleClosedsCodim (topCodim)
open Stacks.LocalCohomologySequence
  (forall_lt_depth_add_topCodim_iff_forall_isCoherent_rightDerived_opens_ι)

namespace SGA.SGA2.ExposeVIII

/-- **SGA 2 VIII.3.2.** Let `X` be locally noetherian and locally immersible in a regular scheme,
`U ⊆ X` open with inclusion `i`, `n ≥ 0` and `F` a coherent Cohen–Macaulay `𝒪_U`-module. Then
`R^p i_* F` is coherent for every `p < n` if and only if `codim(S' ∩ (X ∖ U), S') > n` for every
irreducible component `S'` of the closure of `Supp F`. (For `n < 0`, which SGA allows, both
conditions hold trivially.) -/
theorem cohenMacaulayFinitenessStatement : CohenMacaulayFinitenessStatement.{u} := by
  intro X _ hX U F _ n hCM
  have hnoeth : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  have hqc : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  have hcat : IrreducibleClosedsCodim.IsCatenarySpace X :=
    hX.isUniversallyCatenary.isCatenarySpace (𝟙 X)
  have hAU : U.ι.base '' SheafOfModules.supp F ⊆ (U : Set X) := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hAcl : closure (U.ι.base '' SheafOfModules.supp F) ∩ (U : Set X) ⊆
      U.ι.base '' SheafOfModules.supp F := by
    rintro y ⟨hy, hyU⟩
    let y' : U.toScheme := ⟨y, hyU⟩
    have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent F
      inferInstance
    refine ⟨y', ?_, rfl⟩
    rw [← hcl.closure_eq, U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
    exact hy
  -- the support of `F`: points of `A` specializing to each other
  have hspec : ∀ {a b : U.toScheme}, U.ι.base a ⤳ U.ι.base b → a ⤳ b := fun h =>
    (U.ι.isOpenEmbedding.isInducing.specializes_iff).mp h
  rw [← forall_lt_depth_add_topCodim_iff_forall_isCoherent_rightDerived_opens_ι U F n
    hX.isUniversallyCatenary fun z _ => hX.formalFibersHavePropertySk z n]
  constructor
  · intro h S' hS' s hs
    obtain ⟨⟨s', hs', rfl⟩, hmin⟩ :=
      Scheme.mem_of_isGenericPoint_irreducibleComponents_closure U hAU hAcl hS' hs
    have hdim := Scheme.Modules.supportDim_stalk_eq_zero F hs' fun z hz hzs =>
      U.ι.isOpenEmbedding.injective (hmin _ ⟨z, hz, rfl⟩ (hzs.map U.ι.continuous))
    have hdepth : Module.depth (U.toScheme.presheaf.stalk s')
        (maximalIdeal (U.toScheme.presheaf.stalk s')) (F.presheaf.stalk s') = 0 := by
      have := hCM s' hs'
      rw [Module.IsCohenMacaulayAtMaximalIdeal, hdim] at this
      exact_mod_cast this
    have := (lt_add_codimInClosure_iff (Y := (U : Set X)ᶜ) (x := U.ι.base s') n 0).mpr
      fun z hz hzs => by
        have := h s' hs' z hz hzs
        rwa [hdepth] at this
    rwa [zero_add] at this
  · intro h x hx z hz hzx
    -- a component of the closure of the support through `x`
    let A : Set X := U.ι.base '' SheafOfModules.supp F
    let x₁ : ↥(closure A) := ⟨U.ι.base x, subset_closure ⟨x, hx, rfl⟩⟩
    let S' : Set ↥(closure A) := irreducibleComponent x₁
    have hS' : S' ∈ irreducibleComponents ↥(closure A) :=
      irreducibleComponent_mem_irreducibleComponents x₁
    have hS'irr : IsIrreducible (Subtype.val '' S') :=
      isIrreducible_irreducibleComponent.image _ continuous_subtype_val.continuousOn
    have hS'cl : IsClosed (Subtype.val '' S') :=
      isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_irreducibleComponent
    obtain ⟨s, hs⟩ := QuasiSober.sober hS'irr hS'cl
    obtain ⟨⟨s', hs', rfl⟩, -⟩ :=
      Scheme.mem_of_isGenericPoint_irreducibleComponents_closure U hAU hAcl hS' hs
    have hsx : U.ι.base s' ⤳ U.ι.base x :=
      hs.specializes ⟨x₁, mem_irreducibleComponent, rfl⟩
    have hxz : U.ι.base x ⤳ z := specializes_iff_mem_closure.mpr hzx
    have hdepth : topCodim (closureSingleton (U.ι.base x)) (closureSingleton (U.ι.base s')) ≤
        Module.depth (U.toScheme.presheaf.stalk x)
          (maximalIdeal (U.toScheme.presheaf.stalk x)) (F.presheaf.stalk x) := by
      have h1 := Scheme.Modules.topCodim_le_supportDim_stalk F (hspec hsx) hs'
      rw [← hCM x hx] at h1
      rw [IrreducibleClosedsCodim.topCodim_closureSingleton_map_isOpenEmbedding
        U.ι.isOpenEmbedding x s']
      exact_mod_cast h1
    have hadd := topCodim_additive_of_catenary hcat
      (closureSingleton z) (closureSingleton (U.ι.base x)) (closureSingleton (U.ι.base s'))
      (closureSingleton_le_closureSingleton_iff_specializes.mpr hxz)
      (closureSingleton_le_closureSingleton_iff_specializes.mpr hsx)
    calc (n : ℕ∞) < codimInClosure (U : Set X)ᶜ (U.ι.base s') := h S' hS' _ hs
      _ ≤ topCodim (closureSingleton z) (closureSingleton (U.ι.base s')) :=
        codimInClosure_le hz (specializes_iff_mem_closure.mp (hsx.trans hxz))
      _ = topCodim (closureSingleton (U.ι.base x)) (closureSingleton (U.ι.base s')) +
          topCodim (closureSingleton z) (closureSingleton (U.ι.base x)) := by
        rw [hadd, add_comm]
      _ ≤ _ := add_le_add hdepth le_rfl

end SGA.SGA2.ExposeVIII
