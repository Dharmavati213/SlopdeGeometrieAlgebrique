/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.AmplePowers.ModuleStalk
import StacksFrontier.Topology.Sheaves.Glueing.OModuleMapGluing

/-!
# Global sections supported at a closed point

Let `x` be a closed point of a locally noetherian scheme `X` and `M` an `𝒪_X`-module.

* `AlgebraicGeometry.Scheme.Modules.exists_Γgerm_eq_of_smul_eq_zero`: an element of the stalk `M_x`
  killed by the maximal ideal is the germ of a global section of `M` (which is zero off `x`).
-/

universe u

open CategoryTheory TopologicalSpace Opposite IsLocalRing
open scoped Stacks.ModuleStalk

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Two sections of an `𝒪_X`-module with the same germs are equal. -/
theorem eq_of_germ_eq (M : X.Modules) {U : X.Opens} (s t : Γ(M, U))
    (h : ∀ (y : X) (hy : y ∈ U), M.presheaf.germ U y hy s = M.presheaf.germ U y hy t) : s = t :=
  TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U s t h

/-- Let `x` be a closed point of a locally noetherian scheme `X` and `M` an `𝒪_X`-module. An element
of `M_x` killed by the maximal ideal of `𝒪_{X,x}` is the germ of a global section of `M`. -/
theorem exists_Γgerm_eq_of_smul_eq_zero [IsLocallyNoetherian X] (M : X.Modules) {x : X}
    (hx : IsClosed ({x} : Set X)) (y : M.presheaf.stalk x)
    (hy : ∀ r ∈ maximalIdeal (X.presheaf.stalk x), r • y = 0) :
    ∃ s : Γ(M, ⊤), M.presheaf.germ ⊤ x (Opens.mem_top x) s = y := by
  classical
  -- a section `m` on an affine neighbourhood `V` with germ `y`
  obtain ⟨W, hxW, m₀, hm₀⟩ := M.presheaf.exists_germ_eq y
  obtain ⟨V, hV, hxV, hVW'⟩ := exists_isAffineOpen_mem_and_subset hxW
  have hVW : V ≤ W := hVW'
  set m : Γ(M, V) := M.presheaf.map (homOfLE hVW).op m₀ with hm
  have hmy : M.presheaf.germ V x hxV m = y := by
    rw [hm, M.presheaf.germ_res_apply, hm₀]
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  -- the ideal of `x`
  set p : Ideal Γ(X, V) := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal with hp
  have hmem (a : Γ(X, V)) (z : X) (hz : z ∈ V) :
      a ∈ (hV.primeIdealOf ⟨z, hz⟩).asIdeal ↔
        X.presheaf.germ V z hz a ∈ maximalIdeal (X.presheaf.stalk z) := by
    have h1 : hV.primeIdealOf ⟨z, hz⟩ ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen a ↔
        hV.primeIdealOf ⟨z, hz⟩ ∈ PrimeSpectrum.basicOpen a := by
      rw [hV.fromSpec_preimage_basicOpen]
      rfl
    have h2 : hV.fromSpec (hV.primeIdealOf ⟨z, hz⟩) = z := hV.fromSpec_primeIdealOf ⟨z, hz⟩
    have h3 : hV.primeIdealOf ⟨z, hz⟩ ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen a ↔ z ∈ X.basicOpen a := by
      change hV.fromSpec (hV.primeIdealOf ⟨z, hz⟩) ∈ X.basicOpen a ↔ _
      rw [h2]
    rw [h3, PrimeSpectrum.mem_basicOpen, Scheme.mem_basicOpen _ _ _ hz] at h1
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rw [h1, not_not]
  have hmax : p.IsMaximal := hV.primeIdealOf_isMaximal_of_isClosed ⟨x, hxV⟩ hx
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian p
  -- each generator kills `m` near `x`
  have hkill (a : Γ(X, V)) (ha : a ∈ p) : ∃ (U : X.Opens) (_ : x ∈ U) (hU : U ≤ V),
      M.presheaf.map (homOfLE hU).op (a • m) = 0 := by
    have h0 : M.presheaf.germ V x hxV (a • m) = M.presheaf.germ V x hxV 0 := by
      rw [map_zero]
      refine (Stacks.ModuleStalk.germ_smul M x V hxV a m).trans ?_
      have := hy _ ((hmem a x hxV).mp ha)
      rwa [← hmy] at this
    obtain ⟨U, hxU, i, j, hij⟩ := M.presheaf.germ_eq x hxV hxV _ _ h0
    refine ⟨U, hxU, i.le, ?_⟩
    rw [map_zero] at hij
    exact hij
  choose! N hxN hNV hN using hkill
  have hSp (a : Γ(X, V)) (ha : a ∈ S) : a ∈ p := hS ▸ Ideal.subset_span ha
  -- a neighbourhood of `x` where all of `p` kills `m`
  set U : X.Opens := V ⊓ S.inf N with hU
  have hxU : x ∈ U := by
    refine ⟨hxV, ?_⟩
    have key : ∀ T : Finset Γ(X, V), T ⊆ S → x ∈ T.inf N := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a T _ ih =>
        intro hT
        rw [Finset.inf_insert]
        exact ⟨hxN a (hSp a (hT (Finset.mem_insert_self a T))),
          ih fun b hb ↦ hT (Finset.mem_insert_of_mem hb)⟩
    exact key S subset_rfl
  have hzero (z : X) (hz : z ∈ U) (hzx : z ≠ x) : M.presheaf.germ V z hz.1 m = 0 := by
    have hne : ¬ p ≤ (hV.primeIdealOf ⟨z, hz.1⟩).asIdeal := fun hle ↦ by
      have he := hmax.eq_of_le (hV.primeIdealOf ⟨z, hz.1⟩).2.ne_top hle
      have he' : hV.primeIdealOf ⟨x, hxV⟩ = hV.primeIdealOf ⟨z, hz.1⟩ := PrimeSpectrum.ext he
      have := congrArg hV.fromSpec he'
      rw [hV.fromSpec_primeIdealOf, hV.fromSpec_primeIdealOf] at this
      exact hzx this.symm
    rw [← hS, Ideal.span_le, Set.not_subset] at hne
    obtain ⟨a, haS, ha⟩ := hne
    have hunit : IsUnit (X.presheaf.germ V z hz.1 a) := by
      by_contra hu
      exact ha ((hmem a z hz.1).mpr ((mem_maximalIdeal _).mpr hu))
    have hzN : z ∈ N a := (Finset.inf_le (f := N) haS : S.inf N ≤ N a) hz.2
    have h0 : M.presheaf.germ V z hz.1 (a • m) = 0 := by
      rw [← M.presheaf.germ_res_apply (homOfLE (hNV a (hSp a haS))) z hzN, hN a (hSp a haS),
        map_zero]
    have h1 : X.presheaf.germ V z hz.1 a • M.presheaf.germ V z hz.1 m = 0 :=
      (Stacks.ModuleStalk.germ_smul M z V hz.1 a m).symm.trans h0
    exact (hunit.smul_eq_zero).mp h1
  -- glue with zero
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.presheaf, M.isSheaf⟩
  let W' : Bool → X.Opens := fun b ↦ if b then U else ⟨{x}ᶜ, hx.isOpen_compl⟩
  let mU : Γ(M, U) := M.presheaf.map (homOfLE inf_le_left : U ⟶ V).op m
  have hmU (z : X) (hz : z ∈ U) : M.presheaf.germ U z hz mU = M.presheaf.germ V z hz.1 m :=
    M.presheaf.germ_res_apply (homOfLE inf_le_left : U ⟶ V) z hz m
  let s : ∀ b, F.obj.obj (op (W' b)) := fun b ↦ by
    cases b
    · exact 0
    · exact mU
  have hcov : (⊤ : X.Opens) ≤ ⨆ b, W' b := by
    rw [iSup_bool_eq]
    intro z _
    by_cases hz : z = x
    · exact Or.inl (hz ▸ hxU)
    · exact Or.inr hz
  have hres : ∀ (O : X.Opens) (i : O ⟶ U), x ∉ O → M.presheaf.map i.op mU = 0 := fun O i hO ↦ by
    refine eq_of_germ_eq M _ _ fun z hz ↦ ?_
    rw [M.presheaf.germ_res_apply, hmU, map_zero]
    exact hzero z (i.le hz) fun h ↦ hO (h ▸ hz)
  have hs : TopCat.Presheaf.IsCompatible F.obj W' s := by
    intro b c
    cases b <;> cases c
    · rfl
    · exact (map_zero _).trans (hres (W' false ⊓ W' true) (Opens.infLERight _ _)
        fun h ↦ (show x ∈ ({x}ᶜ : Set X) from h.1) rfl).symm
    · exact (hres (W' true ⊓ W' false) (Opens.infLELeft _ _)
        fun h ↦ (show x ∈ ({x}ᶜ : Set X) from h.2) rfl).trans (map_zero _).symm
    · rfl
  obtain ⟨g, hg, -⟩ := F.existsUnique_gluing' W' ⊤ (fun _ ↦ homOfLE le_top) hcov s hs
  refine ⟨g, ?_⟩
  rw [← hmy, ← hmU x hxU]
  have h := hg true
  exact (M.presheaf.germ_res_apply (homOfLE le_top : U ⟶ ⊤) x hxU g).symm.trans
    (congrArg (M.presheaf.germ U x hxU) h)

end AlgebraicGeometry.Scheme.Modules
