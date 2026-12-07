/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.Comparison
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.IdealMultipleKernel
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Vanishing
import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.H1Vanishing
import StacksFrontier.AlgebraicGeometry.ProperMapping

/-!
# SGA 2, Exposé XII, 2.4, non-respective case: completion is faithful

`faithfulCompletionStatement`: let `X` be proper over a field, `L` ample, `t ∈ Γ(X, L)`, `Y = V(t)`
and suppose `depth 𝒪_{X,x} ≥ 1` at the closed points of `X`. For every open `U ⊇ Y` and every finite
locally free `E` on `U`, a section of `E` that vanishes on all infinitesimal neighbourhoods of `Y`
is zero.

The proof is SGA's: such a section is zero near `Y` by Krull's theorem; its support is then a closed
set of `U` whose associated points have closure in `X` disjoint from `Y`, hence are closed points of
`X`, where the depth is `≥ 1`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite TopologicalSpace

namespace SGA.SGA2.ExposeXII

open Stacks.Divisors (associatedPoints)

variable {X : Scheme.{u}}

/-- A section of a coherent module that is zero on all infinitesimal neighbourhoods of a closed
subscheme `Z` has zero germ at the points of `Z`. -/
theorem germ_eq_zero_of_pullbackGlobalSections_eq_zero {Z V : Scheme.{u}} [IsLocallyNoetherian V]
    (i : Z ⟶ V) [IsClosedImmersion i] (E : V.Modules) [SheafOfModules.IsCoherent E] (d : Γ(E, ⊤))
    (hd : ∀ n : ℕ, AlgebraicGeometry.pullbackGlobalSections
      (Stacks.Algebraization.nthInfinitesimalNeighbourhoodι i n) E d = 0) (z : Z) :
    E.presheaf.germ ⊤ (i z) (Opens.mem_top _) d = 0 := by
  have : E.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent E
  refine Stacks.EnriquesSeveriZariski.eq_zero_of_forall_mem_maximalIdeal_pow_smul E (i z) _
    fun n ↦ ?_
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset
    (show i z ∈ (⊤ : V.Opens) from trivial)
  set v := Stacks.Algebraization.nthInfinitesimalNeighbourhoodι i n
  have hv : v.ker = i.ker ^ (n + 1) :=
    Stacks.Algebraization.ker_nthInfinitesimalNeighbourhoodι i n
  set dW : Γ(E, W) := E.presheaf.map (homOfLE le_top : W ⟶ ⊤).op d with hdW
  -- `d` dies in `v_* v^* E`
  have h0 : ((Scheme.Modules.pullbackPushforwardAdjunction v).unit.app E).app W dW = 0 := by
    set φ := (Scheme.Modules.pullbackPushforwardAdjunction v).unit.app E with hφ
    have htop : φ.app ⊤ d = 0 := by
      have e : AlgebraicGeometry.pullbackGlobalSections v E = φ.app ⊤ :=
        (congrArg (φ.app ⊤ ≫ ·)
          (((Scheme.Modules.pullback v).obj E).presheaf.map_id (op ⊤))).trans (Category.comp_id _)
      exact (ConcreteCategory.congr_hom e d).symm.trans (hd n)
    have hnat := ConcreteCategory.congr_hom
      (φ.mapPresheaf.naturality (homOfLE le_top : W ⟶ ⊤).op) d
    refine hnat.trans ((congrArg (((Scheme.Modules.pushforward v).obj
      ((Scheme.Modules.pullback v).obj E)).presheaf.map (homOfLE le_top : W ⟶ ⊤).op) htop).trans ?_)
    exact map_zero (ConcreteCategory.hom (((Scheme.Modules.pushforward v).obj
      ((Scheme.Modules.pullback v).obj E)).presheaf.map (homOfLE le_top : W ⟶ ⊤).op))
  -- hence lies in `ℐ(W)ⁿ⁺¹ E(W)`
  have h1 : dW ∈ i.ker.ideal ⟨W, hW⟩ ^ (n + 1) • (⊤ : Submodule Γ(V, W) Γ(E, W)) := by
    have h := Stacks.Algebraization.kernelSubmodule_unit_app_eq_idealPowerMultiple i.ker (n + 1) E
      v hv
    have h2 := congrArg (fun P ↦ P.toSubmodule.obj (op W)) h
    simp only [Stacks.Algebraization.kernelSubmodule_toSubmodule_obj] at h2
    rw [← Stacks.Algebraization.idealPowerMultiple_toSubmodule_obj_affine i.ker (n + 1) E ⟨W, hW⟩,
      ← h2]
    exact h0
  -- so its germ lies in `𝔪ⁿ⁺¹ E_z`
  rw [← E.presheaf.germ_res_apply (homOfLE le_top : W ⟶ ⊤) (i z) hzW d]
  have hideal : ∀ a ∈ i.ker.ideal ⟨W, hW⟩,
      V.presheaf.germ W (i z) hzW a ∈ maximalIdeal (V.presheaf.stalk (i z)) := by
    intro a ha
    have hz : i z ∈ i.ker.support := by
      rw [← SetLike.mem_coe, Scheme.Hom.support_ker]
      exact subset_closure ⟨z, rfl⟩
    have hz' := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨W, hW⟩) hzW).mp hz
    rw [Scheme.mem_zeroLocus_iff] at hz'
    rw [mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen]
    exact hz' a ha
  have hpow : ∀ a ∈ i.ker.ideal ⟨W, hW⟩ ^ (n + 1),
      V.presheaf.germ W (i z) hzW a ∈ maximalIdeal (V.presheaf.stalk (i z)) ^ n := by
    intro a ha
    refine Ideal.pow_le_pow_right (Nat.le_succ n) ?_
    have h := Ideal.mem_map_of_mem (V.presheaf.germ W (i z) hzW).hom ha
    rw [Ideal.map_pow] at h
    refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun b hb ↦ ?_) _ h
    exact hideal b hb
  refine Submodule.smul_induction_on (p := fun m ↦ E.presheaf.germ W (i z) hzW m ∈
    maximalIdeal (V.presheaf.stalk (i z)) ^ n •
      (⊤ : Submodule (V.presheaf.stalk (i z)) (E.presheaf.stalk (i z)))) h1 ?_ ?_
  · intro a ha m _
    rw [show E.presheaf.germ W (i z) hzW (a • m) = V.presheaf.germ W (i z) hzW a •
      E.presheaf.germ W (i z) hzW m from Stacks.ModuleStalk.germ_smul E (i z) W hzW a m]
    exact Submodule.smul_mem_smul (hpow a ha) trivial
  · intro m m' hm hm'
    rw [map_add]
    exact add_mem hm hm'

/-- A nonzero section of a coherent module on a locally noetherian scheme has a nonzero germ at some
associated point of the module. -/
theorem exists_mem_associatedPoints_germ_ne_zero {V : Scheme.{u}} [IsLocallyNoetherian V]
    (E : V.Modules) [hE : SheafOfModules.IsCoherent E] (d : Γ(E, ⊤)) (hd : d ≠ 0) :
    ∃ ξ ∈ associatedPoints E, E.presheaf.germ ⊤ ξ (Opens.mem_top _) d ≠ 0 := by
  set u := Stacks.EnriquesSeveriZariski.sectionHom E d with hu
  have hO : SheafOfModules.IsCoherent (Stacks.Ample.unitModule V) :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent V
  set I : V.Modules := Abelian.image u with hI
  have hIcoh : SheafOfModules.IsCoherent I :=
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_image_modules hO hE u
  have : I.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent I
  have hgerm (ξ : V) (h0 : E.presheaf.germ ⊤ ξ (Opens.mem_top _) d = 0)
      (z : (Stacks.Ample.unitModule V).presheaf.stalk ξ) : stalkLinearMap _ _ u ξ z = 0 := by
    refine (Stacks.EnriquesSeveriZariski.stalkLinearMap_sectionHom E d ξ z).trans ?_
    rw [show (E.presheaf.Γgerm ξ).hom d = 0 from h0, smul_zero]
  by_cases hzero : IsZero I
  · -- `u = 0`, so `d = u(1) = 0`
    refine absurd ?_ hd
    have hu0 : u = 0 := by
      rw [← Abelian.image.fac u, hzero.eq_zero_of_tgt (Abelian.factorThruImage u), zero_comp]
    have h1 : E.unitHomEquiv u = E.unitHomEquiv (0 : Stacks.Ample.unitModule V ⟶ E) :=
      congrArg _ hu0
    rw [hu, Stacks.EnriquesSeveriZariski.sectionHom, Equiv.apply_symm_apply] at h1
    have h2 := congrArg (Stacks.NonvanishingSpelling.sectionsEquiv V E) h1
    rw [Equiv.apply_symm_apply] at h2
    rw [h2]
    rfl
  · rw [AlgebraicGeometry.isZero_iff_associatedPoints_eq_empty, ← Set.not_nonempty_iff_eq_empty,
      not_not] at hzero
    obtain ⟨ξ, hξ⟩ := hzero
    refine ⟨ξ, associatedPoints_subset_of_mono (Abelian.image.ι u) hξ, fun h0 ↦ ?_⟩
    have hnt : Nontrivial (I.presheaf.stalk ξ) := hξ.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : I.presheaf.stalk ξ)
    have hsurj : Function.Surjective (stalkLinearMap _ _ (Abelian.factorThruImage u) ξ) :=
      (AlgebraicGeometry.SheafOfModules.epi_iff_surjective_stalkMap (O := V.ringCatSheaf) _).mp
        (inferInstanceAs (Epi (Abelian.factorThruImage u))) ξ
    have hinj : Function.Injective (stalkLinearMap _ _ (Abelian.image.ι u) ξ) :=
      (AlgebraicGeometry.SheafOfModules.mono_iff_injective_stalkMap (O := V.ringCatSheaf) _).mp
        (inferInstanceAs (Mono (Abelian.image.ι u))) ξ
    obtain ⟨z, rfl⟩ := hsurj w
    refine hw (hinj ?_)
    rw [map_zero, ← Scheme.Modules.stalkLinearMap_comp]
    have h1 := hgerm ξ h0 z
    rwa [← Abelian.image.fac u] at h1

/-- An associated point of a finite locally free module on an open `V ⊆ X` has no element of the
maximal ideal of `𝒪_{X,x}` regular on `𝒪_{X,x}`: the depth of `𝒪_{X,x}` is `0` there. -/
theorem not_one_le_depth_of_mem_associatedPoints {V : X.Opens} (E : V.toScheme.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E) {ξ : V.toScheme}
    (hξ : ξ ∈ associatedPoints E) :
    ¬ 1 ≤ Module.depth (X.presheaf.stalk (V.ι ξ)) (maximalIdeal (X.presheaf.stalk (V.ι ξ)))
      (X.presheaf.stalk (V.ι ξ)) := by
  intro h
  rw [Module.one_le_depth_iff_exists_isSMulRegular] at h
  obtain ⟨r, hr, hreg⟩ := h
  -- the same element in `𝒪_{V,ξ}`
  let e : X.presheaf.stalk (V.ι ξ) ≃+* V.toScheme.presheaf.stalk ξ :=
    (asIso (V.ι.stalkMap ξ)).commRingCatIsoToRingEquiv
  have hr' : e r ∈ maximalIdeal (V.toScheme.presheaf.stalk ξ) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, MulEquiv.isUnit_map]
    exact hr
  have hreg' : IsSMulRegular (V.toScheme.presheaf.stalk ξ) (e r) := by
    intro a b hab
    have h1 : e.symm (e r * a) = e.symm (e r * b) := congrArg e.symm hab
    rw [map_mul, map_mul, e.symm_apply_apply] at h1
    exact e.symm.injective (hreg h1)
  have hff := Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree E ξ
  have : Module.Free (V.toScheme.presheaf.stalk ξ) (E.presheaf.stalk ξ) := hff.1
  have : Module.Finite (V.toScheme.presheaf.stalk ξ) (E.presheaf.stalk ξ) := hff.2
  let b := Module.Free.chooseBasis (V.toScheme.presheaf.stalk ξ) (E.presheaf.stalk ξ)
  have hregE : IsSMulRegular (E.presheaf.stalk ξ) (e r) := by
    intro y z hyz
    refine b.repr.injective (Finsupp.ext fun j ↦ hreg' ?_)
    have h1 := congrArg (fun w ↦ b.repr w j) hyz
    simpa using h1
  exact maximalIdeal_not_isAssociatedPrimeStacks_of_one_le_depth
    ((Module.one_le_depth_iff_exists_isSMulRegular _).mpr ⟨e r, hr', hregE⟩) hξ

/-- XII.2.4, non-respective case, for a given open `V ⊇ Y`: a section of a finite locally free
module on `V` that vanishes on all infinitesimal neighbourhoods of `Y` is zero. -/
theorem eq_zero_of_pullbackGlobalSections_eq_zero (k : Type u) [Field k] (f : X ⟶ Spec (.of k))
    [IsProper f] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : Stacks.Ample.IsAmple X L) (t : Γ(L, ⊤))
    (h1 : ∀ x : X, IsClosed ({x} : Set X) →
      1 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x)) (V : X.Opens) (i : (zeroScheme X L t).subscheme ⟶ V.toScheme)
    [IsImmersion i] (hfac : i ≫ V.ι = (zeroScheme X L t).subschemeι) (E : V.toScheme.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E) (d : Γ(E, ⊤))
    (hd : ∀ n : ℕ, AlgebraicGeometry.pullbackGlobalSections
      (Stacks.Algebraization.nthInfinitesimalNeighbourhoodι i n) E d = 0) : d = 0 := by
  have : IsNoetherianRing (CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hcoh : SheafOfModules.IsCoherent E :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree _ E
  have : IsClosedImmersion i := by
    have : IsClosedImmersion (i ≫ V.ι) := hfac ▸ inferInstance
    exact IsClosedImmersion.of_comp i V.ι
  by_contra hne
  obtain ⟨ξ, hξ, hgerm⟩ := exists_mem_associatedPoints_germ_ne_zero E d hne
  refine not_one_le_depth_of_mem_associatedPoints E hE hξ (h1 _ ?_)
  -- the closure of `ξ` in `X` does not meet `Y`
  let W : X.Opens := ⟨(closure {V.ι ξ})ᶜ, isClosed_closure.isOpen_compl⟩
  refine closure_eq_iff_isClosed.mp
    (Stacks.Algebraization.closure_singleton_eq_of_notMem_of_support_zeroScheme_subset
      k f L hL t (V := W) (fun y hy hycl ↦ hgerm ?_) fun h ↦ h (subset_closure rfl))
  have hrange : y ∈ Set.range (zeroScheme X L t).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hy
  obtain ⟨z, rfl⟩ := hrange
  have hspec : ξ ⤳ i z := by
    rw [← V.ι.isOpenEmbedding.isInducing.specializes_iff]
    have hz : V.ι (i z) = (zeroScheme X L t).subschemeι z := by
      rw [← hfac]
      rfl
    rw [hz]
    exact specializes_iff_mem_closure.mpr hycl
  have h0 := germ_eq_zero_of_pullbackGlobalSections_eq_zero i E d hd z
  have h2 := congrArg (E.presheaf.stalkSpecializes hspec) h0
  rw [map_zero] at h2
  refine Eq.trans ?_ h2
  exact (E.presheaf.germ_stalkSpecializes_apply (Opens.mem_top _) hspec d).symm

/-- **XII.2.4, non-respective case, over a field**: see `FaithfulCompletionStatement` for the
statement and the comparison with SGA. -/
theorem faithfulCompletionStatement : FaithfulCompletionStatement.{u} := by
  intro k _ X f _ L _ hL t h1 U E hE s s' hss
  refine sub_eq_zero.mp (eq_zero_of_pullbackGlobalSections_eq_zero k f L hL t h1 _ _
    (Stacks.FundamentalGroup.Neighborhood.toSchemeHom_fac X (zeroScheme X L t) U) E hE (s - s')
    fun n ↦ ?_)
  rw [map_sub, hss n, sub_self]

end SGA.SGA2.ExposeXII
