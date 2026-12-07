/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.StructureSheafCoherentStacksClosure
import SGA.Foundations.Analytic.StructureSheafCoherentStacksBridge
import SGA.Foundations.Analytic.ModulesLongExact
import SGA.Foundations.Analytic.ModulesHomRestriction
import SGA.Foundations.Analytic.ModulesHomPullback
import SGA.Foundations.Analytic.ModulesHomAnalytification
import SGA.Foundations.Analytic.ModulesGeneration
import SGA.Foundations.Analytic.CoherentFree
import SGA.Foundations.Cohomology.Leray
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherenceClosure

/-!
# Local acyclicity of coherent modules from finite free resolutions

Let `Y` be a locally ringed space whose structure sheaf has locally finite relations (it is
coherent: Oka's theorem for analytic spaces), and let `B` be a family of opens of `Y` on which
`𝒪_Y` has no higher cohomology (for `Y = ℂⁿ`, the open boxes: Theorem B for `𝒪`). If `M` is an
`𝒪_Y`-module of finite presentation and the stalk `M_y` has finite projective dimension over
`𝒪_{Y,y}`, then `M` has no higher cohomology on the members of `B` near `y`
(`LocallyRingedSpace.Modules.isAcyclicNear_of_hasProjectiveDimensionLE`): there is an open
`N ∋ y` with `Hᵠ(P, M) = 0` for every `P ∈ B` contained in `N` and every `q > 0`.

The proof is the classical dimension shifting along a local finite free resolution
(Grauert–Remmert, *Coherent analytic sheaves*, Chapter 2; Gunning–Rossi, *Analytic functions of
several complex variables*, VIII.A; Hörmander, *An introduction to complex analysis in several
variables*, 7.2), by induction on the projective dimension `d` of `M_y`:

* near `y`, `M` is a quotient of a finite free module `𝒪^I` (a local finite presentation), and the
  kernel `K` is of finite presentation (Stacks Tag 01BY, from the coherence of `𝒪_Y`) with
  `pd K_y < d` (the stalk functor is exact); from `0 → K → 𝒪^I → M → 0` and
  `Hᵠ(P, 𝒪^I) = 0` one gets `Hᵠ(P, M) ↪ Hᵠ⁺¹(P, K)`;
* if `d = 0`, `M_y` is free; sections realizing a basis of `M_y` give `ψ : 𝒪^I ⟶ M` near `y`
  whose kernel and cokernel are of finite type with zero stalk at `y`, hence vanish near `y`
  (`LocallyRingedSpace.Modules.isAcyclicNear_of_isZero_stalk`).

All steps take place on open subspaces `Y|_W` (`LocallyRingedSpace.restrict`); the hypotheses
pass to them (`LocallyRingedSpace.HasLocallyFiniteRelations.restrict`, `restrictOpens`) and the
cohomology over opens of `W` is the same on `Y` and on `Y|_W`
(`SGA.Foundations.Cohomology.RestrictOpen`).

## Main results

* `LocallyRingedSpace.Modules.IsAcyclicNear B M y`: `M` has no higher cohomology on the members
  of `B` contained in some open neighbourhood of `y`.
* `LocallyRingedSpace.Modules.isAcyclicNear_of_hasProjectiveDimensionLE`: the local acyclicity
  of modules of finite presentation whose stalk has finite projective dimension.
* `LocallyRingedSpace.Modules.isAcyclicNear_of_shortExact_X₃`, `isAcyclicNear_of_shortExact_X₂`,
  `isAcyclicNear_free`, `isAcyclicNear_of_isZero_stalk`: the formal steps.
* `LocallyRingedSpace.Modules.exists_surjective_app_of_epi`: sections of an epimorphism between
  modules of finite presentation are onto over the members of `B` near `y`, given finite
  projective dimension of the stalk of the kernel.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite Abelian

namespace AlgebraicGeometry.LocallyRingedSpace

open AnalyticGeometry

variable {Y : LocallyRingedSpace.{u}}

/-- The relations of the structure sheaf remain locally of finite type on open subspaces. -/
theorem HasLocallyFiniteRelations.restrict (hY : Y.HasLocallyFiniteRelations) (U : Opens Y) :
    (Y.restrict U.isOpenEmbedding).HasLocallyFiniteRelations := by
  intro W p s x hx
  obtain ⟨W', hW', hxW', m, r, hr⟩ :=
    hY (U.isOpenEmbedding.isOpenMap.functor.obj W) p s x.1 ⟨x, hx, rfl⟩
  let V : Opens (Y.restrict U.isOpenEmbedding) := (Opens.map U.inclusion').obj W'
  have hVW : V ≤ W := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := hW' hy
    rwa [show z = y from Subtype.ext hzy] at hz
  have hVW' : U.isOpenEmbedding.isOpenMap.functor.obj V ≤ W' := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  refine ⟨V, hVW, hxW', m, fun k i ↦ Y.presheaf.map (homOfLE hVW').op (r k i), fun y hy ↦ ?_⟩
  let φ := (Y.restrictStalkIso U.isOpenEmbedding y).commRingCatIsoToRingEquiv
  have h1 : (fun i ↦ (Y.restrict U.isOpenEmbedding).presheaf.germ W y (hVW hy) (s i)) =
      fun i ↦ φ.symm (Y.presheaf.germ (U.isOpenEmbedding.isOpenMap.functor.obj W) y.1
        (hW' hy) (s i)) := funext fun i ↦
    (φ.symm_apply_apply _).symm.trans (congrArg φ.symm
      (Y.restrictStalkIso_hom_eq_germ_apply U.isOpenEmbedding W y (hVW hy) (s i)))
  have h2 : (fun k i ↦ (Y.restrict U.isOpenEmbedding).presheaf.germ V y hy
      (Y.presheaf.map (homOfLE hVW').op (r k i))) =
      fun k i ↦ φ.symm (Y.presheaf.germ W' y.1 hy (r k i)) := funext fun k ↦ funext fun i ↦
    (φ.symm_apply_apply _).symm.trans (congrArg φ.symm
      ((Y.restrictStalkIso_hom_eq_germ_apply U.isOpenEmbedding V y hy _).trans
        (Y.presheaf.germ_res_apply (homOfLE hVW') y.1 _ (r k i))))
  rw [h1, h2]
  exact relationModule_map_eq_span φ.symm _ _ (hr y.1 hy)

namespace Modules

/-! ### Restriction to open subspaces -/

section Restrict

/-- The restriction of a module of finite presentation to an open subspace is of finite
presentation. -/
lemma isFinitePresentation_restrictOpen (U : Opens Y) (M : Y.Modules) [M.IsFinitePresentation] :
    ((restrictOpenFunctor U).obj M).IsFinitePresentation := by
  have := isFinitePresentation_pullback (Y.ofRestrict U.isOpenEmbedding) M
  exact isFinitePresentation_of_iso ((restrictOpenIsoPullback U).app M).symm

/-- A finite free module over a coherent structure sheaf is of finite presentation. -/
lemma isFinitePresentation_free
    [Stacks.SheafOfModules.IsCoherent (SheafOfModules.unit Y.ringCatSheaf)]
    (I : Type u) [Finite I] :
    (show Y.Modules from SheafOfModules.free (R := Y.ringCatSheaf) I).IsFinitePresentation := by
  have : Stacks.SheafOfModules.IsCoherent (SheafOfModules.free (R := Y.ringCatSheaf) I) :=
    Stacks.SheafOfModules.isCoherent_sigma _ fun _ ↦ inferInstance
  exact isFinitePresentation_of_isCoherent (show Y.Modules from
    SheafOfModules.free (R := Y.ringCatSheaf) I)

set_option backward.isDefEq.respectTransparency false in
-- the module structures on stalks of a restriction are only defeq after unfolding
attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The projective dimension of a stalk does not change under restriction to an open
subspace. -/
lemma hasProjectiveDimensionLE_stalk_restrictOpen (U : Opens Y) (M : Y.Modules) (y : U) (d : ℕ)
    (h : HasProjectiveDimensionLE ((stalkFunctor y.1).obj M) d) :
    HasProjectiveDimensionLE ((stalkFunctor y).obj ((restrictOpenFunctor U).obj M)) d := by
  let σ := (restrictOpenRingIso U y).commRingCatIsoToRingEquiv
  let e : (stalkFunctor y.1).obj M ≃ₛₗ[RingHomClass.toRingHom σ.symm]
      (stalkFunctor y).obj ((restrictOpenFunctor U).obj M) :=
    { toFun := (restrictOpenStalkEquiv U M y).symm
      invFun := restrictOpenStalkEquiv U M y
      map_add' := map_add _
      map_smul' := (restrictOpenStalkEquiv U M y).symm.map_smul'
      left_inv := (restrictOpenStalkEquiv U M y).apply_symm_apply
      right_inv := (restrictOpenStalkEquiv U M y).symm_apply_apply }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv (M := (stalkFunctor y.1).obj M)
    (N := (stalkFunctor y).obj ((restrictOpenFunctor U).obj M)) σ.symm e d

/-- The opens of the open subspace `U` whose images in `Y` lie in `B`. -/
def restrictOpens (U : Opens Y) (B : Set (Opens Y)) : Set (Opens (Y.restrict U.isOpenEmbedding)) :=
  {V | TopCat.Sheaf.openImage V ∈ B}

/-- If `𝒪_Y` has no higher cohomology on the members of `B`, then `𝒪_{Y|_U}` has none on the
members of `restrictOpens U B`. -/
lemma subsingleton_H'_restrictOpens {B : Set (Opens Y)}
    (hB : ∀ P ∈ B, ∀ q : ℕ, Subsingleton ((structureModule Y).toAbSheaf.H' (q + 1) P))
    (U : Opens Y) :
    ∀ V ∈ restrictOpens U B, ∀ q : ℕ,
      Subsingleton ((structureModule (Y.restrict U.isOpenEmbedding)).toAbSheaf.H' (q + 1) V) :=
  fun V hV q ↦
    (restrictOpenH'AddEquiv U (structureModule Y) (q + 1) V).toEquiv.subsingleton_congr.mp
      (hB _ hV q)

end Restrict

/-! ### Local acyclicity -/

section AcyclicNear

/-- `M` has no higher cohomology on the members of `B` near `y`: there is an open `N ∋ y` such
that `Hᵠ(P, M) = 0` for every `P ∈ B` contained in `N` and every `q > 0`. -/
def IsAcyclicNear (B : Set (Opens Y)) (M : Y.Modules) (y : Y) : Prop :=
  ∃ N : Opens Y, y ∈ N ∧ ∀ P ∈ B, P ≤ N → ∀ q : ℕ, Subsingleton (M.toAbSheaf.H' (q + 1) P)

variable {B : Set (Opens Y)} {y : Y}

/-- Local acyclicity can be checked on an open subspace. -/
lemma IsAcyclicNear.of_restrictOpen {M : Y.Modules} {U : Opens Y} (hy : y ∈ U)
    (h : IsAcyclicNear (restrictOpens U B) ((restrictOpenFunctor U).obj M) ⟨y, hy⟩) :
    IsAcyclicNear B M y := by
  obtain ⟨N, hyN, hN⟩ := h
  refine ⟨TopCat.Sheaf.openImage N, ⟨⟨y, hy⟩, hyN, rfl⟩, fun P hP hPN q ↦ ?_⟩
  have hPU : P ≤ U := fun z hz ↦ by
    obtain ⟨w, -, rfl⟩ := hPN hz
    exact w.2
  refine (restrictOpenH'AddEquivOfLE U M (q + 1) hPU).toEquiv.subsingleton_congr.mpr
    (hN _ ?_ (fun z hz ↦ ?_) q)
  · change TopCat.Sheaf.openImage (TopCat.Sheaf.openPreimage U P) ∈ B
    rwa [TopCat.Sheaf.openImage_openPreimage hPU]
  · obtain ⟨w, hw, hwz⟩ := hPN hz
    rwa [show w = z from Subtype.ext hwz] at hw

/-- Local acyclicity is invariant under isomorphism. -/
lemma IsAcyclicNear.of_iso {M N : Y.Modules} (e : M ≅ N) (h : IsAcyclicNear B M y) :
    IsAcyclicNear B N y := by
  obtain ⟨W, hyW, h⟩ := h
  exact ⟨W, hyW, fun P hP hPW q ↦
    (H'.mapIso e (q + 1) P).toEquiv.subsingleton_congr.mp (h P hP hPW q)⟩

/-- **Dimension shifting**: for a short exact sequence `0 → M₁ → M₂ → M₃ → 0`, if `M₁` and `M₂`
are acyclic on the members of `B` near `y`, so is `M₃`. -/
lemma isAcyclicNear_of_shortExact_X₃ {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (h₁ : IsAcyclicNear B S.X₁ y) (h₂ : IsAcyclicNear B S.X₂ y) : IsAcyclicNear B S.X₃ y := by
  obtain ⟨N₁, hy₁, h₁⟩ := h₁
  obtain ⟨N₂, hy₂, h₂⟩ := h₂
  refine ⟨N₁ ⊓ N₂, ⟨hy₁, hy₂⟩, fun P hP hPN q ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_⟩
  have := h₁ P hP (hPN.trans inf_le_left) (q + 1)
  have := h₂ P hP (hPN.trans inf_le_right) q
  obtain ⟨z, rfl⟩ := (H'.exact_map_δ hS (q + 1) P x).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim z 0, map_zero]

/-- For a short exact sequence `0 → M₁ → M₂ → M₃ → 0`, if `M₁` and `M₃` are acyclic on the
members of `B` near `y`, so is `M₂`. -/
lemma isAcyclicNear_of_shortExact_X₂ {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (h₁ : IsAcyclicNear B S.X₁ y) (h₃ : IsAcyclicNear B S.X₃ y) : IsAcyclicNear B S.X₂ y := by
  obtain ⟨N₁, hy₁, h₁⟩ := h₁
  obtain ⟨N₃, hy₃, h₃⟩ := h₃
  refine ⟨N₁ ⊓ N₃, ⟨hy₁, hy₃⟩, fun P hP hPN q ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_⟩
  have := h₁ P hP (hPN.trans inf_le_left) q
  have := h₃ P hP (hPN.trans inf_le_right) q
  obtain ⟨z, rfl⟩ := (H'.exact_map_map hS (q + 1) P x).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim z 0, map_zero]

/-- If `F`, the kernel and the cokernel of `ψ : F ⟶ M` are acyclic on the members of `B` near
`y`, so is `M`. -/
lemma isAcyclicNear_of_kernel_cokernel {F M : Y.Modules} (ψ : F ⟶ M) (hF : IsAcyclicNear B F y)
    (hK : IsAcyclicNear B (kernel ψ) y) (hC : IsAcyclicNear B (cokernel ψ) y) :
    IsAcyclicNear B M y := by
  have h₁ : (ShortComplex.cokernelSequence (kernel.ι ψ)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := by change Mono (kernel.ι ψ); infer_instance }
  have him : IsAcyclicNear B (Abelian.image ψ) y :=
    (isAcyclicNear_of_shortExact_X₃ h₁ hK hF).of_iso (Abelian.coimageIsoImage ψ)
  have h₂ : (ShortComplex.kernelSequence (cokernel.π ψ)).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact _
      epi_g := by change Epi (cokernel.π ψ); infer_instance }
  exact isAcyclicNear_of_shortExact_X₂ h₂ him hC

/-- A finite free module is acyclic on the members of `B` if `𝒪_Y` is. -/
lemma isAcyclicNear_free
    (hB : ∀ P ∈ B, ∀ q : ℕ, Subsingleton ((structureModule Y).toAbSheaf.H' (q + 1) P))
    (I : Type u) [Finite I] (y : Y) :
    IsAcyclicNear B (SheafOfModules.free (R := Y.ringCatSheaf) I) y := by
  classical
  have := Fintype.ofFinite I
  refine ⟨⊤, trivial, fun P hP _ q ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_⟩
  have hT : ∑ i, (toAbFunctor Y).map (freeProj (X := Y) (I := I) i) ≫
      (toAbFunctor Y).map (SheafOfModules.ιFree (R := Y.ringCatSheaf) i) = 𝟙 _ := by
    refine Eq.trans ?_ (((toAbFunctor Y).congr_map sum_freeProj_ιFree).trans
      ((toAbFunctor Y).map_id _))
    exact (Finset.sum_congr rfl fun i _ ↦ ((toAbFunctor Y).map_comp _ _).symm).trans
      ((toAbFunctor Y).map_sum _ _).symm
  have hπ (i : I) : (H'.toExt x).comp
      (Ext.mk₀ ((toAbFunctor Y).map (freeProj (X := Y) (I := I) i))) (add_zero _) = 0 :=
    @Subsingleton.elim _ (hB P hP q) _ _
  change H'.toExt x = 0
  calc H'.toExt x = (H'.toExt x).comp (Ext.mk₀ (𝟙 _)) (add_zero _) := (Ext.comp_mk₀_id _).symm
    _ = ∑ i, ((H'.toExt x).comp (Ext.mk₀ ((toAbFunctor Y).map (freeProj (X := Y) (I := I) i)))
          (add_zero _)).comp
          (Ext.mk₀ ((toAbFunctor Y).map (SheafOfModules.ιFree (R := Y.ringCatSheaf) i)))
          (add_zero _) := by
        rw [← hT, Ext.mk₀_sum, Ext.comp_sum]
        simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    _ = 0 := by simp only [hπ, Ext.zero_comp, Finset.sum_const_zero]

/-- A module of finite type whose stalk at `y` vanishes is zero on a neighbourhood of `y`; in
particular it is acyclic on the members of `B` near `y`. -/
lemma isAcyclicNear_of_isZero_stalk (M : Y.Modules) [M.IsFiniteType] (y : Y)
    (h : IsZero ((stalkFunctor y).obj M)) (B : Set (Opens Y)) : IsAcyclicNear B M y := by
  have hZ := isOpen_setOf_span_germ_eq_top (M := M) (fun i : PEmpty.{u + 1} ↦ i.elim)
  have hmem (z : Y) : z ∈ {z : Y | Submodule.span (Y.presheaf.stalk z)
      (Set.range fun i : PEmpty.{u + 1} ↦ globalSectionGerm (i.elim : M.sections) z) = ⊤} ↔
      Subsingleton ((stalkFunctor z).obj M) := by
    change Submodule.span _ _ = ⊤ ↔ _
    rw [Set.range_eq_empty, Submodule.span_empty]
    exact subsingleton_iff_bot_eq_top.trans (Submodule.subsingleton_iff _)
  let N : Opens Y := ⟨_, hZ⟩
  have hyN : y ∈ N := (hmem y).mpr (ModuleCat.isZero_iff_subsingleton.mp h)
  refine ⟨N, hyN, fun P _ hPN q ↦ ?_⟩
  have hzero : IsZero ((restrictOpenFunctor N).obj M) := by
    rw [isZero_iff_stalkFunctor_obj_isZero]
    intro z
    rw [ModuleCat.isZero_iff_subsingleton]
    have : Subsingleton (M.presheaf.stalk z.1) := (hmem z.1).mp z.2
    exact (restrictOpenStalkAddIso N M z).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  have hzero' : IsZero ((restrictOpenFunctor N).obj M).toAbSheaf :=
    (toAbFunctor _).map_isZero hzero
  refine (restrictOpenH'AddEquivOfLE N M (q + 1) hPN).toEquiv.subsingleton_congr.mpr
    (subsingleton_of_forall_eq 0 fun x ↦ ?_)
  rw [← Ext.comp_mk₀_id x, hzero'.eq_of_tgt (𝟙 _) 0, Ext.mk₀_zero]
  exact Ext.comp_zero x _ _ _ _

end AcyclicNear

/-! ### Finite free resolutions -/

section Resolution

variable {B : Set (Opens Y)} {y : Y}

/-- If finitely many global sections of a module `M` of finite presentation give an isomorphism
`𝒪_{Y,y}^I ≅ M_y`, then `M` is acyclic on the members of `B` near `y`: the kernel and the
cokernel of `𝒪_Y^I ⟶ M` are of finite type with zero stalk at `y`. -/
lemma isAcyclicNear_of_bijective_stalkMap (hY : Y.HasLocallyFiniteRelations)
    (hB : ∀ P ∈ B, ∀ q : ℕ, Subsingleton ((structureModule Y).toAbSheaf.H' (q + 1) P))
    (M : Y.Modules) [M.IsFinitePresentation] {I : Type u} [Finite I] (s : I → M.sections)
    (hs : Function.Bijective (stalkMap (M.freeHomEquiv.symm s) y)) : IsAcyclicNear B M y := by
  have := isCoherent_unit_of_hasLocallyFiniteRelations hY
  have := isFinitePresentation_free (Y := Y) I
  set ψ := M.freeHomEquiv.symm s
  have := isFinitePresentation_kernel ψ
  have := isFinitePresentation_cokernel ψ
  have := isFiniteType_of_isFinitePresentation (kernel ψ)
  have := isFiniteType_of_isFinitePresentation (cokernel ψ)
  have : Mono ((stalkFunctor y).map ψ) := (ModuleCat.mono_iff_injective _).mpr hs.1
  have : Epi ((stalkFunctor y).map ψ) := (ModuleCat.epi_iff_surjective _).mpr hs.2
  refine isAcyclicNear_of_kernel_cokernel ψ (isAcyclicNear_free hB I y)
    (isAcyclicNear_of_isZero_stalk _ y ?_ B) (isAcyclicNear_of_isZero_stalk _ y ?_ B)
  · exact (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (stalkFunctor y) ψ)
  · exact (isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso (stalkFunctor y) ψ)

/-- The case of a projective stalk: a basis of `M_y` is realized by sections over an open
`W ∋ y`, and the previous lemma applies on `Y|_W`. -/
lemma isAcyclicNear_of_projective_stalk (hY : Y.HasLocallyFiniteRelations)
    (hB : ∀ P ∈ B, ∀ q : ℕ, Subsingleton ((structureModule Y).toAbSheaf.H' (q + 1) P))
    (M : Y.Modules) [M.IsFinitePresentation] (y : Y)
    (hM : Projective ((stalkFunctor y).obj M)) : IsAcyclicNear B M y := by
  classical
  have := isFiniteType_of_isFinitePresentation M
  have : Module.Finite (Y.presheaf.stalk y) (M.presheaf.stalk y) := module_finite_stalk M y
  have : Module.Projective (Y.presheaf.stalk y) (M.presheaf.stalk y) :=
    (IsProjective.iff_projective _).mpr hM
  have : Module.Free (Y.presheaf.stalk y) (M.presheaf.stalk y) :=
    Module.free_of_flat_of_isLocalRing
  let I := Module.Free.ChooseBasisIndex (Y.presheaf.stalk y) (M.presheaf.stalk y)
  let b := Module.Free.chooseBasis (Y.presheaf.stalk y) (M.presheaf.stalk y)
  -- realize the basis by sections over an open neighbourhood `W` of `y`
  choose U hyU t ht using fun i : I ↦ M.presheaf.exists_germ_eq (b i)
  let W : Opens Y := ⟨⋂ i, (U i).1, isOpen_iInter_of_finite fun i ↦ (U i).isOpen⟩
  have hyW : y ∈ W := Set.mem_iInter.mpr hyU
  let y' : Y.restrict W.isOpenEmbedding := (⟨y, hyW⟩ : W)
  have hWU (i : I) : TopCat.Sheaf.openImage (⊤ : Opens W) ≤ U i := by
    rintro _ ⟨z, -, rfl⟩
    exact Set.mem_iInter.mp z.2 i
  let M' := (restrictOpenFunctor W).obj M
  let t' : I → M'.presheaf.obj (op ⊤) := fun i ↦ M.presheaf.map (homOfLE (hWU i)).op (t i)
  let s' : I → M'.sections := fun i ↦ sectionOfTop (t' i)
  let e := restrictOpenStalkEquiv W M y'
  let σ := (restrictOpenRingIso W y').commRingCatIsoToRingEquiv
  have hgerm (i : I) : e (globalSectionGerm (s' i) y') = b i :=
    (congrArg e (globalSectionGerm_sectionOfTop (t' i) y')).trans
      ((restrictOpenStalkEquiv_germ W M y' ⊤ trivial _).trans
        ((M.presheaf.germ_res_apply (homOfLE (hWU i)) y _ (t i)).trans (ht i)))
  -- the map `𝒪_{Y|_W,y}^I → M_y` is bijective
  let LC := Finsupp.linearCombination ((Y.restrict W.isOpenEmbedding).presheaf.stalk y')
    (fun i ↦ globalSectionGerm (s' i) y')
  have key (c : I →₀ (Y.restrict W.isOpenEmbedding).presheaf.stalk y') :
      e (LC c) = Finsupp.linearCombination (Y.presheaf.stalk y) b
        (Finsupp.mapRange σ (map_zero σ) c) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (fun i ↦ zero_smul _ (b i))]
    exact (map_finsuppSum e c _).trans (Finsupp.sum_congr fun i _ ↦
      (map_smulₛₗ e _ _).trans (congrArg (σ (c i) • ·) (hgerm i)))
  have hmap : Function.Bijective (Finsupp.mapRange (α := I) σ (map_zero σ)) :=
    Function.bijective_iff_has_inverse.mpr ⟨Finsupp.mapRange σ.symm (map_zero _),
      fun c ↦ by ext; simp, fun c ↦ by ext; simp⟩
  have hLC : Function.Bijective LC := by
    have : ⇑LC = e.symm ∘ (Finsupp.linearCombination (Y.presheaf.stalk y) b) ∘
        Finsupp.mapRange σ (map_zero σ) :=
      funext fun c ↦ (e.symm_apply_apply (LC c)).symm.trans (congrArg e.symm (key c))
    rw [this, ← Module.Basis.coe_repr_symm]
    exact e.symm.bijective.comp (b.repr.symm.bijective.comp hmap)
  have hbij : Function.Bijective (stalkMap (M'.freeHomEquiv.symm s') y') := by
    let E := stalkFreeLinearEquiv (X := Y.restrict W.isOpenEmbedding) y' I
    have hc : ⇑(stalkMap (M'.freeHomEquiv.symm s') y') = LC ∘ E := funext fun z ↦
      (congrArg (stalkMap (M'.freeHomEquiv.symm s') y') (E.symm_apply_apply z)).symm.trans
        (LinearMap.congr_fun (stalkMap_freeHomEquiv_eq_linearCombination s' y') (E z))
    rw [hc]
    exact hLC.comp E.bijective
  have := isFinitePresentation_restrictOpen W M
  exact IsAcyclicNear.of_restrictOpen hyW (isAcyclicNear_of_bijective_stalkMap (hY.restrict W)
    (subsingleton_H'_restrictOpens hB W) M' s' hbij)

/-- **Local acyclicity of coherent modules** (dimension shifting along a local finite free
resolution). Let `Y` be a locally ringed space whose structure sheaf has locally finite relations
and `B` a family of opens of `Y` on which `𝒪_Y` has no higher cohomology. If `M` is an
`𝒪_Y`-module of finite presentation whose stalk `M_y` has projective dimension `≤ d` over
`𝒪_{Y,y}`, then there is an open `N ∋ y` with `Hᵠ(P, M) = 0` for all `P ∈ B` contained in `N` and
all `q > 0`. -/
theorem isAcyclicNear_of_hasProjectiveDimensionLE (d : ℕ) :
    ∀ {Y : LocallyRingedSpace.{u}} (_ : Y.HasLocallyFiniteRelations) {B : Set (Opens Y)}
      (_ : ∀ P ∈ B, ∀ q : ℕ, Subsingleton ((structureModule Y).toAbSheaf.H' (q + 1) P))
      (M : Y.Modules) [M.IsFinitePresentation] (y : Y),
      HasProjectiveDimensionLE ((stalkFunctor y).obj M) d → IsAcyclicNear B M y := by
  induction d with
  | zero =>
    intro Y hY B hB M _ y h
    exact isAcyclicNear_of_projective_stalk hY hB M y
      ((projective_iff_hasProjectiveDimensionLE_zero _).mpr h)
  | succ d ih =>
    intro Y hY B hB M _ y h
    obtain ⟨W, hyW, P, hP⟩ := exists_finitePresentation_restrictOpen M y
    let y' : Y.restrict W.isOpenEmbedding := (⟨y, hyW⟩ : W)
    let M' := (restrictOpenFunctor W).obj M
    have := isCoherent_unit_of_hasLocallyFiniteRelations (hY.restrict W)
    have : M'.IsFinitePresentation := isFinitePresentation_restrictOpen W M
    have : Finite P.generators.I := hP.isFiniteType_generators.finite
    let F : (Y.restrict W.isOpenEmbedding).Modules := SheafOfModules.free P.generators.I
    let φ : F ⟶ M' := P.generators.π
    have : Epi φ := P.generators.epi
    have := isFinitePresentation_free (Y := Y.restrict W.isOpenEmbedding) P.generators.I
    have := isFinitePresentation_kernel φ
    have hS : (ShortComplex.kernelSequence φ).ShortExact :=
      { exact := ShortComplex.kernelSequence_exact φ
        mono_f := by change Mono (kernel.ι φ); infer_instance
        epi_g := by change Epi φ; infer_instance }
    have : (stalkFunctor y').PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_isLeftAdjoint _
    have hS' := hS.map_of_exact (stalkFunctor y')
    have hproj : Projective ((ShortComplex.kernelSequence φ).map (stalkFunctor y')).X₂ :=
      Projective.of_iso (stalkFreeIso (X := Y.restrict W.isOpenEmbedding) y' _).symm
        (ModuleCat.projective_of_free (M := ModuleCat.of _ (P.generators.I →₀ _))
          Finsupp.basisSingleOne)
    have h' : HasProjectiveDimensionLE ((stalkFunctor y').obj M') (d + 1) :=
      hasProjectiveDimensionLE_stalk_restrictOpen W M (⟨y, hyW⟩ : W) (d + 1) h
    have hK : HasProjectiveDimensionLE ((stalkFunctor y').obj (kernel φ)) d :=
      (hS'.hasProjectiveDimensionLT_X₃_iff d hproj).mp h'
    have h₁ : IsAcyclicNear (restrictOpens W B) (kernel φ) y' :=
      ih (hY.restrict W) (subsingleton_H'_restrictOpens hB W) (kernel φ) y' hK
    have h₂ : IsAcyclicNear (restrictOpens W B) F y' :=
      isAcyclicNear_free (subsingleton_H'_restrictOpens hB W) _ y'
    have h₁' : IsAcyclicNear (restrictOpens W B) (ShortComplex.kernelSequence φ).X₁ y' := h₁
    have h₂' : IsAcyclicNear (restrictOpens W B) (ShortComplex.kernelSequence φ).X₂ y' := h₂
    have h₃ : IsAcyclicNear (restrictOpens W B) (ShortComplex.kernelSequence φ).X₃ y' :=
      isAcyclicNear_of_shortExact_X₃ hS h₁' h₂'
    exact IsAcyclicNear.of_restrictOpen hyW h₃

/-- **Sections of an epimorphism near `y`**: let `φ : F ⟶ M` be an epimorphism of `𝒪_Y`-modules
of finite presentation whose kernel has a stalk of finite projective dimension at `y`. Then
`F(P) → M(P)` is onto for every `P ∈ B` contained in some open neighbourhood of `y`. -/
theorem exists_surjective_app_of_epi (hY : Y.HasLocallyFiniteRelations)
    (hB : ∀ P ∈ B, ∀ q : ℕ, Subsingleton ((structureModule Y).toAbSheaf.H' (q + 1) P))
    {F M : Y.Modules} [F.IsFinitePresentation] [M.IsFinitePresentation] (φ : F ⟶ M) [Epi φ]
    (y : Y) {d : ℕ} (hd : HasProjectiveDimensionLE ((stalkFunctor y).obj (kernel φ)) d) :
    ∃ N : Opens Y, y ∈ N ∧ ∀ P ∈ B, P ≤ N → Function.Surjective (φ.val.app (op P)) := by
  have := isCoherent_unit_of_hasLocallyFiniteRelations hY
  have := isFinitePresentation_kernel φ
  obtain ⟨N, hyN, hN⟩ := isAcyclicNear_of_hasProjectiveDimensionLE d hY hB (kernel φ) y hd
  have hS : (ShortComplex.kernelSequence φ).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact φ
      mono_f := by change Mono (kernel.ι φ); infer_instance
      epi_g := by change Epi φ; infer_instance }
  exact ⟨N, hyN, fun P hP hPN ↦ TopCat.Sheaf.surjective_app_of_subsingleton_H'_one
    (shortExact_map_toAbFunctor hS) P (hN P hP hPN 0)⟩

end Resolution

end Modules

end AlgebraicGeometry.LocallyRingedSpace
