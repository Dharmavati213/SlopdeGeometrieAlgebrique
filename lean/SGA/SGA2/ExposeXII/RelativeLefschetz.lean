/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVII.CoherenceAvoidingDimension
import SGA.SGA2.ExposeXII.FaithfulCompletion
import SGA.SGA2.ExposeXII.RelativeComparison
import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzNeighbourhoodSectionsComplete
import StacksFrontier.AlgebraicGeometry.Divisors.MorphismAssociatedPoints.Flat
import StacksFrontier.AlgebraicGeometry.FormalGeometry.SectionRingCone.NeighbourhoodRestriction

/-!
# SGA 2, Exposé XII, 2.4 and 2.5 over a base

Let `f : X → W` be proper, `W` affine and noetherian, `L` ample on `X`, `t` a section of `L` and `Y = V(t)`.

* `eq_of_specializes_of_notMem`: a point outside an open neighbourhood of `Y` has no other specialization in its
  fibre.
* `le_sheafDepthAt_of_notMem` (XII.2.5): if `F` is coherent and flat over `W`, and its depth on the fibres is
  greater than `n` at their closed points, then the depth of `F` is greater than `n` at every point outside an
  open neighbourhood of `Y`.
* `eq_zero_of_pullbackGlobalSections_eq_zero_of_relativeDepth` (XII.2.4, first case): if `f` is flat with fibres of
  depth `≥ 1` at their closed points, then `E ↦ Ê` is faithful on the locally free modules on every open
  neighbourhood of `Y`.
* `lef_zeroScheme_of_relativeDepth` (XII.2.4, second case): if the depth is `≥ 2` and `t` is regular, then
  `Lef(X, Y)`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry IsLocalRing TensorProduct

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeX
open Stacks.Algebraization (sheafDepthAt)
open Stacks.Divisors (associatedPoints)
open Stacks.FundamentalGroup (Neighborhood)

section Algebra

variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
  [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalHom (algebraMap A B)]

/-- XII (16): the depth of a finite `B`-module that is flat over `A` is at least its fibre depth. -/
theorem fibreDepth_le_depth (M : Type u) [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [Module.Finite B M] [Module.Flat A M] :
    fibreDepth A B M ≤ Module.depth B (maximalIdeal B) M := by
  have key := IsLocalRing.depth_tensorProduct_eq (A := A) (B := B) A M
  have e₁ : (M ⊗[A] A) ≃ₗ[B] M := AlgebraTensorModule.rid A B M
  -- `M ⊗ A/𝔪 = M/𝔪M` over `B`
  let g : M →ₗ[B] M ⊗[A] (A ⧸ maximalIdeal A) :=
    (AlgebraTensorModule.mk A B M (A ⧸ maximalIdeal A)).flip 1
  have hg (m : M) : g m = m ⊗ₜ (1 : A ⧸ maximalIdeal A) := rfl
  have hsurj : Function.Surjective g := by
    intro z
    induction z with
    | zero => exact ⟨0, map_zero g⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add g x y⟩
    | tmul m c =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨a • m, ?_⟩
      rw [hg, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
  have hker : LinearMap.ker g = fibreIdeal A B • (⊤ : Submodule B M) := by
    ext m
    have h1 : m ∈ (fibreIdeal A B • (⊤ : Submodule B M)) ↔
        m ∈ (maximalIdeal A • (⊤ : Submodule A M)) := by
      have h := Ideal.smul_restrictScalars (maximalIdeal A) (⊤ : Submodule B M)
      rw [Submodule.restrictScalars_top] at h
      rw [← h]
      rfl
    rw [h1, LinearMap.mem_ker, hg,
      ← (TensorProduct.tensorQuotEquivQuotSMul M (maximalIdeal A)).map_eq_zero_iff,
      ← map_one (Ideal.Quotient.mk (maximalIdeal A)),
      TensorProduct.tensorQuotEquivQuotSMul_tmul_mk, one_smul, Submodule.Quotient.mk_eq_zero]
  let e₂ : (M ⧸ (fibreIdeal A B • (⊤ : Submodule B M))) ≃ₗ[B] (M ⊗[A] (A ⧸ maximalIdeal A)) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj)
  rw [Ideal.depth_eq_of_linearEquiv e₁, ← Ideal.depth_eq_of_linearEquiv e₂] at key
  rw [fibreDepth, ← IsLocalRing.depth_eq_moduleDepth _ le_rfl, ← IsLocalRing.depth_eq_moduleDepth _ le_rfl,
    key]
  exact le_add_self

end Algebra

/-- `𝒪 ⊗ L^m ≅ L^m`. -/
def unitTwistPowIso {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (m : ℤ) :
    Stacks.Divisors.twistPow L (Stacks.Ample.unitModule X) m ≅
      Stacks.Ample.tensorPowModule X L m :=
  Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _ ≪≫ tensorPowSchemeIso L m

section Points

variable {X W : Scheme.{u}} [IsAffine W] (f : X ⟶ W) [IsProper f]

/-- If the closure of `x` is contained in an affine open set, then `x` has no other specialization in its
fibre. -/
theorem eq_of_specializes_of_closure_subset {U : X.Opens} (hU : IsAffineOpen U) {x y : X}
    (hx : closure ({x} : Set X) ⊆ U) (hxy : x ⤳ y) (h : f y = f x) : y = x := by
  let Z : Scheme.{u} := Stacks.EnriquesSeveriZariski.closureSubscheme x
  let i : Z ⟶ X := Stacks.EnriquesSeveriZariski.closureSubschemeι x
  have hZ : IsAffine Z := Stacks.EnriquesSeveriZariski.isAffine_closureSubscheme hU hx
  have hrange : Set.range i = closure ({x} : Set X) :=
    Stacks.EnriquesSeveriZariski.range_closureSubschemeι x
  have hfin : IsFinite (i ≫ f) := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨x', hx'⟩ : x ∈ Set.range i := by
    rw [hrange]
    exact subset_closure rfl
  obtain ⟨y', hy'⟩ : y ∈ Set.range i := by
    rw [hrange]
    exact specializes_iff_mem_closure.mp hxy
  have hsp : x' ⤳ y' := by
    rw [← i.isClosedEmbedding.isInducing.specializes_iff, hx', hy']
    exact hxy
  have hd := (i ≫ f).isDiscrete_preimage_singleton (f x)
  have hxF : x' ∈ (i ≫ f) ⁻¹' {f x} := by
    simp [hx']
  have hyF : y' ∈ (i ≫ f) ⁻¹' {f x} := by
    simp [hy', h]
  have key : (⟨x', hxF⟩ : (i ≫ f) ⁻¹' {f x}) ⤳ ⟨y', hyF⟩ := (subtype_specializes_iff _ _).mpr hsp
  have : DiscreteTopology ((i ≫ f) ⁻¹' {f x}) := hd.1
  have hxy' : x' = y' := congrArg Subtype.val key.eq
  rw [← hx', ← hy', hxy']

variable (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
  (t : Γ(L, ⊤))

include hL in
/-- A point outside an open neighbourhood of `V(t)` has no other specialization in its fibre. -/
theorem eq_of_specializes_of_notMem {V : X.Opens}
    (hV : ((zeroScheme X L t).support : Set X) ⊆ V) {x y : X} (hx : x ∉ V) (hxy : x ⤳ y)
    (h : f y = f x) : y = x := by
  have haff := Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple
    L hL (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ f) t
  refine eq_of_specializes_of_closure_subset f haff (fun y hy ↦ ?_) hxy h
  refine Stacks.Algebraization.mem_nonvanishingOpen_of_notMem_support_zeroScheme L t fun hyY ↦ ?_
  exact closure_minimal (Set.singleton_subset_iff.mpr hx) V.isOpen.isClosed_compl hy (hV hyY)

variable [IsLocallyNoetherian W]

include hL in
/-- **XII.2.5**: let `F` be coherent on `X` and flat over `W`, such that the depth of `F_s` is greater than `n` at the
closed points of every fibre. Then the depth of `F` is greater than `n` at every point outside an open
neighbourhood `V` of `Y = V(t)`.

Compared with SGA: `W` is affine; `f` is proper with an ample module (in SGA: projective); SGA states it for the
points of a closed set `Z` not meeting `Y`, which is the complement of such a `V`. -/
theorem le_sheafDepthAt_of_notMem (F : X.Modules) [SheafOfModules.IsCoherent F]
    (hflat : IsFlatOver f.toLRSHom.toShHom F) (n : ℕ) (hdepth : HasRelativeDepthGT f F n)
    {V : X.Opens} (hV : ((zeroScheme X L t).support : Set X) ⊆ V) {x : X} (hx : x ∉ V) :
    ((n + 1 : ℕ) : ℕ∞) ≤ sheafDepthAt F x := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine (hdepth.le_sheafFibreDepth_of_forall x fun y hy hxy ↦
    eq_of_specializes_of_notMem f L hL t hV hx hxy hy).trans ?_
  let A := W.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.Finite B (F.presheaf.stalk x) :=
    AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent F x
  let : Module A (F.presheaf.stalk x) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B (F.presheaf.stalk x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat A (F.presheaf.stalk x) := hflat x
  exact fibreDepth_le_depth (A := A) (B := B) (F.presheaf.stalk x)

include hL in
/-- XII.2.5 for `𝒪_X`, `f` flat. -/
theorem le_depth_stalk_of_notMem [Flat f] (n : ℕ)
    (hdepth : HasRelativeDepthGT f (Stacks.Ample.unitModule X) n)
    {V : X.Opens} (hV : ((zeroScheme X L t).support : Set X) ⊆ V) {x : X} (hx : x ∉ V) :
    ((n + 1 : ℕ) : ℕ∞) ≤
      Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hO : SheafOfModules.IsCoherent (Stacks.Ample.unitModule X) :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have h := le_sheafDepthAt_of_notMem f L hL t (Stacks.Ample.unitModule X)
    (isFlatOver_structureSheafModule f) n hdepth hV hx
  let e : (X.presheaf.stalk x) ≃ₗ[X.presheaf.stalk x]
      ((Stacks.Ample.unitModule X).presheaf.stalk x) :=
    (ExposeVII.unitStalkIso X x).toLinearEquiv
  exact h.trans_eq (Module.depth_eq_depth_of_linearEquiv _ e).symm

include hL in
/-- **XII.2.4, first case**: let `f` be flat, with fibres of depth `≥ 1` at their closed points. A section of a finite
locally free module on an open neighbourhood `V` of `Y` is zero if it vanishes on all the infinitesimal
neighbourhoods of `Y`. (Applied to `ℋom(F, G)` this says that `F ↦ F̂` is faithful.)

Compared with SGA: `W` is affine, `f` is proper with an ample module, and `t` need not be regular. -/
theorem eq_zero_of_pullbackGlobalSections_eq_zero_of_relativeDepth [Flat f]
    (hdepth : HasRelativeDepthGT f (Stacks.Ample.unitModule X) 0)
    (V : X.Opens) (i : (zeroScheme X L t).subscheme ⟶ V.toScheme)
    [IsImmersion i] (hfac : i ≫ V.ι = (zeroScheme X L t).subschemeι) (E : V.toScheme.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E) (d : Γ(E, ⊤))
    (hd : ∀ n : ℕ, AlgebraicGeometry.pullbackGlobalSections
      (Stacks.Algebraization.nthInfinitesimalNeighbourhoodι i n) E d = 0) : d = 0 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hcoh : SheafOfModules.IsCoherent E :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree _ E
  have : IsClosedImmersion i := by
    have : IsClosedImmersion (i ≫ V.ι) := hfac ▸ inferInstance
    exact IsClosedImmersion.of_comp i V.ι
  by_contra hne
  obtain ⟨ξ, hξ, hgerm⟩ := exists_mem_associatedPoints_germ_ne_zero E d hne
  refine not_one_le_depth_of_mem_associatedPoints E hE hξ ?_
  -- the closure of `ξ` in `X` does not meet `Y`
  let U : X.Opens := ⟨(closure {V.ι ξ})ᶜ, isClosed_closure.isOpen_compl⟩
  refine le_depth_stalk_of_notMem f L hL t 0 hdepth (V := U) (fun y hy hycl ↦ hgerm ?_)
    fun h ↦ h (subset_closure rfl)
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

include hL in
/-- **XII.2.4, second case**: let `f` be flat, with fibres of depth `≥ 2` at their closed points, and let `t` be regular
(it vanishes at no associated point of `X`). Then `Lef(X, Y)`: for every open neighbourhood `U` of `Y`, the
functor `F ↦ F̂` is fully faithful on locally free modules.

Compared with SGA: `W` is affine (in SGA, `S` is locally noetherian, and the question is local on `S`); `f` is
proper with an ample module. -/
theorem lef_zeroScheme_of_relativeDepth [Flat f]
    (hdepth : HasRelativeDepthGT f (Stacks.Ample.unitModule X) 1)
    (ht : ∀ x ∈ associatedPoints (Stacks.Ample.unitModule X),
      x ∉ (zeroScheme X L t).support) :
    Lef X (zeroScheme X L t) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  have hO : SheafOfModules.IsCoherent (Stacks.Ample.unitModule X) :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  intro W'
  have : IsNoetherian (Neighborhood.open X (zeroScheme X L t) W').toScheme :=
    Stacks.Coherent.isNoetherian_of_isOpenImmersion (Neighborhood.open X (zeroScheme X L t) W').ι
  refine Stacks.Algebraization.sectionsCompleteFiniteLocallyFree_of_sectionsCompleteAmplePowers _ ?_
  set V := Neighborhood.open X (zeroScheme X L t) W'
  set i := (zeroScheme X L t).subschemeι with hi
  set j := Neighborhood.toSchemeHom X (zeroScheme X L t) W'
  have hjfac : j ≫ V.ι = i := Neighborhood.toSchemeHom_fac X _ W'
  have hsupp : ((zeroScheme X L t).support : Set X) ⊆ V := Neighborhood.support_subset_open X _ W'
  have hrange : Set.range i.base ⊆ V := by
    rw [hi, Scheme.IdealSheafData.range_subschemeι]
    exact hsupp
  have hLinv : AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
    Stacks.InvertibleBridge.algebraicGeometryIsInvertible_of_stacksIsInvertible
  have hample : AlgebraicGeometry.Scheme.Modules.IsAmple X L :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).mpr hL
  refine ⟨(Scheme.Modules.pullback V.ι).obj L, inferInstance,
    Stacks.AmpleRestrict.isAmple_pullback_ι_of_isNoetherian V L hample, 0, fun m _ ↦ ?_⟩
  let G : X.Modules := Stacks.Ample.tensorPowModule X L (m : ℤ)
  have hGqc : G.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule L _
  have hGcoh : SheafOfModules.IsCoherent G :=
    Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_tensorPowModule L _
  have hGflf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G :=
    Stacks.Algebraization.isFiniteLocallyFree_tensorPowModule L _
  -- the powers of `L` are twists of `𝒪`
  have eG : Stacks.Divisors.twistPow L (Stacks.Ample.unitModule X) (m : ℤ) ≅ G :=
    unitTwistPowIso L (m : ℤ)
  have hGflat : IsFlatOver f.toLRSHom.toShHom G := isFlatOver_of_isFiniteLocallyFree f G hGflf
  have hGdepth : HasRelativeDepthGT f G 1 := fun s z hz ↦ by
    have h1 := hdepth s z hz
    rw [sheafDepthAt_pullback_fiberι] at h1 ⊢
    exact h1.trans_eq ((sheafFibreDepth_twistPow f L (Stacks.Ample.unitModule X) m _).symm.trans
      (sheafFibreDepth_congr f eG _))
  have hGass : ∀ x ∈ associatedPoints G, x ∉ (zeroScheme X L t).support := fun x hx ↦
    ht x ((Stacks.Divisors.associatedPoints_twist_eq L _ (m : ℤ)).subset
      (associatedPoints_subset_of_mono eG.inv hx))
  have hiso := isIso_zeroSchemeComparison_of_relativeDepth f L hL t G hGflat 1 hGdepth hGass 0
    (by norm_num)
  have hGX : Stacks.Algebraization.IsInfinitesimalSectionsComplete i G :=
    Stacks.Algebraization.isInfinitesimalSectionsComplete_of_isIso_comparison i G (zeroScheme X L t)
      (Stacks.Algebraization.zeroSchemeTowerIdeal_succ_le X L t)
      (Scheme.IdealSheafData.ker_subschemeι _).symm hiso
  have hres := AlgebraicGeometry.restriction_bijective_of_depth_ge_two X G V fun x hx ↦
    le_sheafDepthAt_of_notMem f L hL t G hGflat 1 hGdepth hsupp hx
  have e : (Scheme.Modules.pullback V.ι).obj G ≅
      Stacks.SheafOfModules.Invertible.tensorPower V.toScheme.toRingedSpace.presheaf
        (structureSheafRing V.toScheme.toRingedSpace).property
        ((Scheme.Modules.pullback V.ι).obj L) (m : ℤ) :=
    (Scheme.Modules.pullback V.ι).mapIso
        (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (m : ℤ)).symm ≪≫
      AlgebraicGeometry.Scheme.Modules.pullbackTensorPowerIso V.ι L m
  exact Stacks.Algebraization.isInfinitesimalSectionsComplete_of_iso j e
    (Stacks.Algebraization.isInfinitesimalSectionsComplete_of_isOpenImmersion_factor i V hrange j hjfac G
      hGX hres)

end Points

end SGA.SGA2.ExposeXII
