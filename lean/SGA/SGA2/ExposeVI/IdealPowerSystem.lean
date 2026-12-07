/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SupportedExtLimitVanishing
import StacksFrontier.AlgebraicGeometry.Coherent.HomColimit.IdealPowerSections
import StacksFrontier.AlgebraicGeometry.FormalFunctions.IdealPowerShortExact
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AdicInverseSystem.Sections
import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.AdicQuotientSystem
import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.Quasicoherent.HigherDirectImage

/-!
# The modules `JⁿF`

Let `X` be a locally noetherian scheme, `J` a coherent ideal, `Y` its closed set, and `F` a coherent module. The modules
`JⁿF` form a system that satisfies the conditions of `isZero_colimit_derivedSystem`
(`isLocallyAdic_idealPowerSystem`). The module `F/JⁿF` has its support in `Y`
(`support_adicQuotientSystem_subset`).

This is used in SGA 2 II.6 and VI.2.3.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.Algebraization (idealPowerMultiple idealPowerMultiple_antitone submoduleInclusion
  submoduleInclusion_comp_ι adicQuotientSystem affineSectionsEquiv affineSectionsEquiv_naturality
  idealPowerMultiple_toSubmodule_obj_affine)

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

variable {X : Scheme.{u}} (J : X.IdealSheafData) (F : X.Modules)

instance mono_idealPowerMultiple_ι (n : ℕ) :
    Mono (C := X.Modules) (idealPowerMultiple J n F).ι :=
  (Stacks.Algebraization.idealPowerQuotientShortComplex_shortExact J n F).mono_f

/-- The system `n ↦ JⁿF`. -/
def idealPowerSystem : ℕᵒᵖ ⥤ X.Modules where
  obj n := (idealPowerMultiple J n.unop F).toSheafOfModules
  map h := submoduleInclusion (idealPowerMultiple_antitone J F (leOfHom h.unop))
  map_id n := by
    rw [← cancel_mono (f := (idealPowerMultiple J n.unop F).ι)]
    exact (submoduleInclusion_comp_ι _).trans (Category.id_comp _).symm
  map_comp {n m l} f g := by
    rw [← cancel_mono (f := (idealPowerMultiple J l.unop F).ι), Category.assoc,
      submoduleInclusion_comp_ι, submoduleInclusion_comp_ι, submoduleInclusion_comp_ι]

/-- The inclusions `JⁿF → F`. -/
def idealPowerSystemι : idealPowerSystem J F ⟶ (Functor.const ℕᵒᵖ).obj F where
  app n := (idealPowerMultiple J n.unop F).ι
  naturality _ _ _ := (submoduleInclusion_comp_ι _).trans (Category.comp_id _).symm

/-- The projections `F → F/JⁿF`. -/
def adicQuotientSystemπ : (Functor.const ℕᵒᵖ).obj F ⟶ adicQuotientSystem J F where
  app n := cokernel.π (C := X.Modules) (idealPowerMultiple J n.unop F).ι
  naturality _ _ _ := (Category.id_comp _).trans (cokernel.π_desc _ _ _).symm

/-- The sequences `0 → JⁿF → F → F/JⁿF → 0` are exact. -/
theorem idealPowerSystem_shortExact (n : ℕᵒᵖ) :
    (ShortComplex.mk ((idealPowerSystemι J F).app n) ((adicQuotientSystemπ J F).app n)
      (cokernel.condition (C := X.Modules) (idealPowerMultiple J n.unop F).ι)).ShortExact :=
  Stacks.Algebraization.idealPowerQuotientShortComplex_shortExact J n.unop F

/-- Let `L → M → N` be linear maps. If `M → N` is injective with image `I^n N`, and the image of `L` in `N` lies in
`I^{n+k} N`, then the image of `L` in `M` lies in `I^k M`. -/
theorem mem_pow_smul_top_of_range {A : Type*} [CommRing A] (I : Ideal A) {M N : Type*} [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] (i : M →ₗ[A] N) (hi : Function.Injective i) (n k : ℕ)
    (hrange : LinearMap.range i = I ^ n • ⊤) (y : M) (hy : i y ∈ (I ^ (n + k) • ⊤ : Submodule A N)) :
    y ∈ (I ^ k • ⊤ : Submodule A M) := by
  have hmap : (I ^ (n + k) • ⊤ : Submodule A N) = (I ^ k • ⊤ : Submodule A M).map i := by
    rw [Submodule.map_smul'', Submodule.map_top, hrange, ← Submodule.mul_smul, ← pow_add, add_comm k n]
  rw [hmap] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  exact hi hzy ▸ hz

/-- The sections of `JⁿF → F`, as a linear map. -/
def idealPowerSectionsι (n : ℕ) (U : X.Opens) :
    Γ((idealPowerSystem J F).obj (op n), U) →ₗ[Γ(X, U)] Γ(F, U) where
  toFun x := ((idealPowerSystemι J F).app (op n)).app U x
  map_add' := map_add _
  map_smul' r x := Scheme.Modules.Hom.app_smul ((idealPowerSystemι J F).app (op n)) r x

theorem idealPowerSectionsι_injective (n : ℕ) (U : X.Opens) :
    Function.Injective (idealPowerSectionsι J F n U) :=
  fun _ _ h => Subtype.ext h

theorem idealPowerSectionsι_range (n : ℕ) (U : X.Opens) (hU : IsAffineOpen U) [F.IsQuasicoherent] :
    LinearMap.range (idealPowerSectionsι J F n U) = J.ideal ⟨U, hU⟩ ^ n • ⊤ := by
  rw [← idealPowerMultiple_toSubmodule_obj_affine J n F ⟨U, hU⟩]
  ext s
  constructor
  · rintro ⟨z, rfl⟩
    exact z.2
  · intro hs
    exact ⟨⟨s, hs⟩, rfl⟩

/-- The inclusions `J^{n+k}F → J^nF → F`, on sections. -/
theorem idealPowerSectionsι_map (n k : ℕ) (U : X.Opens)
    (x : Γ((idealPowerSystem J F).obj (op (n + k)), U)) :
    idealPowerSectionsι J F n U
        (((idealPowerSystem J F).map (homOfLE (Nat.le_add_right n k)).op).app U x) =
      idealPowerSectionsι J F (n + k) U x := by
  have h := (idealPowerSystemι J F).naturality (homOfLE (Nat.le_add_right n k)).op
  have h' := (h.trans (Category.comp_id _))
  exact congrArg (fun g => g.app U x) h'

/-- On an affine open set `U`, a section of `J^{n+k}F` lies in `J(U)^k J^nF`. -/
theorem map_mem_smul_top (U : X.Opens) (hU : IsAffineOpen U) [F.IsQuasicoherent] (n k : ℕ)
    (x : Γ((idealPowerSystem J F).obj (op (n + k)), U)) :
    ((idealPowerSystem J F).map (homOfLE (Nat.le_add_right n k)).op).app U x ∈
      (J.ideal ⟨U, hU⟩ ^ k • ⊤ : Submodule Γ(X, U) Γ((idealPowerSystem J F).obj (op n), U)) := by
  refine mem_pow_smul_top_of_range (J.ideal ⟨U, hU⟩) (idealPowerSectionsι J F n U)
    (idealPowerSectionsι_injective J F n U) n k (idealPowerSectionsι_range J F n U hU) _ ?_
  rw [idealPowerSectionsι_map, ← idealPowerSectionsι_range J F (n + k) U hU]
  exact LinearMap.mem_range_self _ x

theorem mem_smul_top_of_linearEquiv {A : Type*} [CommRing A] (I : Ideal A) {M N : Type*} [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (w : M)
    (hw : e w ∈ (I • ⊤ : Submodule A N)) : w ∈ (I • ⊤ : Submodule A M) := by
  have hmap : (I • ⊤ : Submodule A N) = (I • ⊤ : Submodule A M).map e.toLinearMap := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  rw [hmap] at hw
  obtain ⟨z, hz, hzw⟩ := hw
  exact e.injective hzw ▸ hz

/-- The same on the chart `Spec Γ(X, U) → X`. -/
theorem chart_map_mem_smul_top (U : X.Opens) (hU : IsAffineOpen U) [F.IsQuasicoherent] (n k : ℕ)
    (x : (moduleSpecΓFunctor (R := Γ(X, U))).obj
      ((Scheme.Modules.restrictFunctor hU.fromSpec).obj ((idealPowerSystem J F).obj (op (n + k))))) :
    ((moduleSpecΓFunctor (R := Γ(X, U))).map ((Scheme.Modules.restrictFunctor hU.fromSpec).map
      ((idealPowerSystem J F).map (homOfLE (Nat.le_add_right n k)).op))).hom x ∈
      (J.ideal ⟨U, hU⟩ ^ k • ⊤ : Submodule Γ(X, U) ((moduleSpecΓFunctor (R := Γ(X, U))).obj
        ((Scheme.Modules.restrictFunctor hU.fromSpec).obj ((idealPowerSystem J F).obj (op n))))) := by
  let a := (idealPowerSystem J F).map (homOfLE (Nat.le_add_right n k)).op
  refine mem_smul_top_of_linearEquiv (J.ideal ⟨U, hU⟩ ^ k)
    (affineSectionsEquiv ((idealPowerSystem J F).obj (op n)) U hU) _ ?_
  have h := affineSectionsEquiv_naturality a U hU x
  have h' := map_mem_smul_top J F U hU n k
    (affineSectionsEquiv ((idealPowerSystem J F).obj (op (n + k))) U hU x)
  rw [← h] at h'
  exact h'

/-- On an affine chart, the closed set of `J` is the closed set of the ideal `J(U)`. -/
theorem affineSupportClosed_ideal (U : X.Opens) (hU : IsAffineOpen U) :
    ExposeII.affineSupportClosed (J.ideal ⟨U, hU⟩) =
      schemeClosedSupportPreimage hU.fromSpec J.support := by
  refine Closeds.ext (Set.ext fun p => ?_)
  change p ∈ PrimeSpectrum.zeroLocus (J.ideal ⟨U, hU⟩ : Set Γ(X, U)) ↔ hU.fromSpec p ∈ (J.support : Set X)
  have h1 : hU.fromSpec '' PrimeSpectrum.zeroLocus (J.ideal ⟨U, hU⟩ : Set Γ(X, U)) =
      (J.support : Set X) ∩ U := by
    rw [J.coe_support_inter ⟨U, hU⟩]
    exact hU.fromSpec_image_zeroLocus _
  have hp : hU.fromSpec p ∈ (U : Set X) := by
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self p
  constructor
  · intro h
    exact (h1.subset (Set.mem_image_of_mem _ h)).1
  · intro h
    obtain ⟨q, hq, hqp⟩ := h1.superset ⟨h, hp⟩
    exact hU.fromSpec.isOpenEmbedding.injective hqp ▸ hq

/-- The modules `JⁿF` satisfy the conditions of `isZero_colimit_derivedSystem`. -/
theorem isLocallyAdic_idealPowerSystem [IsLocallyNoetherian X] [F.IsFinitePresentation] :
    IsLocallyAdic J.support (idealPowerSystem J F) := by
  intro x
  obtain ⟨U, hU, hxU, -, hfin⟩ :=
    ExposeIII.exists_affine_mem_subset_finiteCoefficients F (V := ⊤) (x := x) (by simp)
  have hR : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hfin' : Module.Finite Γ(X, U) ((moduleSpecΓFunctor (R := Γ(X, U))).obj
      ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F)) := hfin
  refine ⟨Γ(X, U), hR, hU.fromSpec, inferInstance, J.ideal ⟨U, hU⟩, ?_, affineSupportClosed_ideal J U hU,
    fun n => ?_, fun n => ?_, fun n k y => chart_map_mem_smul_top J F U hU n k y⟩
  · rw [hU.range_fromSpec]
    exact hxU
  · have : (idealPowerMultiple J n F).toSheafOfModules.IsQuasicoherent :=
      Stacks.Algebraization.isQuasicoherent_idealPowerMultiple J n F
    exact Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec
      ((idealPowerMultiple J n F).toSheafOfModules)
  · let ι : (idealPowerSystem J F).obj (op n) ⟶ F := (idealPowerSystemι J F).app (op n)
    let g := (moduleSpecΓFunctor (R := Γ(X, U))).map ((Scheme.Modules.restrictFunctor hU.fromSpec).map ι)
    have hm : Mono ι := mono_idealPowerMultiple_ι J F n
    have hg : Mono g := inferInstance
    exact Module.Finite.of_injective g.hom ((ModuleCat.mono_iff_injective g).mp hg)

/-- The module `F/JⁿF` has its support in the closed set of `J`. -/
theorem support_adicQuotientSystem_subset [F.IsQuasicoherent] (n : ℕᵒᵖ) :
    ExposeVII.schemeModuleSupport ((adicQuotientSystem J F).obj n) ⊆ J.support := by
  intro x hx
  by_contra hxJ
  let Q : X.Modules := (adicQuotientSystem J F).obj n
  -- the sections of `F/JⁿF` over affine open sets that do not meet the closed set of `J` are zero
  have hzero : ∀ V : X.affineOpens, Disjoint (V.1 : Set X) (J.support : Set X) →
      ∀ s : Γ(Q, V.1), s = 0 := by
    intro V hV s
    have htop : J.ideal V = ⊤ := Stacks.AlgebraicGeometry.IdealPower.ideal_eq_top_of_disjoint_support J hV
    have h := Stacks.Algebraization.pow_smul_top_idealPowerQuotient_eq_bot J n.unop F V
    rw [htop, Ideal.top_pow, Submodule.top_smul] at h
    exact (Submodule.mem_bot Γ(X, V.1)).mp (h ▸ Submodule.mem_top)
  refine not_nontrivial_iff_subsingleton.mpr ?_ hx
  refine subsingleton_of_forall_eq 0 fun t => ?_
  obtain ⟨W, hxW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Q.presheaf t
  let N : X.Opens := W ⊓ J.support.compl
  obtain ⟨V, hV, hxV, hVN⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := N) ⟨hxW, hxJ⟩
  have hVW : V ≤ W := fun y hy => (hVN hy).1
  rw [← TopCat.Presheaf.germ_res_apply Q.presheaf (homOfLE hVW) x hxV s,
    hzero ⟨V, hV⟩ (Set.disjoint_left.mpr fun y hy => (hVN hy).2) (Q.presheaf.map (homOfLE hVW).op s),
    map_zero]

end SGA.SGA2.ExposeVI
