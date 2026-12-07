/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.ExtTensorPushforward
import SGA.Foundations.QuasiCoherent.StalkModule
import SGA.SGA1.ExposeIII.FlatModuleLifting
import StacksFrontier.AlgebraicGeometry.Bridge.SchemeBridge
import StacksFrontier.AlgebraicGeometry.ClosedImmersionTFAE.Basic
import StacksFrontier.AlgebraicGeometry.Descent.VectorBundleCodimensionOne
import StacksFrontier.AlgebraicGeometry.Divisors.EtaQuasicoherent
import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.QuasicoherentWeakSerre
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.QuasicoherentCriteria
import StacksFrontier.AlgebraicGeometry.Thickenings.FirstOrderConormalInclusion
import StacksFrontier.RingTheory.Module.Projective.NilpotentIdeal

/-!
# SGA 1, III.7.1: lifting locally free sheaves

Let `i : X ⟶ X'` be a closed immersion of schemes whose ideal has square zero, `j : X₀ ⟶ X` a closed
immersion such that the ideal of `X₀` in `X'` kills the ideal of `X`, and `ℰ` a locally free sheaf
of finite type on `X`. Let `ℰ₀` be the restriction of `ℰ` to `X₀`, let `gr` be the ideal of `X` in
`X'`, as a module on `X₀`, and `𝒢 = ℋom(ℰ₀, gr ⊗ ℰ₀)`. In III.7.1, `X = Xₙ`, `X' = Xₙ₊₁` and `gr` is
`gr^{n+1}(𝒪_X)`.

* `flatLift_isFiniteLocallyFree`: a flat extension of `ℰ` to `X'` is locally free of finite type.
* `nonempty_locallyFreeLift_iff`: `ℰ` extends to a locally free sheaf of finite type on `X'` if and
  only if its obstruction `locallyFreeObstruction` in `H²(X₀, 𝒢)` is zero.
* `locallyFreeLift_isPrincipalHomogeneous`: the classes of extensions, up to isomorphism inducing
  the identity on `ℰ`, form a principal homogeneous space under `H¹(X₀, 𝒢)`.

Both come from the case of flat modules (`FlatModuleLifting`), where the groups are
`Ext^n(ℰ, i^* 𝓘 ⊗ ℰ)`; `extLiftingAddEquiv` identifies them with `H^n(X₀, 𝒢)`.

SGA's other form of `𝒢`, when `X` is flat over `S`, is not treated here.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct Opposite
open AlgebraicGeometry.RingedSpaceThickening
open AlgebraicGeometry.RingedSpaceThickening.FlatModuleDeformation
open RingedSpaceModuleAdjunction

/-- Let `A' → A` be a surjective ring map with nilpotent kernel, and `M` a flat `A'`-module. If
`A ⊗ M` is a finite projective `A`-module, then `M` is a finite projective `A'`-module. -/
theorem Module.Flat.finite_and_projective_of_isNilpotent_ker {A' A M : Type*} [CommRing A']
    [CommRing A] [Algebra A' A] [AddCommGroup M] [Module A' M] [Module.Flat A' M]
    (hs : Function.Surjective (algebraMap A' A))
    (hn : IsNilpotent (RingHom.ker (algebraMap A' A)))
    [Module.Finite A (A ⊗[A'] M)] [Module.Projective A (A ⊗[A'] M)] :
    Module.Finite A' M ∧ Module.Projective A' M := by
  let I := RingHom.ker (algebraMap A' A)
  let e : (A' ⧸ I) ≃+* A := RingHom.quotientKerEquivOfSurjective hs
  let _ : Algebra A (A' ⧸ I) := (e.symm : A →+* A' ⧸ I).toAlgebra
  have : IsScalarTower A' A (A' ⧸ I) := .of_algebraMap_eq fun a ↦ by
    change Ideal.Quotient.mk I a = e.symm (algebraMap A' A a)
    rw [RingEquiv.eq_symm_apply]
    rfl
  let E : (A' ⧸ I) ⊗[A] (A ⊗[A'] M) ≃ₗ[A' ⧸ I] M ⧸ I • (⊤ : Submodule A' M) :=
    AlgebraTensorModule.cancelBaseChange A' A (A' ⧸ I) (A' ⧸ I) M ≪≫ₗ
      (TensorProduct.quotTensorEquivQuotSMul M I).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective
  have hfin : Module.Finite (A' ⧸ I) (M ⧸ I • (⊤ : Submodule A' M)) := .equiv E
  have hproj : Module.Projective (A' ⧸ I) (M ⧸ I • (⊤ : Submodule A' M)) := .of_equiv E
  refine ⟨?_, Module.Flat.projective_of_isNilpotent_of_projective_quotient_smul_top hn hproj⟩
  have hfin' : Module.Finite A' (M ⧸ I • (⊤ : Submodule A' M)) := .trans (A' ⧸ I) _
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' A' (M ⧸ I • (⊤ : Submodule A' M))
  obtain ⟨f, hf⟩ := Module.projective_lifting_property (I • (⊤ : Submodule A' M)).mkQ g
    (Submodule.mkQ_surjective _)
  exact Module.Finite.of_surjective f
    (LinearMap.surjective_of_surjective_comp_mkQ_of_isNilpotent I f hn (hf ▸ hg))

namespace SGA.SGA1.ExposeIII

open Lean Elab Tactic Meta in
/-- Close the goal with a term whose type is the goal only up to unfolding; the check is left to the
kernel. (The elaborator needs minutes to compare the zeros of the `Ext` groups over
`(idThickening i hi).X` and over `X`.) -/
local elab "kernel_exact " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let e ← Tactic.elabTermEnsuringType t none
  g.assign (← instantiateMVars e)

private lemma flat_of_smul_eq {R M : Type*} [CommRing R] [AddCommGroup M] (m₁ m₂ : Module R M)
    (h : ∀ (r : R) (x : M), m₁.smul r x = m₂.smul r x) (hf : @Module.Flat R M _ _ m₁) :
    @Module.Flat R M _ _ m₂ := by
  have : m₁ = m₂ := Module.ext (by funext r x; exact h r x)
  exact this ▸ hf

variable {X X' : Scheme.{u}} (i : X ⟶ X') [IsClosedImmersion i] (hi : i.ker ^ 2 = ⊥)

/-- A first-order thickening of schemes, as a first-order thickening of ringed spaces. -/
lemma isFirstOrderThickening_toShHom (hi : i.ker ^ 2 = ⊥) :
    IsFirstOrderThickening i.toLRSHom.toShHom :=
  Stacks.Thickenings.isFirstOrderThickening_toShHom i hi

/-- A flat extension of a quasi-coherent module is quasi-coherent. -/
theorem flatLift_isQuasicoherent (E : X.Modules) [hqc : E.IsQuasicoherent]
    (A : FlatLift (idThickening i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi).1) E) :
    (show X'.Modules from A.module').IsQuasicoherent := by
  let D := idThickening i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi).1
  have hep : Epi ((modulePullbackPushforwardAdjunction D.i).unit.app A.module') :=
    epi_unit_app_of_isThickening D.i D.i_isThickening A.module'
  let S := ShortComplex.mk
    (kernel.ι ((modulePullbackPushforwardAdjunction D.i).unit.app A.module'))
    ((modulePullbackPushforwardAdjunction D.i).unit.app A.module') (kernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel _ }
  have hE : ∀ F : X.Modules, F.IsQuasicoherent →
      (show X'.Modules from (modulePushforward i.toLRSHom.toShHom).obj F).IsQuasicoherent :=
    fun F _ ↦ inferInstanceAs ((Scheme.Modules.pushforward i).obj F).IsQuasicoherent
  refine Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_X₂_of_shortExact
    (X := X') (S := S) hS ?_ ?_
  · have e := A.infinitesimalIso (isFirstOrderThickening_toShHom i hi)
      (isStrict_idThickening _ (isFirstOrderThickening_toShHom i hi).1)
    refine (SheafOfModules.isQuasicoherent X'.ringCatSheaf).prop_of_iso e (hE _ ?_)
    have h₁ : (AlgebraicGeometry.SheafOfModules.idealSheaf i.toLRSHom.toShHom).IsQuasicoherent :=
      Stacks.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf i
    have h₂ := AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent i.toLRSHom.toShHom
      (AlgebraicGeometry.SheafOfModules.idealSheaf i.toLRSHom.toShHom)
    exact @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace _ E h₂ hqc
  · refine (SheafOfModules.isQuasicoherent X'.ringCatSheaf).prop_of_iso
      ((modulePushforward i.toLRSHom.toShHom).mapIso A.identification.symm) (hE E inferInstance)


/-- III.7.1: a flat extension of a locally free sheaf of finite type is locally free of finite
type. -/
theorem flatLift_isFiniteLocallyFree (E : X.Modules)
    [hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    (A : FlatLift (idThickening i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi).1) E) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (show X'.Modules from A.module') := by
  have hqcE : E.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree E
  have hqc := flatLift_isQuasicoherent i hi E A
  let E' : X'.Modules := A.module'
  have hqc' : E'.IsQuasicoherent := hqc
  have hflat := ((isFlatOver_tfae (𝟙 X') E').out 1 2).mp A.flat
  have hE' := ((Stacks.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae E).out 4 3).mp hE
  refine ((Stacks.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae E').out 3 4).mp ?_
  have key (V : X'.affineOpens) :
      SheafOfModules.IsLocallyFree.{u, u, u} ((Scheme.Modules.pullback V.2.fromSpec).obj E') ∧
        SheafOfModules.IsFiniteType.{u, u, u}
          ((Scheme.Modules.pullback V.2.fromSpec).obj E') := by
    have hW : IsAffineOpen (i ⁻¹ᵁ V.1) := V.2.preimage i
    have hVopen : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
    let φ := i.app V.1
    have hφ : Spec.map φ ≫ V.2.fromSpec = hW.fromSpec ≫ i := by
      have := V.2.SpecMap_appLE_fromSpec i hW le_rfl
      rwa [Scheme.Hom.appLE_eq_app] at this
    -- the module on `Spec Γ(X', V)`
    let F := E'.restrict V.2.fromSpec
    have hF : F.IsQuasicoherent := inferInstance
    let eF : F ≅ (Scheme.Modules.pullback V.2.fromSpec).obj E' :=
      (Scheme.Modules.restrictFunctorIsoPullback V.2.fromSpec).app E'
    let M := F.ΓSpec
    let eM : tilde M ≅ F := F.tildeΓIso
    -- its restriction to `Spec Γ(X, i⁻¹ V)` is locally free
    have e : (Scheme.Modules.pullback (Spec.map φ)).obj (tilde M) ≅
        (Scheme.Modules.pullback hW.fromSpec).obj E :=
      (Scheme.Modules.pullback (Spec.map φ)).mapIso (eM ≪≫ eF) ≪≫
        (Scheme.Modules.pullbackComp _ _).app E' ≪≫
        (Scheme.Modules.pullbackCongr hφ).app E' ≪≫
        ((Scheme.Modules.pullbackComp _ _).app E').symm ≪≫
        (Scheme.Modules.pullback hW.fromSpec).mapIso A.identification
    let e' := (pullbackSpecMapTildeIso φ M).symm ≪≫ e
    have hX := (isLocallyFree_and_isFiniteType_tilde_iff _).1
      ⟨@Scheme.Modules.isLocallyFree_of_iso _ _ _ e'.symm
          (@Scheme.Modules.isLocallyFree_pullback _ _ _ _ hE'.1),
        @Scheme.Modules.isFiniteType_of_iso _ _ _ e'.symm
          (@Scheme.Modules.isFiniteType_pullback _ _ _ _ hE'.2)⟩
    -- `M` is flat over `Γ(X', V)`
    have hMflat : Module.Flat Γ(X', V.1) M := by
      have h := hflat V.1 V.2 V.1 V.2 le_rfl
      have h' : Module.Flat Γ(X', V.1) Γ(E', V.1) := by
        refine flat_of_smul_eq _ _ (fun r x ↦ ?_) h
        change (((𝟙 X' : X' ⟶ X').appLE V.1 V.1 (le_refl V.1)).hom r) • x = r • x
        have h1 : (𝟙 X' : X' ⟶ X').appLE V.1 V.1 (le_refl V.1) = 𝟙 _ := by
          change (𝟙 X' : X' ⟶ X').app V.1 ≫ X'.presheaf.map (homOfLE (le_refl V.1)).op = 𝟙 _
          have h2 : (𝟙 X' : X' ⟶ X').app V.1 = 𝟙 _ := Scheme.Hom.id_app V.1
          rw [h2]
          exact (Category.id_comp _).trans (X'.presheaf.map_id _)
        rw [h1]
        rfl
      exact Module.Flat.of_linearEquiv (E'.restrictFromSpecTopLinearEquiv V.2)
    let _ := φ.hom.toAlgebra
    have hp : Module.Projective Γ(X, i ⁻¹ᵁ V.1) (Γ(X, i ⁻¹ᵁ V.1) ⊗[Γ(X', V.1)] M) := hX.1
    have hf : Module.Finite Γ(X, i ⁻¹ᵁ V.1) (Γ(X, i ⁻¹ᵁ V.1) ⊗[Γ(X', V.1)] M) := hX.2
    have hM := Module.Flat.finite_and_projective_of_isNilpotent_ker (A' := Γ(X', V.1))
      (A := Γ(X, i ⁻¹ᵁ V.1)) (M := M) (i.app_surjective V.1 V.2)
      ⟨2, Stacks.Thickenings.ker_app_sq_eq_bot i hi V.1⟩
    have hM' := (isLocallyFree_and_isFiniteType_tilde_iff M).2 ⟨hM.2, hM.1⟩
    exact ⟨@Scheme.Modules.isLocallyFree_of_iso _ _ _ (eM ≪≫ eF) hM'.1,
      @Scheme.Modules.isFiniteType_of_iso _ _ _ (eM ≪≫ eF) hM'.2⟩
  have hcov : ∀ x : X', ∃ V : X'.affineOpens, x ∈ Set.range V.2.fromSpec := fun x ↦ by
    obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_affineOpens_eq_top X').ge (Set.mem_univ x))
    exact ⟨V, by rwa [V.2.range_fromSpec]⟩
  have (V : X'.affineOpens) : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  exact ⟨Scheme.Modules.isLocallyFree_of_forall_pullback (M := E')
    (fun V : X'.affineOpens ↦ V.2.fromSpec) hcov fun V ↦ (key V).1,
    Scheme.Modules.isFiniteType_of_forall_pullback (M := E')
    (fun V : X'.affineOpens ↦ V.2.fromSpec) hcov fun V ↦ (key V).2⟩

section Ideal

variable {X₀ : Scheme.{u}} (j : X₀ ⟶ X) [IsClosedImmersion j]

/-- If the product of the ideals of two closed subschemes is zero, so is the product of two sections
of these ideals. -/
lemma mul_eq_zero_of_ker_mul_ker_eq_bot {Z Z' Y : Scheme.{u}} (f : Z ⟶ Y) (g : Z' ⟶ Y)
    [IsClosedImmersion f] [IsClosedImmersion g] (h : f.ker * g.ker = ⊥) (U : Y.Opens)
    (a b : Γ(Y, U)) (ha : f.app U a = 0) (hb : g.app U b = 0) : a * b = 0 := by
  have hres {Z : Scheme.{u}} (f : Z ⟶ Y) (c : Γ(Y, U)) (hc : f.app U c = 0) (V : Y.affineOpens)
      (hVU : V.1 ≤ U) [QuasiCompact f] :
      Y.presheaf.map (homOfLE hVU).op c ∈ f.ker.ideal V := by
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    have hnat := Scheme.Hom.naturality f (U := V) (U' := U) (homOfLE hVU).op
    have h2 := congrArg (fun k : Γ(Y, U) ⟶ Γ(Z, f ⁻¹ᵁ V) ↦ k.hom c) hnat
    simp only [CommRingCat.comp_apply] at h2
    refine h2.trans ?_
    rw [show (f.app U).hom c = 0 from hc, map_zero]
  refine TopCat.Presheaf.IsSheaf.section_ext (F := Y.presheaf) Y.sheaf.property
    (U := op U) (s := a * b) (t := 0) fun x hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  refine ⟨V, hVU, hxV, ?_⟩
  have hm := Ideal.mul_mem_mul (hres f a ha ⟨V, hV⟩ hVU) (hres g b hb ⟨V, hV⟩ hVU)
  have hbot : f.ker.ideal ⟨V, hV⟩ * g.ker.ideal ⟨V, hV⟩ = ⊥ :=
    congrArg (fun K : Scheme.IdealSheafData Y ↦ K.ideal ⟨V, hV⟩) h
  rw [hbot, Ideal.mem_bot] at hm
  rw [map_mul, map_zero]
  exact hm

/-- If the ideal of `X₀` in `X'` kills the ideal of `X` in `X'`, the latter is a module on `X₀`. -/
lemma isIso_unit_ideal_of_mul_eq_bot (h : (j ≫ i).ker * i.ker = ⊥) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (j ≫ i)).unit.app
      (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)) := by
  refine (Stacks.Tag08KS.isIso_unit_app_iff_of_isClosedImmersion (j ≫ i) _).2 fun U a ha m ↦ ?_
  let ι := kernel.ι (SheafOfModules.unitToPushforwardObjUnit
    (structureSheafHom i.toLRSHom.toShHom))
  have hmono :
      Mono ((SheafOfModules.evaluation (structureSheafRing X'.toRingedSpace) (op U)).map ι) :=
    inferInstance
  have hinj : Function.Injective (ι.val.app (op U)).hom := (ModuleCat.mono_iff_injective _).1 hmono
  apply hinj
  rw [map_zero]
  refine ((ι.val.app (op U)).hom.map_smul a m).trans ?_
  have hm : i.app U ((ι.val.app (op U)).hom m) = 0 :=
    congrArg (fun k : Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom ⟶
        (modulePushforward i.toLRSHom.toShHom).obj
          (SheafOfModules.unit (structureSheafRing X.toRingedSpace)) ↦
        (k.val.app (op U)).hom m) (kernel.condition (SheafOfModules.unitToPushforwardObjUnit
      (structureSheafHom i.toLRSHom.toShHom)))
  exact mul_eq_zero_of_ker_mul_ker_eq_bot (j ≫ i) i h U a _ ha hm


/-- The ideal of `X` in `X'`, as a module on `X₀` (SGA's `gr^{n+1}`, for `X = Xₙ`, `X' = Xₙ₊₁`). -/
noncomputable def idealOnSub : X₀.Modules :=
  (Scheme.Modules.pullback (j ≫ i)).obj (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)

omit [IsClosedImmersion j] in
lemma isQuasicoherent_idealOnSub : (idealOnSub i j).IsQuasicoherent := by
  exact @AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent _ _
    (j ≫ i).toLRSHom.toShHom (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)
    (Stacks.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf i)

/-- The ideal of `X` in `X'`, as a module on `X`, is the direct image of `idealOnSub`. -/
noncomputable def idealPullbackIso (h : (j ≫ i).ker * i.ker = ⊥) :
    (Scheme.Modules.pullback i).obj (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom) ≅
      (Scheme.Modules.pushforward j).obj (idealOnSub i j) :=
  haveI := isIso_unit_ideal_of_mul_eq_bot i j h
  (Scheme.Modules.pullback i).mapIso (asIso
      ((Scheme.Modules.pullbackPushforwardAdjunction (j ≫ i)).unit.app
        (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom))) ≪≫
    (Scheme.Modules.pullback i).mapIso
      ((Scheme.Modules.pushforwardComp j i).symm.app (idealOnSub i j)) ≪≫
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app
      ((Scheme.Modules.pushforward j).obj (idealOnSub i j)))

/-- The coefficients `i^* 𝓘 ⊗ ℰ` of the obstruction to lifting `ℰ`. -/
noncomputable def liftingCoefficients (hi : i.ker ^ 2 = ⊥)
    (E : Stacks.Duality.LocallyFreeTwist.Mod X) : Stacks.Duality.LocallyFreeTwist.Mod X :=
  baseIdealTensor (idThickening i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi).1) E

/-- The coefficients `i^* 𝓘 ⊗ ℰ` of the obstruction, as a module on `X₀` tensored with `ℰ`. -/
noncomputable def liftingCoefficientsIso (hi : i.ker ^ 2 = ⊥) (h : (j ≫ i).ker * i.ker = ⊥)
    (E : Stacks.Duality.LocallyFreeTwist.Mod X) :
    liftingCoefficients i hi E ≅
      (Scheme.tensorRightFunctor (X := X) E).obj
        ((Scheme.Modules.pushforward j).obj (idealOnSub i j)) :=
  (Scheme.tensorRightFunctor (X := X) E).mapIso
    ((Scheme.Modules.pullbackId X).app ((Scheme.Modules.pullback i).obj
      (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)) ≪≫ idealPullbackIso i j h)

/-- III.7.1: the sheaf `𝒢 = ℋom(ℰ₀, gr ⊗ ℰ₀)` on `X₀`, where `ℰ₀` is the restriction of `ℰ` to `X₀`
and `gr` is the ideal of `X` in `X'`. -/
noncomputable def locallyFreeLiftingSheaf (E : X.Modules) : X₀.Modules :=
  (Scheme.sheafHomFunctor (X := X₀) ((Scheme.Modules.pullback j).obj E)).obj
    ((Scheme.tensorRightFunctor (X := X₀) ((Scheme.Modules.pullback j).obj E)).obj (idealOnSub i j))

/-- The cohomology group `H^n(X₀, 𝒢)` of III.7.1. -/
noncomputable abbrev LocallyFreeLiftingCohomology (E : X.Modules) (n : ℕ) : Type u :=
  _root_.Hgroup (structureSheafRing X₀.toRingedSpace) ⊤ n (locallyFreeLiftingSheaf i j E)

attribute [local instance] HasExt.standard

variable (hi : i.ker ^ 2 = ⊥) (h : (j ≫ i).ker * i.ker = ⊥)
  (E : Stacks.Duality.LocallyFreeTwist.Mod X)
  [hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]

/-- `Ext^n(ℰ, i^* 𝓘 ⊗ ℰ) ≅ H^n(X₀, 𝒢)`. -/
noncomputable def extLiftingAddEquiv (n : ℕ) :
    Abelian.Ext.{u + 1} E (liftingCoefficients i hi E) n ≃+
      LocallyFreeLiftingCohomology i j E n :=
  (Abelian.extCongrRightAddEquiv E
    (liftingCoefficientsIso i j hi h E) n).trans
    (Scheme.extTensorPushforwardAddEquiv E j (idealOnSub i j) (isQuasicoherent_idealOnSub i j) n)

section

attribute [local instance] HasDerivedCategory.standard

/-- The obstruction to extending `ℰ`, in `Ext²(ℰ, i^* 𝓘 ⊗ ℰ)`. -/
noncomputable def liftingExtClass : Abelian.Ext.{u + 1} E (liftingCoefficients i hi E) 2 :=
  flatModuleObstruction.{u, u + 1, u + 1} i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi) E

omit hE in
private lemma nonempty_flatLift_iff_liftingExtClass_eq_zero
    (hfl : AlgebraicGeometry.IsFlatOver (idThickening i.toLRSHom.toShHom
      (isFirstOrderThickening_toShHom i hi).1).f E) :
    Nonempty (FlatLift
      (idThickening i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi).1) E) ↔
      liftingExtClass i hi E = 0 := by
  kernel_exact nonempty_flatLift_iff_flatModuleObstruction_eq_zero.{u, u + 1, u + 1}
    i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi) E hfl

end

/-- III.7.1: the obstruction, in `H²(X₀, 𝒢)`, to extending the locally free sheaf `ℰ` to a locally
free sheaf on `X'`. -/
noncomputable def locallyFreeObstruction : LocallyFreeLiftingCohomology i j E 2 :=
  extLiftingAddEquiv i j hi h E 2 (liftingExtClass i hi E)

/-- A locally free sheaf of finite type `ℰ'` on `X'`, with an isomorphism `i^* ℰ' ≅ ℰ`. -/
structure LocallyFreeLift (E : X.Modules) where
  /-- The sheaf `ℰ'` on `X'`. -/
  module' : X'.Modules
  /-- `ℰ'` is locally free of finite type. -/
  isFiniteLocallyFree : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} module'
  /-- The isomorphism `i^* ℰ' ≅ ℰ`. -/
  identification : (Scheme.Modules.pullback i).obj module' ≅ E

/-- Two extensions of `ℰ` are isomorphic if there is an isomorphism which induces the identity on
`ℰ`. -/
def LocallyFreeLift.IsIsomorphic {i : X ⟶ X'} {E : X.Modules} (A B : LocallyFreeLift i E) : Prop :=
  ∃ e : A.module' ≅ B.module',
    (Scheme.Modules.pullback i).mapIso e ≪≫ B.identification = A.identification

/-- The extensions of `ℰ`, up to isomorphism. -/
def locallyFreeLiftSetoid (i : X ⟶ X') (E : X.Modules) : Setoid (LocallyFreeLift i E) where
  r := LocallyFreeLift.IsIsomorphic
  iseqv := by
    refine ⟨fun A ↦ ⟨Iso.refl _, by simp⟩, ?_, ?_⟩
    · rintro A B ⟨e, he⟩
      refine ⟨e.symm, ?_⟩
      rw [← he]
      simp
    · rintro A B C ⟨e, he⟩ ⟨f, hf⟩
      refine ⟨e ≪≫ f, ?_⟩
      rw [← he, ← hf]
      simp

/-- The set of classes of extensions of `ℰ`, up to isomorphism inducing the identity on `ℰ`. -/
abbrev LocallyFreeLiftClass (i : X ⟶ X') (E : X.Modules) : Type _ :=
  Quotient (locallyFreeLiftSetoid i E)

omit [IsClosedImmersion i] in
/-- A locally free sheaf of finite type is flat. -/
lemma isFlatOver_of_locallyFree (F : X'.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F) :
    AlgebraicGeometry.IsFlatOver (𝟙 X'.toRingedSpace) F := by
  have hqc : F.IsQuasicoherent := Scheme.isQuasicoherent_of_locallyFree (X := X') (hfree := hF) F
  exact AlgebraicGeometry.VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree (𝟙 X') F

/-- A locally free extension of `ℰ` is a flat extension. -/
noncomputable def LocallyFreeLift.toFlatLift {i : X ⟶ X'} [IsClosedImmersion i]
    (hi : i.ker ^ 2 = ⊥) {E : X.Modules} (A : LocallyFreeLift i E) :
    FlatLift (idThickening i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi).1) E where
  module' := A.module'
  flat := isFlatOver_of_locallyFree A.module' A.isFiniteLocallyFree
  identification := A.identification

/-- III.7.1: a flat extension of a locally free sheaf `ℰ` is a locally free extension. -/
noncomputable def LocallyFreeLift.ofFlatLift
    {i : X ⟶ X'} [IsClosedImmersion i] (hi : i.ker ^ 2 = ⊥) {E : X.Modules}
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
    (A : FlatLift (idThickening i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi).1) E) :
    LocallyFreeLift i E where
  module' := A.module'
  isFiniteLocallyFree := flatLift_isFiniteLocallyFree i hi E A
  identification := A.identification

/-- III.7.1: the classes of locally free extensions of a locally free sheaf are the classes of flat
extensions. -/
noncomputable def locallyFreeLiftClassEquiv (hi : i.ker ^ 2 = ⊥) {E : X.Modules}
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E) :
    LocallyFreeLiftClass i E ≃
      FlatLiftClass
        (idThickening i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi).1) E where
  toFun := Quotient.map (fun A ↦ A.toFlatLift hi) fun _ _ h ↦ h
  invFun := Quotient.map (fun A ↦ LocallyFreeLift.ofFlatLift hi hE A) fun _ _ h ↦ h
  left_inv := by rintro ⟨A⟩; rfl
  right_inv := by rintro ⟨A⟩; rfl

/-- III.7.1, existence. Let `i : X ⟶ X'` be a closed immersion whose ideal has square zero, and let
`X₀` be a closed subscheme of `X` whose ideal in `X'` kills the ideal of `X`. A locally free sheaf
of finite type `ℰ` on `X` extends to a locally free sheaf of finite type on `X'` if and only if its
obstruction in `H²(X₀, 𝒢)` is zero, where `𝒢 = ℋom(ℰ₀, gr ⊗ ℰ₀)`.

SGA: `X = Xₙ`, `X' = Xₙ₊₁` and `X₀` are the reductions of an `S`-prescheme modulo powers of an ideal
`𝓘`. Then the ideal of `X` is `𝓘ⁿ⁺¹` and the ideal of `X₀` in `Xₙ₊₁` is `𝓘`. -/
theorem nonempty_locallyFreeLift_iff :
    Nonempty (LocallyFreeLift i E) ↔ locallyFreeObstruction i j hi h E = 0 := by
  have h₂ : Nonempty (LocallyFreeLift i E) ↔ Nonempty (FlatLift
      (idThickening i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi).1) E) :=
    ⟨fun ⟨A⟩ ↦ ⟨A.toFlatLift hi⟩, fun ⟨A⟩ ↦ ⟨LocallyFreeLift.ofFlatLift hi hE A⟩⟩
  rw [h₂, nonempty_flatLift_iff_liftingExtClass_eq_zero i hi E
    (isFlatOver_of_locallyFree (X' := X) E hE)]
  exact (map_eq_zero_iff _ (extLiftingAddEquiv i j hi h E 2).injective).symm

include j hi h hE in
/-- III.7.1: if `H²(X₀, 𝒢) = 0`, every locally free sheaf of finite type on `X` extends to `X'`. -/
theorem nonempty_locallyFreeLift_of_subsingleton
    [Subsingleton (LocallyFreeLiftingCohomology i j E 2)] : Nonempty (LocallyFreeLift i E) :=
  (nonempty_locallyFreeLift_iff i j hi h E).2 (Subsingleton.elim _ _)

/-- The difference of two classes of extensions of `ℰ`, in `Ext¹(ℰ, i^* 𝓘 ⊗ ℰ)`. -/
noncomputable def liftingExtDifference (a b : FlatLiftClass
      (idThickening i.toLRSHom.toShHom (isFirstOrderThickening_toShHom i hi).1) E) :
    Abelian.Ext.{u + 1} E (liftingCoefficients i hi E) 1 :=
  flatLiftClassDifferenceBase.{u, u + 1} (idThickening i.toLRSHom.toShHom
      (isFirstOrderThickening_toShHom i hi).1) (isFirstOrderThickening_toShHom i hi)
    (isStrict_idThickening _ (isFirstOrderThickening_toShHom i hi).1)
    (isIso_baseToSourceIdeal_of_isFlat _
      (isStrict_idThickening _ (isFirstOrderThickening_toShHom i hi).1)
      (isFlat_id X'.toRingedSpace)) E a b

omit hE in
private lemma liftingExtDifference_isPrincipalHomogeneous
    (hfl : AlgebraicGeometry.IsFlatOver (idThickening i.toLRSHom.toShHom
      (isFirstOrderThickening_toShHom i hi).1).f E) :
    (∀ a b c, liftingExtDifference i hi E a b + liftingExtDifference i hi E b c =
        liftingExtDifference i hi E a c) ∧
      ∀ b, Function.Bijective fun a ↦ liftingExtDifference i hi E a b := by
  kernel_exact flatLift_isPrincipalHomogeneous.{u, u + 1} i.toLRSHom.toShHom
    (isFirstOrderThickening_toShHom i hi) hfl

/-- III.7.1, uniqueness: the difference, in `H¹(X₀, 𝒢)`, of two classes of extensions of `ℰ`. -/
noncomputable def locallyFreeLiftDifference (a b : LocallyFreeLiftClass i E) :
    LocallyFreeLiftingCohomology i j E 1 :=
  extLiftingAddEquiv i j hi h E 1 (liftingExtDifference i hi E
    (locallyFreeLiftClassEquiv i hi hE a) (locallyFreeLiftClassEquiv i hi hE b))

/-- III.7.1, uniqueness: the classes of extensions of `ℰ`, up to isomorphism inducing the identity
on `ℰ`, form a principal homogeneous space under `H¹(X₀, 𝒢)`: the difference of two classes is
additive, and for every class `b` the map `a ↦ a - b` is a bijection onto `H¹(X₀, 𝒢)`. -/
theorem locallyFreeLift_isPrincipalHomogeneous :
    (∀ a b c : LocallyFreeLiftClass i E,
      locallyFreeLiftDifference i j hi h E a b + locallyFreeLiftDifference i j hi h E b c =
        locallyFreeLiftDifference i j hi h E a c) ∧
      ∀ b : LocallyFreeLiftClass i E,
        Function.Bijective fun a ↦ locallyFreeLiftDifference i j hi h E a b := by
  obtain ⟨hadd, hbij⟩ := liftingExtDifference_isPrincipalHomogeneous i hi E
    (isFlatOver_of_locallyFree (X' := X) E hE)
  refine ⟨fun a b c ↦ ?_, fun b ↦ ?_⟩
  · rw [locallyFreeLiftDifference, locallyFreeLiftDifference, locallyFreeLiftDifference, ← map_add,
      hadd]
  · have h₁ := (hbij (locallyFreeLiftClassEquiv i hi hE b)).comp
      (locallyFreeLiftClassEquiv i hi hE).bijective
    have h₂ : Function.Bijective (extLiftingAddEquiv i j hi h E 1) :=
      (extLiftingAddEquiv i j hi h E 1).bijective
    kernel_exact (Function.Bijective.comp h₂ h₁)

end Ideal

end SGA.SGA1.ExposeIII
