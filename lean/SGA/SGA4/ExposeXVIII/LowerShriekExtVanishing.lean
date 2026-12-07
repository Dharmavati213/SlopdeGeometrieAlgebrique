/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.PoincareDualitySepClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CoefficientChange.DerivedConstantSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CoefficientChange.ExtensionByZeroExtendScalars

/-!
# `Ext^1(Rf_! v_! ℤ/N, M) = 0` over a separably closed field

Let `k` be separably closed, `f : W → Spec k` with a compactification, `v : V → W` étale, and
`P = Rf_!(v_! ℤ/N)` in the derived category of `Spec k`. Then every map `P → M[1]` is zero, for every sheaf
of `ℤ/N`-modules `M` on `Spec k` (`lowerShriek_hom_eq_zero`). This is the main step in the proof that `P` is a
perfect complex.

The proof: if a prime `ℓ` kills `M`, then maps `P → M[1]` are maps `P ⊗ ℤ/ℓ → M[1]` of complexes of
`ℤ/ℓ`-vector spaces. The complex `P ⊗ ℤ/ℓ = Rf_!(v_! ℤ/ℓ)` lives in degrees `≥ 0`, and `M` is an injective
sheaf of `ℤ/ℓ`-modules. The general case follows by induction on the number of primes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

section General

/-- There are no maps from a complex in degrees `≥ 0` to `E[1]`, if `E` is injective. -/
theorem hom_shift_one_eq_zero_of_injective {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {E : C} [Injective E] (X : DerivedCategory C) [X.IsGE 0] (g : X ⟶ (singleShift C 1).obj E) :
    g = 0 := by
  obtain ⟨L, _, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isGE 0
  let he := ((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).app E ≪≫
    (DerivedCategory.singleFunctorIsoCompQ C (-1)).app E
  rw [← cancel_epi e.inv, ← cancel_mono he.hom, comp_zero, zero_comp, Category.assoc]
  exact DerivedCategory.to_singleFunctor_obj_eq_zero_of_injective (e.inv ≫ g ≫ he.hom) 0 (by omega)

/-- If `A → M → C` is exact and the maps from `P` to `A[1]` and to `C[1]` are zero, so are the maps from
`P` to `M[1]`. -/
theorem hom_shift_one_eq_zero_of_shortExact {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {S : ShortComplex C} (hS : S.ShortExact) (P : DerivedCategory C)
    (h₁ : ∀ g : P ⟶ (singleShift C 1).obj S.X₁, g = 0)
    (h₃ : ∀ g : P ⟶ (singleShift C 1).obj S.X₃, g = 0)
    (g : P ⟶ (singleShift C 1).obj S.X₂) : g = 0 := by
  have hT := Triangle.shift_distinguished _ hS.singleTriangle_distinguished 1
  obtain ⟨g', hg'⟩ := Triangle.coyoneda_exact₂ _ hT g (h₃ _)
  have h : g' = 0 := h₁ g'
  rw [hg', h]
  exact zero_comp

end General

section ChangeOfRings

variable {Λ₁ Λ₂ : Type} [CommRing Λ₁] [CommRing Λ₂] (φ : Λ₁ →+* Λ₂) (X : Scheme.{u})

/-- The derived extension of scalars of the constant sheaf `Λ₁` lives in degrees `≥ 0`. -/
theorem isGE_derivedExtendScalars_unit :
    ((etaleModuleDerivedExtendScalars.{u, 0} φ X).obj ((DerivedCategory.singleFunctor _ 0).obj
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} Λ₁ X.smallEtaleTopology))).IsGE 0 := by
  let M : ModuleCat.{u + 1} Λ₁ := ModuleCat.of Λ₁ (ULift.{u + 1} Λ₁)
  let F : EtaleModules.{u, 0} Λ₁ X := (etaleModuleConstantSheafFunctor.{u, 0} Λ₁ X).obj M
  -- the complex `Λ₁[0]` is `K`-flat
  let N : CochainComplex (ModuleCat.{u + 1} Λ₁) ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M
  let S : CochainComplex (EtaleModules.{u, 0} Λ₁ X) ℤ :=
    ((etaleModuleConstantSheafFunctor.{u, 0} Λ₁ X).mapHomologicalComplex (ComplexShape.up ℤ)).obj N
  let e : S ≅ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F :=
    (HomologicalComplex.singleMapHomologicalComplex (etaleModuleConstantSheafFunctor.{u, 0} Λ₁ X)
      (ComplexShape.up ℤ) 0).app M
  have hN : ∀ i, Module.Flat Λ₁ (N.X i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have hM : Module.Flat Λ₁ M := inferInstanceAs (Module.Flat Λ₁ (ULift.{u + 1} Λ₁))
      exact Module.Flat.of_linearEquiv
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).toLinearEquiv
    · have h0 : IsZero (N.X i) := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi
      have := ModuleCat.subsingleton_of_isZero h0
      infer_instance
  have hflat := kFlatLeft_etaleModuleConstantSheaf_of_isStrictlyLE.{u, 0} Λ₁ X N 0 hN
  let K := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj S
  have hiso := isIso_etaleModuleDerivedExtendScalarsCounit_app.{u, 0} φ X K hflat
  let T : CochainComplex (EtaleModules.{u, 0} Λ₂ X) ℤ :=
    ((etaleModuleExtendScalarsUniv.{u, 0} φ X).mapHomologicalComplex (ComplexShape.up ℤ)).obj S
  have hT : T.IsStrictlyGE 0 := inferInstance
  let i : (etaleModuleDerivedExtendScalars.{u, 0} φ X).obj ((DerivedCategory.singleFunctor _ 0).obj F) ≅
      DerivedCategory.Q.obj T :=
    (etaleModuleDerivedExtendScalars.{u, 0} φ X).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app F ≪≫ DerivedCategory.Q.mapIso e.symm ≪≫
          ((DerivedCategory.quotientCompQhIso _).app S).symm) ≪≫
      asIso ((etaleModuleDerivedExtendScalarsCounit.{u, 0} φ X).app K) ≪≫
      (DerivedCategory.quotientCompQhIso _).app T
  have h1 : (DerivedCategory.Q.obj T).IsGE 0 := inferInstance
  exact DerivedCategory.TStructure.t.isGE_of_iso i.symm 0

/-- `Rf_!(v_! Λ₂)`, with `Λ₂` replaced by the extension of scalars of `Λ₁`, lives in degrees `≥ 0`. So does
the extension of scalars of `Rf_!(v_! Λ₁)`. -/
theorem isGE_derivedExtendScalars_lowerShriek (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ₁) = 0) {X} {V S : Scheme.{u}}
    [CompactSpace S] {f : X ⟶ S} (j : CompactificationOf (Over.mk f)) (v : V ⟶ X) [Etale v] :
    ((etaleModuleDerivedExtendScalars.{u, 0} φ S).obj ((derivedLowerShriekUnbounded.{u, 0} f j Λ₁).obj
      ((etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ₁ v).obj ((DerivedCategory.singleFunctor _ 0).obj
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} Λ₁ V.smallEtaleTopology))))).IsGE 0 := by
  let U := (DerivedCategory.singleFunctor _ 0).obj
    (Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} Λ₁ V.smallEtaleTopology)
  have h1 := isIso_derivedLowerShriekUnboundedExtendScalarsMap_of_torsion.{u, 0} φ
    (fun x => hΛ.imp fun m hm => ⟨hm.1, by rw [hm.2, zero_mul]⟩) f j
  have h2 := isIso_derivedExtensionByZeroUnboundedExtendScalarsMap.{u, 0} φ v
  have h3 : ((etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ₂ v).obj
      ((etaleModuleDerivedExtendScalars.{u, 0} φ V).obj U)).IsGE 0 := by
    have := isGE_derivedExtendScalars_unit φ V
    have h4 : ((etaleModuleExtensionByZero.{u, 0} Λ₂ v).mapDerivedCategory.obj
        ((etaleModuleDerivedExtendScalars.{u, 0} φ V).obj U)).IsGE 0 := by
      rw [DerivedCategory.isGE_iff]
      intro i hi
      exact (Functor.map_isZero (etaleModuleExtensionByZero.{u, 0} Λ₂ v) (DerivedCategory.isZero_of_isGE
        ((etaleModuleDerivedExtendScalars.{u, 0} φ V).obj U) 0 i hi)).of_iso
        (((etaleModuleExtensionByZero.{u, 0} Λ₂ v).mapDerivedCategoryHomologyIso i).app _)
    exact DerivedCategory.TStructure.t.isGE_of_iso
      ((etaleModuleDerivedExtensionByZeroUnboundedIso.{u, 0} Λ₂ v).app _).symm 0
  have h5 := isGE_derivedLowerShriekUnbounded_obj Λ₂ j
    ((etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ₂ v).obj
      ((etaleModuleDerivedExtendScalars.{u, 0} φ V).obj U)) 0
  let i : (etaleModuleDerivedExtendScalars.{u, 0} φ S).obj ((derivedLowerShriekUnbounded.{u, 0} f j Λ₁).obj
      ((etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ₁ v).obj U)) ≅
      (derivedLowerShriekUnbounded.{u, 0} f j Λ₂).obj ((etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ₂ v).obj
        ((etaleModuleDerivedExtendScalars.{u, 0} φ V).obj U)) :=
    (asIso (derivedLowerShriekUnboundedExtendScalarsMap.{u, 0} φ f j)).app _ ≪≫
      (derivedLowerShriekUnbounded.{u, 0} f j Λ₂).mapIso
        ((asIso (derivedExtensionByZeroUnboundedExtendScalarsMap.{u, 0} φ v)).app U)
  exact DerivedCategory.TStructure.t.isGE_of_iso i.symm 0

end ChangeOfRings

section SepClosed

variable {k : Type u} [Field k] [IsSepClosed k] {N : ℕ}

/-- A sheaf of `ℤ/N`-modules on `Spec k` that is killed by a prime `ℓ` dividing `N` comes from a sheaf of
`ℤ/ℓ`-modules. -/
theorem exists_restrict_iso_of_nsmul_eq_zero {ℓ : ℕ} (hℓ : ℓ ∣ N)
    (M : EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) (hM : ℓ • 𝟙 M = 0) :
    ∃ V : EtaleModules.{u, 0} (ZMod ℓ) (Spec (.of k)),
      Nonempty ((LevelChange.restrict (Spec (.of k)) hℓ).obj V ≅ M) := by
  have h₁ := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod N) k
  have h₂ := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod ℓ) k
  let Γ := etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of k))
  let Γ' := etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))
  let A : ModuleCat.{u + 1} (ZMod N) := Γ.obj M
  have hA : ∀ x : A, ℓ • x = 0 := by
    intro x
    have h : Γ.map (ℓ • 𝟙 M) = 0 := by rw [hM, Functor.map_zero]
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
    exact congrArg (fun g : A ⟶ A => g.hom x) h
  let : Module (ZMod ℓ) A := AddCommGroup.zmodModule hA
  let B : ModuleCat.{u + 1} (ZMod ℓ) := ModuleCat.of (ZMod ℓ) A
  have hsmul : ∀ (r : ZMod N) (x : A), (ZMod.castHom hℓ (ZMod ℓ) r) • x = r • x := by
    intro r x
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective r
    rw [map_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  let A' : ModuleCat.{u + 1} (ZMod N) :=
    (ModuleCat.restrictScalars.{u + 1} (ZMod.castHom hℓ (ZMod ℓ))).obj B
  let l : A' ≃ₗ[ZMod N] A := { (AddEquiv.refl A) with map_smul' := fun r x => hsmul r x }
  let e : A' ≅ A := l.toModuleIso
  let V := Γ'.objPreimage B
  refine ⟨V, ⟨Γ.preimageIso ?_⟩⟩
  exact ((etaleModuleGlobalSectionsRestrictScalars (ZMod.castHom hℓ (ZMod ℓ)) (Spec (.of k))).symm.app V) ≪≫
    (ModuleCat.restrictScalars.{u + 1} (ZMod.castHom hℓ (ZMod ℓ))).mapIso (Γ'.objObjPreimageIso B) ≪≫ e

variable [NeZero N] {W V : Scheme.{u}} {f : W ⟶ Spec (.of k)} (j : CompactificationOf (Over.mk f))
  (v : V ⟶ W) [Etale v]

/-- The complex `Rf_!(v_! ℤ/N)`. -/
noncomputable abbrev lowerShriekUnit (N : ℕ) :
    DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) :=
  (derivedLowerShriekUnbounded.{u, 0} f j (ZMod N)).obj
    ((etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} (ZMod N) v).obj
      ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf (X := V) N)))

/-- Maps `Rf_!(v_! ℤ/N) → M[1]` are zero if `M` is killed by a prime. -/
theorem lowerShriek_hom_eq_zero_of_prime {ℓ : ℕ} (hp : ℓ.Prime) (hℓ : ℓ ∣ N)
    (M : EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) (hM : ℓ • 𝟙 M = 0)
    (g : lowerShriekUnit j v N ⟶ (singleShift _ 1).obj M) : g = 0 := by
  have : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨F, ⟨e⟩⟩ := exists_restrict_iso_of_nsmul_eq_zero hℓ M hM
  let φ := ZMod.castHom hℓ (ZMod ℓ)
  let e' : (etaleModuleDerivedRestrictScalars.{u, 0} φ (Spec (.of k))).obj ((singleShift _ 1).obj F) ≅
      (singleShift _ 1).obj M :=
    (mapSingleShiftIso (LevelChange.restrict (Spec (.of k)) hℓ) F 1).symm ≪≫ (singleShift _ 1).mapIso e
  have h₁ := isGE_derivedExtendScalars_lowerShriek φ (exists_natCast_zmod_eq_zero N (NeZero.ne N)) j v
  have h₂ : Injective F := injective_etaleModule_of_isSepClosed k ℓ F
  have h₃ : (etaleModuleDerivedExtendRestrictAdj.{u, 0} φ (Spec (.of k))).homEquiv _ _ 0 = g ≫ e'.inv := by
    rw [← Equiv.eq_symm_apply]
    exact (hom_shift_one_eq_zero_of_injective _ _).symm
  have h₄ : g ≫ e'.inv = 0 := by
    rw [← h₃, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  rw [← cancel_mono e'.inv, h₄, zero_comp]

/-- Over a separably closed field, every map `Rf_!(v_! ℤ/N) → M[1]` is zero, for every sheaf of
`ℤ/N`-modules `M` on `Spec k`. -/
theorem lowerShriek_hom_eq_zero (M : EtaleModules.{u, 0} (ZMod N) (Spec (.of k)))
    (g : lowerShriekUnit j v N ⟶ (singleShift _ 1).obj M) : g = 0 := by
  have key : ∀ (e : ℕ), e ∣ N → ∀ (M : EtaleModules.{u, 0} (ZMod N) (Spec (.of k))), e • 𝟙 M = 0 →
      ∀ g : lowerShriekUnit j v N ⟶ (singleShift _ 1).obj M, g = 0 := by
    intro e
    induction e using induction_on_primes with
    | zero => exact fun h => absurd (Nat.eq_zero_of_zero_dvd h) (NeZero.ne N)
    | one =>
      intro _ M hM g
      rw [one_smul] at hM
      have h0 : IsZero ((singleShift _ 1).obj M) :=
        Functor.map_isZero _ ((IsZero.iff_id_eq_zero M).2 hM)
      exact h0.eq_of_tgt _ _
    | prime_mul p e hp ih =>
      intro hN M hM g
      let a : M ⟶ M := p • 𝟙 M
      let S : ShortComplex (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) :=
        ShortComplex.mk (kernel.ι a) (Abelian.factorThruImage a) (by
          rw [← cancel_mono (Abelian.image.ι a), Category.assoc, Abelian.image.fac, kernel.condition,
            zero_comp])
      have hS : S.ShortExact :=
        { exact := by
            let S' := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
            let θ : S ⟶ S' :=
              { τ₁ := 𝟙 _
                τ₂ := 𝟙 _
                τ₃ := Abelian.image.ι a
                comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
                comm₂₃ := (Category.id_comp _).trans (Abelian.image.fac a).symm }
            have h1 : Epi θ.τ₁ := inferInstanceAs (Epi (𝟙 _))
            have h2 : IsIso θ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
            have h3 : Mono θ.τ₃ := inferInstanceAs (Mono (Abelian.image.ι a))
            exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono θ).2 (ShortComplex.exact_kernel a)
          mono_f := inferInstanceAs (Mono (kernel.ι a))
          epi_g := inferInstanceAs (Epi (Abelian.factorThruImage a)) }
      refine hom_shift_one_eq_zero_of_shortExact hS _ ?_ ?_ g
      · refine lowerShriek_hom_eq_zero_of_prime j v hp ((Dvd.intro e rfl).trans hN) _ ?_
        have h1 : (p • 𝟙 S.X₁) ≫ kernel.ι a = 0 := by
          rw [Preadditive.nsmul_comp, Category.id_comp]
          have h2 := kernel.condition a
          rw [Preadditive.comp_nsmul, Category.comp_id] at h2
          exact h2
        rw [← cancel_mono (kernel.ι a), h1, zero_comp]
      · refine ih ((Dvd.intro_left p rfl).trans hN) _ ?_
        rw [← cancel_mono (Abelian.image.ι a), ← cancel_epi (Abelian.factorThruImage a), zero_comp,
          comp_zero, Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Abelian.image.fac]
        show e • (p • 𝟙 M) = 0
        rw [smul_smul, mul_comm]
        exact hM
  refine key N dvd_rfl M ?_ g
  rw [nsmul_id_sheaf_zmod_eq M (a := N) (b := 0) (by simp), zero_smul]

end SepClosed

end SGA.SGA4.ExposeXVIII
