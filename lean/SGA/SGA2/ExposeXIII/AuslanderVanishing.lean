/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.RingTheory.LocalCohomology.LocalDualityTransfer.CompleteLocal
import StacksFrontier.Homology.DerivedComplete.DerivedHomCompletionVanishing.VanishingCriteria
import Mathlib.RingTheory.Localization.FractionRing

/-!
# SGA 2, XIII.1, the last remark: `Extⁱ(K, M) = 0` for the fraction field of a complete ring

Let `A` be a complete noetherian local domain that is not a field, `K` its fraction field and `M` a
finite `A`-module. Then `Extⁱ_A(K, M) = 0` for every `i` (`subsingleton_ext_fractionField`). SGA
attributes this to Auslander. It asked for `M = A` regular.

Proof. Let `f ≠ 0` be in the maximal ideal. It acts bijectively on `K`, so `K` is a module over
`A[1/f]`. The module `M` is complete, hence derived complete, and then there are no nonzero maps in
`D(A)` from a complex of `A[1/f]`-modules to `M` ([Stacks, Tag 091P]).

SGA also deduces it from Auslander's theorem that `Extⁱ(-, M)` turns filtered colimits into limits
when `A` is complete local; that theorem is not formalized here.
-/

noncomputable section

universe u

open CategoryTheory Limits IsLocalRing

namespace SGA.SGA2.ExposeXIII

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

omit [IsNoetherianRing A] in
/-- A module on which `f` acts bijectively comes from a module over `A[1/f]`. -/
theorem exists_restrictScalars_iso (f : A) (K : ModuleCat.{u} A)
    (hf : Function.Bijective fun x : K => f • x) :
    ∃ K' : ModuleCat.{u} (Localization.Away f),
      Nonempty ((ModuleCat.restrictScalars (algebraMap A (Localization.Away f))).obj K' ≅ K) := by
  have hloc : IsLocalizedModule (.powers f) (LinearMap.id : K →ₗ[A] K) := by
    refine { map_units := ?_, surj := fun y => ⟨(y, 1), by simp⟩,
             exists_of_eq := fun h => ⟨1, by simpa using h⟩ }
    rintro ⟨_, n, rfl⟩
    rw [Module.End.isUnit_iff]
    have h1 : Function.Bijective (algebraMap A (Module.End A K) f) := hf
    have h2 := h1.iterate n
    simpa [map_pow, Module.End.pow_apply, ← Module.End.coe_pow] using h2
  let e : LocalizedModule (.powers f) K ≃ₗ[A] K :=
    IsLocalizedModule.iso (.powers f) (LinearMap.id : K →ₗ[A] K)
  let K' : ModuleCat.{u} (Localization.Away f) :=
    ModuleCat.of (Localization.Away f) (LocalizedModule (.powers f) K)
  let N : ModuleCat.{u} A :=
    (ModuleCat.restrictScalars (algebraMap A (Localization.Away f))).obj K'
  let e' : N ≃ₗ[A] K :=
    { e.toAddEquiv with
      map_smul' := fun a x => by
        let y : LocalizedModule (.powers f) K := x
        have h : (algebraMap A (Localization.Away f) a) • y = a • y := algebraMap_smul _ a y
        exact (congrArg e h).trans (e.map_smul a y) }
  exact ⟨K', ⟨e'.toModuleIso⟩⟩

/-- Let `A` be complete for an ideal `I`, `f ∈ I` and `M` a finite module. If `f` acts bijectively
on a module `K`, then `Extⁱ(K, M) = 0` for every `i`. -/
theorem subsingleton_ext_of_bijective_smul (I : Ideal A) [IsAdicComplete I A] (f : A) (hfI : f ∈ I)
    (K M : ModuleCat.{u} A) [Module.Finite A M] (hf : Function.Bijective fun x : K => f • x)
    (i : ℕ) : Subsingleton (Abelian.Ext K M i) := by
  obtain ⟨K', ⟨e⟩⟩ := exists_restrictScalars_iso f K hf
  let R := ModuleCat.restrictScalars.{u} (algebraMap A (Localization.Away f))
  let sM := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M
  let sK := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj K
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A)) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  have hM : IsDerivedCompleteModule I M := Dualizing.isDerivedCompleteModule_of_finite I M
  have hiso : IsIso (Pi.lift fun n : ℕ =>
      Pi.π (fun _ : ℕ => sM) n - f • Pi.π (fun _ : ℕ => sM) (n + 1)) := by
    have h : IsIso (oneSubSmulShift sM f) := hM f hfI
    have he : oneSubSmulShift sM f = Pi.lift fun n : ℕ =>
        Pi.π (fun _ : ℕ => sM) n - f • Pi.π (fun _ : ℕ => sM) (n + 1) := by
      refine Pi.hom_ext _ _ fun n => ?_
      rw [oneSubSmulShift_π, Pi.lift_π]
    exact he ▸ h
  have horth := ((DerivedHomAway.tfae_ext_localization_vanishing A f sM).2.2.out 7 2).mp hiso
  -- the complex `K`, shifted by `-i`, comes from `D(A[1/f])`
  let E : DerivedCategory (ModuleCat.{u} (Localization.Away f)) :=
    ((DerivedCategory.singleFunctor _ 0).obj K')⟦(-(i : ℤ))⟧
  let eE : R.mapDerivedCategory.obj E ≅ sK⟦(-(i : ℤ))⟧ :=
    (R.mapDerivedCategory.commShiftIso (-(i : ℤ))).app _ ≪≫
      (shiftFunctor _ (-(i : ℤ))).mapIso ((R.mapDerivedCategorySingleFunctor 0).app K' ≪≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).mapIso e)
  have hsub : Subsingleton (R.mapDerivedCategory.obj E ⟶ sM) := horth E
  have hzero : ∀ g : sK⟦(-(i : ℤ))⟧ ⟶ sM, g = 0 := fun g => by
    rw [← cancel_epi eE.hom]
    exact hsub.elim _ _
  refine ⟨fun α β => ?_⟩
  have hall : ∀ γ : Abelian.Ext K M i, γ.hom = 0 := fun γ => by
    let φ : sK ⟶ sM⟦(i : ℤ)⟧ := γ.hom
    have h1 : φ⟦(-(i : ℤ))⟧' = 0 := by
      rw [← cancel_mono ((shiftFunctorCompIsoId _ (i : ℤ) (-(i : ℤ)) (by omega)).hom.app sM)]
      rw [zero_comp]
      exact hzero _
    have h2 : φ⟦(-(i : ℤ))⟧' = (0 : sK ⟶ sM⟦(i : ℤ)⟧)⟦(-(i : ℤ))⟧' := by
      rw [h1, Functor.map_zero]
    exact (shiftFunctor _ (-(i : ℤ))).map_injective h2
  exact Abelian.Ext.ext ((hall α).trans (hall β).symm)

/-- **SGA 2 XIII.1, last remark (Auslander)**: let `A` be a complete noetherian local domain, not a
field, with fraction field `K`, and `M` a finite `A`-module. Then `Extⁱ_A(K, M) = 0` for every `i`.

Compared with SGA: "not a field" is added (for a field `K = A` and `Hom(K, A) = A`). -/
theorem subsingleton_ext_fractionField [IsLocalRing A] [IsDomain A]
    [IsAdicComplete (maximalIdeal A) A] (hA : ¬ IsField A) (M : ModuleCat.{u} A)
    [Module.Finite A M] (i : ℕ) :
    Subsingleton (Abelian.Ext (ModuleCat.of A (FractionRing A)) M i) := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt IsLocalRing.isField_iff_maximalIdeal_eq.mpr hA)
  refine subsingleton_ext_of_bijective_smul (maximalIdeal A) f hf _ M ?_ i
  have hu : algebraMap A (FractionRing A) f ≠ 0 := by
    simpa using hf0
  have he : (fun x : FractionRing A => f • x) = fun x => algebraMap A (FractionRing A) f * x := by
    funext x
    exact Algebra.smul_def f x
  change Function.Bijective fun x : FractionRing A => f • x
  rw [he]
  exact mulLeft_bijective₀ _ hu

end SGA.SGA2.ExposeXIII
