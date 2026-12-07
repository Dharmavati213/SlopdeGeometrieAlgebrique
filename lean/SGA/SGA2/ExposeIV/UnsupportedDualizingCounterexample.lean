/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIV.LocalInjectiveEnvelopes
import SGA.SGA2.ExposeIV.SupportedFunctorDuality

/-!
# SGA 2, Exposé IV, 4.1 and 4.7: a dualizing module that is not an injective envelope

SGA 2 IV.4.1 calls a module `I` dualizing if the functor `M ↦ Hom(M, I)` is dualizing on the modules of finite type
with support in the closed point. IV.4.7 b) and c) say that such a module is unique up to isomorphism, and that it
is an injective envelope of the residue field. With this definition both are false.

Let `A` be a noetherian local domain that is not a field, with field of fractions `K`, and let `E` be an injective
envelope of the residue field. There are no maps `M → K` from the modules above. So `E` and `E × K` give the same
functor. But `E × K` is not isomorphic to `E`.

In the repository a dualizing module must also have its support in the closed point (`SupportedDualizingModule`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite IsLocalRing

namespace SGA.SGA2.ExposeIV

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]

omit [IsNoetherianRing A] in
/-- There are no nonzero maps from a module of finite type with support in the closed point to the field of
fractions of a local domain that is not a field. -/
theorem linearMap_fractionRing_eq_zero (hA : ¬ IsField A) (M : ModuleCat.{u} A) [Module.Finite A M]
    (hM : supportedModuleProperty (maximalIdeal A) M) (f : M →ₗ[A] FractionRing A) : f = 0 := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((not_iff_not.mpr isField_iff_maximalIdeal_eq).mp hA)
  have hrad : a ∈ (Module.annihilator A M).radical := by
    have h : PrimeSpectrum.zeroLocus (Module.annihilator A M : Set A) ⊆
        PrimeSpectrum.zeroLocus (maximalIdeal A : Set A) := by
      rw [← Module.support_eq_zeroLocus]
      exact hM
    exact (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).mp h ha
  obtain ⟨n, hn⟩ := hrad
  refine LinearMap.ext fun x => ?_
  have h : a ^ n • f x = 0 := by
    rw [← map_smul, Module.mem_annihilator.mp hn x, map_zero]
  rw [Algebra.smul_def] at h
  refine (mul_eq_zero.mp h).resolve_left ?_
  exact (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr (pow_ne_zero n ha0)

variable (E : ModuleCat.{u} A)

/-- The module `E × K`. -/
abbrev prodFractionRing : ModuleCat.{u} A :=
  ModuleCat.of A (E × FractionRing A)

/-- The modules `E` and `E × K` give the same functor on the modules of finite type with support in the closed
point. -/
def homProdFractionRingIso (hA : ¬ IsField A) :
    supportedModuleHomFunctor (maximalIdeal A) (prodFractionRing E) ⋙
        forget₂ (ModuleCat A) AddCommGrpCat.{u} ≅
      supportedModuleHomFunctor (maximalIdeal A) E ⋙ forget₂ (ModuleCat A) AddCommGrpCat.{u} :=
  NatIso.ofComponents
    (fun M => AddEquiv.toAddCommGrpIso
      { toFun := fun g : M.unop.obj.obj ⟶ prodFractionRing E =>
          g ≫ ModuleCat.ofHom (LinearMap.fst A E (FractionRing A))
        invFun := fun f : M.unop.obj.obj ⟶ E =>
          f ≫ ModuleCat.ofHom (LinearMap.inl A E (FractionRing A))
        left_inv := fun g => by
          have h := linearMap_fractionRing_eq_zero hA M.unop.obj.obj M.unop.property
            ((LinearMap.snd A E (FractionRing A)).comp g.hom)
          refine ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext rfl ?_)
          exact (LinearMap.congr_fun h x).symm
        right_inv := fun f => rfl
        map_add' := fun g g' => rfl })
    (fun f => rfl)

omit [IsNoetherianRing A] in
/-- The module `E × K` does not have its support in the closed point. -/
theorem not_supported_prodFractionRing (hA : ¬ IsField A) :
    ¬ supportedModuleProperty (maximalIdeal A) (prodFractionRing E) := by
  intro h
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((not_iff_not.mpr isField_iff_maximalIdeal_eq).mp hA)
  have hmem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ Module.support A (prodFractionRing E) := by
    rw [Module.mem_support_iff_exists_annihilator]
    refine ⟨((0, 1) : E × FractionRing A), fun r hr => ?_⟩
    have h1 := (Submodule.mem_annihilator_span_singleton _ r).mp hr
    have h2 : r • (1 : FractionRing A) = 0 := congrArg Prod.snd h1
    rw [Algebra.smul_def, mul_one] at h2
    exact (map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mp h2
  exact ha0 (h hmem ha)

/-- IV.4.1, 4.7 b), c): counterexample. Let `A` be a noetherian local domain that is not a field. There are two
modules `E` and `E'` that are dualizing in the sense of IV.4.1 (the functors `Hom(-, E)` and `Hom(-, E')` are
dualizing), but `E` is an injective envelope of the residue field and `E'` is not isomorphic to `E`. -/
theorem exists_dualizing_not_iso (hA : ¬ IsField A) :
    ∃ E E' : ModuleCat.{u} A,
      SupportedFunctorDuality (maximalIdeal A)
        (supportedModuleHomFunctor (maximalIdeal A) E ⋙ forget₂ (ModuleCat A) AddCommGrpCat.{u}) ∧
      SupportedFunctorDuality (maximalIdeal A)
        (supportedModuleHomFunctor (maximalIdeal A) E' ⋙ forget₂ (ModuleCat A) AddCommGrpCat.{u}) ∧
      SupportedDualizingModule E ∧ ¬ Nonempty (E ≅ E') := by
  obtain ⟨E, hE⟩ := exists_supportedDualizingModule (R := A)
  obtain ⟨hs, hI, hres⟩ := (supportedDualizingModule_iff_support_injective_residue E).mp hE
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have key : ∀ T : (SupportedFGModuleCat (maximalIdeal A))ᵒᵖ ⥤ AddCommGrpCat.{u}, ∀ [T.Additive],
      Nonempty (T ≅ supportedModuleHomFunctor (maximalIdeal A) E ⋙
        forget₂ (ModuleCat A) AddCommGrpCat.{u}) → SupportedFunctorDuality (maximalIdeal A) T := by
    intro T _ hT
    have hexres := (supportedFunctor_exact_residue_iff_injectiveRepresentation (maximalIdeal A) T).mpr
      ⟨E, hI, hres, hT⟩
    exact supportedFunctor_duality_of_exact_residue (maximalIdeal A) T hexres.1 hexres.2
  refine ⟨E, prodFractionRing E, key _ ⟨Iso.refl _⟩, key _ ⟨homProdFractionRingIso E hA⟩, hE, ?_⟩
  rintro ⟨e⟩
  exact not_supported_prodFractionRing E hA
    ((supportedModuleProperty (maximalIdeal A)).prop_of_iso e hs)

end SGA.SGA2.ExposeIV
