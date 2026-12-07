/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Localization.BaseChange
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.RingTheory.IntegralClosure.Pi
import SGA.SGA1.ExposeI.NormalCoveringsScheme

/-!
# SGA 1, Exposé I, I.10.4 (ii), (iii), I.10.5 and I.10.6 for schemes

The sorites of unramifiedness over a normal integral scheme `Y` with function field `K`, for the
scheme-level notion `IsUnramifiedOverScheme` of `NormalCoveringsScheme` (I.10.4 (i) is there).
There are no noetherian hypotheses.

* `etale_fromNormalization_of_forall_exists_isUnramifiedOver`: the normalization of `Y` in a
  `K`-algebra `L` is étale over `Y` as soon as every point of `Y` has an affine open
  neighbourhood `W` such that the integral closure of `Γ(Y, W)` in `L` is étale over `Γ(Y, W)`.
  All the statements below are reduced by it to the affine forms of `NormalCoverings`.
* I.10.4 (ii), transitivity: `isUnramifiedOverScheme_trans` for a connected étale covering
  `Y' ⟶ Y` and an extension `M` of `K(Y')` unramified over `Y'`,
  `isUnramifiedOverScheme_trans_of_isIntegralHom` for `Y'` normal, integral and dominant over
  `Y` with `K(Y')` unramified over `Y`, and `isUnramifiedOverScheme_trans_normalization` for `Y'`
  the normalization of `Y` in an extension `L` unramified over `Y`. (SGA allows any normal `Y'`
  with field `L` dominating `Y`; this is false for `Y' = Spec L`, see
  `isUnramifiedOverScheme_trans`.)
* I.10.5, in SGA's affine form: `exists_integralClosure_tensorProduct_algEquiv` (the
  normalization of `A'` in `K' ⊗_K L` is `A' ⊗_A Ā`).
* I.10.4 (iii), translation: `isUnramifiedOverScheme_tensorProduct` (for a dominant morphism
  `Y' ⟶ Y` of integral schemes with `Y'` normal, `K(Y') ⊗_K L` is unramified over `Y'`); the form
  `etale_fromNormalization_tensorProduct` allows `L` to be any integral `K`-algebra, for instance
  a finite product of fields.
* I.10.6, compositum: `isUnramifiedOverScheme_of_adjoin_eq_top`.
* I.10.3, finite products of fields: `etale_fromNormalization_pi_iff` (the normalization of `Y`
  in a finite product `∏ L_i` is étale iff the normalization in each `L_i` is),
  `isUnramifiedOverScheme_pi`.
-/

universe u

namespace SGA.SGA1.ExposeI

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

section Algebra

/-- Let `A` be a ring with a localization `K` at its nonzerodivisors and `L` a `K`-algebra,
integral over `K`. Then `L` is the localization of the integral closure of `A` in `L` at the
nonzerodivisors of `A`. (Mathlib's `IsIntegralClosure.isLocalization` is the case where `L` is a
field.) -/
theorem isLocalization_integralClosure (A K L : Type*) [CommRing A] [CommRing K] [CommRing L]
    [Algebra A K] [IsLocalization (nonZeroDivisors A) K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [Algebra.IsIntegral K L] :
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) (nonZeroDivisors A)) L := by
  rw [isLocalization_iff]
  refine ⟨?_, fun z ↦ ?_, fun {x y} h ↦ ⟨1, by rw [Subtype.ext h]⟩⟩
  · rintro ⟨_, a, ha, rfl⟩
    rw [← IsScalarTower.algebraMap_apply A (integralClosure A L) L,
      IsScalarTower.algebraMap_apply A K L]
    exact (IsLocalization.map_units K ⟨a, ha⟩).map _
  · obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors A) z
      (Algebra.IsIntegral.isIntegral (R := K) z)
    refine ⟨⟨⟨m • z, hm⟩, ⟨algebraMap A _ m, m, m.2, rfl⟩⟩, ?_⟩
    change z * algebraMap A L m = m • z
    rw [Submonoid.smul_def, Algebra.smul_def, mul_comm]

/-- I.10.5: let `A → A'` be a homomorphism of domains with fraction fields `K → K'`, with `A'`
integrally closed, and let `L` be an integral `K`-algebra (SGA: a finite product of finite
separable extensions) unramified over `A`, with `Ā` the normalization of `A` in `L`. Then
`A' ⊗_A Ā` is étale over `A'`, and the normalization of `A'` in `L' = K' ⊗_K L` is identified with
`A' ⊗_A Ā`, by `a' ⊗ b ↦ a' ⊗ b`. (This is the form with `L ⊗_K K'` of
`isIntegralClosure_tensor_of_etale`.) -/
theorem exists_integralClosure_tensorProduct_algEquiv (A A' K K' L : Type u) [CommRing A]
    [CommRing A'] [IsDomain A'] [IsIntegrallyClosed A'] [Field K] [Field K'] [CommRing L]
    [Algebra A K] [IsFractionRing A K] [Algebra A' K'] [IsFractionRing A' K'] [Algebra A A']
    [Algebra K K'] [Algebra A K'] [IsScalarTower A A' K'] [IsScalarTower A K K'] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [Algebra.IsIntegral K L] (h : IsUnramifiedOver A L) :
    Algebra.Etale A' (A' ⊗[A] integralClosure A L) ∧
      ∃ e : integralClosure A' (K' ⊗[K] L) ≃ₐ[A'] A' ⊗[A] integralClosure A L,
        ∀ (a' : A') (b : integralClosure A L),
          (e.symm (a' ⊗ₜ b) : K' ⊗[K] L) = algebraMap A' K' a' ⊗ₜ (b : L) := by
  have : Algebra.Etale A (integralClosure A L) := h
  obtain ⟨hEt, hIC⟩ := isIntegralClosure_tensor_of_etale A A' (integralClosure A L) K'
  have := isLocalization_integralClosure A K L
  have hpo : Algebra.IsPushout A K (integralClosure A L) L :=
    (Algebra.isPushout_of_isLocalization (nonZeroDivisors A) K (integralClosure A L) L).symm
  let e₁ : K ⊗[A] integralClosure A L ≃ₐ[K] L := Algebra.IsPushout.equiv A K (integralClosure A L) L
  let e₂ : K' ⊗[K] (K ⊗[A] integralClosure A L) ≃ₐ[K'] K' ⊗[A] integralClosure A L :=
    Algebra.TensorProduct.cancelBaseChange A K K' K' (integralClosure A L)
  let e₃ : K' ⊗[A'] (A' ⊗[A] integralClosure A L) ≃ₐ[K'] K' ⊗[A] integralClosure A L :=
    Algebra.TensorProduct.cancelBaseChange A A' K' K' (integralClosure A L)
  let e₄ : K' ⊗[K] (K ⊗[A] integralClosure A L) ≃ₐ[K'] K' ⊗[K] L :=
    Algebra.TensorProduct.congr AlgEquiv.refl e₁
  let e₅ : (A' ⊗[A] integralClosure A L) ⊗[A'] K' ≃ₐ[A'] K' ⊗[A'] (A' ⊗[A] integralClosure A L) :=
    Algebra.TensorProduct.comm A' _ _
  let e : (A' ⊗[A] integralClosure A L) ⊗[A'] K' ≃ₐ[A'] K' ⊗[K] L :=
    e₅.trans ((e₃.trans (e₂.symm.trans e₄)).restrictScalars A')
  let e₆ := IsIntegralClosure.equiv A' (integralClosure A' ((A' ⊗[A] integralClosure A L) ⊗[A'] K'))
    ((A' ⊗[A] integralClosure A L) ⊗[A'] K') (A' ⊗[A] integralClosure A L)
  refine ⟨hEt, e.symm.mapIntegralClosure.trans e₆, fun a' b ↦ ?_⟩
  have h₁ : ((e₆.symm (a' ⊗ₜ b) : integralClosure A' _) :
      (A' ⊗[A] integralClosure A L) ⊗[A'] K') = (a' ⊗ₜ b) ⊗ₜ 1 :=
    (IsIntegralClosure.algebraMap_equiv A' (integralClosure A' _) _ _
      (e₆.symm (a' ⊗ₜ b))).symm.trans (congrArg _ (e₆.apply_symm_apply _))
  have h₂ : e ((a' ⊗ₜ[A] b) ⊗ₜ[A'] (1 : K')) = algebraMap A' K' a' ⊗ₜ (b : L) := by
    simp [e, e₁, e₂, e₃, e₄, e₅, Algebra.IsPushout.equiv_tmul, Algebra.smul_def]
  rw [← h₂, ← h₁]
  rfl

/-- I.10.4 (iii), affine form: under the hypotheses of I.10.5, `K' ⊗_K L` is unramified over
`A'`. -/
theorem isUnramifiedOver_tensorProduct (A A' K K' L : Type u) [CommRing A]
    [CommRing A'] [IsDomain A'] [IsIntegrallyClosed A'] [Field K] [Field K'] [CommRing L]
    [Algebra A K] [IsFractionRing A K] [Algebra A' K'] [IsFractionRing A' K'] [Algebra A A']
    [Algebra K K'] [Algebra A K'] [IsScalarTower A A' K'] [IsScalarTower A K K'] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [Algebra.IsIntegral K L] (h : IsUnramifiedOver A L) :
    IsUnramifiedOver A' (K' ⊗[K] L) := by
  obtain ⟨hEt, e, -⟩ := exists_integralClosure_tensorProduct_algEquiv A A' K K' L h
  exact Algebra.Etale.of_equiv e.symm

end Algebra

section Criterion

variable (Y : Scheme.{u}) [IsIntegral Y] (L : Type u) [CommRing L] [Algebra Y.functionField L]

variable {Y} in
/-- Over a nonempty affine open `W` of `Y`, the normalization of `Y` in `L` is étale iff the
integral closure of `Γ(Y, W)` in `L` is étale over `Γ(Y, W)`. -/
lemma etale_app_fromNormalization_iff {W : Y.Opens} (hW : IsAffineOpen W) [Nonempty W] :
    ((fromSpecFunctionFieldExtension Y L).fromNormalization.app W).hom.Etale ↔
      letI := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
      IsUnramifiedOver Γ(Y, W) L := by
  let := ((fromSpecFunctionFieldExtension Y L).fromNormalization.app W).hom.toAlgebra
  let := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
  change (algebraMap Γ(Y, W) _).Etale ↔ Algebra.Etale _ _
  rw [RingHom.etale_algebraMap]
  exact ⟨fun _ ↦ .of_equiv (normalizationSectionsEquiv L hW),
    fun _ ↦ .of_equiv (normalizationSectionsEquiv L hW).symm⟩

/-- I.10.3, the affine description on a covering: the normalization of the integral scheme `Y` in
a `K(Y)`-algebra `L` is étale over `Y` as soon as every point of `Y` has an affine open
neighbourhood `W` such that the integral closure of `Γ(Y, W)` in `L` is étale over `Γ(Y, W)`. -/
theorem etale_fromNormalization_of_forall_exists_isUnramifiedOver
    (h : ∀ y : Y, ∃ (W : Y.Opens) (_ : IsAffineOpen W) (hy : y ∈ W),
      haveI : Nonempty W := ⟨⟨y, hy⟩⟩
      letI := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
      IsUnramifiedOver Γ(Y, W) L) :
    Etale (fromSpecFunctionFieldExtension Y L).fromNormalization := by
  set g := (fromSpecFunctionFieldExtension Y L).fromNormalization
  have hQ : RingHom.StableUnderCompositionWithLocalizationAwaySource RingHom.Etale :=
    fun R S T _ _ _ _ r _ f hf ↦ RingHom.Etale.stableUnderComposition _ _
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway r)) hf
  refine (HasRingHomProperty.iff_exists_appLE (P := @Etale) hQ).mpr fun x ↦ ?_
  obtain ⟨W, hW, hxW, hWL⟩ := h (g x)
  have : Nonempty W := ⟨⟨g x, hxW⟩⟩
  refine ⟨⟨W, hW⟩, ⟨g ⁻¹ᵁ W, hW.preimage g⟩, hxW, le_rfl, ?_⟩
  rw [← Scheme.Hom.app_eq_appLE]
  exact (etale_app_fromNormalization_iff L hW).mpr hWL

end Criterion

section Dominant

variable {Y Y' : Scheme.{u}} [IsIntegral Y] [IsIntegral Y'] (g : Y' ⟶ Y) [IsDominant g]

/-- The map on function fields is compatible with the restriction maps of sections to the
function fields. -/
lemma germToFunctionField_functionFieldMap (W : Y.Opens) (W' : Y'.Opens) [Nonempty W]
    [Nonempty W'] (hle : W' ≤ g ⁻¹ᵁ W) :
    Y.germToFunctionField W ≫ functionFieldMap g =
      g.appLE W W' hle ≫ Y'.germToFunctionField W' := by
  have h' : g (genericPoint Y') ∈ W := hle (genericPoint_mem_of_nonempty Y' W')
  rw [Scheme.germToFunctionField, germ_functionFieldMap g W _ h', Scheme.Hom.appLE,
    Category.assoc, Scheme.germToFunctionField, TopCat.Presheaf.germ_res]

end Dominant

section Transitivity

variable {Y Y' : Scheme.{u}} [IsIntegral Y] [IsIntegral Y'] (f : Y' ⟶ Y) [IsDominant f]
  [IsIntegralHom f] [Etale f] (M : Type u)

/-- I.10.4 (ii), in terms of étale normalizations and for any algebra: let `f : Y' ⟶ Y` be a
dominant, integral and étale morphism of integral schemes and `M` a `K(Y')`-algebra such that the
normalization of `Y'` in `M` is étale over `Y'`. Then the normalization of `Y` in `M` is étale
over `Y`. (No normality is needed.) -/
theorem etale_fromNormalization_trans [CommRing M] [Algebra Y'.functionField M]
    (h : Etale (fromSpecFunctionFieldExtension Y' M).fromNormalization) :
    letI := ((algebraMap Y'.functionField M).comp (functionFieldMap f).hom).toAlgebra
    Etale (fromSpecFunctionFieldExtension Y M).fromNormalization := by
  let := ((algebraMap Y'.functionField M).comp (functionFieldMap f).hom).toAlgebra
  refine etale_fromNormalization_of_forall_exists_isUnramifiedOver Y M fun y ↦ ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  refine ⟨W, hW, hyW, ?_⟩
  have : Nonempty W := ⟨⟨y, hyW⟩⟩
  have hη : genericPoint Y' ∈ f ⁻¹ᵁ W := by
    change f (genericPoint Y') ∈ W
    rw [map_genericPoint_of_isDominant f]
    exact genericPoint_mem_of_nonempty Y W
  have : Nonempty (f ⁻¹ᵁ W) := ⟨⟨_, hη⟩⟩
  have hW' : IsAffineOpen (f ⁻¹ᵁ W) := hW.preimage f
  let _ : Algebra Γ(Y, W) Γ(Y', f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra
  let _ : Algebra Γ(Y', f ⁻¹ᵁ W) M :=
    ((algebraMap Y'.functionField M).comp (Y'.germToFunctionField (f ⁻¹ᵁ W)).hom).toAlgebra
  let _ : Algebra Γ(Y, W) M :=
    ((algebraMap Y.functionField M).comp (Y.germToFunctionField W).hom).toAlgebra
  have : IsScalarTower Γ(Y, W) Γ(Y', f ⁻¹ᵁ W) M := .of_algebraMap_eq fun a ↦ by
    have := congr($(germToFunctionField_functionFieldMap f W (f ⁻¹ᵁ W) le_rfl) a)
    rw [← Scheme.Hom.app_eq_appLE] at this
    exact congrArg (algebraMap Y'.functionField M) this
  have : Algebra.IsIntegral Γ(Y, W) Γ(Y', f ⁻¹ᵁ W) :=
    Algebra.isIntegral_def.mpr (f.isIntegral_app W hW)
  have : Algebra.Etale Γ(Y, W) Γ(Y', f ⁻¹ᵁ W) := by
    rw [← RingHom.etale_algebraMap]
    change (f.app W).hom.Etale
    rw [Scheme.Hom.app_eq_appLE]
    exact HasRingHomProperty.appLE @Etale f inferInstance ⟨W, hW⟩ ⟨f ⁻¹ᵁ W, hW'⟩ le_rfl
  exact isUnramifiedOver_trans Γ(Y, W) Γ(Y', f ⁻¹ᵁ W) M
    ((etale_fromNormalization_iff_isUnramifiedOver Y' M).mp h (f ⁻¹ᵁ W) hW')

variable [IsNormal Y] [Field M] [Algebra Y'.functionField M]

/-- I.10.4 (ii), transitivity: let `Y` be a normal integral scheme, `f : Y' ⟶ Y` a connected
étale covering (by I.10.3: `Y'` is the normalization of `Y` in an extension `L = K(Y')` of `K(Y)`
unramified over `Y`) and `M` an extension of `K(Y')` unramified over `Y'`. Then `M` is unramified
over `Y`.

SGA allows `Y'` to be any normal prescheme with field `L` dominating `Y`, "for example the
normalization of `Y` in `L`". The statement is false in that generality: for `Y' = Spec L`, every
finite separable extension `M` of `L` is unramified over `Y'`. Here `Y'` is integral over `Y`. -/
theorem isUnramifiedOverScheme_trans (h : IsUnramifiedOverScheme Y' M) :
    letI := ((algebraMap Y'.functionField M).comp (functionFieldMap f).hom).toAlgebra
    IsUnramifiedOverScheme Y M := by
  let := ((algebraMap Y'.functionField M).comp (functionFieldMap f).hom).toAlgebra
  have : IsNormal Y' := isNormal_of_etale f
  exact (isUnramifiedOverScheme_iff_etale Y M).mpr
    (etale_fromNormalization_trans f M ((isUnramifiedOverScheme_iff_etale Y' M).mp h))

end Transitivity

section IntegralDominant

variable {Y Y' : Scheme.{u}} [IsIntegral Y] [IsIntegral Y'] (f : Y' ⟶ Y) [IsDominant f]
  [IsIntegralHom f] [IsNormal Y']

/-- I.10.3: a normal integral scheme `Y'`, integral and dominant over the integral scheme `Y`, is
the normalization of `Y` in its function field; so if the latter is étale over `Y`, then `Y'` is
étale over `Y`. -/
theorem etale_of_isIntegralHom_of_etale_fromNormalization
    (h : letI := functionFieldAlgebra f
      Etale (fromSpecFunctionFieldExtension Y Y'.functionField).fromNormalization) :
    Etale f := by
  let := functionFieldAlgebra f
  have hQ : RingHom.StableUnderCompositionWithLocalizationAwaySource RingHom.Etale :=
    fun R S T _ _ _ _ r _ f hf ↦ RingHom.Etale.stableUnderComposition _ _
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway r)) hf
  refine (HasRingHomProperty.iff_exists_appLE (P := @Etale) hQ).mpr fun x ↦ ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  have : Nonempty W := ⟨⟨f x, hxW⟩⟩
  have : Nonempty (f ⁻¹ᵁ W) := ⟨⟨x, hxW⟩⟩
  have hW' : IsAffineOpen (f ⁻¹ᵁ W) := hW.preimage f
  refine ⟨⟨W, hW⟩, ⟨f ⁻¹ᵁ W, hW'⟩, hxW, le_rfl, ?_⟩
  rw [← Scheme.Hom.app_eq_appLE]
  let _ : Algebra Γ(Y, W) Γ(Y', f ⁻¹ᵁ W) := (f.app W).hom.toAlgebra
  let _ : Algebra Γ(Y, W) Y'.functionField :=
    ((algebraMap Y.functionField Y'.functionField).comp (Y.germToFunctionField W).hom).toAlgebra
  have : IsScalarTower Γ(Y, W) Γ(Y', f ⁻¹ᵁ W) Y'.functionField := .of_algebraMap_eq fun a ↦ by
    have := congr($(germToFunctionField_functionFieldMap f W (f ⁻¹ᵁ W) le_rfl) a)
    rwa [← Scheme.Hom.app_eq_appLE] at this
  have : Algebra.IsIntegral Γ(Y, W) Γ(Y', f ⁻¹ᵁ W) :=
    Algebra.isIntegral_def.mpr (f.isIntegral_app W hW)
  have := functionField_isFractionRing_of_isAffineOpen Y' _ hW'
  have : IsIntegrallyClosed Γ(Y', f ⁻¹ᵁ W) :=
    (isNormal_iff_forall_affineOpen_normal Y').mp ‹_› ⟨_, hW'⟩ ‹_›
  have : IsIntegralClosure Γ(Y', f ⁻¹ᵁ W) Γ(Y, W) Y'.functionField :=
    IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have hE : Algebra.Etale Γ(Y, W) (integralClosure Γ(Y, W) Y'.functionField) :=
    (etale_fromNormalization_iff_isUnramifiedOver Y Y'.functionField).mp h W hW
  have : Algebra.Etale Γ(Y, W) Γ(Y', f ⁻¹ᵁ W) :=
    .of_equiv (IsIntegralClosure.equiv Γ(Y, W) (integralClosure Γ(Y, W) Y'.functionField)
      Y'.functionField Γ(Y', f ⁻¹ᵁ W))
  exact RingHom.etale_algebraMap.mpr this

/-- I.10.4 (ii), transitivity, in SGA's form with `Y'` integral over `Y`: let `Y` be a normal
integral scheme, `Y'` a normal integral scheme, integral and dominant over `Y`, whose function
field `L` is unramified over `Y`, and `M` an extension of `L` unramified over `Y'`. Then `M` is
unramified over `Y`. (SGA does not ask that `Y'` be integral over `Y`; without it the statement
is false, see `isUnramifiedOverScheme_trans`.) -/
theorem isUnramifiedOverScheme_trans_of_isIntegralHom [IsNormal Y]
    (hL : letI := functionFieldAlgebra f; IsUnramifiedOverScheme Y Y'.functionField)
    (M : Type u) [Field M] [Algebra Y'.functionField M] (h : IsUnramifiedOverScheme Y' M) :
    letI := ((algebraMap Y'.functionField M).comp (functionFieldMap f).hom).toAlgebra
    IsUnramifiedOverScheme Y M := by
  let := functionFieldAlgebra f
  have := etale_of_isIntegralHom_of_etale_fromNormalization f
    ((isUnramifiedOverScheme_iff_etale Y Y'.functionField).mp hL)
  exact isUnramifiedOverScheme_trans f M h

end IntegralDominant

section TransitivityNormalization

variable (Y : Scheme.{u}) [IsIntegral Y] [IsNormal Y] (L : Type u) [Field L]
  [Algebra Y.functionField L] (M : Type u) [Field M]
  [Algebra (fromSpecFunctionFieldExtension Y L).normalization.functionField M]

/-- I.10.4 (ii), transitivity, for the normalization: let `L` be an extension of the function
field `K` of the normal integral scheme `Y`, unramified over `Y`, let `Y'` be the normalization of
`Y` in `L` (whose function field is `L`, `nonempty_functionField_normalization_algEquiv`), and `M`
an extension of `K(Y')` unramified over `Y'`. Then `M` is unramified over `Y`. -/
theorem isUnramifiedOverScheme_trans_normalization (hL : IsUnramifiedOverScheme Y L)
    (h : IsUnramifiedOverScheme (fromSpecFunctionFieldExtension Y L).normalization M) :
    letI := ((algebraMap (fromSpecFunctionFieldExtension Y L).normalization.functionField M).comp
      (functionFieldMap (fromSpecFunctionFieldExtension Y L).fromNormalization).hom).toAlgebra
    IsUnramifiedOverScheme Y M := by
  have := (isUnramifiedOverScheme_iff_etale Y L).mp hL
  exact isUnramifiedOverScheme_trans (fromSpecFunctionFieldExtension Y L).fromNormalization M h

end TransitivityNormalization

section Translation

variable {Y Y' : Scheme.{u}} [IsIntegral Y] [IsIntegral Y'] (g : Y' ⟶ Y) [IsDominant g]
  [IsNormal Y'] (L : Type u)

/-- I.10.4 (iii), I.10.5, in terms of étale normalizations and for any integral algebra: let
`g : Y' ⟶ Y` be a dominant morphism of integral schemes with `Y'` normal, and `L` an integral
`K(Y)`-algebra (for instance a finite product of finite extensions) such that the normalization of
`Y` in `L` is étale over `Y`. Then the normalization of `Y'` in `K(Y') ⊗_{K(Y)} L` is étale over
`Y'`. Over affine opens `W' ⊆ g⁻¹(W)` it is `Γ(Y', W') ⊗_{Γ(Y, W)} Ā`, with `Ā` the normalization
of `Γ(Y, W)` in `L` (`exists_integralClosure_tensorProduct_algEquiv`). -/
theorem etale_fromNormalization_tensorProduct [CommRing L] [Algebra Y.functionField L]
    [Algebra.IsIntegral Y.functionField L]
    (h : Etale (fromSpecFunctionFieldExtension Y L).fromNormalization) :
    letI := functionFieldAlgebra g
    Etale (fromSpecFunctionFieldExtension Y'
      (Y'.functionField ⊗[Y.functionField] L)).fromNormalization := by
  let := functionFieldAlgebra g
  refine etale_fromNormalization_of_forall_exists_isUnramifiedOver Y' _ fun y' ↦ ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g y')) isOpen_univ
  obtain ⟨_, ⟨W', hW', rfl⟩, hyW', hle : W' ≤ g ⁻¹ᵁ W⟩ :=
    Y'.isBasis_affineOpens.exists_subset_of_mem_open (show y' ∈ g ⁻¹ᵁ W from hyW)
      (g ⁻¹ᵁ W).isOpen
  refine ⟨W', hW', hyW', ?_⟩
  have : Nonempty W := ⟨⟨_, hyW⟩⟩
  have : Nonempty W' := ⟨⟨_, hyW'⟩⟩
  let _ : Algebra Γ(Y, W) Γ(Y', W') := (g.appLE W W' hle).hom.toAlgebra
  let _ : Algebra Γ(Y, W) Y'.functionField :=
    ((algebraMap Y.functionField Y'.functionField).comp
      (algebraMap Γ(Y, W) Y.functionField)).toAlgebra
  have : IsScalarTower Γ(Y, W) Y.functionField Y'.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(Y, W) Γ(Y', W') Y'.functionField := .of_algebraMap_eq fun a ↦
    congr($(germToFunctionField_functionFieldMap g W W' hle) a)
  let _ : Algebra Γ(Y, W) L :=
    ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
  have : IsScalarTower Γ(Y, W) Y.functionField L := .of_algebraMap_eq fun _ ↦ rfl
  have := functionField_isFractionRing_of_isAffineOpen Y W hW
  have := functionField_isFractionRing_of_isAffineOpen Y' W' hW'
  have : IsIntegrallyClosed Γ(Y', W') :=
    (isNormal_iff_forall_affineOpen_normal Y').mp ‹_› ⟨W', hW'⟩ ‹_›
  have hinst : ((algebraMap Y'.functionField (Y'.functionField ⊗[Y.functionField] L)).comp
      (Y'.germToFunctionField W').hom).toAlgebra =
        (inferInstance : Algebra Γ(Y', W') (Y'.functionField ⊗[Y.functionField] L)) :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [hinst]
  exact isUnramifiedOver_tensorProduct Γ(Y, W) Γ(Y', W') Y.functionField Y'.functionField L
    ((etale_fromNormalization_iff_isUnramifiedOver Y L).mp h W hW)

/-- I.10.4 (iii), translation: let `Y'` be a normal integral scheme dominating the normal integral
scheme `Y`, with function fields `K'/K`, and `L` an algebraic extension of `K` unramified over
`Y`. Then `K' ⊗_K L` is unramified over `Y'`. (SGA writes `L ⊗_K K'`. By I.10.5 the normalization
of `Y'` in it is, over affine opens `W' ⊆ g⁻¹(W)`, the base change of the normalization of `Y` in
`L`: `exists_integralClosure_tensorProduct_algEquiv`.) -/
theorem isUnramifiedOverScheme_tensorProduct [IsNormal Y] [Field L] [Algebra Y.functionField L]
    [Algebra.IsAlgebraic Y.functionField L] (h : IsUnramifiedOverScheme Y L) :
    letI := functionFieldAlgebra g
    IsUnramifiedOverScheme Y' (Y'.functionField ⊗[Y.functionField] L) := by
  let := functionFieldAlgebra g
  have : Algebra.IsIntegral Y.functionField L := Algebra.IsAlgebraic.isIntegral
  have := etale_fromNormalization_tensorProduct g L ((isUnramifiedOverScheme_iff_etale Y L).mp h)
  exact (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr
    ⟨inferInstance, inferInstance⟩

/-- I.10.6: let `Y'` be a normal integral scheme dominating the normal integral scheme `Y`, with
function fields `K'/K`, `L` an algebraic extension of `K` unramified over `Y`, and `L₁` a
*compositum* of `L/K` and `K'/K`: an extension of `K'` with a `K`-homomorphism `ι : L → L₁`
whose image generates `L₁` over `K'`. Then `L₁` is unramified over `Y'`. (The affine supplement
`Ā' = A'[Ā]` is `integralClosure_eq_adjoin_of_etale`.) -/
theorem isUnramifiedOverScheme_of_adjoin_eq_top [IsNormal Y] [Field L] [Algebra Y.functionField L]
    [Algebra.IsAlgebraic Y.functionField L] (L₁ : Type u) [Field L₁] [Algebra Y'.functionField L₁]
    (ι : L →+* L₁)
    (hι : ι.comp (algebraMap Y.functionField L) =
      (algebraMap Y'.functionField L₁).comp (functionFieldMap g).hom)
    (hgen : Algebra.adjoin Y'.functionField (Set.range ι) = ⊤)
    (h : IsUnramifiedOverScheme Y L) : IsUnramifiedOverScheme Y' L₁ := by
  have : Algebra.IsIntegral Y.functionField L := Algebra.IsAlgebraic.isIntegral
  refine (isUnramifiedOverScheme_iff_etale Y' L₁).mpr
    (etale_fromNormalization_of_forall_exists_isUnramifiedOver Y' _ fun y' ↦ ?_)
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g y')) isOpen_univ
  obtain ⟨_, ⟨W', hW', rfl⟩, hyW', hle : W' ≤ g ⁻¹ᵁ W⟩ :=
    Y'.isBasis_affineOpens.exists_subset_of_mem_open (show y' ∈ g ⁻¹ᵁ W from hyW)
      (g ⁻¹ᵁ W).isOpen
  refine ⟨W', hW', hyW', ?_⟩
  have : Nonempty W := ⟨⟨_, hyW⟩⟩
  have : Nonempty W' := ⟨⟨_, hyW'⟩⟩
  let _ : Algebra Γ(Y, W) Γ(Y', W') := (g.appLE W W' hle).hom.toAlgebra
  let _ : Algebra Γ(Y, W) L :=
    ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
  have : IsScalarTower Γ(Y, W) Y.functionField L := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra Γ(Y', W') L₁ :=
    ((algebraMap Y'.functionField L₁).comp (Y'.germToFunctionField W').hom).toAlgebra
  have : IsScalarTower Γ(Y', W') Y'.functionField L₁ := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra Γ(Y, W) L₁ :=
    ((algebraMap Γ(Y', W') L₁).comp (algebraMap Γ(Y, W) Γ(Y', W'))).toAlgebra
  have : IsScalarTower Γ(Y, W) Γ(Y', W') L₁ := .of_algebraMap_eq fun _ ↦ rfl
  have := functionField_isFractionRing_of_isAffineOpen Y W hW
  have := functionField_isFractionRing_of_isAffineOpen Y' W' hW'
  have : IsIntegrallyClosed Γ(Y', W') :=
    (isNormal_iff_forall_affineOpen_normal Y').mp ‹_› ⟨W', hW'⟩ ‹_›
  have : Algebra.Etale Γ(Y, W) (integralClosure Γ(Y, W) L) :=
    (etale_fromNormalization_iff_isUnramifiedOver Y L).mp
      ((isUnramifiedOverScheme_iff_etale Y L).mp h) W hW
  -- `ι` is compatible with the structure maps from `Γ(Y, W)`
  have hιA (a : Γ(Y, W)) : ι (algebraMap Γ(Y, W) L a) = algebraMap Γ(Y, W) L₁ a := by
    have h₁ := congr($hι (Y.germToFunctionField W a))
    have h₂ := congr($(germToFunctionField_functionFieldMap g W W' hle) a)
    exact h₁.trans (congrArg (algebraMap Y'.functionField L₁) h₂)
  let ι' : integralClosure Γ(Y, W) L →ₐ[Γ(Y, W)] L₁ :=
    { ι.comp (algebraMap (integralClosure Γ(Y, W) L) L) with commutes' := hιA }
  refine (integralClosure_eq_adjoin_of_etale Γ(Y, W) Γ(Y', W') (integralClosure Γ(Y, W) L)
    Y'.functionField L₁ ι' ?_).2
  rw [eq_top_iff, ← hgen]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨l, rfl⟩
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors Γ(Y, W)) l (Algebra.IsIntegral.isIntegral (R := Y.functionField) l)
  set c : Y'.functionField := (functionFieldMap g).hom (algebraMap Γ(Y, W) Y.functionField m)
  have hc : c ≠ 0 := by
    refine (map_ne_zero_iff _ (functionFieldMap g).hom.injective).mpr ?_
    exact (map_ne_zero_iff _ (IsFractionRing.injective Γ(Y, W) Y.functionField)).mpr
      (nonZeroDivisors.ne_zero m.2)
  have h₁ : ι' ⟨m • l, hm⟩ = algebraMap Y'.functionField L₁ c * ι l := by
    change ι (m • l) = _
    rw [Submonoid.smul_def, Algebra.smul_def, map_mul]
    exact congrArg (· * ι l) congr($hι (algebraMap Γ(Y, W) Y.functionField m))
  have h₂ : ι l = algebraMap Y'.functionField L₁ c⁻¹ * ι' ⟨m • l, hm⟩ := by
    rw [h₁, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [SetLike.mem_coe, h₂]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Set.mem_range_self _))

end Translation

section Products

variable {ι : Type u} [Finite ι] (A : Type u) [CommRing A] (L : ι → Type u)
  [∀ i, CommRing (L i)] [∀ i, Algebra A (L i)]

/-- I.10.3, finite products (affine form): a finite product `∏ L_i` of `A`-algebras is unramified
over `A` iff every `L_i` is. -/
theorem isUnramifiedOver_pi_iff :
    IsUnramifiedOver A (Π i, L i) ↔ ∀ i, IsUnramifiedOver A (L i) := by
  classical
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have : Algebra.Etale A (integralClosure A (Π i, L i)) := h
    have : Algebra.Etale A (Π i, integralClosure A (L i)) :=
      .of_equiv (_root_.integralClosurePiEquiv A L)
    let _ : Algebra (Π i, integralClosure A (L i)) (integralClosure A (L j)) :=
      (Pi.evalRingHom (fun i ↦ integralClosure A (L i)) j).toAlgebra
    have : IsScalarTower A (Π i, integralClosure A (L i)) (integralClosure A (L j)) :=
      .of_algebraMap_eq fun _ ↦ rfl
    have : IsLocalization.Away (Pi.single j 1 : Π i, integralClosure A (L i))
        (integralClosure A (L j)) :=
      IsLocalization.away_of_isIdempotentElem_of_mul
        (by rw [IsIdempotentElem, ← Pi.single_mul, mul_one])
        (fun x y ↦ by
          change x j = y j ↔ _
          refine ⟨fun hxy ↦ funext fun i ↦ ?_, fun hxy ↦ by simpa using congrFun hxy j⟩
          by_cases hij : i = j
          · subst hij
            simp [hxy]
          · simp [Pi.single_eq_of_ne hij])
        (Function.surjective_eval j)
    have : Algebra.Etale (Π i, integralClosure A (L i)) (integralClosure A (L j)) :=
      .of_isLocalizationAway (Pi.single j 1)
    exact Algebra.Etale.comp A (Π i, integralClosure A (L i)) (integralClosure A (L j))
  · have (i : ι) : Algebra.Etale A (integralClosure A (L i)) := h i
    exact Algebra.Etale.of_equiv (_root_.integralClosurePiEquiv A L).symm

end Products

section ProductsScheme

variable (Y : Scheme.{u}) [IsIntegral Y] {ι : Type u} [Finite ι] (L : ι → Type u)
  [∀ i, CommRing (L i)] [∀ i, Algebra Y.functionField (L i)]

/-- I.10.3, finite products: the normalization of the integral scheme `Y` in a finite product
`∏ L_i` of `K(Y)`-algebras is étale over `Y` iff the normalization of `Y` in each `L_i` is. (SGA's
extensions unramified over `Y` are the finite products of finite separable field extensions with
this property.) -/
theorem etale_fromNormalization_pi_iff :
    Etale (fromSpecFunctionFieldExtension Y (Π i, L i)).fromNormalization ↔
      ∀ i, Etale (fromSpecFunctionFieldExtension Y (L i)).fromNormalization := by
  simp_rw [etale_fromNormalization_iff_isUnramifiedOver]
  refine ⟨fun h i W hW _ ↦ ?_, fun h W hW _ ↦ ?_⟩
  · let _ (i : ι) : Algebra Γ(Y, W) (L i) :=
      ((algebraMap Y.functionField (L i)).comp (Y.germToFunctionField W).hom).toAlgebra
    have hinst : ((algebraMap Y.functionField (Π i, L i)).comp
        (Y.germToFunctionField W).hom).toAlgebra =
          (inferInstance : Algebra Γ(Y, W) (Π i, L i)) :=
      Algebra.algebra_ext _ _ fun _ ↦ rfl
    have h' := h W hW
    rw [hinst] at h'
    exact (isUnramifiedOver_pi_iff Γ(Y, W) L).mp h' i
  · let _ (i : ι) : Algebra Γ(Y, W) (L i) :=
      ((algebraMap Y.functionField (L i)).comp (Y.germToFunctionField W).hom).toAlgebra
    have hinst : ((algebraMap Y.functionField (Π i, L i)).comp
        (Y.germToFunctionField W).hom).toAlgebra =
          (inferInstance : Algebra Γ(Y, W) (Π i, L i)) :=
      Algebra.algebra_ext _ _ fun _ ↦ rfl
    rw [hinst]
    exact (isUnramifiedOver_pi_iff Γ(Y, W) L).mpr fun i ↦ h i W hW

/-- I.10.3, finite products: over a normal integral scheme `Y`, a finite product of extensions
of `K(Y)` unramified over `Y` is unramified over `Y`. -/
theorem isUnramifiedOverScheme_pi [IsNormal Y] (F : ι → Type u) [∀ i, Field (F i)]
    [∀ i, Algebra Y.functionField (F i)] (h : ∀ i, IsUnramifiedOverScheme Y (F i)) :
    IsUnramifiedOverScheme Y (Π i, F i) := by
  have := (etale_fromNormalization_pi_iff Y F).mpr fun i ↦
    (isUnramifiedOverScheme_iff_etale Y (F i)).mp (h i)
  exact (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr
    ⟨inferInstance, inferInstance⟩

end ProductsScheme

end SGA.SGA1.ExposeI
