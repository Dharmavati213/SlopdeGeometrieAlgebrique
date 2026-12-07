/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RiemannHigherGeneric
import SGA.SGA1.ExposeXII.RiemannHigherDescentAffine
import SGA.SGA1.ExposeXIII.KunnethCurveOpen

/-!
# Coverings that become algebraic on a generically finite extension

Let `T ⊆ C` be domains of finite type over `ℂ`, with `C` algebraic over `T`, and `E` a finite covering of
`T(ℂ)`. If the inverse image of `E` on `C(ℂ)` is algebraic, then `E` is algebraic over a dense basic open
subset of `T` (`RiemannHigher.isGenericallyAlgebraic_of_isAlgebraic`): a localization of `C` is finite over
a localization of `T`, and algebraicity descends along finite surjective morphisms
(`riemannExistenceFiniteDescent`).
-/

noncomputable section

open CategoryTheory Topology Opposite CommAlgCat TopCat.FiniteCovering

namespace SGA.SGA1.ExposeXII.RiemannHigher

/-- **Descent of algebraicity along generically finite dominant maps.** -/
theorem isGenericallyAlgebraic_of_isAlgebraic {T C : Type} [CommRing T] [IsDomain T] [Algebra ℂ T]
    [Algebra.FiniteType ℂ T] [CommRing C] [IsDomain C] [Algebra ℂ C] [Algebra.FiniteType ℂ C]
    [Algebra T C] [IsScalarTower ℂ T C] [Algebra.IsAlgebraic T C]
    (hinj : Function.Injective (algebraMap T C))
    (E : TopCat.FiniteCovering (TopCat.of (Points ℂ T)))
    (hE : (pointsFunctor ℂ C).essImage
      ((baseChange (pointsHom (IsScalarTower.toAlgHom ℂ T C))).obj E)) :
    IsGenericallyAlgebraic E := by
  have : FaithfulSMul T C := (faithfulSMul_iff_algebraMap_injective T C).mpr hinj
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℂ T
  have : CharZero T := charZero_of_injective_algebraMap (algebraMap ℂ T).injective
  have : Algebra.FiniteType T C := .of_restrictScalars_finiteType ℂ T C
  obtain ⟨f, hf, r, hr, H⟩ := ExposeXIII.exists_finite_etale_away (R := T) (S := C)
  let Cf := Localization.Away f
  let Rr := Localization.Away r
  let Sr := Localization.Away (algebraMap T Cf r)
  have hu : IsUnit (algebraMap T Sr r) := by
    rw [IsScalarTower.algebraMap_apply T Cf Sr]
    exact IsLocalization.Away.algebraMap_isUnit _
  let : Algebra Rr Sr := (IsLocalization.Away.lift r hu).toAlgebra
  have : IsScalarTower T Rr Sr := .of_algebraMap_eq fun x ↦
    (IsLocalization.Away.lift_eq r hu x).symm
  obtain ⟨hfin, -⟩ := H Rr Sr
  -- `T_r → (C_f)_r` is injective
  have hfC : Submonoid.powers f ≤ nonZeroDivisors C := powers_le_nonZeroDivisors_of_noZeroDivisors hf
  have hdCf : IsDomain Cf := IsLocalization.isDomain_localization hfC
  have hinjCf : Function.Injective (algebraMap T Cf) := by
    rw [IsScalarTower.algebraMap_eq T C Cf]
    exact (IsLocalization.injective Cf hfC).comp hinj
  have hr' : algebraMap T Cf r ≠ 0 := by
    rw [ne_eq, ← map_zero (algebraMap T Cf)]
    exact hinjCf.ne hr
  have hrC : Submonoid.powers (algebraMap T Cf r) ≤ nonZeroDivisors Cf :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hr'
  have hinjSr : Function.Injective (algebraMap T Sr) := by
    rw [IsScalarTower.algebraMap_eq T Cf Sr]
    exact (IsLocalization.injective Sr hrC).comp hinjCf
  have hinjR : Function.Injective (algebraMap Rr Sr) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) x
    have h₁ : algebraMap Rr Sr (algebraMap T Rr a) = 0 := by
      have h₂ := IsLocalization.mk'_spec Rr a s
      rw [← h₂, map_mul, hx, zero_mul]
    rw [← IsScalarTower.algebraMap_apply] at h₁
    have h₃ : a = 0 := hinjSr (h₁.trans (map_zero _).symm)
    subst h₃
    exact IsLocalization.mk'_zero s
  have : IsScalarTower ℂ Rr Sr := .of_algebraMap_eq fun c ↦ by
    have e₁ : algebraMap ℂ Rr c = algebraMap T Rr (algebraMap ℂ T c) :=
      IsScalarTower.algebraMap_apply ℂ T Rr c
    have e₂ : algebraMap ℂ Sr c = algebraMap Cf Sr (algebraMap ℂ Cf c) :=
      IsScalarTower.algebraMap_apply ℂ Cf Sr c
    have e₃ : algebraMap ℂ Cf c = algebraMap T Cf (algebraMap ℂ T c) :=
      IsScalarTower.algebraMap_apply ℂ T Cf c
    rw [e₁, e₂, e₃, ← IsScalarTower.algebraMap_apply T Rr Sr]
    exact (IsScalarTower.algebraMap_apply T Cf Sr _).symm
  let φ : Rr →ₐ[ℂ] Sr := IsScalarTower.toAlgHom ℂ Rr Sr
  let ψ : C →ₐ[ℂ] Sr := (IsScalarTower.toAlgHom ℂ Cf Sr).comp (IsScalarTower.toAlgHom ℂ C Cf)
  have : Algebra.FiniteType ℂ Rr := inferInstance
  have : Algebra.FiniteType ℂ Sr := inferInstance
  refine ⟨r, mem_nonZeroDivisors_of_ne_zero hr, ?_⟩
  refine riemannExistenceFiniteDescent Rr Sr φ ?_ hinjR _ ?_
  · exact RingHom.finite_algebraMap.mpr hfin
  · refine Functor.essImage.ofIso ?_ (mem_essImage_baseChange ψ hE)
    refine (baseChangeCompIso _ _ (pointsHom (ψ.comp (IsScalarTower.toAlgHom ℂ T C))) rfl E).symm ≪≫
      baseChangeCompIso _ _ _ ?_ E
    refine (pointsHom_comp _ _).trans (congrArg pointsHom (AlgHom.ext fun t ↦ ?_))
    change algebraMap Rr Sr (algebraMap T Rr t) = algebraMap Cf Sr (algebraMap C Cf
      (algebraMap T C t))
    refine (IsScalarTower.algebraMap_apply T Rr Sr t).symm.trans
      ((IsScalarTower.algebraMap_apply T Cf Sr t).trans ?_)
    exact congrArg (algebraMap Cf Sr) (IsScalarTower.algebraMap_apply T C Cf t)

end SGA.SGA1.ExposeXII.RiemannHigher
