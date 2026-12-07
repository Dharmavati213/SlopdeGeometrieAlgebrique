/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeV.LocalCohomologyFiniteLengthCriterion
import SGA.SGA2.ExposeV.ModuleDimensionVanishing
import SGA.SGA2.ExposeV.ModuleExtFinite
import SGA.SGA2.ExposeV.RegularLocalDimensionFormula

/-!
# SGA 2, Exposé VIII: local duality over a quotient of a regular local ring

SGA 2 VIII.2 uses the local duality theorem V.2.1 in the following form: over a regular local ring
`R` of dimension `d`, `H^j(M) = 0` if and only if `Ext^{d-j}_R(M, R) = 0`, for a finite module `M`.
This file is the only one of Exposé VIII that imports Exposés I–VII; the other files use results of
Exposés III–V (on `Ext` and on dimension) through it. It reads the statement above for the local
cohomology of a stalk: `S` is a local ring which is a quotient of a localization `R_q` of
a regular ring `R`, and `N` is the localization at `q` of a finite `R`-module `M`.

Local cohomology is Mathlib's `localCohomology`, `Ext` is Mathlib's `Ext R (ModuleCat R)`
(written `moduleExtValue` in Exposé V).
-/

universe u

open CategoryTheory Limits IsLocalRing
open SGA.SGA2.ExposeV

namespace SGA.SGA2.ExposeVIII

/-- A module object is zero exactly when its length is zero. -/
private lemma isZero_iff_length_eq_zero {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    IsZero M ↔ Module.length R M = 0 := by
  rw [ModuleCat.isZero_iff_subsingleton, Module.length_eq_zero_iff]

/-- Local duality (SGA 2 V.2.1) at a prime `q` of a regular ring `R`: for a local ring `S` which is
a quotient of `R_q`, a finite `R`-module `M` and an `S`-module `N` which is the localization of `M`
at `q`, `H^j_{𝔪_S}(N) = 0` if and only if `j > dim R_q` or `Ext^{dim R_q - j}_R(M, R)_q = 0`. -/
theorem isZero_localCohomology_iff_subsingleton_ext {R S : Type u} [CommRing R] [IsRegularRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S] (q : Ideal R) [q.IsPrime]
    (hq : q = (maximalIdeal S).under R)
    (hS : ∀ s : S, ∃ (r t : R), t ∉ q ∧ algebraMap R S t * s = algebraMap R S r)
    {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N] (f : M →ₗ[R] N) [hf : IsLocalizedModule q.primeCompl f]
    (d : ℕ) (hd : ringKrullDim (Localization.AtPrime q) = d) (j : ℕ) :
    IsZero ((localCohomology (maximalIdeal S) j).obj (ModuleCat.of S N)) ↔
      d < j ∨ Subsingleton (LocalizedModule q.primeCompl
        (moduleExtValue (ModuleCat.of R M) (ModuleCat.of R R) (d - j))) := by
  have hunit : ∀ t : q.primeCompl, IsUnit (algebraMap R S t) := by
    intro t
    by_contra hnu
    have hmem : (t : R) ∈ (maximalIdeal S).under R :=
      Ideal.mem_comap.mpr ((mem_maximalIdeal _).mpr hnu)
    rw [← hq] at hmem
    exact t.2 hmem
  let Rq := Localization.AtPrime q
  let σ : Rq →+* S := IsLocalization.lift (M := q.primeCompl) hunit
  have hσ : ∀ r : R, σ (algebraMap R Rq r) = algebraMap R S r := IsLocalization.lift_eq hunit
  have hσsurj : Function.Surjective σ := by
    intro s
    obtain ⟨r, t, ht, hs⟩ := hS s
    refine ⟨IsLocalization.mk' Rq r (⟨t, ht⟩ : q.primeCompl), ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    exact hs.symm
  let Mq := (ModuleCat.of R M).localizedModule q.primeCompl
  let g := (ModuleCat.of R M).localizedModuleMkLinearMap q.primeCompl
  have hg : IsLocalizedModule q.primeCompl g :=
    (ModuleCat.of R M).localizedModule_isLocalizedModule q.primeCompl
  let e₁ : Mq ≃ₗ[R] N := IsLocalizedModule.linearEquiv q.primeCompl g f
  have hsmul : ∀ (a : Rq) (m : Mq), e₁ (a • m) = σ a • e₁ m := by
    intro a m
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj q.primeCompl a
    refine IsLocalizedModule.smul_injective f s ?_
    have h1 : (s : R) • (a • m) = r • m := by
      rw [← algebraMap_smul Rq (s : R) (a • m), smul_smul, mul_comm, hrs, algebraMap_smul]
    have h2 : (s : R) • (σ a • e₁ m) = r • e₁ m := by
      rw [← algebraMap_smul S (s : R) (σ a • e₁ m), smul_smul, ← hσ, ← map_mul, mul_comm, hrs, hσ,
        algebraMap_smul]
    change (s : R) • e₁ (a • m) = (s : R) • (σ a • e₁ m)
    rw [h2, ← map_smul, h1, map_smul]
  let eN : (ModuleCat.restrictScalars σ).obj (ModuleCat.of S N) ≅ Mq :=
    (LinearEquiv.toModuleIso (X₁ := Mq) (X₂ := (ModuleCat.restrictScalars σ).obj (ModuleCat.of S N))
      { e₁ with map_smul' := hsmul }).symm
  have hfin : Module.Finite Rq Mq :=
    Module.Finite.of_isLocalizedModule q.primeCompl g
  -- pass from `S` to `R_q`
  have hpass : IsZero ((localCohomology (maximalIdeal S) j).obj (ModuleCat.of S N)) ↔
      IsZero ((localCohomology (maximalIdeal Rq) j).obj Mq) := by
    have e := localRing_localCohomologyScalarChangeIso σ hσsurj (ModuleCat.of S N) j
    have e' := (localCohomology (maximalIdeal Rq) j).mapIso eN
    rw [← (e.symm ≪≫ e').isZero_iff, ModuleCat.isZero_iff_subsingleton,
      ModuleCat.isZero_iff_subsingleton]
    exact Iff.rfl
  rw [hpass]
  by_cases hj : d < j
  · exact iff_of_true (regularLocal_localCohomology_isZero_of_gt d hd Mq j hj) (Or.inl hj)
  · rw [isZero_iff_length_eq_zero, regularLocal_localCohomology_length_eq_ext d hd j (d - j)
      (by omega) Mq, Module.length_eq_zero_iff,
      ← localizedModule_ext_ring_subsingleton_iff q.primeCompl (ModuleCat.of R M) (d - j)]
    exact (or_iff_right hj).symm

end SGA.SGA2.ExposeVIII
