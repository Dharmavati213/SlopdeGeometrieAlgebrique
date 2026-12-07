/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.CodimOne
import SGA.SGA2.ExposeVIII.DualFiniteness
import StacksFrontier.RingTheory.LocalCohomology.DimensionVanishing.SupportReduction

/-!
# SGA 2, Exposé VIII, 2.1 on an affine chart

Let `X` be locally noetherian, `U ⊆ X` open, `F` coherent, and let `V` be an affine open whose ring
is a quotient of a regular ring. Suppose that `H^{i-1}(F_x) = 0` at the points `x ∈ U` with
`c(x) = 1` (condition c) of SGA 2 VIII.2.2). Then the local cohomology module `H^i_I(Γ(V, F))` is
finite over `Γ(V, 𝒪_X)`, where `I` is any ideal which defines the closed subset `V ∖ U` of `V`
(`finite_localCohomologyModule_sections`).

This is VIII.2.1 (and VIII.2.2) on `V`, for the module of local cohomology instead of the sheaf
`ℋⁱ_Y(F)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open SGA.SGA2.ExposeV (moduleExtValue)

attribute [local instance 10000] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeVIII

/-- The support of `Ext^q(M, R)` is contained in the support of `M`. -/
theorem mem_support_of_mem_support_ext {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (q : ℕ) (w : PrimeSpectrum R)
    (hw : w ∈ Module.support R (moduleExtValue M (ModuleCat.of R R) q)) :
    w ∈ Module.support R M := by
  by_contra hM
  have hsub : Subsingleton (LocalizedModule w.asIdeal.primeCompl M) :=
    not_nontrivial_iff_subsingleton.mp fun h => hM (Module.mem_support_iff.mpr h)
  let Mw := M.localizedModule w.asIdeal.primeCompl
  have hg : IsLocalizedModule w.asIdeal.primeCompl
      (M.localizedModuleMkLinearMap w.asIdeal.primeCompl) :=
    M.localizedModule_isLocalizedModule w.asIdeal.primeCompl
  have hsub' : Subsingleton Mw := (IsLocalizedModule.iso w.asIdeal.primeCompl
    (M.localizedModuleMkLinearMap w.asIdeal.primeCompl)).symm.toEquiv.subsingleton
  have : HasProjectiveDimensionLT Mw 0 :=
    (hasProjectiveDimensionLT_zero_iff_isZero Mw).mpr (ModuleCat.isZero_of_subsingleton Mw)
  have hz := (SGA.SGA2.ExposeIII.isZero_moduleExt_iff_subsingleton_ext Mw
    (ModuleCat.of (Localization w.asIdeal.primeCompl) (Localization w.asIdeal.primeCompl)) q).mpr
    (HasProjectiveDimensionLT.subsingleton Mw 0 q (Nat.zero_le q) _)
  have h0 := (SGA.SGA2.ExposeV.localizedModule_ext_ring_subsingleton_iff w.asIdeal.primeCompl M
    q).mpr (ModuleCat.subsingleton_of_isZero hz)
  exact not_subsingleton_iff_nontrivial.mpr (Module.mem_support_iff.mp hw) h0

variable {X : Scheme.{u}} {V : X.Opens}

/-- The prime of `R` at `x ∈ V` is the inverse image of the prime of `Γ(V, 𝒪_X)` at `x`. -/
theorem chartPrime_eq_comap_primeIdealOf (hV : IsAffineOpen V) {R : Type u} [CommRing R]
    (π : R →+* Γ(X, V)) (x : X) (hx : x ∈ V) :
    chartPrime π x hx = (hV.primeIdealOf ⟨x, hx⟩).asIdeal.comap π := by
  rw [hV.primeIdealOf_eq_map_closedPoint ⟨x, hx⟩]
  rfl

/-- On a chart, a point whose prime is contained in the prime of `y` specializes to `y`. -/
theorem specializes_of_chartPrime_le (hV : IsAffineOpen V) {R : Type u} [CommRing R]
    (π : R →+* Γ(X, V)) (hπ : Function.Surjective π) {x y : X} (hx : x ∈ V) (hy : y ∈ V)
    (h : chartPrime π x hx ≤ chartPrime π y hy) : x ⤳ y := by
  rw [chartPrime_eq_comap_primeIdealOf hV, chartPrime_eq_comap_primeIdealOf hV] at h
  have hle : hV.primeIdealOf ⟨x, hx⟩ ≤ hV.primeIdealOf ⟨y, hy⟩ :=
    (Ideal.comap_le_comap_iff_of_surjective π hπ _ _).mp h
  have hs := ((PrimeSpectrum.le_iff_specializes _ _).mp hle).map hV.fromSpec.continuous
  have hx' := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  have hy' := hV.fromSpec_primeIdealOf ⟨y, hy⟩
  have hs' : hV.fromSpec (hV.primeIdealOf ⟨x, hx⟩) ⤳ hV.fromSpec (hV.primeIdealOf ⟨y, hy⟩) := hs
  rwa [hx', hy'] at hs'

/-- The point of `V` which corresponds to a prime of `R` that contains the kernel of a surjection
`π : R → Γ(V, 𝒪_X)`. -/
theorem exists_chartPrime_eq (hV : IsAffineOpen V) {R : Type u} [CommRing R] (π : R →+* Γ(X, V))
    (hπ : Function.Surjective π) (w : Ideal R) [hw : w.IsPrime] (hker : RingHom.ker π ≤ w) :
    ∃ (x : X) (hx : x ∈ V), chartPrime π x hx = w := by
  have hP : (w.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ hker
  let y : PrimeSpectrum Γ(X, V) := ⟨w.map π, hP⟩
  let v := hV.isoSpec.inv y
  have hv : hV.primeIdealOf v = y := by
    change hV.isoSpec.hom (hV.isoSpec.inv y) = y
    exact Scheme.inv_hom_apply hV.isoSpec y
  refine ⟨v.1, v.2, ?_⟩
  rw [chartPrime_eq_comap_primeIdealOf hV]
  change (hV.primeIdealOf v).asIdeal.comap π = w
  rw [hv]
  change (w.map π).comap π = w
  rw [Ideal.comap_map_of_surjective π hπ, sup_eq_left]
  exact hker

/-- **SGA 2 VIII.2.1 on a chart**, over the regular ring. Let `V` be an affine open with a
surjection `π : R → Γ(V, 𝒪_X)`, `R = ULift B` regular, and `I` an ideal of `Γ(V, 𝒪_X)` whose zero
locus is `V ∖ U`. If `H^{i-1}(F_x) = 0` at the points `x ∈ U` with `c(x) = 1`, `i ≥ 1`, then
`H^i_{π⁻¹I}(Γ(V, F))` is a finite `R`-module. -/
theorem finite_localCohomologyModule_chartModule [IsLocallyNoetherian X] (U : X.Opens)
    (F : X.Modules) [F.IsCoherent] (i : ℕ) (hi : 1 ≤ i)
    (hc : ∀ x ∈ U, codimInClosure (U : Set X)ᶜ x = 1 →
      IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) (i - 1)).obj
        (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x))))
    (hV : IsAffineOpen V) {B : Type u} [CommRing B] [IsRegularRing (ULift.{0} B)]
    (π : ULift.{0} B →+* Γ(X, V)) (hπ : Function.Surjective π) (I : Ideal Γ(X, V))
    (hI : ∀ (x : X) (hx : x ∈ V), x ∈ U ↔ ¬ I ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal) :
    Module.Finite (ULift.{0} B) (Stacks.LocalCohomology.localCohomologyModule (ULift.{0} B)
      (I.comap π) (IsNoetherian.noetherian _) (chartModule π F) i) := by
  have hfin := chartModule_finite π hπ hV F
  -- membership in `U`, on the primes of `R`
  have hmem : ∀ (x : X) (hx : x ∈ V), x ∈ U ↔ ¬ I.comap π ≤ chartPrime π x hx := by
    intro x hx
    rw [hI x hx, chartPrime_eq_comap_primeIdealOf hV,
      Ideal.comap_le_comap_iff_of_surjective π hπ]
  refine finite_localCohomologyModule_of_forall_height_ne (I.comap π) (chartModule π F) i
    fun q w hw hIw z hwz hIz hz => ?_
  -- the points of `V` that correspond to `w` and `z`
  have hker : RingHom.ker π ≤ w.asIdeal := by
    have hwM := mem_support_of_mem_support_ext (chartModule π F) q w hw
    refine le_trans (fun r hr => ?_) (Module.mem_support_iff_of_finite.mp hwM)
    refine Module.mem_annihilator.mpr fun m => ?_
    change π r • (show Γ(F, V) from m) = 0
    rw [RingHom.mem_ker.mp hr, zero_smul]
  obtain ⟨x, hxV, hx⟩ := exists_chartPrime_eq hV π hπ w.asIdeal hker
  obtain ⟨y, hyV, hy⟩ := exists_chartPrime_eq hV π hπ z.asIdeal (hker.trans hwz)
  have hxU : x ∈ U := (hmem x hxV).mpr (by rw [hx]; exact hIw)
  have hyU : y ∉ U := fun h => (hmem y hyV).mp h (by rw [hy]; exact hIz)
  have hxy : x ⤳ y := specializes_of_chartPrime_le hV π hπ hxV hyV (by rw [hx, hy]; exact hwz)
  have he : ringKrullDim (Localization.AtPrime (chartPrime π y hyV)) =
      ((q + i : ℕ) : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (chartPrime π y hyV), hy, hz]
    rfl
  have h0 := subsingleton_ext_of_codimInClosure_eq_one U F i hi hc hV π hπ hxU hyU hxy hxV hyV
    (q + i) he (by omega)
  rw [show q + i - i = q by omega] at h0
  have hw' : (⟨chartPrime π x hxV, inferInstance⟩ : PrimeSpectrum (ULift.{0} B)) ∈
      Module.support (ULift.{0} B) (moduleExtValue (chartModule π F)
        (ModuleCat.of (ULift.{0} B) (ULift.{0} B)) q) := by
    have hwx : (⟨chartPrime π x hxV, inferInstance⟩ : PrimeSpectrum (ULift.{0} B)) = w :=
      PrimeSpectrum.ext hx
    rw [hwx]; exact hw
  exact not_subsingleton_iff_nontrivial.mpr (Module.mem_support_iff.mp hw') h0

end SGA.SGA2.ExposeVIII
