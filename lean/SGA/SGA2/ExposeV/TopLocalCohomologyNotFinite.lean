/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeV.LocalRingTopNonvanishing
import SGA.SGA2.ExposeV.LocalRingUpperVanishing
import SGA.SGA2.ExposeV.TopLocalCohomologyExactness
import SGA.SGA2.ExposeV.LocalCohomologyLinear

/-!
# SGA 2, end of III.3: `Hⁿ_𝔪(A)` is not of finite type

At the end of III.3, SGA gives as an example: for a noetherian local ring `A` of dimension `n > 0`, the module `Hⁿ_𝔪(A)`
is not of finite type. Here this is proved for every such `A` (`not_finite_topLocalCohomology`).

The proof. Choose `x ∈ 𝔪` outside every minimal prime of `A`. Then `A/xA` has dimension `n - 1`, so `Hⁿ_𝔪(A/xA) = 0`.
Also `Hⁿ⁺¹_𝔪` is zero on all modules. The exact sequences `0 → K → A → xA → 0` and `0 → xA → A → A/xA → 0` then show
that multiplication by `x` is onto on `Hⁿ_𝔪(A)` (`smul_surjective_topLocalCohomology`). If `Hⁿ_𝔪(A)` were of finite
type, Nakayama's lemma would make it zero. But it is not zero (V.3.1 (iii), `localRing_topLocalCohomology_nontrivial`).
-/

noncomputable section

universe u

open CategoryTheory Limits IsLocalRing
open scoped Pointwise

namespace SGA.SGA2.ExposeV

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- If `dim A > 0`, some element of the maximal ideal lies in no minimal prime of `A` (prime avoidance). -/
theorem exists_mem_maximalIdeal_notMem_minimalPrimes (h : 0 < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R, ∀ p ∈ minimalPrimes R, x ∉ p := by
  by_contra! hcon
  have hsub : ((maximalIdeal R : Ideal R) : Set R) ⊆ ⋃ p ∈ minimalPrimes R, (p : Set R) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := hcon x hx
    exact Set.mem_biUnion hp hxp
  have hmem : maximalIdeal R ∈ minimalPrimes R :=
    (Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite (minimalPrimes.finite_of_isNoetherianRing R)
      (maximalIdeal R) (maximalIdeal R) (fun p hp _ _ => hp.1.1) (maximalIdeal.isMaximal R).ne_top
      (maximalIdeal.isMaximal R).ne_top).mp hsub
  have h0 : (maximalIdeal R).height = 0 := Ideal.height_eq_zero_iff.mpr hmem
  have hd := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
  rw [h0] at hd
  rw [← hd] at h
  exact lt_irrefl _ h

/-- Let `n = dim A > 0` and let `x ∈ 𝔪` lie in no minimal prime. Then multiplication by `x` is onto on `Hⁿ_𝔪(A)`. -/
theorem smul_surjective_topLocalCohomology (n : ℕ) (hn : 0 < n) (hdim : ringKrullDim R = n) {x : R}
    (hx : x ∈ maximalIdeal R) (hxp : ∀ p ∈ minimalPrimes R, x ∉ p) :
    Function.Surjective
      (fun h : (_root_.localCohomology (maximalIdeal R) n).obj (ModuleCat.of R R) => x • h) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let H := _root_.localCohomology (maximalIdeal R) (m + 1)
  -- The ideal `xA`, the map `A → xA`, `a ↦ xa`, and the inclusion `xA → A`.
  let I : Submodule R R := x • (⊤ : Submodule R R)
  let p : R →ₗ[R] I :=
    LinearMap.codRestrict I (x • LinearMap.id) fun r => Submodule.smul_mem_pointwise_smul r x ⊤ trivial
  have hp : Function.Surjective p := by
    rintro ⟨y, hy⟩
    obtain ⟨r, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists y x ⊤).mp hy
    exact ⟨r, rfl⟩
  -- `Hⁿ(A) → Hⁿ(xA)` is onto, because `Hⁿ⁺¹` vanishes on the kernel.
  have he₁ : Epi (H.map (ModuleCat.ofHom p)) :=
    localCohomology_map_shortExact_epi (maximalIdeal R) (m + 1) p.shortComplexKer
      (LinearMap.shortExact_shortComplexKer hp)
      (localRing_localCohomology_isZero_of_gt (m + 1) hdim _ (m + 2) (by omega))
  -- `Hⁿ(xA) → Hⁿ(A)` is onto, because `Hⁿ(A/xA) = 0`.
  let S : ShortComplex (ModuleCat.{u} R) :=
    ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero
  have hS : S.ShortExact :=
    ModuleCat.shortComplex_shortExact S (LinearMap.exact_subtype_mkQ I) I.injective_subtype
      (Submodule.mkQ_surjective I)
  have hann : ∀ q ∈ (Module.annihilator R R).minimalPrimes, x ∉ q := by
    have : Module.annihilator R R = ⊥ :=
      Module.annihilator_eq_bot.mpr ((faithfulSMul_iff_algebraMap_injective R R).mpr fun {_ _} a ↦ a)
    rw [this]
    exact hxp
  have hdQ : Module.supportDim R (QuotSMulTop x R) = m := by
    apply ENat.WithBot.add_one_cancel.mp
    rw [Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal hann hx,
      Module.supportDim_self_eq_ringKrullDim, hdim]
    simp
  have hQ : IsZero (H.obj S.X₃) :=
    localRing_localCohomology_isZero_of_gt_moduleDim (ModuleCat.of R (QuotSMulTop x R)) m hdQ (m + 1)
      (by omega)
  have he₂ : Epi (H.map S.f) :=
    (localCohomology_map_shortExact_exact (maximalIdeal R) (m + 1) S hS).epi_f (hQ.eq_of_tgt _ _)
  -- The composite is multiplication by `x`.
  have hcomp : ModuleCat.ofHom p ≫ S.f = x • 𝟙 (ModuleCat.of R R) := by
    ext
    simp [S, p]
  have hmap : H.map (x • 𝟙 (ModuleCat.of R R)) = x • 𝟙 (H.obj (ModuleCat.of R R)) := by
    rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
  have he : Epi (x • 𝟙 (H.obj (ModuleCat.of R R))) := by
    rw [← hmap, ← hcomp, CategoryTheory.Functor.map_comp]
    exact epi_comp _ _
  intro h
  obtain ⟨h', hh'⟩ := (ModuleCat.epi_iff_surjective _).mp he h
  exact ⟨h', by simpa using hh'⟩

/-- End of III.3: if `A` is a noetherian local ring of dimension `n > 0`, then `Hⁿ_𝔪(A)` is not an `A`-module of finite
type. SGA gives this as an example; here `A` is any noetherian local ring. -/
theorem not_finite_topLocalCohomology (n : ℕ) (hn : 0 < n) (hdim : ringKrullDim R = n) :
    ¬ Module.Finite R ((_root_.localCohomology (maximalIdeal R) n).obj (ModuleCat.of R R)) := by
  intro hfin
  obtain ⟨x, hx, hxp⟩ :=
    exists_mem_maximalIdeal_notMem_minimalPrimes (R := R) (by rw [hdim]; exact_mod_cast hn)
  have hsurj := smul_surjective_topLocalCohomology n hn hdim hx hxp
  let H := (_root_.localCohomology (maximalIdeal R) n).obj (ModuleCat.of R R)
  have hle : (⊤ : Submodule R H) ≤ maximalIdeal R • ⊤ := by
    intro h _
    obtain ⟨h', rfl⟩ := hsurj h
    exact Submodule.smul_mem_smul hx Submodule.mem_top
  have hbot : (⊤ : Submodule R H) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) ⊤ (Module.finite_def.mp hfin) hle
      (maximalIdeal_le_jacobson ⊥)
  have hnt : Nontrivial H := localRing_topLocalCohomology_nontrivial n (ModuleCat.of R R)
    (by rw [Module.supportDim_self_eq_ringKrullDim, hdim])
  obtain ⟨a, b, hab⟩ := hnt
  have ha : a = 0 := (Submodule.eq_bot_iff _).mp hbot a Submodule.mem_top
  have hb : b = 0 := (Submodule.eq_bot_iff _).mp hbot b Submodule.mem_top
  exact hab (ha.trans hb.symm)

end SGA.SGA2.ExposeV
