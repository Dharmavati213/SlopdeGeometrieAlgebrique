/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.AuslanderBuchsbaum
import SGA.Foundations.CommAlg.DepthStacks
import SGA.Foundations.CommAlg.FlatDepth
import SGA.Foundations.CommAlg.RegularLocalRing
import StacksFrontier.RingTheory.Depth.AlgebraMap
import StacksFrontier.RingTheory.Depth.ShortExact
import StacksFrontier.RingTheory.Flat.DegreewiseChase
import StacksFrontier.RingTheory.Flat.LocalCriteria.FibreCriteria

/-!
# Depth on the fibre and syzygies

Let `A → B` be a local homomorphism of noetherian local rings whose fibre `B/𝔪_A B` is regular of
dimension `r`. The *fibre depth* of a `B`-module `M` is the depth of `M/𝔪_A M`.

* `add_one_le_fibreDepth_of_exact`: if `0 → K → E → M → 0` is exact, `E` is finite free and `M` is
  flat over `A`, then the fibre depth of `K` is one more than that of `M`, up to the bound `r`.
* `free_of_le_fibreDepth`: a finite `B`-module that is flat over `A` and has fibre depth `r` is free.

These two facts are used in `RelativeDepthVanishing` to prove SGA 2 XII.1.5.
-/

universe u

open IsLocalRing RingTheory.Sequence

namespace SGA.SGA2.ExposeXII

variable (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]

/-- The ideal `𝔪_A B` of `B`. -/
abbrev fibreIdeal : Ideal B := (maximalIdeal A).map (algebraMap A B)

/-- The depth of the `B`-module `M/𝔪_A M`. -/
noncomputable def fibreDepth (M : Type u) [AddCommGroup M] [Module B M] : ℕ∞ :=
  Module.depth B (maximalIdeal B) (M ⧸ (fibreIdeal A B • (⊤ : Submodule B M)))

variable {A B}

theorem fibreDepth_congr {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (e : M ≃ₗ[B] N) : fibreDepth A B M = fibreDepth A B N := by
  refine Module.depth_eq_depth_of_linearEquiv _ (Submodule.Quotient.equiv _ _ e ?_)
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

section

variable {K E M : Type u} [AddCommGroup K] [AddCommGroup E] [AddCommGroup M] [Module B K]
  [Module B E] [Module B M] {f : K →ₗ[B] E} {g : E →ₗ[B] M}

omit [IsLocalRing B] in
/-- If `0 → K → E → M → 0` is exact and `M` is flat over `A`, then `K ∩ 𝔪E = 𝔪K`, `𝔪 = 𝔪_A`. -/
theorem mem_fibreIdeal_smul_top_of_flat [Module A M] [IsScalarTower A B M] [Module.Flat A M]
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) (x : K)
    (hx : f x ∈ fibreIdeal A B • (⊤ : Submodule B E)) :
    x ∈ fibreIdeal A B • (⊤ : Submodule B K) := by
  classical
  let : Module A E := Module.compHom E (algebraMap A B)
  have : IsScalarTower A B E := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module A K := Module.compHom K (algebraMap A B)
  have : IsScalarTower A B K := .of_algebraMap_smul fun _ _ ↦ rfl
  -- write `f x` as a combination of elements of `E` with coefficients in `𝔪_A`
  obtain ⟨ι, hι, a, e, ha, hsum⟩ : ∃ (ι : Type u) (_ : Fintype ι) (a : ι → A) (e : ι → E),
      (∀ i, a i ∈ maximalIdeal A) ∧ ∑ i, a i • e i = f x := by
    have hx' : f x ∈ maximalIdeal A • Submodule.span A (Set.range (id : E → E)) := by
      rw [Set.range_id, Submodule.span_univ]
      have h := Ideal.smul_restrictScalars (maximalIdeal A) (⊤ : Submodule B E)
      rw [Submodule.restrictScalars_top] at h
      rw [← h]
      exact hx
    obtain ⟨c, hc, hsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).mp hx'
    refine ⟨c.support, inferInstance, fun i ↦ c i, fun i ↦ i, fun i ↦ hc i, ?_⟩
    rw [← hsum, Finsupp.sum]
    exact Finset.sum_coe_sort c.support fun z ↦ c z • z
  -- the image of this combination in `M` is a relation, hence a trivial one
  have hg' : ∀ (c : A) (z : E), g (c • z) = c • g z := fun c z ↦ by
    rw [← algebraMap_smul B c z, map_smul, algebraMap_smul]
  have hf' : ∀ (c : A) (z : K), f (c • z) = c • f z := fun c z ↦ by
    rw [← algebraMap_smul B c z, map_smul, algebraMap_smul]
  have hrel : ∑ i, a i • g (e i) = 0 := by
    have h := congrArg g hsum
    rw [map_sum, (hfg (f x)).mpr ⟨x, rfl⟩] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ ↦ (hg' _ _).symm
  obtain ⟨k, c, y, hy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  choose w hw using fun j ↦ hg (y j)
  have hk : ∀ i, ∃ z : K, f z = e i - ∑ j, c i j • w j := fun i ↦ by
    refine (hfg _).mp ?_
    rw [map_sub, map_sum, sub_eq_zero]
    exact (hy i).trans (Finset.sum_congr rfl fun j _ ↦ by rw [hg', hw])
  choose z hz using hk
  have hxz : x = ∑ i, a i • z i := hf (by
    have h0 : ∑ i, a i • ∑ j, c i j • w j = 0 := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_smul, hc j, zero_smul]
    rw [map_sum, ← hsum, ← sub_eq_zero]
    simp_rw [hf', hz, smul_sub]
    rw [Finset.sum_sub_distrib, h0, sub_zero, sub_self])
  rw [hxz]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← algebraMap_smul B (a i) (z i)]
  exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ (ha i)) trivial

end

section Regular

variable [IsNoetherianRing B] {r : ℕ} [IsRegularLocalRing (B ⧸ fibreIdeal A B)]

omit [IsNoetherianRing B] in
theorem map_maximalIdeal_mk_fibreIdeal :
    (maximalIdeal B).map (Ideal.Quotient.mk (fibreIdeal A B)) =
      maximalIdeal (B ⧸ fibreIdeal A B) :=
  IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective

omit [IsNoetherianRing B] in
/-- The fibre depth is the depth of `M/𝔪_A M` as a module over `B/𝔪_A B`. -/
theorem fibreDepth_eq_depth_quotient (M : Type u) [AddCommGroup M] [Module B M]
    [Module.Finite B M] :
    fibreDepth A B M = (maximalIdeal (B ⧸ fibreIdeal A B)).depth
      (M ⧸ (fibreIdeal A B • (⊤ : Submodule B M))) := by
  have : Module.Finite (B ⧸ fibreIdeal A B) (M ⧸ (fibreIdeal A B • (⊤ : Submodule B M))) :=
    Module.Finite.of_restrictScalars_finite B _ _
  rw [fibreDepth, IsLocalRing.depth_eq_moduleDepth _ le_rfl, ← map_maximalIdeal_mk_fibreIdeal]
  exact Module.depth_eq_depth_map_algebraMap (A := B) (B := B ⧸ fibreIdeal A B)
    Ideal.Quotient.mk_surjective (maximalIdeal B) _

omit [IsNoetherianRing B] in
/-- A finite free `B`-module has fibre depth at least `r = dim B/𝔪_A B`. -/
theorem le_fibreDepth_of_free (hr : ringKrullDim (B ⧸ fibreIdeal A B) = r) (E : Type u)
    [AddCommGroup E] [Module B E] [Module.Finite B E] [Module.Free B E] :
    (r : ℕ∞) ≤ fibreDepth A B E := by
  rw [fibreDepth_eq_depth_quotient]
  have : Module.Free (B ⧸ fibreIdeal A B) (E ⧸ (fibreIdeal A B • (⊤ : Submodule B E))) :=
    Module.Free.of_equiv
      ((TensorProduct.quotTensorEquivQuotSMul E (fibreIdeal A B)).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective)
  by_cases h : Subsingleton (E ⧸ (fibreIdeal A B • (⊤ : Submodule B E)))
  · rw [Ideal.depth_eq_top_of_subsingleton]
    exact le_top
  · have := not_subsingleton_iff_nontrivial.mp h
    rw [Ideal.depth_of_free]
    have h := IsRegularLocalRing.depth_eq_ringKrullDim' (R := B ⧸ fibreIdeal A B)
    rw [hr] at h
    exact (by exact_mod_cast h.symm.le)

/-- If `0 → K → E → M → 0` is exact, `E` is finite free over `B` and `M` is flat over `A`, then `K` has
fibre depth `≥ j + 1` as soon as `M` has fibre depth `≥ j` and `j + 1 ≤ r`. -/
theorem add_one_le_fibreDepth_of_exact (hr : ringKrullDim (B ⧸ fibreIdeal A B) = r)
    {K E M : Type u} [AddCommGroup K] [AddCommGroup E] [AddCommGroup M] [Module B K]
    [Module B E] [Module B M] [Module.Finite B E] [Module.Free B E] {f : K →ₗ[B] E} {g : E →ₗ[B] M}
    [Module A M] [IsScalarTower A B M] [Module.Flat A M]
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) {j : ℕ}
    (hj : j + 1 ≤ r) (hM : (j : ℕ∞) ≤ fibreDepth A B M) :
    ((j + 1 : ℕ) : ℕ∞) ≤ fibreDepth A B K := by
  let I := fibreIdeal A B
  have hIf : (I • (⊤ : Submodule B K)) ≤ (I • (⊤ : Submodule B E)).comap f := by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  have hIg : (I • (⊤ : Submodule B E)) ≤ (I • (⊤ : Submodule B M)).comap g := by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  let f' := Submodule.mapQ _ _ f hIf
  let g' := Submodule.mapQ _ _ g hIg
  have hf' : Function.Injective f' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_fibreIdeal_smul_top_of_flat hf hfg hg x hx)
  have hg' : Function.Surjective g' := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hex : Function.Exact f' g' := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    constructor
    · intro hy
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hy
      have hmap : (I • (⊤ : Submodule B E)).map g = I • (⊤ : Submodule B M) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hg]
      rw [← hmap] at hy
      obtain ⟨y', hy', hyy⟩ := hy
      obtain ⟨x, hx⟩ := (hfg (y - y')).mp (by rw [map_sub, hyy, sub_self])
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      rw [Submodule.mapQ_apply, hx, Submodule.Quotient.mk_sub,
        (Submodule.Quotient.mk_eq_zero _).mpr hy', sub_zero]
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← hx, Submodule.mapQ_apply, Submodule.mapQ_apply, (hfg (f x)).mpr ⟨x, rfl⟩,
        Submodule.Quotient.mk_zero]
  have key := (Module.min_depth_le_depth_of_exact (maximalIdeal B) hex hf' hg').2.2
  refine le_trans (le_min ?_ ?_) key
  · exact (by exact_mod_cast hj : ((j + 1 : ℕ) : ℕ∞) ≤ r).trans (le_fibreDepth_of_free hr E)
  · rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left hM 1

/-- A finite `B`-module that is flat over `A` and whose fibre depth is at least `r = dim B/𝔪_A B` is
free. -/
theorem free_of_le_fibreDepth [IsNoetherianRing A] [IsLocalHom (algebraMap A B)]
    (hr : ringKrullDim (B ⧸ fibreIdeal A B) = r) (M : Type u) [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Module A M] [IsScalarTower A B M] [Module.Flat A M]
    (hM : (r : ℕ∞) ≤ fibreDepth A B M) : Module.Free B M := by
  cases subsingleton_or_nontrivial M
  · exact Module.Free.of_subsingleton B M
  refine (Module.Flat.free_and_flat_of_free_maximalIdeal (R := A) (S := B) (M := M) ?_).1
  rw [fibreDepth_eq_depth_quotient, Ideal.le_depth_iff] at hM
  obtain ⟨rs, hlen, hmem, hreg⟩ := hM
  have : Module.Finite (B ⧸ fibreIdeal A B) (M ⧸ (fibreIdeal A B • (⊤ : Submodule B M))) :=
    Module.Finite.of_restrictScalars_finite B _ _
  refine IsRegularLocalRing.free_of_isWeaklyRegular _ hmem hreg ?_
  rw [hlen, hr]

/-- A finite `B`-module whose fibre depth is greater than `r = dim B/𝔪_A B` is zero. -/
theorem subsingleton_of_lt_fibreDepth [IsLocalHom (algebraMap A B)]
    (hr : ringKrullDim (B ⧸ fibreIdeal A B) = r) (M : Type u) [AddCommGroup M] [Module B M]
    [Module.Finite B M] (hM : (r : ℕ∞) < fibreDepth A B M) : Subsingleton M := by
  by_contra h
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp h
  have hI : fibreIdeal A B ≤ maximalIdeal B :=
    ((IsLocalRing.local_hom_TFAE (algebraMap A B)).out 1 3).mp ‹_›
  have hne : (fibreIdeal A B • (⊤ : Submodule B M)) ≠ ⊤ := fun htop ↦
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (M := M)
      (hI.trans (IsLocalRing.maximalIdeal_le_jacobson _))) htop.symm
  have : Nontrivial (M ⧸ (fibreIdeal A B • (⊤ : Submodule B M))) :=
    Submodule.Quotient.nontrivial_iff.mpr hne
  have : Module.Finite (B ⧸ fibreIdeal A B) (M ⧸ (fibreIdeal A B • (⊤ : Submodule B M))) :=
    Module.Finite.of_restrictScalars_finite B _ _
  rw [fibreDepth_eq_depth_quotient] at hM
  have h1 := IsLocalRing.depth_le_ringKrullDim (R := B ⧸ fibreIdeal A B)
    (M := M ⧸ (fibreIdeal A B • (⊤ : Submodule B M)))
  rw [hr] at h1
  exact absurd hM (not_lt.mpr (by exact_mod_cast h1))

end Regular

end SGA.SGA2.ExposeXII
