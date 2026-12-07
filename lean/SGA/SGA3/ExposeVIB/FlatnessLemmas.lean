/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Equalizer

/-!
# SGA 3, Exposé VI_B, 1.3.0 and 12.7: two lemmas on algebras

* `flat_of_flat_quotient_of_flat_away`: let `t` be an element of a ring `A` that is a nonzerodivisor on `A` and on a module `M`. If `M / t M` is flat over `A / t A`
  and the localization of `M` at `t` is flat over `A`, then `M` is flat over `A`.
* `flat_of_flat_fibres` (12.7): the same over a discrete valuation ring.
* `finiteType_of_quotient`, `finitePresentation_of_quotient` (1.3.0): an algebra is of finite type (of finite presentation) if it is so modulo a nilpotent ideal.
-/

open TensorProduct

namespace SGA.SGA3.ExposeVIB

section Flat

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {t : A}

/-- If `t` times a family of elements satisfies a linear relation trivially, the family itself does. -/
lemma isTrivialRelation_of_smul (hA : ∀ a : A, t * a = 0 → a = 0) (hM : ∀ m : M, t • m = 0 → m = 0)
    [Module.Flat (A ⧸ Ideal.span {t}) (M ⧸ (Ideal.span {t} • ⊤ : Submodule A M))] {l : ℕ} {f : Fin l → A} {x : Fin l → M}
    (h : Module.IsTrivialRelation f fun i ↦ t • x i) : Module.IsTrivialRelation f x := by
  obtain ⟨k, a, y, h₁, h₂⟩ := h
  replace h₁ : ∀ i, t • x i = ∑ j, a i j • y j := h₁
  let I : Ideal A := Ideal.span {t}
  let π : A →+* A ⧸ I := Ideal.Quotient.mk I
  let q : M →ₗ[A] M ⧸ (I • ⊤ : Submodule A M) := Submodule.mkQ _
  have hq (c : A) (m : M) : q (c • m) = π c • q m := rfl
  have hI (m : M) (hm : q m = 0) : ∃ w, m = t • w := by
    have h3 : m ∈ (I • ⊤ : Submodule A M) := (Submodule.Quotient.mk_eq_zero _).mp hm
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h3
    obtain ⟨w, -, hw⟩ := h3
    exact ⟨w, hw.symm⟩
  -- the relations between the classes of the `y j`
  let F : (Fin l →₀ A ⧸ I) →ₗ[A ⧸ I] (Fin k →₀ A ⧸ I) :=
    Finsupp.lsum (A ⧸ I) fun i ↦ LinearMap.toSpanSingleton (A ⧸ I) _ (Finsupp.equivFunOnFinite.symm fun j ↦ π (a i j))
  let X : (Fin k →₀ A ⧸ I) →ₗ[A ⧸ I] M ⧸ (I • ⊤ : Submodule A M) := Finsupp.linearCombination (A ⧸ I) fun j ↦ q (y j)
  have hF (i : Fin l) : F (Finsupp.single i 1) = Finsupp.equivFunOnFinite.symm fun j ↦ π (a i j) := by
    simp [F]
  have hX (v : Fin k → A ⧸ I) : X (Finsupp.equivFunOnFinite.symm v) = ∑ j, v j • q (y j) := by
    simp [X, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hXF : X ∘ₗ F = 0 := by
    refine Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring ?_
    change X (F (Finsupp.single i 1)) = 0
    rw [hF, hX]
    have h3 := congrArg q (h₁ i)
    rw [map_sum] at h3
    simp only [hq] at h3
    rw [← h3]
    have : π t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
    rw [this, zero_smul]
  obtain ⟨n, b, z, hb, hb'⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hXF
  -- lift everything to `A` and `M`
  choose B hB using fun (j : Fin k) (c : Fin n) ↦ Ideal.Quotient.mk_surjective (I := I) (b (Finsupp.single j 1) c)
  choose Z hZ using fun c : Fin n ↦ Submodule.mkQ_surjective (I • ⊤ : Submodule A M) (z (Finsupp.single c 1))
  have hzsum (v : Fin n →₀ A ⧸ I) : z v = ∑ c, v c • z (Finsupp.single c 1) := by
    have h3 : v = ∑ c, v c • Finsupp.single c (1 : A ⧸ I) := by
      ext c
      simp
    conv_lhs => rw [h3]
    rw [map_sum]
    exact Finset.sum_congr rfl fun c _ ↦ map_smul z _ _
  have hy (j : Fin k) : ∃ w, y j = ∑ c, B j c • Z c + t • w := by
    obtain ⟨w, hw⟩ := hI (y j - ∑ c, B j c • Z c) (by
      have h3 : q (y j) = z (b (Finsupp.single j 1)) := by
        have h4 := DFunLike.congr_fun hb (Finsupp.single j 1)
        rw [LinearMap.comp_apply] at h4
        rw [← h4]
        simp [X]
      rw [map_sub, map_sum, h3, hzsum, sub_eq_zero]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hq, ← hZ c, ← hB j c])
    exact ⟨w, by rw [← hw]; abel⟩
  choose w hw using hy
  have hc (i : Fin l) (c : Fin n) : ∃ d, ∑ j, a i j * B j c = t * d := by
    have h3 : π (∑ j, a i j * B j c) = 0 := by
      have h4 := DFunLike.congr_fun (DFunLike.congr_fun hb' (Finsupp.single i 1)) c
      rw [LinearMap.comp_apply, hF] at h4
      have h5 (v : Fin k → A ⧸ I) : b (Finsupp.equivFunOnFinite.symm v) c = ∑ j, v j * b (Finsupp.single j 1) c := by
        have h6 : Finsupp.equivFunOnFinite.symm v = ∑ j, v j • Finsupp.single j (1 : A ⧸ I) := by
          ext j
          simp [Finsupp.single_apply]
        rw [h6, map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [h5] at h4
      rw [map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h4
      rw [map_mul, ← hB j c]
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h3)
    exact ⟨d, by rw [← hd, mul_comm]⟩
  choose d hd using hc
  refine ⟨n + k, fun i ↦ Fin.append (d i) (a i), Fin.append Z w, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    refine sub_eq_zero.mp (hM _ ?_)
    rw [smul_sub, h₁ i, sub_eq_zero]
    have e₁ : ∑ j, a i j • y j = ∑ j, ∑ c, (a i j * B j c) • Z c + ∑ j, t • a i j • w j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw j, smul_add, Finset.smul_sum]
      simp only [smul_smul, mul_comm t]
    rw [e₁, Finset.sum_comm, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_smul, hd, mul_smul]
  · refine Fin.addCases (fun c ↦ ?_) (fun j ↦ ?_) j
    · simp only [Fin.append_left]
      refine hA _ ?_
      have e₁ : t * ∑ i, f i * d i c = ∑ j, (∑ i, f i * a i j) * B j c := by
        rw [Finset.mul_sum]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_left_comm, ← hd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc]
      rw [e₁]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [h₂, zero_mul]
    · simp only [Fin.append_right]
      exact h₂ j

/-- The general form of VI_B 12.7: let `t` be an element of a ring `A` that is a nonzerodivisor on `A` and on the module `M`. Let `f : M → M'` be a map to a flat
module, such that elements of the kernel are killed by a power of `t`, and elements of `M'` are in the image after multiplication by a power of `t` (for example the
localization at `t`). If `M / t M` is flat over `A / t A`, then `M` is flat over `A`. -/
theorem flat_of_flat_quotient_of_flat_away (hA : ∀ a : A, t * a = 0 → a = 0) (hM : ∀ m : M, t • m = 0 → m = 0)
    [Module.Flat (A ⧸ Ideal.span {t}) (M ⧸ (Ideal.span {t} • ⊤ : Submodule A M))] {M' : Type*} [AddCommGroup M'] [Module A M'] [Module.Flat A M']
    (f : M →ₗ[A] M') (hker : ∀ m, f m = 0 → ∃ n : ℕ, t ^ n • m = 0) (him : ∀ y, ∃ (n : ℕ) (m : M), t ^ n • y = f m) : Module.Flat A M := by
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro l g x hx
  -- a power of `t` makes the relation trivial
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Module.IsTrivialRelation g fun i ↦ t ^ N • x i := by
    have h1 : ∑ i, g i • f (x i) = 0 := by
      have := congrArg f hx
      rwa [map_sum, map_zero, Finset.sum_congr rfl fun i _ ↦ map_smul f (g i) (x i)] at this
    obtain ⟨k, a, y, h₁, h₂⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h1
    replace h₁ : ∀ i, f (x i) = ∑ j, a i j • y j := h₁
    choose n m hm using fun j ↦ him (y j)
    let N₁ := ∑ j, n j
    have hm' (j : Fin k) : t ^ N₁ • y j = f (t ^ (N₁ - n j) • m j) := by
      have hle : n j ≤ N₁ := Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      rw [map_smul, ← hm, smul_smul, ← pow_add, Nat.sub_add_cancel hle]
    have h3 (i : Fin l) : f (t ^ N₁ • x i - ∑ j, a i j • t ^ (N₁ - n j) • m j) = 0 := by
      rw [map_sub, map_smul, map_sum, h₁ i, Finset.smul_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ← hm', smul_comm]
    choose n' hn' using fun i ↦ hker _ (h3 i)
    let N₂ := ∑ i, n' i
    refine ⟨N₂ + N₁, k, a, fun j ↦ t ^ N₂ • t ^ (N₁ - n j) • m j, fun i ↦ ?_, h₂⟩
    have hle : n' i ≤ N₂ := Finset.single_le_sum (f := n') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h4 : t ^ N₂ • (t ^ N₁ • x i - ∑ j, a i j • t ^ (N₁ - n j) • m j) = 0 := by
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hn', smul_zero]
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at h4
    change t ^ (N₂ + N₁) • x i = _
    rw [h4, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  induction N with
  | zero => simpa using hN
  | succ N ih =>
    refine ih (isTrivialRelation_of_smul hA hM ?_)
    simpa only [pow_succ', mul_smul] using hN

/-- A flat module over a domain has no torsion. -/
lemma eq_zero_of_smul_eq_zero_of_flat {R N : Type*} [CommRing R] [IsDomain R] [AddCommGroup N] [Module R N] [Module.Flat R N] {r : R} (hr : r ≠ 0) (x : N)
    (hx : r • x = 0) : x = 0 := by
  have h1 : Function.Injective ((LinearMap.lsmul R R r).lTensor N) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ fun a b h ↦ mul_left_cancel₀ hr h
  have h2 : x ⊗ₜ[R] (1 : R) = 0 := h1 (by
    rw [map_zero, LinearMap.lTensor_tmul, LinearMap.lsmul_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hx, TensorProduct.zero_tmul])
  simpa using congrArg (TensorProduct.rid R N) h2

/-- VI_B 12.7: let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`. Let `A` be a flat `R`-algebra and `M` an `A`-module that is
flat over `R`. If `M / ϖ M` is flat over `A / ϖ A` and `M ⊗ K` is flat over `A`, then `M` is flat over `A`. (SGA: `M ⊗ K` is flat over `A ⊗ K`. This is the same,
since `A ⊗ K` is flat over `A`.) -/
theorem flat_of_flat_fibres {R K A M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing A] [Algebra R A] [Module.Flat R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Flat R M] {ϖ : R}
    (hϖ : Irreducible ϖ) [Module.Flat (A ⧸ Ideal.span {algebraMap R A ϖ}) (M ⧸ (Ideal.span {algebraMap R A ϖ} • ⊤ : Submodule A M))]
    [Module.Flat A (M ⊗[R] K)] : Module.Flat A M := by
  have hne : ϖ ≠ 0 := hϖ.ne_zero
  have hA (x : A) (hx : ϖ • x = 0) : x = 0 := eq_zero_of_smul_eq_zero_of_flat hne x hx
  have hM (x : M) (hx : ϖ • x = 0) : x = 0 := eq_zero_of_smul_eq_zero_of_flat hne x hx
  let f : M →ₗ[A] M ⊗[R] K :=
    { toFun := fun m ↦ m ⊗ₜ 1
      map_add' := fun m m' ↦ TensorProduct.add_tmul _ _ _
      map_smul' := fun a m ↦ rfl }
  have hf : Function.Injective f := by
    have h1 : Function.Injective ((Algebra.linearMap R K).lTensor M) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (IsFractionRing.injective R K)
    intro m m' h
    have h3 : m ⊗ₜ[R] (1 : K) = m' ⊗ₜ[R] (1 : K) := h
    have h2 := h1 (a₁ := m ⊗ₜ 1) (a₂ := m' ⊗ₜ 1) (by simpa using h3)
    simpa using congrArg (TensorProduct.rid R M) h2
  refine flat_of_flat_quotient_of_flat_away (t := algebraMap R A ϖ) (fun a ha ↦ ?_) (fun m hm ↦ ?_) f (fun m hm ↦ ⟨0, ?_⟩) fun y ↦ ?_
  · exact hA a (by rw [Algebra.smul_def, ha])
  · exact hM m (by rw [← algebraMap_smul A, hm])
  · rw [hf (hm.trans (map_zero f).symm), smul_zero]
  · have hs (n : ℕ) (m : M) (c : K) : (algebraMap R A ϖ) ^ n • (m ⊗ₜ[R] c) = m ⊗ₜ[R] (ϖ ^ n • c) := by
      rw [← map_pow, TensorProduct.smul_tmul', algebraMap_smul, TensorProduct.smul_tmul]
    induction y with
    | zero => exact ⟨0, 0, by rw [smul_zero, map_zero]⟩
    | tmul m c =>
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
      refine ⟨n, ((↑u⁻¹ : R) * a) • m, ?_⟩
      rw [hs]
      have e : ϖ ^ n • (algebraMap R K a / algebraMap R K b) = algebraMap R K ((↑u⁻¹ : R) * a) := by
        have h1 : algebraMap R K b ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hb0
        rw [Algebra.smul_def, ← mul_div_assoc, div_eq_iff h1, ← map_mul, ← map_mul, hu]
        congr 1
        have hu' : (↑u⁻¹ : R) * u = 1 := Units.inv_mul u
        linear_combination (-(ϖ ^ n * a)) * hu'
      rw [e]
      change _ = (((↑u⁻¹ : R) * a) • m) ⊗ₜ[R] (1 : K)
      rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    | add y z hy hz =>
      obtain ⟨n, m, hm⟩ := hy
      obtain ⟨n', m', hm'⟩ := hz
      refine ⟨n + n', algebraMap R A ϖ ^ n' • m + algebraMap R A ϖ ^ n • m', ?_⟩
      rw [map_add, map_smul, map_smul, ← hm, ← hm', smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm n']

end Flat

section Nilpotent

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] {𝔫 : Ideal A}

/-- Nakayama's lemma for a nilpotent ideal: a submodule that generates a module modulo the ideal is the whole module. -/
lemma eq_top_of_sup_smul {M : Type*} [AddCommGroup M] [Module A M] (h𝔫 : IsNilpotent 𝔫) (N : Submodule A M) (h : N ⊔ 𝔫 • ⊤ = ⊤) : N = ⊤ := by
  obtain ⟨k, hk⟩ := h𝔫
  have key (n : ℕ) : (⊤ : Submodule A M) ≤ N ⊔ 𝔫 ^ n • (⊤ : Submodule A M) := by
    induction n with
    | zero =>
      have : (𝔫 ^ 0 • (⊤ : Submodule A M)) = ⊤ := by rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      rw [this]
      exact le_sup_right
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      have e : 𝔫 ^ n • (⊤ : Submodule A M) = 𝔫 ^ n • N ⊔ 𝔫 ^ (n + 1) • (⊤ : Submodule A M) := by
        conv_lhs => rw [← h]
        rw [Submodule.smul_sup, ← Submodule.mul_smul, ← pow_succ]
      rw [e]
      exact sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right
  have h1 := key k
  rw [hk, Ideal.zero_eq_bot, Submodule.bot_smul, sup_bot_eq] at h1
  exact top_le_iff.mp h1

/-- VI_B 1.3.0 (i): let `A → B → C` be homomorphisms of rings and `𝔫` a nilpotent ideal of `A`. If `C / 𝔫 C` is an algebra of finite type over `B`, then `C` is an
algebra of finite type over `B`. (SGA: over `B / 𝔫 B`, which is the same.) -/
theorem finiteType_of_quotient (h𝔫 : IsNilpotent 𝔫) [Algebra.FiniteType B (C ⧸ 𝔫.map (algebraMap A C))] : Algebra.FiniteType B C := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType B (C ⧸ 𝔫.map (algebraMap A C))›.out
  choose x hx using fun y : s ↦ Ideal.Quotient.mk_surjective y.1
  let D : Subalgebra B C := Algebra.adjoin B (Set.range x)
  have hfin : (Set.range x).Finite := Set.finite_range x
  let N : Submodule A C := (Subalgebra.toSubmodule D).restrictScalars A
  have hN : N ⊔ 𝔫 • ⊤ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have h1 : Ideal.Quotient.mkₐ B (𝔫.map (algebraMap A C)) c ∈ D.map (Ideal.Quotient.mkₐ B (𝔫.map (algebraMap A C))) := by
      have h2 : D.map (Ideal.Quotient.mkₐ B (𝔫.map (algebraMap A C))) = ⊤ := by
        rw [AlgHom.map_adjoin, ← top_le_iff, ← hs]
        refine Algebra.adjoin_mono fun y hy ↦ ⟨x ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hx ⟨y, hy⟩⟩
      rw [h2]
      exact Algebra.mem_top
    obtain ⟨d, hd, hdc⟩ := h1
    have h3 : c - d ∈ 𝔫.map (algebraMap A C) := Ideal.Quotient.eq.mp hdc.symm
    have h4 : c - d ∈ (𝔫 • ⊤ : Submodule A C) := by
      rw [Ideal.smul_top_eq_map]
      exact h3
    rw [← add_sub_cancel d c]
    exact Submodule.add_mem_sup hd h4
  have h5 := eq_top_of_sup_smul h𝔫 N hN
  have h6 : D = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have : c ∈ N := h5 ▸ Submodule.mem_top
    exact this
  refine ⟨hfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact h6

/-- The main step of VI_B 1.3.0 (ii): let `φ : P → C` be surjective, with `C` flat over `A`. Let `J` be a finitely generated ideal in the kernel that is equal
to the kernel modulo `𝔫`. Then the kernel is finitely generated. -/
theorem finitePresentation_of_surjective {P : Type*} [CommRing P] [Algebra A P] (φ : P →ₐ[A] C) (hφ : Function.Surjective φ) (h𝔫 : IsNilpotent 𝔫)
    [Module.Flat A C] {J : Ideal P} (hJ : J.FG) (hJφ : J ≤ RingHom.ker φ) (h : ∀ x, φ x ∈ 𝔫.map (algebraMap A C) → x ∈ J ⊔ 𝔫.map (algebraMap A P)) :
    (RingHom.ker φ).FG := by
  suffices hs : RingHom.ker φ = J by rw [hs]; exact hJ
  -- the kernel as a module over `A`
  let K : Submodule A P := LinearMap.ker φ.toLinearMap
  have hK (x : P) : x ∈ K ↔ φ x = 0 := Iff.rfl
  -- since `C` is flat, elements of the kernel in `𝔫 P` are in `𝔫 K`
  have hflat (x : P) (hx : x ∈ K) (hx' : x ∈ (𝔫 • ⊤ : Submodule A P)) : (⟨x, hx⟩ : K) ∈ (𝔫 • ⊤ : Submodule A K) := by
    have hinj : Function.Injective (K.subtype.lTensor (A ⧸ 𝔫)) :=
      LinearMap.lTensor_injective_of_exact_of_flat φ.toLinearMap hφ K.subtype K.injective_subtype
        (LinearMap.exact_subtype_ker_map φ.toLinearMap) (A ⧸ 𝔫)
    have h1 : (1 : A ⧸ 𝔫) ⊗ₜ[A] (⟨x, hx⟩ : K) = 0 := by
      refine hinj ?_
      rw [map_zero, LinearMap.lTensor_tmul]
      refine (TensorProduct.quotTensorEquivQuotSMul P 𝔫).injective ?_
      rw [map_zero]
      have h2 := TensorProduct.quotTensorEquivQuotSMul_mk_tmul 𝔫 (1 : A) x
      rw [one_smul] at h2
      refine Eq.trans h2 ((Submodule.Quotient.mk_eq_zero _).mpr hx')
    have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul K 𝔫) h1
    rw [map_zero] at h2
    have h3 := TensorProduct.quotTensorEquivQuotSMul_mk_tmul 𝔫 (1 : A) (⟨x, hx⟩ : K)
    rw [one_smul] at h3
    exact (Submodule.Quotient.mk_eq_zero _).mp (h3.symm.trans h2)
  let N : Submodule A K := (J.restrictScalars A).comap K.subtype
  have hN : N ⊔ 𝔫 • ⊤ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨j, hj, y, hy, hxy⟩ := Submodule.mem_sup.mp (h x (by rw [(hK x).mp hx]; exact zero_mem _))
    have hjK : j ∈ K := hJφ hj
    have hyK : y ∈ K := by
      have := K.sub_mem hx hjK
      rwa [← hxy, add_sub_cancel_left] at this
    have hy' : y ∈ (𝔫 • ⊤ : Submodule A P) := by
      rw [Ideal.smul_top_eq_map]
      exact hy
    have e : (⟨x, hx⟩ : K) = ⟨j, hjK⟩ + ⟨y, hyK⟩ := Subtype.ext hxy.symm
    rw [e]
    exact Submodule.add_mem_sup (show j ∈ J from hj) (hflat y hyK hy')
  have h7 := eq_top_of_sup_smul h𝔫 N hN
  refine le_antisymm (fun x hx ↦ ?_) hJφ
  have : (⟨x, hx⟩ : K) ∈ N := h7 ▸ Submodule.mem_top
  exact this

/-- VI_B 1.3.0 (ii): if `C` is flat over `A`, and `C / 𝔫 C` is an algebra of finite presentation over `B / 𝔫 B`, then `C` is an algebra of finite presentation over `B`.
As in SGA. -/
theorem finitePresentation_of_quotient (h𝔫 : IsNilpotent 𝔫) [Module.Flat A C]
    [Algebra (B ⧸ 𝔫.map (algebraMap A B)) (C ⧸ 𝔫.map (algebraMap A C))]
    (hcomp : ∀ b : B, algebraMap (B ⧸ 𝔫.map (algebraMap A B)) (C ⧸ 𝔫.map (algebraMap A C)) (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (algebraMap B C b))
    [Algebra.FinitePresentation (B ⧸ 𝔫.map (algebraMap A B)) (C ⧸ 𝔫.map (algebraMap A C))] : Algebra.FinitePresentation B C := by
  let B' := B ⧸ 𝔫.map (algebraMap A B)
  let C' := C ⧸ 𝔫.map (algebraMap A C)
  have htower : IsScalarTower B B' C' := IsScalarTower.of_algebraMap_eq fun b ↦ (hcomp b).symm
  have : Algebra.FiniteType B B' := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ B _) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType B C' := Algebra.FiniteType.trans (S := B') ‹_› inferInstance
  have hft : Algebra.FiniteType B C := finiteType_of_quotient h𝔫
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let P := MvPolynomial (Fin n) B
  let P' := MvPolynomial (Fin n) B'
  -- the presentation modulo `𝔫`
  let ψ : P' →ₐ[B'] C' := MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk _ (φ (MvPolynomial.X i))
  let r : P →+* P' := MvPolynomial.map (Ideal.Quotient.mk _)
  have hr : Function.Surjective r := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hψ (x : P) : ψ (r x) = Ideal.Quotient.mk _ (φ x) := by
    have h1 : (ψ.toRingHom.comp r) = (Ideal.Quotient.mk (𝔫.map (algebraMap A C))).comp φ.toRingHom := by
      refine MvPolynomial.ringHom_ext (fun b ↦ ?_) fun i ↦ ?_
      · change ψ (MvPolynomial.map _ (MvPolynomial.C b)) = Ideal.Quotient.mk _ (φ (MvPolynomial.C b))
        rw [MvPolynomial.map_C]
        refine (ψ.commutes _).trans ((hcomp b).trans ?_)
        congr 1
        exact (φ.commutes b).symm
      · change ψ (MvPolynomial.map _ (MvPolynomial.X i)) = _
        rw [MvPolynomial.map_X]
        exact MvPolynomial.aeval_X _ _
    exact congr($h1 x)
  have hψs : Function.Surjective ψ := fun c ↦ by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨x, rfl⟩ := hφ c
    exact ⟨r x, hψ x⟩
  have hker : (RingHom.ker ψ).FG := Algebra.FinitePresentation.ker_fG_of_surjective ψ hψs
  obtain ⟨s, hs⟩ := hker
  have hmem (y : s) : ∃ x : P, r x = y.1 ∧ φ x = 0 := by
    obtain ⟨x, hx⟩ := hr y.1
    have h1 : ψ y.1 = 0 := by
      have : y.1 ∈ RingHom.ker ψ := hs ▸ Ideal.subset_span y.2
      exact this
    rw [← hx, hψ, Ideal.Quotient.eq_zero_iff_mem] at h1
    have h1' : φ x ∈ (𝔫 • ⊤ : Submodule A C) := by
      rw [Ideal.smul_top_eq_map]
      exact h1
    -- correct `x` by an element of `𝔫 P`
    have h2 : ∀ c ∈ (𝔫 • ⊤ : Submodule A C), ∃ z ∈ 𝔫.map (algebraMap A P), φ z = c := by
      intro c hc
      refine Submodule.smul_induction_on hc (fun a ha c _ ↦ ?_) fun c c' hc hc' ↦ ?_
      · obtain ⟨z, rfl⟩ := hφ c
        refine ⟨algebraMap A P a * z, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha), ?_⟩
        rw [map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply A B P, φ.commutes, ← IsScalarTower.algebraMap_apply]
      · obtain ⟨z, hz, rfl⟩ := hc
        obtain ⟨z', hz', rfl⟩ := hc'
        exact ⟨z + z', add_mem hz hz', map_add _ _ _⟩
    obtain ⟨z, hz, hzx⟩ := h2 _ h1'
    refine ⟨x - z, ?_, by rw [map_sub, hzx, sub_self]⟩
    have h3 : r z = 0 := by
      have h4 : 𝔫.map (algebraMap A P) ≤ RingHom.ker r := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change r (algebraMap A P a) = 0
        rw [IsScalarTower.algebraMap_apply A B P]
        change MvPolynomial.map _ (MvPolynomial.C _) = 0
        rw [MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha), map_zero]
      exact h4 hz
    rw [map_sub, hx, h3, sub_zero]
  choose x hx hx0 using hmem
  let J : Ideal P := Ideal.span (Set.range x)
  have hJ : J.FG := ⟨(Set.finite_range x).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hJφ : J ≤ RingHom.ker (φ.restrictScalars A) := Ideal.span_le.mpr (by
    rintro _ ⟨y, rfl⟩
    exact hx0 y)
  have hfin := finitePresentation_of_surjective (φ.restrictScalars A) hφ h𝔫 hJ hJφ fun w hw ↦ by
    have h1 : r w ∈ RingHom.ker ψ := by
      change ψ (r w) = 0
      rw [hψ]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hw
    have h2 : J.map r = RingHom.ker ψ := by
      rw [Ideal.map_span, ← hs, ← Set.range_comp]
      congr 1
      ext y
      constructor
      · rintro ⟨y, rfl⟩
        change r (x y) ∈ s
        rw [hx]
        exact y.2
      · intro hy
        exact ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩
    rw [← h2, Ideal.mem_map_iff_of_surjective r hr] at h1
    obtain ⟨j, hj, hjw⟩ := h1
    have h3 : w - j ∈ RingHom.ker r := by
      change r (w - j) = 0
      rw [map_sub, hjw, sub_self]
    have h4 : RingHom.ker r ≤ 𝔫.map (algebraMap A P) := by
      rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_map]
      exact le_of_eq (congrArg (fun g : A →+* P ↦ 𝔫.map g) (IsScalarTower.algebraMap_eq A B P).symm)
    rw [← add_sub_cancel j w]
    exact Submodule.add_mem_sup hj (h4 h3)
  exact Algebra.FinitePresentation.of_surjective hφ hfin

end Nilpotent

end SGA.SGA3.ExposeVIB
