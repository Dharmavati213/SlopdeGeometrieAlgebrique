/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Submodule
import SGA.Foundations.CommAlg.SeparatingFamily

/-!
# Separating families over a base

Let `φ j : B → C j` be homomorphisms of flat `A`-algebras.

* `IsSeparatingFamily.of_isNilpotent`: let `J` be a nilpotent ideal of `A` whose graded pieces are projective over `A / J`. If the family
  is separating over `A / J`, it is separating (SGA 3 IX 4.2).
* `IsSeparatingFamily.of_residueField`: if `B` is noetherian and the family is separating over all residue fields of `A`, it is separating
  (SGA 3 IX 4.3).
* `IsSeparatingFamily.tensor_of_residueField`: then it is separating after every base change `A → A'` (SGA 3 IX 4.4). Only `B` must be
  noetherian, not `A`.

## References

* EGA IV 11.9, 11.10.
* SGA 3, Exposé IX, 4.2–4.5.
-/

open TensorProduct

universe u

namespace RingHom.IsSeparatingFamily

section Nilpotent

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {J : Type*} {C : J → Type*} [∀ j, CommRing (C j)]
  [∀ j, Algebra A (C j)] {φ : ∀ j, B →ₐ[A] C j}

/-- The product map `N ⊗ D → D` of an ideal `N` of `A` and an `A`-algebra `D`. -/
private noncomputable def idealMul (N : Ideal A) (D : Type*) [CommRing D] [Algebra A D] : N ⊗[A] D →ₗ[A] D :=
  (TensorProduct.lid A D).toLinearMap ∘ₗ LinearMap.rTensor D N.subtype

private lemma idealMul_tmul (N : Ideal A) (D : Type*) [CommRing D] [Algebra A D] (a : N) (d : D) :
    idealMul N D (a ⊗ₜ d) = (a : A) • d := rfl

private lemma idealMul_injective (N : Ideal A) (D : Type*) [CommRing D] [Algebra A D] [Module.Flat A D] :
    Function.Injective (idealMul N D) :=
  (TensorProduct.lid A D).injective.comp (Module.Flat.rTensor_preserves_injective_linearMap N.subtype N.injective_subtype)

private lemma idealMul_mul (N : Ideal A) (D : Type*) [CommRing D] [Algebra A D] (d : D) (τ : N ⊗[A] D) :
    idealMul N D (LinearMap.lTensor N (LinearMap.mulLeft A d) τ) = d * idealMul N D τ := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rw [LinearMap.lTensor_tmul, idealMul_tmul, idealMul_tmul, LinearMap.mulLeft_apply, mul_smul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]

private lemma idealMul_map (N : Ideal A) {D : Type*} [CommRing D] [Algebra A D] (ψ : B →ₐ[A] D) (τ : N ⊗[A] B) :
    idealMul N D (LinearMap.lTensor N ψ.toLinearMap τ) = ψ (idealMul N B τ) := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rw [LinearMap.lTensor_tmul, idealMul_tmul, idealMul_tmul, map_smul]; rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

private lemma rTensor_lTensor_comm {M M' N N' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] [AddCommGroup N]
    [Module A N] [AddCommGroup N'] [Module A N'] (f : M →ₗ[A] M') (g : N →ₗ[A] N') (x : M ⊗[A] N) :
    LinearMap.rTensor N' f (LinearMap.lTensor M g x) = LinearMap.lTensor M' g (LinearMap.rTensor N f x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

private lemma lTensor_mulLeft_quotient (I : Ideal A) (b : B) (x : (A ⧸ I) ⊗[A] B) :
    LinearMap.lTensor (A ⧸ I) (LinearMap.mulLeft A b) x = (1 ⊗ₜ b) * x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.mulLeft_apply]
  | add y z hy hz => rw [map_add, hy, hz, mul_add]

/-- One step: if `t` is in `Jⁿ B` and `g` is nilpotent on all its images, then a power of `g` moves `t` to `Jⁿ⁺¹ B`. -/
private lemma exists_step (I : Ideal A) (n : ℕ) [Module.Projective (A ⧸ I) (↥(I ^ n) ⧸ (I • ⊤ : Submodule A ↥(I ^ n)))]
    [∀ j, Module.Flat A (C j)] (h : IsSeparatingFamily fun j ↦ (baseChangeHom (A ⧸ I) (φ j)).toRingHom) (g : B)
    (τ : ↥(I ^ n) ⊗[A] B) (hgt : ∀ j, ∃ m : ℕ, φ j (g ^ m * idealMul (I ^ n) B τ) = 0) :
    ∃ (k : ℕ) (τ' : ↥(I ^ (n + 1)) ⊗[A] B), idealMul (I ^ (n + 1)) B τ' = g ^ k * idealMul (I ^ n) B τ := by
  classical
  let W : Submodule A ↥(I ^ n) := I • ⊤
  let Q := ↥(I ^ n) ⧸ W
  let L (k : ℕ) : ↥(I ^ n) ⊗[A] B →ₗ[A] ↥(I ^ n) ⊗[A] B := LinearMap.lTensor _ (LinearMap.mulLeft A (g ^ k))
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := A ⧸ I) (P := Q)).mp ‹_›
  let s' : Q →ₗ[A] Q →₀ (A ⧸ I) := s.restrictScalars A
  let r' : (Q →₀ (A ⧸ I)) →ₗ[A] Q := (Finsupp.linearCombination (A ⧸ I) _root_.id).restrictScalars A
  have hrs : r' ∘ₗ s' = LinearMap.id := LinearMap.ext fun x ↦ LinearMap.congr_fun hs x
  let lam (q : Q) : ↥(I ^ n) →ₗ[A] A ⧸ I := Finsupp.lapply q ∘ₗ s' ∘ₗ W.mkQ
  -- the coordinates of `τ`
  let x (q : Q) : (A ⧸ I) ⊗[A] B := LinearMap.rTensor B (lam q) τ
  have hx (q : Q) : ∃ k : ℕ, (1 ⊗ₜ g) ^ k * x q = 0 := h (1 ⊗ₜ g) (x q) fun j ↦ by
    obtain ⟨m, hm⟩ := hgt j
    refine ⟨m, ?_⟩
    have h1 : LinearMap.lTensor _ (φ j).toLinearMap (L m τ) = 0 := by
      refine idealMul_injective (I ^ n) (C j) ?_
      rw [idealMul_map, idealMul_mul, hm, map_zero]
    have h2 : (1 ⊗ₜ g) ^ m * x q = LinearMap.rTensor B (lam q) (L m τ) := by
      rw [rTensor_lTensor_comm, lTensor_mulLeft_quotient, Algebra.TensorProduct.tmul_pow, one_pow]
    change LinearMap.lTensor (A ⧸ I) (φ j).toLinearMap ((1 ⊗ₜ g) ^ m * x q) = 0
    rw [h2, ← rTensor_lTensor_comm, h1, map_zero]
  choose k hk using hx
  let y : Q →₀ (A ⧸ I) ⊗[A] B := TensorProduct.finsuppLeft A A (A ⧸ I) B Q (LinearMap.rTensor B (s' ∘ₗ W.mkQ) τ)
  have hy (q : Q) : y q = x q := by
    rw [TensorProduct.finsuppLeft_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  let K := y.support.sup k
  have hK (q : Q) : (1 ⊗ₜ g) ^ K * x q = 0 := by
    by_cases hq : q ∈ y.support
    · exact pow_mul_eq_zero_of_le (hk q) (Finset.le_sup hq)
    · rw [← hy, Finsupp.notMem_support_iff.mp hq, mul_zero]
  have h3 : LinearMap.rTensor B (s' ∘ₗ W.mkQ) (L K τ) = 0 := by
    refine (TensorProduct.finsuppLeft A A (A ⧸ I) B Q).injective (Finsupp.ext fun q ↦ ?_)
    rw [TensorProduct.finsuppLeft_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, map_zero, Finsupp.zero_apply, ← hK q]
    change LinearMap.rTensor B (lam q) (L K τ) = _
    rw [rTensor_lTensor_comm, lTensor_mulLeft_quotient, Algebra.TensorProduct.tmul_pow, one_pow]
  have h4 : LinearMap.rTensor B W.mkQ (L K τ) = 0 := by
    have e : W.mkQ = r' ∘ₗ (s' ∘ₗ W.mkQ) := by rw [← LinearMap.comp_assoc, hrs, LinearMap.id_comp]
    rw [e, LinearMap.rTensor_comp, LinearMap.comp_apply, h3, map_zero]
  have hex : Function.Exact (LinearMap.rTensor B W.subtype) (LinearMap.rTensor B W.mkQ) :=
    rTensor_exact B (LinearMap.exact_subtype_mkQ W) W.mkQ_surjective
  obtain ⟨σ, hσ⟩ := (hex _).mp h4
  have hW (w : W) : ((w : ↥(I ^ n)) : A) ∈ I ^ (n + 1) := by
    have h5 : W ≤ Submodule.comap (Submodule.subtype (I ^ n)) (I ^ (n + 1)) :=
      Submodule.smul_le.mpr fun a ha z _ ↦ by
        rw [pow_succ']
        exact Ideal.mul_mem_mul ha z.2
    exact h5 w.2
  let ρ : W →ₗ[A] ↥(I ^ (n + 1)) := LinearMap.codRestrict (I ^ (n + 1)) ((Submodule.subtype (I ^ n)) ∘ₗ W.subtype) hW
  refine ⟨K, LinearMap.rTensor B ρ σ, ?_⟩
  rw [← idealMul_mul]
  change _ = idealMul (I ^ n) B (L K τ)
  rw [← hσ]
  clear hσ
  induction σ using TensorProduct.induction_on with
  | zero => simp
  | tmul a z => rfl
  | add a z ha hz => rw [map_add, map_add, map_add, map_add, ha, hz]

/-- Let `I` be a nilpotent ideal of `A` such that the modules `Iⁿ / Iⁿ⁺¹` are projective over `A / I`, and let `φ j : B → C j` be
homomorphisms of `A`-algebras, where the `C j` are flat. If the family is separating over `A / I`, then it is separating. -/
theorem of_isNilpotent (I : Ideal A) (hI : IsNilpotent I)
    [∀ n, Module.Projective (A ⧸ I) (↥(I ^ n) ⧸ (I • ⊤ : Submodule A ↥(I ^ n)))] [∀ j, Module.Flat A (C j)]
    (h : IsSeparatingFamily fun j ↦ (baseChangeHom (A ⧸ I) (φ j)).toRingHom) : IsSeparatingFamily fun j ↦ (φ j).toRingHom := by
  intro g t hgt
  have key (n : ℕ) : ∃ (k : ℕ) (τ : ↥(I ^ n) ⊗[A] B), idealMul (I ^ n) B τ = g ^ k * t := by
    induction n with
    | zero => exact ⟨0, ⟨1, by simp⟩ ⊗ₜ t, by rw [idealMul_tmul, one_smul, pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨k, τ, hτ⟩ := ih
      obtain ⟨k', τ', hτ'⟩ := exists_step (φ := φ) I n h g τ fun j ↦ by
        obtain ⟨m, hm⟩ := hgt j
        refine ⟨m, ?_⟩
        have hm' : φ j (g ^ m * t) = 0 := hm
        rw [hτ, mul_left_comm, map_mul, hm', mul_zero]
      exact ⟨k' + k, τ', by rw [hτ', hτ, pow_add, mul_assoc]⟩
  obtain ⟨n, hn⟩ := hI
  obtain ⟨k, τ, hτ⟩ := key n
  refine ⟨k, ?_⟩
  rw [← hτ]
  have h1 : ∀ y ∈ I ^ n, y = 0 := by
    rw [hn]
    exact fun y hy ↦ hy
  have h0 : (Submodule.subtype (I ^ n)) = 0 := LinearMap.ext fun x ↦ h1 x x.2
  rw [idealMul, h0, LinearMap.rTensor_zero, LinearMap.comp_zero, LinearMap.zero_apply]

end Nilpotent

section Noetherian

variable {A : Type u} {B : Type*} [CommRing A] [CommRing B] [Algebra A B] {J : Type*} {C : J → Type*} [∀ j, CommRing (C j)]
  [∀ j, Algebra A (C j)] {φ : ∀ j, B →ₐ[A] C j}

/-- A family which is separating over all residue fields of `A` is separating over all fields. -/
theorem tensor_field_of_residueField
    (h : ∀ (p : Ideal A) [p.IsPrime], IsSeparatingFamily fun j ↦ (baseChangeHom p.ResidueField (φ j)).toRingHom)
    (K : Type*) [Field K] [Algebra A K] : IsSeparatingFamily fun j ↦ (baseChangeHom K (φ j)).toRingHom := by
  let p : Ideal A := RingHom.ker (algebraMap A K)
  have hp : p.IsPrime := RingHom.ker_isPrime _
  let f : p.ResidueField →ₐ[A] K := Ideal.ResidueField.liftₐ p (Algebra.ofId A K) le_rfl fun a ha ↦
    (IsUnit.mk0 (algebraMap A K a) ha : _)
  let _ : Algebra p.ResidueField K := f.toRingHom.toAlgebra
  have : IsScalarTower A p.ResidueField K := IsScalarTower.of_algebraMap_eq fun a ↦ (f.commutes a).symm
  exact tensor_trans p.ResidueField K (tensor_field K (h p))

/-- Let `φ j : B → C j` be homomorphisms of `A`-algebras, where `B` is noetherian and the `C j` are flat over `A`. If the family is
separating over all residue fields of `A`, then it is separating. -/
theorem of_residueField [IsNoetherianRing B] [∀ j, Module.Flat A (C j)]
    (h : ∀ (p : Ideal A) [p.IsPrime], IsSeparatingFamily fun j ↦ (baseChangeHom p.ResidueField (φ j)).toRingHom) :
    IsSeparatingFamily fun j ↦ (φ j).toRingHom := by
  intro g t hgt
  by_contra hne
  push Not at hne
  -- a prime ideal `q` with `g ∉ q` and `t ≠ 0` in `B_q`
  let a : Ideal B := LinearMap.ker (LinearMap.toSpanSingleton B B t)
  have ha (b : B) : b ∈ a ↔ b * t = 0 := by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  obtain ⟨q, hq, haq, hgq⟩ := Ideal.exists_le_prime_disjoint a (Submonoid.powers g) (by
    rw [Set.disjoint_left]
    rintro _ hb ⟨n, rfl⟩
    exact hne n ((ha _).mp hb))
  have hg : g ∉ q := fun hg ↦ Set.disjoint_left.mp hgq hg ⟨1, pow_one g⟩
  let p : Ideal A := q.comap (algebraMap A B)
  let R := Localization.AtPrime p
  let m : Ideal R := IsLocalRing.maximalIdeal R
  let Bq := Localization.AtPrime q
  let mq : Ideal Bq := IsLocalRing.maximalIdeal Bq
  have hgu : IsUnit (algebraMap B Bq g) := IsLocalization.map_units Bq (⟨g, hg⟩ : q.primeCompl)
  have key (n : ℕ) : algebraMap B Bq t ∈ mq ^ n := by
    obtain _ | n := n
    · simp
    let An := R ⧸ m ^ (n + 1)
    let I : Ideal An := m.map (Ideal.Quotient.mk (m ^ (n + 1)))
    have hI : IsNilpotent I := ⟨n + 1, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩
    have hmax : I.IsMaximal := by
      refine (Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk (m ^ (n + 1))) Ideal.Quotient.mk_surjective
        inferInstance).resolve_left fun htop ↦ ?_
      obtain ⟨k, hk⟩ := hI
      have htop' : I = ⊤ := htop
      rw [htop', Ideal.top_pow] at hk
      have : Nontrivial An := Ideal.Quotient.nontrivial_iff.mpr (fun h' ↦
        (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique (h'.symm.le.trans (Ideal.pow_le_self (Nat.succ_ne_zero n)))))
      exact absurd hk (by simp)
    let _ : Field (An ⧸ I) := Ideal.Quotient.field I
    have h1 : IsSeparatingFamily fun j ↦ (baseChangeHom (An ⧸ I) (baseChangeHom An (φ j))).toRingHom :=
      tensor_trans' An (An ⧸ I) (tensor_field_of_residueField h (An ⧸ I))
    have hproj (k : ℕ) : Module.Projective (An ⧸ I) (↥(I ^ k) ⧸ (I • ⊤ : Submodule An ↥(I ^ k))) := inferInstance
    have h2 : IsSeparatingFamily fun j ↦ (baseChangeHom An (φ j)).toRingHom := of_isNilpotent I hI h1
    obtain ⟨k, hk⟩ := h2 (1 ⊗ₜ g) (1 ⊗ₜ t) fun j ↦ by
      obtain ⟨k, hk⟩ := hgt j
      refine ⟨k, ?_⟩
      have hk' : φ j (g ^ k * t) = 0 := hk
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul]
      change (1 : An) ⊗ₜ[A] φ j (g ^ k * t) = 0
      rw [hk', TensorProduct.tmul_zero]
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul] at hk
    -- compare with `B_q`
    let f : R →+* Bq := Localization.localRingHom p q (algebraMap A B) rfl
    have hf : m ≤ mq.comap f := ((IsLocalRing.local_hom_TFAE f).out 1 4).mp
      (Localization.isLocalHom_localRingHom p q (algebraMap A B) rfl)
    let f' : An →+* Bq ⧸ mq ^ (n + 1) := Ideal.Quotient.lift (m ^ (n + 1)) ((Ideal.Quotient.mk (mq ^ (n + 1))).comp f) fun x hx ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      have h3 : m ^ (n + 1) ≤ (mq ^ (n + 1)).comap f := (Ideal.pow_right_mono hf _).trans (Ideal.le_comap_pow f _)
      exact h3 hx
    have hf' (a : A) : f' (algebraMap A An a) = algebraMap A (Bq ⧸ mq ^ (n + 1)) a := by
      change Ideal.Quotient.mk (mq ^ (n + 1)) (f (algebraMap A R a)) = Ideal.Quotient.mk (mq ^ (n + 1)) (algebraMap A Bq a)
      rw [Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply A B Bq]
    let F : An ⊗[A] B →ₐ[A] Bq ⧸ mq ^ (n + 1) := Algebra.TensorProduct.lift (⟨f', hf'⟩ : An →ₐ[A] _)
      (IsScalarTower.toAlgHom A B (Bq ⧸ mq ^ (n + 1))) fun _ _ ↦ Commute.all _ _
    have h4 := congrArg F hk
    have h4' : F (1 ⊗ₜ (g ^ k * t)) = Ideal.Quotient.mk (mq ^ (n + 1)) (algebraMap B Bq (g ^ k * t)) := by
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    rw [map_zero, h4'] at h4
    have h5 : algebraMap B Bq (g ^ k * t) ∈ mq ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp h4
    rw [map_mul, map_pow] at h5
    exact ((mq ^ (n + 1)).unit_mul_mem_iff_mem (hgu.pow k)).mp h5
  have hnoeth : IsNoetherianRing Bq := IsLocalization.isNoetherianRing q.primeCompl Bq inferInstance
  have h6 : algebraMap B Bq t ∈ (⨅ n : ℕ, mq ^ n : Ideal Bq) := Ideal.mem_iInf.mpr key
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing mq (IsLocalRing.maximalIdeal.isMaximal Bq).ne_top, Ideal.mem_bot,
    IsLocalization.map_eq_zero_iff q.primeCompl] at h6
  obtain ⟨s, hs⟩ := h6
  exact s.2 (haq ((ha _).mpr hs))

/-- Every element of `A' ⊗ B` comes from `A'' ⊗ B`, with a finitely generated subalgebra `A''` of `A'`. -/
private lemma exists_finset_mem_range (A' : Type*) [CommRing A'] [Algebra A A'] (x : A' ⊗[A] B) :
    ∃ s : Finset A', ∀ A'' : Subalgebra A A', (s : Set A') ⊆ A'' →
      ∃ y : A'' ⊗[A] B, Algebra.TensorProduct.map A''.val (AlgHom.id A B) y = x := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun A'' _ ↦ ⟨0, map_zero _⟩⟩
  | tmul a b => exact ⟨{a}, fun A'' h ↦ ⟨(⟨a, h (by simp)⟩ : A'') ⊗ₜ b, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨s', hs'⟩ := hy
    refine ⟨s ∪ s', fun A'' h ↦ ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at h
    obtain ⟨x', hx'⟩ := hs A'' h.1
    obtain ⟨y', hy'⟩ := hs' A'' h.2
    exact ⟨x' + y', by rw [map_add, hx', hy']⟩

/-- Let `φ j : B → C j` be homomorphisms of flat `A`-algebras, where `B` is noetherian. If the family is separating over all residue fields
of `A`, then it is separating after every base change `A → A'`. -/
theorem tensor_of_residueField [IsNoetherianRing B] [∀ j, Module.Flat A (C j)]
    (h : ∀ (p : Ideal A) [p.IsPrime], IsSeparatingFamily fun j ↦ (baseChangeHom p.ResidueField (φ j)).toRingHom)
    (A' : Type u) [CommRing A'] [Algebra A A'] : IsSeparatingFamily fun j ↦ (baseChangeHom A' (φ j)).toRingHom := by
  classical
  intro g t hgt
  obtain ⟨s, hs⟩ := exists_finset_mem_range A' g
  obtain ⟨s', hs'⟩ := exists_finset_mem_range A' t
  let A'' : Subalgebra A A' := Algebra.adjoin A (s ∪ s' : Finset A')
  have hA'' : Algebra.FiniteType A A'' := (Subalgebra.fg_iff_finiteType A'').mp (Subalgebra.fg_adjoin_finset _)
  obtain ⟨g', rfl⟩ := hs A'' (subset_trans (by simp) Algebra.subset_adjoin)
  obtain ⟨t', rfl⟩ := hs' A'' (subset_trans (by simp) Algebra.subset_adjoin)
  have hft : Algebra.FiniteType B (B ⊗[A] A'') := inferInstance
  have hn1 : IsNoetherianRing (B ⊗[A] A'') := Algebra.FiniteType.isNoetherianRing B _
  have hn2 : IsNoetherianRing (A'' ⊗[A] B) := isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm A B A'').toRingEquiv
  have h1 : IsSeparatingFamily fun j ↦ (baseChangeHom A'' (φ j)).toRingHom :=
    of_residueField fun p _ ↦ tensor_trans' A'' p.ResidueField (tensor_field_of_residueField h p.ResidueField)
  have hinj (j : J) : Function.Injective (Algebra.TensorProduct.map A''.val (AlgHom.id A (C j))) :=
    Module.Flat.rTensor_preserves_injective_linearMap A''.val.toLinearMap Subtype.val_injective
  have hcomm (j : J) (x : A'' ⊗[A] B) : baseChangeHom A' (φ j) (Algebra.TensorProduct.map A''.val (AlgHom.id A B) x) =
      Algebra.TensorProduct.map A''.val (AlgHom.id A (C j)) (baseChangeHom A'' (φ j) x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => rfl
    | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  obtain ⟨n, hn⟩ := h1 g' t' fun j ↦ by
    obtain ⟨n, hn⟩ := hgt j
    refine ⟨n, hinj j ?_⟩
    rw [map_zero]
    change Algebra.TensorProduct.map A''.val (AlgHom.id A (C j)) (baseChangeHom A'' (φ j) (g' ^ n * t')) = 0
    rw [← hcomm, map_mul, map_pow]
    exact hn
  exact ⟨n, by rw [← map_pow, ← map_mul, hn, map_zero]⟩

end Noetherian

end RingHom.IsSeparatingFamily
