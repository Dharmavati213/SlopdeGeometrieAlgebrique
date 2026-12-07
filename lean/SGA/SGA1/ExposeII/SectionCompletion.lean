/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Module.LocalizedModule.Basic
import SGA.SGA1.ExposeII.RegularImmersionSmooth
import SGA.SGA1.ExposeII.RegularSystemFiltration

/-!
# SGA 1, Exposé II, II.4.17 (iii bis): the completion along a section, as a sheaf

Let `X = Spec S` be of finite type over a noetherian `Y = Spec R`, let `i` be a section of `X` over `Y`, and let
`σ : S → R` be the map of rings. Let `J = ker σ`, let `y` be a point of `Y` and `x = i(y)`. II.4.17 says
that the following conditions are equivalent: (i) `X` is smooth over `Y` at `x`; (iii bis) there is an open
neighbourhood `U` of `y` such that the sheaf of algebras `lim i*(𝒪_X/𝒥^{m+1})` over `𝒪_Y` is isomorphic to
`𝒪_Y[[t₁, …, tₙ]]` over `U`.

We prove this equivalence in the form (`isSmoothAt_iff_exists_bijective_localized`): there are `f ∈ R` with
`f(y) ≠ 0` and `x₁, …, xₙ ∈ J` such that for all `m`, the map `R[t₁, …, tₙ]/(t)ᵐ → S/Jᵐ`, `tᵢ ↦ xᵢ`, becomes an
isomorphism if we invert `f`. The sheaf `i*(𝒪_X/𝒥ᵐ)` is the quasi-coherent sheaf of the `R`-algebra `S/Jᵐ`. So the
condition says that `𝒪_Y[t]/(t)ᵐ → i*(𝒪_X/𝒥ᵐ)` is an isomorphism over `U = D(f)`, for all `m`.
-/

open MvPolynomial Algebra

universe u

namespace SGA.SGA1.ExposeII

section RegularSystems

/-- A regular system of generators stays regular if we multiply all its members by the same unit. -/
lemma IsRegularSystemOfGenerators.smul_unit {A ι : Type*} [CommRing A] {x : ι → A}
    (hx : IsRegularSystemOfGenerators x) {s : A} (hs : IsUnit s) :
    IsRegularSystemOfGenerators fun i ↦ s * x i := by
  have hspan : Ideal.span (Set.range fun i ↦ s * x i) = Ideal.span (Set.range x) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨u, rfl⟩ := hs
      have : x i = (↑u⁻¹ : A) * (u * x i) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  intro d F hF hFx m
  have he : eval (fun i ↦ s * x i) F = s ^ d * eval x F := by
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hdeg' : ν.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF (mem_support_iff.mp hν)
    have hdeg : ∑ i ∈ ν.support, ν i = d := hdeg'
    rw [mul_left_comm, Finset.prod_congr rfl fun i _ ↦ mul_pow s (x i) (ν i),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hspan] at hFx ⊢
  rw [he] at hFx
  exact hx d F hF ((Ideal.unit_mul_mem_iff_mem _ (hs.pow d)).1 hFx) m

open RingTheory.Sequence in
/-- A sequence which is weakly regular at a prime `Q` of a noetherian ring is weakly regular on a basic open
neighbourhood of `Q`. -/
lemma exists_isWeaklyRegular_away {S : Type*} [CommRing S] [IsNoetherianRing S] (Q : Ideal S)
    [Q.IsPrime] (rs : List S)
    (h : IsWeaklyRegular (Localization.AtPrime Q) (rs.map (algebraMap S (Localization.AtPrime Q)))) :
    ∃ s ∉ Q, ∀ s' : S, s ∣ s' →
      IsWeaklyRegular (Localization.Away s') (rs.map (algebraMap S (Localization.Away s'))) := by
  classical
  have key (T : Type _) [CommRing T] [Algebra S T] :
      IsWeaklyRegular T (rs.map (algebraMap S T)) ↔ ∀ i : Fin rs.length, ∀ w : T,
        algebraMap S T rs[i] * w ∈ (Ideal.ofList (rs.take i)).map (algebraMap S T) →
          w ∈ (Ideal.ofList (rs.take i)).map (algebraMap S T) := by
    rw [isWeaklyRegular_iff_Fin]
    constructor
    · intro H i w hw
      have H' := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).1
        (H ⟨i, by rw [List.length_map]; exact i.2⟩) w
      simp only [List.getElem_map, ← List.map_take, ← Ideal.map_ofList, smul_eq_mul, Ideal.mul_top,
        Fin.getElem_fin] at H'
      exact H' hw
    · intro H i
      rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
      intro w hw
      have hi : (i : ℕ) < rs.length := by simpa using i.2
      simp only [List.getElem_map, ← List.map_take, ← Ideal.map_ofList, smul_eq_mul, Ideal.mul_top,
        Fin.getElem_fin] at hw ⊢
      exact H ⟨i, hi⟩ w hw
  rw [key] at h
  -- the colon ideals
  let I (i : Fin rs.length) : Ideal S := Ideal.ofList (rs.take i)
  let C (i : Fin rs.length) : Ideal S := Submodule.comap (LinearMap.mulLeft S rs[i]) (I i)
  have hC (i : Fin rs.length) : ∃ s ∉ Q, ∀ z ∈ C i, s * z ∈ I i := by
    obtain ⟨G, hG⟩ := IsNoetherian.noetherian (C i)
    have hz (z : S) (hz : z ∈ C i) : ∃ s : Q.primeCompl, (s : S) * z ∈ I i := by
      have hmem : algebraMap S (Localization.AtPrime Q) z ∈ (I i).map (algebraMap S _) := by
        refine h i _ ?_
        rw [← map_mul]
        have hz' : rs[i] * z ∈ I i := hz
        exact Ideal.mem_map_of_mem _ hz'
      obtain ⟨s, hs, hsz⟩ :=
        (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl (Localization.AtPrime Q) (I i) z).1
          hmem
      exact ⟨⟨s, hs⟩, hsz⟩
    choose! t ht using hz
    refine ⟨∏ z ∈ G, (t z : S), ?_, fun z hz ↦ ?_⟩
    · exact (Q.primeCompl.prod_mem fun z _ ↦ (t z).2 :)
    · have hle : C i ≤ Submodule.comap (LinearMap.mulLeft S (∏ z ∈ G, (t z : S))) (I i) := by
        rw [← hG, Submodule.span_le]
        intro z hzG
        have hzC : z ∈ C i := hG ▸ Submodule.subset_span hzG
        change (∏ z ∈ G, (t z : S)) * z ∈ I i
        rw [← Finset.mul_prod_erase _ _ hzG, mul_right_comm]
        exact Ideal.mul_mem_right _ _ (ht z hzC)
      exact hle hz
  choose s hsQ hs using hC
  refine ⟨∏ i, s i, (Q.primeCompl.prod_mem fun i _ ↦ hsQ i :), fun s' hs' ↦ (key _).2 fun i w hw ↦ ?_⟩
  obtain ⟨⟨z, ⟨_, k, rfl⟩⟩, hzk⟩ := IsLocalization.surj (Submonoid.powers s') w
  simp only at hzk
  have hu : IsUnit (algebraMap S (Localization.Away s') (s' ^ k)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit s').pow k
  have hz : algebraMap S (Localization.Away s') (rs[i] * z) ∈ (I i).map (algebraMap S _) := by
    rw [map_mul, ← hzk, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ hw
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers s')
    (Localization.Away s') (I i) (rs[i] * z)).1 hz
  have h₁ : s' ^ N * z ∈ C i := by
    change rs[i] * (s' ^ N * z) ∈ I i
    rw [mul_left_comm]
    exact hN
  have h₂ : s' * (s' ^ N * z) ∈ I i := by
    obtain ⟨c, hc⟩ := (Finset.dvd_prod_of_mem s (Finset.mem_univ i)).trans hs'
    have := Ideal.mul_mem_left (I i) c (hs i _ h₁)
    rwa [← mul_assoc, mul_comm c, ← hc] at this
  have h₃ : algebraMap S (Localization.Away s') z ∈ (I i).map (algebraMap S _) := by
    refine (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers s')
      (Localization.Away s') (I i) z).2 ⟨s' ^ (N + 1), ⟨N + 1, rfl⟩, ?_⟩
    rw [pow_succ', mul_assoc]
    exact h₂
  rw [← hzk] at h₃
  exact (Ideal.mul_unit_mem_iff_mem _ hu).1 h₃

end RegularSystems

section SectionMap

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}

/-- The map `R[t₁, …, tₙ]/(t)ᵐ → S/Jᵐ`, `tᵢ ↦ xᵢ`, for elements `xᵢ` of `J`. -/
noncomputable def sectionMap (J : Ideal S) (x : Fin n → S) (hx : ∀ i, x i ∈ J) (m : ℕ) :
    (MvPolynomial (Fin n) R ⧸ idealOfVars (Fin n) R ^ m) →ₐ[R] S ⧸ J ^ m :=
  Ideal.quotientMapₐ (J ^ m) (aeval x) (by
    rw [← Ideal.map_le_iff_le_comap]
    exact (map_aeval_pow_idealOfVars_le x m).trans (Ideal.pow_right_mono (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact hx i)) m))

lemma sectionMap_mk (J : Ideal S) (x : Fin n → S) (hx : ∀ i, x i ∈ J) (m : ℕ)
    (p : MvPolynomial (Fin n) R) :
    sectionMap J x hx m (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (aeval x p) :=
  rfl

/-- A fraction `z/s` in a localized module is zero if and only if an allowed denominator kills `z`. -/
lemma localizedModule_mk_eq_zero_iff {M : Type u} [AddCommGroup M] [Module R M] {T : Submonoid R}
    (z : M) (s : T) : LocalizedModule.mk z s = 0 ↔ ∃ c : T, c • z = 0 := by
  rw [← LocalizedModule.zero_mk (1 : T), LocalizedModule.mk_eq]
  simp only [one_smul, smul_zero]

/-- The localization of a linear map is bijective if its kernel and its cokernel are killed by powers of `f`. -/
lemma bijective_localizedModule_map {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M]
    [Module R N] (f : R) (φ : M →ₗ[R] N) (hinj : ∀ z, φ z = 0 → ∃ k : ℕ, f ^ k • z = 0)
    (hsurj : ∀ w, ∃ (k : ℕ) (z : M), φ z = f ^ k • w) :
    Function.Bijective (LocalizedModule.map (Submonoid.powers f) φ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using LocalizedModule.induction_on with | h z s => ?_
    rw [LocalizedModule.map_mk, localizedModule_mk_eq_zero_iff] at hz
    obtain ⟨⟨_, c, rfl⟩, hc⟩ := hz
    have hc' : φ (f ^ c • z) = 0 := by
      rw [map_smul]
      exact hc
    obtain ⟨k, hk⟩ := hinj _ hc'
    rw [localizedModule_mk_eq_zero_iff]
    refine ⟨⟨f ^ (k + c), k + c, rfl⟩, ?_⟩
    change f ^ (k + c) • z = 0
    rw [pow_add, mul_smul, hk]
  · intro w
    induction w using LocalizedModule.induction_on with | h w s => ?_
    obtain ⟨k, z, hz⟩ := hsurj w
    refine ⟨LocalizedModule.mk z (⟨f ^ k, k, rfl⟩ * s), ?_⟩
    rw [LocalizedModule.map_mk, hz, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, ← mul_smul]
    rw [mul_comm (s : R)]

/-- Conversely, the kernel and the cokernel are killed by powers of `f`. -/
lemma exists_of_bijective_localizedModule_map {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f : R} {φ : M →ₗ[R] N}
    (h : Function.Bijective (LocalizedModule.map (Submonoid.powers f) φ)) :
    (∀ z, φ z = 0 → ∃ k : ℕ, f ^ k • z = 0) ∧ ∀ w, ∃ (k : ℕ) (z : M), φ z = f ^ k • w := by
  constructor
  · intro z hz
    have h0 : LocalizedModule.mk z (1 : Submonoid.powers f) = 0 := by
      refine h.1 ?_
      rw [LocalizedModule.map_mk, hz, map_zero, LocalizedModule.zero_mk]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (localizedModule_mk_eq_zero_iff _ _).1 h0
    exact ⟨k, hk⟩
  · intro w
    obtain ⟨z, hz⟩ := h.2 (LocalizedModule.mk w 1)
    induction z using LocalizedModule.induction_on with | h z s => ?_
    rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at hz
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hz
    obtain ⟨_, l, rfl⟩ := s
    refine ⟨k + l, f ^ k • z, ?_⟩
    simp only [one_smul, Submonoid.smul_def] at hk
    rw [map_smul, hk, pow_add, mul_smul]

variable (σ : S →ₐ[R] R)

/-- The value of `σ` at a polynomial in elements of `ker σ` is its constant coefficient. -/
lemma apply_aeval_of_mem_ker {x : Fin n → S} (hx : ∀ i, x i ∈ RingHom.ker σ)
    (p : MvPolynomial (Fin n) R) : σ (aeval x p) = p.coeff 0 := by
  have hσx : (σ : S → R) ∘ x = 0 := funext fun i ↦ hx i
  rw [← AlgHom.comp_apply, comp_aeval]
  have : (aeval fun i ↦ σ (x i) : MvPolynomial (Fin n) R →ₐ[R] R) = aeval (0 : Fin n → R) := by
    congr 1
  rw [this]
  simp [constantCoeff_eq]

lemma sub_algebraMap_mem_ker (y : S) : y - algebraMap R S (σ y) ∈ RingHom.ker σ := by
  rw [RingHom.mem_ker, map_sub]
  simp

/-- II.4.17, (i) ⇒ (iii bis), the algebra: let `s J ⊆ (x₁, …, xₙ)` with `xᵢ ∈ J = ker σ`, and let the `xᵢ` be a
regular system of generators in `S_s`. Then `R[t]/(t)ᵐ → S/Jᵐ` is an isomorphism if we invert `σ(s)`. -/
theorem bijective_localized_sectionMap {x : Fin n → S} (hx : ∀ i, x i ∈ RingHom.ker σ) {s : S}
    (hs : ∀ j ∈ RingHom.ker σ, s * j ∈ Ideal.span (Set.range x))
    (hreg : IsRegularSystemOfGenerators fun i ↦ algebraMap S (Localization.Away s) (x i)) (m : ℕ) :
    Function.Bijective (LocalizedModule.map (Submonoid.powers (σ s))
      (sectionMap (RingHom.ker σ) x hx m).toLinearMap) := by
  classical
  set J := RingHom.ker σ
  set f := σ s
  have hxJ : Ideal.span (Set.range x) ≤ J := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact hx i)
  have hsf : s - algebraMap R S f ∈ J := sub_algebraMap_mem_ker σ s
  refine bijective_localizedModule_map f _ (fun z hz ↦ ?_) fun w ↦ ?_
  · -- the kernel
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hp : aeval x p ∈ J ^ m := Ideal.Quotient.eq_zero_iff_mem.1 hz
    have key : ∀ d ≤ m, ∃ k : ℕ, C (f ^ k) * p ∈ idealOfVars (Fin n) R ^ d := by
      intro d
      induction d with
      | zero => exact fun _ ↦ ⟨0, by simp⟩
      | succ d ih =>
        intro hd
        obtain ⟨k, hk⟩ := ih (by omega)
        set p' := C (f ^ k) * p
        let F := homogeneousComponent d p'
        have hF : F.IsHomogeneous d := homogeneousComponent_isHomogeneous d p'
        have hp'F : p' - F ∈ idealOfVars (Fin n) R ^ (d + 1) := by
          rw [mem_pow_idealOfVars_iff']
          intro ν hν
          rw [coeff_sub, coeff_homogeneousComponent]
          split_ifs with h
          · exact sub_self _
          · rw [sub_zero]
            exact (mem_pow_idealOfVars_iff' d p').1 hk ν (by omega)
        have hmap (q : MvPolynomial (Fin n) R) (e : ℕ) (hq : q ∈ idealOfVars (Fin n) R ^ e) :
            aeval x q ∈ J ^ e :=
          Ideal.pow_right_mono hxJ e (map_aeval_pow_idealOfVars_le x e (Ideal.mem_map_of_mem _ hq))
        have hFJ : aeval x F ∈ J ^ (d + 1) := by
          have h₁ : aeval x p' ∈ J ^ (d + 1) := by
            refine Ideal.pow_le_pow_right hd ?_
            rw [map_mul]
            exact Ideal.mul_mem_left _ _ hp
          have h₂ := hmap _ _ hp'F
          rw [map_sub] at h₂
          have := sub_mem h₁ h₂
          rwa [sub_sub_cancel] at this
        -- in `S_s`
        let E := Localization.Away s
        let xE : Fin n → E := fun i ↦ algebraMap S E (x i)
        have hJE : J.map (algebraMap S E) = Ideal.span (Set.range xE) := by
          refine le_antisymm ?_ ?_
          · rw [Ideal.map_le_iff_le_comap]
            intro j hj
            rw [Ideal.mem_comap]
            have h₁ : algebraMap S E (s * j) ∈ Ideal.span (Set.range xE) := by
              have := Ideal.mem_map_of_mem (algebraMap S E) (hs j hj)
              rwa [Ideal.map_span, ← Set.range_comp] at this
            rw [map_mul] at h₁
            exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit s)).1 h₁
          · rw [Ideal.span_le]
            rintro _ ⟨i, rfl⟩
            exact Ideal.mem_map_of_mem _ (hx i)
        let FE : MvPolynomial (Fin n) E := MvPolynomial.map (algebraMap R E) F
        have hFE : eval xE FE ∈ Ideal.span (Set.range xE) ^ (d + 1) := by
          have e : eval xE FE = algebraMap S E (aeval x F) := by
            rw [eval_map, aeval_def, eval₂_comp_left, ← IsScalarTower.algebraMap_eq]
            rfl
          rw [e, ← hJE, ← Ideal.map_pow]
          exact Ideal.mem_map_of_mem _ hFJ
        have hcoeff (ν : Fin n →₀ ℕ) : ∃ N : ℕ, f ^ N * F.coeff ν = 0 := by
          have h₁ := hreg d FE (hF.map _) hFE ν
          change coeff ν (MvPolynomial.map (algebraMap R E) F) ∈ Ideal.span (Set.range xE) at h₁
          rw [coeff_map, ← hJE, IsScalarTower.algebraMap_apply R S E] at h₁
          obtain ⟨_, ⟨N, rfl⟩, hN⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
            (Submonoid.powers s) E J _).1 h₁
          refine ⟨N, ?_⟩
          have : σ (s ^ N * algebraMap R S (F.coeff ν)) = 0 := hN
          rwa [map_mul, map_pow, AlgHom.commutes] at this
        choose N hN using hcoeff
        let M := ∑ ν ∈ F.support, N ν
        have hM : C (f ^ M) * F = 0 := by
          ext ν
          rw [coeff_C_mul, coeff_zero]
          by_cases hν : ν ∈ F.support
          · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le
              (Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _) hν)
            have hM' : M = N ν + c := hc
            rw [hM', pow_add, mul_right_comm, hN, zero_mul]
          · rw [notMem_support_iff.1 hν, mul_zero]
        refine ⟨M + k, ?_⟩
        have e : C (f ^ (M + k)) * p = C (f ^ M) * (p' - F) := by
          rw [mul_sub, hM, sub_zero, pow_add, C_mul, mul_assoc]
        rw [e]
        exact Ideal.mul_mem_left _ _ hp'F
    obtain ⟨k, hk⟩ := key m le_rfl
    refine ⟨k, ?_⟩
    change Ideal.Quotient.mk _ (f ^ k • p) = 0
    rw [smul_eq_C_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hk
  · -- the cokernel
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    have step (d : ℕ) (j : S) (hj : j ∈ J ^ d) : ∃ (k : ℕ) (p : MvPolynomial (Fin n) R),
        algebraMap R S (f ^ k) * j - aeval x p ∈ J ^ (d + 1) := by
      have h₁ : s ^ d * j ∈ Ideal.span (Set.range x) ^ d := by
        have hle : Ideal.span {s} * J ≤ Ideal.span (Set.range x) := by
          rw [Ideal.mul_le]
          intro a ha b hb
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
          rw [mul_assoc]
          exact Ideal.mul_mem_left _ _ (hs b hb)
        refine Ideal.pow_right_mono hle d ?_
        rw [mul_pow, Ideal.span_singleton_pow]
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hj
      obtain ⟨W, hW, hWx⟩ := (mem_span_pow_iff_exists_isHomogeneous x d _).1 h₁
      let p : MvPolynomial (Fin n) R := MvPolynomial.map (σ : S →+* R) W
      refine ⟨d, p, ?_⟩
      have h₂ : eval x (W - MvPolynomial.map (algebraMap R S) p) ∈ J ^ (d + 1) := by
        rw [eval_eq, pow_succ']
        refine Ideal.sum_mem _ fun ν hν ↦ Ideal.mul_mem_mul ?_ ?_
        · rw [coeff_sub, coeff_map, coeff_map]
          exact sub_algebraMap_mem_ker σ _
        · have hν' : ν.degree = d := by
            have hom : (W - MvPolynomial.map (algebraMap R S) p).IsHomogeneous d :=
              hW.sub ((hW.map _).map _)
            have := hom (mem_support_iff.mp hν)
            rw [Finsupp.degree_eq_weight_one]
            exact this
          have := (mem_span_pow_iff_exists_isHomogeneous x d _).mpr
            ⟨monomial ν 1, isHomogeneous_monomial _ hν', rfl⟩
          refine Ideal.pow_right_mono hxJ d ?_
          simpa [eval_monomial, Finsupp.prod] using this
      have h₃ : (algebraMap R S (f ^ d) - s ^ d) * j ∈ J ^ (d + 1) := by
        rw [pow_succ']
        refine Ideal.mul_mem_mul ?_ hj
        have : s ^ d - algebraMap R S f ^ d ∈ J :=
          Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ d) hsf
        rw [map_pow, ← neg_sub]
        exact neg_mem this
      have e : algebraMap R S (f ^ d) * j - aeval x p =
          (algebraMap R S (f ^ d) - s ^ d) * j +
            eval x (W - MvPolynomial.map (algebraMap R S) p) := by
        have e₁ : aeval x p = eval x (MvPolynomial.map (algebraMap R S) p) := by
          rw [eval_map, aeval_def]
        rw [map_sub, hWx, e₁]
        ring
      rw [e]
      exact add_mem h₃ h₂
    have key (d : ℕ) : ∃ (k : ℕ) (p : MvPolynomial (Fin n) R),
        algebraMap R S (f ^ k) * y - aeval x p ∈ J ^ d := by
      induction d with
      | zero => exact ⟨0, 0, by simp⟩
      | succ d ih =>
        obtain ⟨k, p, hk⟩ := ih
        obtain ⟨k', p', hk'⟩ := step d _ hk
        refine ⟨k' + k, C (f ^ k') * p + p', ?_⟩
        have e : algebraMap R S (f ^ (k' + k)) * y - aeval x (C (f ^ k') * p + p') =
            algebraMap R S (f ^ k') * (algebraMap R S (f ^ k) * y - aeval x p) - aeval x p' := by
          rw [map_add, map_mul, aeval_C, pow_add, map_mul]
          ring
        rw [e]
        exact hk'
    obtain ⟨k, p, hk⟩ := key m
    refine ⟨k, Ideal.Quotient.mk _ p, ?_⟩
    change Ideal.Quotient.mk (J ^ m) (aeval x p) = Ideal.Quotient.mk (J ^ m) (f ^ k • y)
    rw [Algebra.smul_def]
    exact (Ideal.Quotient.eq.2 hk).symm

variable [IsNoetherianRing R] [FiniteType R S]

/-- II.4.17, (i) ⇒ (iii bis): suppose that `S` is smooth over `R` at the point of the section over the prime `q`. There are
`f ∉ q` and `xᵢ ∈ J` such that `R[t]/(t)ᵐ → S/Jᵐ`, `tᵢ ↦ xᵢ`, is an isomorphism for all `m`, if we invert `f`. -/
theorem exists_bijective_localized_of_isSmoothAt (q : Ideal R) [q.IsPrime]
    (h : IsSmoothAt R (q.comap σ)) :
    ∃ f ∉ q, ∃ (n : ℕ) (x : Fin n → S) (hx : ∀ i, x i ∈ RingHom.ker σ), ∀ m,
      Function.Bijective (LocalizedModule.map (Submonoid.powers f)
        (sectionMap (RingHom.ker σ) x hx m).toLinearMap) := by
  classical
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  let Q : Ideal S := q.comap σ
  let P := Localization.AtPrime Q
  have hJQ : RingHom.ker σ ≤ Q := fun j hj ↦ by
    change σ j ∈ q
    rw [RingHom.mem_ker.1 hj]
    exact q.zero_mem
  obtain ⟨n, y, hy, hyreg⟩ := (isSmoothAt_iff_exists_isRegularSystemOfGenerators_ker σ Q hJQ).1 h
  -- a common denominator
  have hyJ (i : Fin n) : ∃ (j : S) (u : S), j ∈ RingHom.ker σ ∧ u ∉ Q ∧
      y i * algebraMap S P u = algebraMap S P j := by
    have : y i ∈ (RingHom.ker σ).map (algebraMap S P) := hy ▸ Ideal.subset_span ⟨i, rfl⟩
    obtain ⟨⟨j, u⟩, hju⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl P).1 this
    exact ⟨j, u, j.2, u.2, hju⟩
  choose j u hj hu hju using hyJ
  let a : S := ∏ i, u i
  have haQ : a ∉ Q := (Q.primeCompl.prod_mem fun i _ ↦ hu i :)
  have haP : IsUnit (algebraMap S P a) := IsLocalization.map_units P (⟨a, haQ⟩ : Q.primeCompl)
  let x (i : Fin n) : S := j i * ∏ k ∈ Finset.univ.erase i, u k
  have hx (i : Fin n) : x i ∈ RingHom.ker σ := Ideal.mul_mem_right _ _ (hj i)
  have hxy (i : Fin n) : algebraMap S P (x i) = algebraMap S P a * y i := by
    have : a = u i * ∏ k ∈ Finset.univ.erase i, u k :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [this, map_mul, map_mul, ← hju i]
    ring
  have hxreg : IsRegularSystemOfGenerators fun i ↦ algebraMap S P (x i) := by
    have := hyreg.smul_unit haP
    simpa only [hxy] using this
  have hspan : Ideal.span (Set.range fun i ↦ algebraMap S P (x i)) =
      (RingHom.ker σ).map (algebraMap S P) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_map_of_mem _ (hx i)
    · rw [← hy, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine (Ideal.unit_mul_mem_iff_mem _ haP).1 ?_
      rw [← hxy]
      exact Ideal.subset_span ⟨i, rfl⟩
  -- a neighbourhood where the `xᵢ` generate `J`
  obtain ⟨s₁, hs₁, hs₁J⟩ : ∃ s ∉ Q, ∀ z ∈ RingHom.ker σ, s * z ∈ Ideal.span (Set.range x) := by
    obtain ⟨G, hG⟩ := IsNoetherian.noetherian (RingHom.ker σ)
    have hz (z : S) (hz : z ∈ RingHom.ker σ) :
        ∃ s : Q.primeCompl, (s : S) * z ∈ Ideal.span (Set.range x) := by
      have hmem : algebraMap S P z ∈ (Ideal.span (Set.range x)).map (algebraMap S P) := by
        rw [Ideal.map_span, ← Set.range_comp]
        have := Ideal.mem_map_of_mem (algebraMap S P) hz
        rw [← hspan] at this
        exact this
      obtain ⟨s, hs, hsz⟩ :=
        (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl P _ z).1 hmem
      exact ⟨⟨s, hs⟩, hsz⟩
    choose! t ht using hz
    refine ⟨∏ z ∈ G, (t z : S), (Q.primeCompl.prod_mem fun z _ ↦ (t z).2 :), fun z hz ↦ ?_⟩
    have hle : RingHom.ker σ ≤
        Submodule.comap (LinearMap.mulLeft S (∏ z ∈ G, (t z : S))) (Ideal.span (Set.range x)) := by
      rw [← hG, Submodule.span_le]
      intro z hzG
      have hzJ : z ∈ RingHom.ker σ := hG ▸ Submodule.subset_span hzG
      change (∏ z ∈ G, (t z : S)) * z ∈ Ideal.span (Set.range x)
      rw [← Finset.mul_prod_erase _ _ hzG, mul_right_comm]
      exact Ideal.mul_mem_right _ _ (ht z hzJ)
    exact hle hz
  -- a neighbourhood where the `xᵢ` form a regular system of generators
  have hne : Ideal.span (Set.range fun i ↦ algebraMap S P (x i)) ≠ ⊤ := by
    rw [hspan]
    intro htop
    have hle : (RingHom.ker σ).map (algebraMap S P) ≤ IsLocalRing.maximalIdeal P := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hJQ
    rw [htop, top_le_iff] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal P).ne_top hle
  have hweak := isWeaklyRegular_of_isRegularSystemOfGenerators _ hne hxreg
  have hlist : (List.ofFn fun i ↦ algebraMap S P (x i)) = (List.ofFn x).map (algebraMap S P) :=
    List.map_ofFn.symm
  rw [hlist] at hweak
  obtain ⟨s₂, hs₂, hs₂w⟩ := exists_isWeaklyRegular_away Q (List.ofFn x) hweak
  let s := s₁ * s₂
  have hQp : Q.IsPrime := inferInstance
  have hsQ : s ∉ Q := fun hs ↦ (hQp.mem_or_mem hs).elim hs₁ hs₂
  have hreg : IsRegularSystemOfGenerators fun i ↦ algebraMap S (Localization.Away s) (x i) := by
    have hw := hs₂w s (dvd_mul_left _ _)
    rw [List.map_ofFn] at hw
    have := (isRegularSystemOfGenerators_of_isWeaklyRegular _ hw).comp_equiv
      (finCongr (List.length_ofFn (f := algebraMap S (Localization.Away s) ∘ x)).symm)
    convert this using 1
    ext i
    simp
  refine ⟨σ s, hsQ, n, x, hx, bijective_localized_sectionMap σ hx (fun z hz ↦ ?_) hreg⟩
  change s₁ * s₂ * z ∈ _
  rw [mul_comm s₁, mul_assoc]
  exact Ideal.mul_mem_left _ _ (hs₁J z hz)

/-- II.4.17, (iii bis) ⇒ (i). -/
theorem isSmoothAt_of_bijective_localized (q : Ideal R) [q.IsPrime] {f : R} (hf : f ∉ q)
    {x : Fin n → S} (hx : ∀ i, x i ∈ RingHom.ker σ)
    (h : ∀ m, Function.Bijective (LocalizedModule.map (Submonoid.powers f)
      (sectionMap (RingHom.ker σ) x hx m).toLinearMap)) :
    IsSmoothAt R (q.comap σ) := by
  classical
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  let Q : Ideal S := q.comap σ
  let P := Localization.AtPrime Q
  let J : Ideal S := RingHom.ker σ
  have hJQ : J ≤ Q := fun j hj ↦ by
    change σ j ∈ q
    rw [RingHom.mem_ker.1 hj]
    exact q.zero_mem
  have hunit (s : S) (hs : s ∉ Q) : IsUnit (algebraMap S P s) :=
    IsLocalization.map_units P (⟨s, hs⟩ : Q.primeCompl)
  have hRS (r : R) (hr : r ∉ q) : algebraMap R S r ∉ Q := fun hmem ↦ hr (by
    have : σ (algebraMap R S r) ∈ q := hmem
    rwa [AlgHom.commutes] at this)
  have hxJ : Ideal.span (Set.range x) ≤ J := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact hx i)
  -- the `xᵢ` generate `J` at `Q`
  let xP : Fin n → P := fun i ↦ algebraMap S P (x i)
  have hJP : J.map (algebraMap S P) ≤ IsLocalRing.maximalIdeal P := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hJQ
  have hle : Ideal.span (Set.range xP) ≤ J.map (algebraMap S P) := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_map_of_mem _ (hx i))
  have hgen : J.map (algebraMap S P) ≤
      Ideal.span (Set.range xP) ⊔ IsLocalRing.maximalIdeal P • J.map (algebraMap S P) := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap]
    obtain ⟨k, p, hp⟩ := (exists_of_bijective_localizedModule_map (h 2)).2 (Ideal.Quotient.mk _ z)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    have hp' : aeval x p - f ^ k • z ∈ J ^ 2 := Ideal.Quotient.eq.1 hp
    have h0 : p.coeff 0 = 0 := by
      have h₁ : σ (aeval x p - f ^ k • z) = 0 := Ideal.pow_le_self two_ne_zero hp'
      rw [map_sub, apply_aeval_of_mem_ker σ hx, map_smul, RingHom.mem_ker.1 hz, smul_zero,
        sub_zero] at h₁
      exact h₁
    have hpx : aeval x p ∈ Ideal.span (Set.range x) := by
      have h₁ : p ∈ idealOfVars (Fin n) R ^ 1 := by
        rw [mem_pow_idealOfVars_iff']
        intro ν hν
        have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
        rw [this, h0]
      have := map_aeval_pow_idealOfVars_le x 1 (Ideal.mem_map_of_mem _ h₁)
      rwa [pow_one] at this
    have h₂ : algebraMap S P (f ^ k • z) ∈
        Ideal.span (Set.range xP) ⊔ IsLocalRing.maximalIdeal P • J.map (algebraMap S P) := by
      have e : f ^ k • z = aeval x p - (aeval x p - f ^ k • z) := by ring
      rw [e, map_sub]
      refine sub_mem (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
      · have := Ideal.mem_map_of_mem (algebraMap S P) hpx
        rwa [Ideal.map_span, ← Set.range_comp] at this
      · have h₃ := Ideal.mem_map_of_mem (algebraMap S P) hp'
        rw [pow_two, Ideal.map_mul] at h₃
        exact Ideal.mul_mono_left hJP h₃
    rw [show f ^ k • z = algebraMap R S f ^ k * z by rw [Algebra.smul_def, map_pow], map_mul,
      map_pow] at h₂
    exact (Ideal.unit_mul_mem_iff_mem _ ((hunit _ (hRS f hf)).pow k)).1 h₂
  have hspan : Ideal.span (Set.range xP) = J.map (algebraMap S P) := by
    refine le_antisymm hle ?_
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) hgen
  -- they are a regular system
  refine (isSmoothAt_iff_exists_isRegularSystemOfGenerators_ker σ Q hJQ).2 ⟨n, xP, hspan, ?_⟩
  intro d F hF hFx ν
  rw [hspan] at hFx ⊢
  -- a common denominator of the coefficients
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset Q.primeCompl
    (F.support.image F.coeff)
  have hb' (μ : Fin n →₀ ℕ) : ∃ c : S, algebraMap S P c = algebraMap S P b * F.coeff μ := by
    by_cases hμ : μ ∈ F.support
    · obtain ⟨c, hc⟩ := hb _ (Finset.mem_image_of_mem _ hμ)
      exact ⟨c, by rw [hc, Algebra.smul_def]⟩
    · exact ⟨0, by rw [notMem_support_iff.1 hμ, mul_zero, map_zero]⟩
  choose c hc using hb'
  let G : MvPolynomial (Fin n) S := ∑ μ ∈ F.support, monomial μ (c μ)
  have hGc (μ : Fin n →₀ ℕ) (hμ : μ ∈ F.support) : G.coeff μ = c μ := by
    rw [coeff_sum, Finset.sum_eq_single μ, coeff_monomial, if_pos rfl]
    · intro μ' _ hne
      rw [coeff_monomial, if_neg hne]
    · exact fun hn ↦ absurd hμ hn
  have hdeg (μ : Fin n →₀ ℕ) (hμ : μ ∈ F.support) : μ.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.mp hμ)
  have hGhom : G.IsHomogeneous d :=
    IsHomogeneous.sum _ _ _ fun μ hμ ↦ isHomogeneous_monomial _ (hdeg μ hμ)
  have hGF : MvPolynomial.map (algebraMap S P) G = C (algebraMap S P b) * F := by
    ext μ
    rw [coeff_map, coeff_C_mul]
    by_cases hμ : μ ∈ F.support
    · rw [hGc μ hμ, hc]
    · have : G.coeff μ = 0 := by
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun μ' hμ' ↦ ?_
        rw [coeff_monomial, if_neg]
        rintro rfl
        exact hμ hμ'
      rw [this, map_zero, notMem_support_iff.1 hμ, mul_zero]
  -- the value of `G` is in `J^(d+1)`, up to a factor outside `Q`
  have hGx : algebraMap S P (eval x G) ∈ (J ^ (d + 1)).map (algebraMap S P) := by
    have e : algebraMap S P (eval x G) = algebraMap S P b * eval xP F := by
      have e₁ : algebraMap S P (eval x G) = eval xP (MvPolynomial.map (algebraMap S P) G) := by
        rw [eval_map]
        exact eval₂_comp_left (algebraMap S P) (RingHom.id S) x G
      rw [e₁, hGF, map_mul, eval_C]
    rw [e, Ideal.map_pow]
    exact Ideal.mul_mem_left _ _ hFx
  obtain ⟨s, hsQ, hs⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl P (J ^ (d + 1)) _).1 hGx
  -- the polynomial with coefficients `σ(s) σ(coefficients of G)`
  let G₀ : MvPolynomial (Fin n) R := C (σ s) * MvPolynomial.map (σ : S →+* R) G
  have hG₀ : aeval x G₀ ∈ J ^ (d + 1) := by
    have h₁ : eval x (G - MvPolynomial.map (algebraMap R S) (MvPolynomial.map (σ : S →+* R) G)) ∈
        J ^ (d + 1) := by
      rw [eval_eq, pow_succ']
      refine Ideal.sum_mem _ fun μ hμ ↦ Ideal.mul_mem_mul ?_ ?_
      · rw [coeff_sub, coeff_map, coeff_map]
        exact sub_algebraMap_mem_ker σ _
      · have hμ' : μ.degree = d := by
          have hom : (G - MvPolynomial.map (algebraMap R S)
              (MvPolynomial.map (σ : S →+* R) G)).IsHomogeneous d := hGhom.sub ((hGhom.map _).map _)
          rw [Finsupp.degree_eq_weight_one]
          exact hom (mem_support_iff.mp hμ)
        have := (mem_span_pow_iff_exists_isHomogeneous x d _).mpr
          ⟨monomial μ 1, isHomogeneous_monomial _ hμ', rfl⟩
        refine Ideal.pow_right_mono hxJ d ?_
        simpa [eval_monomial, Finsupp.prod] using this
    have h₂ : (s - algebraMap R S (σ s)) * eval x G ∈ J ^ (d + 1) := by
      rw [pow_succ']
      refine Ideal.mul_mem_mul (sub_algebraMap_mem_ker σ s) (Ideal.pow_right_mono hxJ d ?_)
      exact (mem_span_pow_iff_exists_isHomogeneous x d _).2 ⟨G, hGhom, rfl⟩
    have e : aeval x G₀ = s * eval x G - (s - algebraMap R S (σ s)) * eval x G -
        algebraMap R S (σ s) *
          eval x (G - MvPolynomial.map (algebraMap R S) (MvPolynomial.map (σ : S →+* R) G)) := by
      have e₁ : aeval x (MvPolynomial.map (σ : S →+* R) G) =
          eval x (MvPolynomial.map (algebraMap R S) (MvPolynomial.map (σ : S →+* R) G)) := by
        rw [eval_map, aeval_def]
      rw [map_mul, aeval_C, map_sub, e₁]
      ring
    rw [e]
    exact sub_mem (sub_mem hs h₂) (Ideal.mul_mem_left _ _ h₁)
  -- so the coefficients of `G₀` vanish near `q`
  obtain ⟨k, hk⟩ := (exists_of_bijective_localizedModule_map (h (d + 1))).1
    (Ideal.Quotient.mk _ G₀) (Ideal.Quotient.eq_zero_iff_mem.2 hG₀)
  have hk' : f ^ k • G₀ ∈ idealOfVars (Fin n) R ^ (d + 1) := Ideal.Quotient.eq_zero_iff_mem.1 hk
  by_cases hν : ν ∈ F.support
  · have h₀ : f ^ k * (σ s * σ (c ν)) = 0 := by
      have := (mem_pow_idealOfVars_iff' _ _).1 hk' ν (by rw [hdeg ν hν]; omega)
      rw [coeff_smul, coeff_C_mul, coeff_map, hGc ν hν, smul_eq_mul] at this
      exact this
    have h₁ : algebraMap S P (c ν) ∈ J.map (algebraMap S P) := by
      have hu : IsUnit (algebraMap S P (algebraMap R S (f ^ k * σ s))) := by
        refine hunit _ (hRS _ fun hmem ↦ ?_)
        rcases ‹q.IsPrime›.mem_or_mem hmem with h' | h'
        · exact hf (‹q.IsPrime›.mem_of_pow_mem k h')
        · exact hsQ h'
      refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ?_
      rw [← map_mul]
      refine Ideal.mem_map_of_mem _ ?_
      change σ _ = 0
      rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_assoc, h₀]
    rw [hc] at h₁
    exact (Ideal.unit_mul_mem_iff_mem _ (hunit _ b.2)).1 h₁
  · rw [notMem_support_iff.1 hν]
    exact Ideal.zero_mem _

/-- **II.4.17, (i) ⇔ (iii bis)**, affine form: let `R` be noetherian, `S` of finite type over `R`, and `σ : S → R` an
`R`-algebra retraction (a section `i` of `X = Spec S` over `Y = Spec R`), with `J = ker σ`. Let `y` be the point
of `Y` given by the prime `q`, and `x = i(y)`. Then `X` is smooth over `Y` at `x` if and only if there are an open
neighbourhood `U = D(f)` of `y` and `x₁, …, xₙ ∈ J` such that for all `m` the map `R[t]/(t)ᵐ → S/Jᵐ`, `tᵢ ↦ xᵢ`,
is an isomorphism over `U`.

SGA's condition (iii bis) is about the limit over `m`: the sheaf of algebras `lim i*(𝒪_X/𝒥ᵐ)` is isomorphic to
`𝒪_Y[[t]]` over `U`. Here the isomorphisms are compatible with the projections to the finite levels. SGA takes any
scheme `X` in which `i(Y)` is closed; here `X` and `Y` are affine. -/
theorem isSmoothAt_iff_exists_bijective_localized (q : Ideal R) [q.IsPrime] :
    IsSmoothAt R (q.comap σ) ↔
      ∃ f ∉ q, ∃ (n : ℕ) (x : Fin n → S) (hx : ∀ i, x i ∈ RingHom.ker σ), ∀ m,
        Function.Bijective (LocalizedModule.map (Submonoid.powers f)
          (sectionMap (RingHom.ker σ) x hx m).toLinearMap) :=
  ⟨exists_bijective_localized_of_isSmoothAt σ q, fun ⟨_, hf, _, _, hx, h⟩ ↦
    isSmoothAt_of_bijective_localized σ q hf hx h⟩

end SectionMap

end SGA.SGA1.ExposeII
