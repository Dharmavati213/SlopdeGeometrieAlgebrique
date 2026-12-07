/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.IsSepClosed
import SGA.Foundations.CommAlg.GaloisDualBasisTensor
import SGA.Foundations.Limits.EtaleOverPolynomialModel
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothDescent

/-!
# SGA 4 XV 3.1 over a normal domain with separably closed fraction field

Let `O` be a normal domain with separably closed fraction field `K`, not necessarily noetherian, and `R` a domain, étale over `O[t, x₁, …, xₙ]`, such that `R/t`
is a domain. Let `Ω` be a Galois extension of the fraction field of `R`, of degree invertible in `O`, which is étale where `c ≠ 0`, for some `c ∈ O` not
zero in `R/t`. If `Ω` splits along `t = 0`, then it becomes trivial on an étale neighbourhood of any point of `t = 0`, after inverting `c`
(`exists_etale_of_splits`).

Everything is defined over a normal subring `A` of `O`, of finite type over `ℤ`, and over a larger one which contains a root of high order of `c`. So
`exists_normalization_etale_away` applies.
-/

universe u

open scoped TensorProduct
open IsLocalRing

namespace SGA.SGA1.ExposeXIII

/-- Let `R = O ⊗ R₀`, with `R₀` smooth over a subring `A₀` of `O`. For `A` large between `A₀` and `O`, the subring `R₁ = A ⊗ R₀` of `R` contains a given finite
subset. -/
theorem exists_level {O R : Type u} [CommRing O] [CommRing R] [IsDomain R] [Algebra O R] (A₀ : Subalgebra ℤ O) (R₀ : Type u) [CommRing R₀]
    [Algebra A₀ R₀] [Algebra.Smooth A₀ R₀] (t₀ : R₀) [Algebra.Smooth A₀ (R₀ ⧸ Ideal.span {t₀})] (e : O ⊗[A₀] R₀ ≃ₐ[O] R) (W : Finset R) :
    ∃ T : Finset O, ∀ A : Subalgebra ℤ O, (↑T : Set O) ⊆ A → A₀ ≤ A → ∃ (R₁ : Type u) (_ : CommRing R₁) (_ : IsDomain R₁) (_ : Algebra A R₁)
      (_ : Algebra.Smooth A R₁) (m : R₁ →+* R) (t₁ : R₁), Function.Injective m ∧ (∀ x : A, m (algebraMap A R₁ x) = algebraMap O R x) ∧
      (∀ r ∈ W, r ∈ m.range) ∧ m t₁ = e (1 ⊗ₜ t₀) ∧ Algebra.Smooth A (R₁ ⧸ Ideal.span {t₁}) ∧
      (∀ x, m x ∈ Ideal.span {e (1 ⊗ₜ t₀)} → x ∈ Ideal.span {t₁}) ∧ (∀ ρ : R₀, e (1 ⊗ₜ ρ) ∈ m.range) ∧
      ∀ x, m x ∈ Subring.closure (algebraMap O R '' A ∪ Set.range fun ρ : R₀ => e (1 ⊗ₜ ρ)) := by
  classical
  choose S hS using fun z : O ⊗[A₀] R₀ => TensorProduct.exists_finset z
  refine ⟨W.biUnion fun r => (S (e.symm r)).image Prod.fst, fun A hT hA => ?_⟩
  let : Algebra A₀ A := (Subalgebra.inclusion hA).toRingHom.toAlgebra
  have htow : IsScalarTower A₀ A O := .of_algebraMap_eq fun _ => rfl
  have hAO : Function.Injective (algebraMap A O) := Subtype.val_injective
  let R₁ := A ⊗[A₀] R₀
  have hmi := levelMap_injective (A₀ := A₀) (A := A) (O := O) R₀ hAO
  let m : R₁ →+* R := (e : O ⊗[A₀] R₀ →+* R).comp (levelMap A₀ A O R₀ : R₁ →+* O ⊗[A₀] R₀)
  have hm : ∀ x, m x = e (levelMap A₀ A O R₀ x) := fun _ => rfl
  have hminj : Function.Injective m := e.injective.comp hmi
  have hdom : IsDomain R₁ := hminj.isDomain m
  have hmt : ∀ (x : A) (ρ : R₀), m (x ⊗ₜ ρ) = e ((x : O) ⊗ₜ ρ) := fun _ _ => rfl
  refine ⟨R₁, inferInstance, hdom, inferInstance, inferInstance, m, 1 ⊗ₜ t₀, hminj, fun x => ?_, fun r hr => ?_, hmt 1 t₀,
    smooth_quotient_span_tmul R₀ t₀, fun x hx => ?_, fun ρ => ⟨1 ⊗ₜ ρ, hmt 1 ρ⟩, fun x => ?_⟩
  · rw [hm, AlgHom.commutes]
    exact e.commutes (x : O)
  · have h1 : ∀ p ∈ S (e.symm r), p.1 ∈ A := fun p hp =>
      hT (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image_of_mem _ hp⟩))
    refine ⟨∑ p ∈ (S (e.symm r)).attach, (⟨p.1.1, h1 p.1 p.2⟩ : A) ⊗ₜ p.1.2, ?_⟩
    rw [map_sum]
    simp_rw [hmt]
    rw [← map_sum, Finset.sum_attach (S (e.symm r)) (fun p => (p.1 : O) ⊗ₜ[A₀] p.2), ← hS, AlgEquiv.apply_symm_apply]
  · refine mem_span_of_levelMap_mem (O := O) R₀ t₀ hAO ?_
    have h1 : e (levelMap A₀ A O R₀ x) ∈ Ideal.span {e (1 ⊗ₜ t₀)} := hx
    rw [Ideal.mem_span_singleton] at h1 ⊢
    obtain ⟨y, hy⟩ := h1
    refine ⟨e.symm y, e.injective ?_⟩
    rw [hy, map_mul, AlgEquiv.apply_symm_apply]
  · induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul x ρ =>
      have h1 : m (x ⊗ₜ ρ) = algebraMap O R x * e (1 ⊗ₜ ρ) := by
        rw [hmt, ← AlgEquiv.commutes e, ← map_mul, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rfl
      rw [h1]
      exact mul_mem (Subring.subset_closure (Or.inl ⟨x, x.2, rfl⟩)) (Subring.subset_closure (Or.inr ⟨ρ, rfl⟩))
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The elements of the fraction field of a subring. -/
theorem mem_range_fractionRing_iff {R Q R₁ Q₁ : Type*} [CommRing R] [IsDomain R] [Field Q] [Algebra R Q] [IsFractionRing R Q] [CommRing R₁] [IsDomain R₁]
    [Field Q₁] [Algebra R₁ Q₁] [IsFractionRing R₁ Q₁] [Algebra Q₁ Q] (m : R₁ →+* R)
    (hm : ∀ r, algebraMap Q₁ Q (algebraMap R₁ Q₁ r) = algebraMap R Q (m r)) (z : Q) :
    z ∈ (algebraMap Q₁ Q).range ↔ ∃ x y : R₁, m y ≠ 0 ∧ algebraMap R Q (m y) * z = algebraMap R Q (m x) := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R₁) w
    have hy0 : algebraMap R₁ Q₁ y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    refine ⟨x, y, fun h => ?_, ?_⟩
    · refine (map_ne_zero (algebraMap Q₁ Q)).2 hy0 ?_
      rw [hm, h, map_zero]
    · rw [← hm, ← hm, ← map_mul, mul_div_cancel₀ _ hy0]
  · rintro ⟨x, y, hy, h⟩
    have hy' : algebraMap R Q (m y) ≠ 0 := fun h0 => hy (IsFractionRing.injective R Q (h0.trans (map_zero _).symm))
    refine ⟨algebraMap R₁ Q₁ x / algebraMap R₁ Q₁ y, ?_⟩
    rw [map_div₀, hm, hm, ← h, mul_div_cancel_left₀ _ hy']

/-- A monic polynomial with coefficients in a subring. -/
theorem isIntegral_of_coeffs_mem_range {R R₁ Ω : Type*} [CommRing R] [Nontrivial R] [CommRing R₁] [CommRing Ω] [Algebra R Ω] [Algebra R₁ Ω] (m : R₁ →+* R)
    (hm : ∀ r, algebraMap R₁ Ω r = algebraMap R Ω (m r)) {x : Ω} {p : Polynomial R} (hp : p.Monic) (hpx : Polynomial.eval₂ (algebraMap R Ω) x p = 0)
    (h : ∀ r ∈ p.coeffs, r ∈ m.range) : IsIntegral R₁ x := by
  have h1 : p ∈ Polynomial.lifts m := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    by_cases hk : p.coeff k = 0
    · rw [hk]
      exact ⟨0, map_zero m⟩
    · exact h _ (Polynomial.mem_coeffs_iff.2 ⟨k, Polynomial.mem_support_iff.2 hk, rfl⟩)
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic h1 hp
  refine ⟨q, hqm, ?_⟩
  have h2 : algebraMap R₁ Ω = (algebraMap R Ω).comp m := RingHom.ext hm
  rw [h2, ← Polynomial.eval₂_map, hq, hpx]

set_option maxHeartbeats 1600000 in
-- many algebra structures on the fraction fields of the two levels
open Classical in
/-- SGA 4 XV 3.1, with any normal domain `O` whose fraction field `K` is separably closed. Let `R` be a normal domain, étale over `O[t, x₁, …, xₙ]`, such that `R/t` is a
domain, and let `Ω` be a Galois extension of the fraction field of `R`, of degree invertible in `O`, with a dual basis of integral elements up to a factor `c ∈ O`,
not zero in `R/t`. Let `s` be a map from the integral closure of `R` in `Ω` to the fraction field of `R/t`, which extends `R → R/t`. Then every prime
of `R` which contains `t` has an étale neighbourhood `R'` such that the integral closure of `R` in `Ω` maps to every `R'`-algebra in which `c` is invertible. -/
theorem exists_etale_of_splits {O K : Type u} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K] [Algebra O K] [IsFractionRing O K]
    [IsSepClosed K] {σ : Type} [Finite σ] {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra O R]
    [Algebra (MvPolynomial (Option σ) O) R] [IsScalarTower O (MvPolynomial (Option σ) O) R] [Algebra.Etale (MvPolynomial (Option σ) O) R]
    (t : R) (ht : t = algebraMap (MvPolynomial (Option σ) O) R (MvPolynomial.X none))
    [htp : (Ideal.span {t}).IsPrime] (ht0 : t ≠ 0) {Q Ω : Type u} [Field Q] [Field Ω] [Algebra Q Ω] [FiniteDimensional Q Ω] [IsGalois Q Ω] [Algebra R Q]
    [IsFractionRing R Q] [Algebra R Ω] [IsScalarTower R Q Ω] {ι : Type} [Fintype ι] (a b : ι → Ω) (c : O) (hct : ¬ t ∣ algebraMap O R c)
    (hab : ∀ g : Gal(Ω/Q), ∑ i, a i * g (b i) = if g = 1 then algebraMap R Ω (algebraMap O R c) else 0)
    (ha : ∀ i, IsIntegral R (a i)) (hb : ∀ i, IsIntegral R (b i)) (hn : IsUnit (Nat.card Gal(Ω/Q) : O))
    {F' : Type u} [Field F'] [Algebra (R ⧸ Ideal.span {t}) F'] [IsFractionRing (R ⧸ Ideal.span {t}) F'] (s : integralClosure R Ω →+* F')
    (hs : ∀ r, s (algebraMap R _ r) = algebraMap (R ⧸ Ideal.span {t}) F' (Ideal.Quotient.mk _ r)) (𝔮 : Ideal R) [𝔮.IsPrime] (ht𝔮 : t ∈ 𝔮) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (𝔮' : Ideal R') (_ : 𝔮'.IsPrime),
      𝔮'.comap (algebraMap R R') = 𝔮 ∧ ∀ (T : Type u) [CommRing T] (τ : R' →+* T), IsUnit (τ (algebraMap R R' (algebraMap O R c))) →
        ∃ φ : integralClosure R Ω →+* T, ∀ r, φ (algebraMap R _ r) = τ (algebraMap R R' r) := by
  let G := Gal(Ω/Q)
  let tr := Algebra.trace Q Ω
  have hRΩ : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R Q Ω]
    exact (algebraMap Q Ω).injective.comp (IsFractionRing.injective R Q)
  have hdomD : IsDomain (R ⧸ Ideal.span {t}) := Ideal.Quotient.isDomain _
  have hc0 : algebraMap O R c ≠ 0 := fun h => hct (h ▸ dvd_zero t)
  have hcΩ : algebraMap R Ω (algebraMap O R c) ≠ 0 := fun h => hc0 (hRΩ (h.trans (map_zero _).symm))
  obtain ⟨A₀, R₀, _, _, t₀, e, ⟨s₀, hs₀⟩, _, _, het⟩ := exists_model_of_etale_mvPolynomial (σ := σ) O R
  have het' : e (1 ⊗ₜ t₀) = t := het.trans ht.symm
  -- the finite data
  have hfrac : ∀ z : Q, ∃ u v : R, v ≠ 0 ∧ algebraMap R Q v * z = algebraMap R Q u := fun z => by
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    exact ⟨u, v, nonZeroDivisors.ne_zero hv, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv)⟩
  choose u v hv huv using hfrac
  have hfrac' : ∀ z : F', ∃ u v : R, Ideal.Quotient.mk (Ideal.span {t}) v ≠ 0 ∧
      algebraMap (R ⧸ Ideal.span {t}) F' (Ideal.Quotient.mk _ v) * z = algebraMap (R ⧸ Ideal.span {t}) F' (Ideal.Quotient.mk _ u) := fun z => by
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ Ideal.span {t}) z
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨u, v, nonZeroDivisors.ne_zero hv, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv)⟩
  choose u' v' hv' huv' using hfrac'
  choose pa hpa hpa' using ha
  choose pb hpb hpb' using hb
  let Z : Finset Q := (Finset.univ.image fun i => tr (a i)) ∪ (Finset.univ.image fun i => tr (b i)) ∪
    (Finset.univ.image fun p : ι × ι × ι => tr (b p.1 * (a p.2.1 * a p.2.2))) ∪
    (Finset.univ.image fun p : ι × ι × G => tr (b p.1 * p.2.2 (a p.2.1))) ∪ (Finset.univ.image fun p : ι × ι × G => tr (b p.1 * p.2.2 (b p.2.1)))
  let sa : ι → F' := fun i => s ⟨a i, pa i, hpa i, hpa' i⟩
  let W : Finset R := Z.image u ∪ Z.image v ∪ (Finset.univ.biUnion fun i => (pa i).coeffs) ∪ (Finset.univ.biUnion fun i => (pb i).coeffs) ∪
    (Finset.univ.image fun i => u' (sa i)) ∪ (Finset.univ.image fun i => v' (sa i))
  obtain ⟨T, hT⟩ := exists_level A₀ R₀ t₀ e W
  -- what one knows at every level
  have key : ∀ (R₁ : Type u) [CommRing R₁] [IsDomain R₁] (m : R₁ →+* R) (_ : Function.Injective m) (_ : ∀ r ∈ W, r ∈ m.range) (Q₁ : Type u) [Field Q₁]
      [Algebra R₁ Q₁] [IsFractionRing R₁ Q₁] [Algebra Q₁ Q] (_ : ∀ r, algebraMap Q₁ Q (algebraMap R₁ Q₁ r) = algebraMap R Q (m r)) [Algebra R₁ Ω]
      (_ : ∀ r, algebraMap R₁ Ω r = algebraMap R Ω (m r)),
      (∀ z ∈ Z, z ∈ (algebraMap Q₁ Q).range) ∧ (∀ i, IsIntegral R₁ (a i)) ∧ (∀ i, IsIntegral R₁ (b i)) := by
    intro R₁ _ _ m hm hW Q₁ _ _ _ _ hQ₁ _ hΩ₁
    refine ⟨fun z hz => ?_, fun i => ?_, fun i => ?_⟩
    · obtain ⟨x, hx⟩ := hW (u z) (by simp only [W, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem u hz))))))
      obtain ⟨y, hy⟩ := hW (v z) (by simp only [W, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem v hz))))))
      exact (mem_range_fractionRing_iff m hQ₁ z).2 ⟨x, y, hy ▸ hv z, by rw [hx, hy, huv]⟩
    · refine isIntegral_of_coeffs_mem_range m hΩ₁ (hpa i) (hpa' i) fun r hr => hW r ?_
      simp only [W, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hr⟩))))
    · refine isIntegral_of_coeffs_mem_range m hΩ₁ (hpb i) (hpb' i) fun r hr => hW r ?_
      simp only [W, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hr⟩)))
  have hZa : ∀ i, tr (a i) ∈ Z := fun i => by
    simp only [Z, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem (fun i => tr (a i)) (Finset.mem_univ i)))))
  have hZb : ∀ i, tr (b i) ∈ Z := fun i => by
    simp only [Z, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem (fun i => tr (b i)) (Finset.mem_univ i)))))
  have hZaa : ∀ i j k, tr (b i * (a j * a k)) ∈ Z := fun i j k => by
    simp only [Z, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem (fun p : ι × ι × ι => tr (b p.1 * (a p.2.1 * a p.2.2))) (Finset.mem_univ (i, j, k)))))
  have hZga : ∀ i j (g : G), tr (b i * g (a j)) ∈ Z := fun i j g => by
    simp only [Z, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image_of_mem (fun p : ι × ι × G => tr (b p.1 * p.2.2 (a p.2.1))) (Finset.mem_univ (i, j, g))))
  have hZgb : ∀ i j (g : G), tr (b i * g (b j)) ∈ Z := fun i j g => by
    simp only [Z, Finset.mem_union]
    exact Or.inr (Finset.mem_image_of_mem (fun p : ι × ι × G => tr (b p.1 * p.2.2 (b p.2.1))) (Finset.mem_univ (i, j, g)))
  have hWu' : ∀ i, u' (sa i) ∈ W := fun i => by
    simp only [W, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image_of_mem (fun i => u' (sa i)) (Finset.mem_univ i)))
  have hWv' : ∀ i, v' (sa i) ∈ W := fun i => by
    simp only [W, Finset.mem_union]
    exact Or.inr (Finset.mem_image_of_mem (fun i => v' (sa i)) (Finset.mem_univ i))
  have hnQ : ∀ (Q₁ : Type u) [Field Q₁] [Algebra Q₁ Q], (Module.finrank Q Ω : Q₁) ≠ 0 := by
    intro Q₁ _ _ h0
    have h1 : IsUnit (Nat.card G : Q) := by
      have := (hn.map (algebraMap O R)).map (algebraMap R Q)
      rwa [map_natCast, map_natCast] at this
    have h2 : (Nat.card G : Q) = algebraMap Q₁ Q (Module.finrank Q Ω : Q₁) := by
      rw [map_natCast, IsGalois.card_aut_eq_finrank]
    rw [h2, h0, map_zero] at h1
    exact not_isUnit_zero h1
  -- the first level
  obtain ⟨ninv, hninv⟩ := hn.exists_right_inv
  obtain ⟨A₁, hA₁fg, hA₁T, hA₁ic, -⟩ := exists_subalgebra_isIntegrallyClosed_of_isIntegrallyClosed K (T ∪ s₀ ∪ {c, ninv})
  have hTA₁ : (↑T : Set O) ⊆ A₁ := fun x hx => hA₁T (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl (Or.inl hx))
  have hA₀₁ : A₀ ≤ A₁ := by
    rw [← hs₀, Algebra.adjoin_le_iff]
    exact fun x hx => hA₁T (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl (Or.inr hx))
  have hcA₁ : c ∈ A₁ := hA₁T (by simp)
  have hnA₁ : ninv ∈ A₁ := hA₁T (by simp)
  have hA₁noeth : IsNoetherianRing A₁ := by
    have : Algebra.FiniteType ℤ A₁ := (Subalgebra.fg_iff_finiteType A₁).1 hA₁fg
    exact Algebra.FiniteType.isNoetherianRing ℤ A₁
  obtain ⟨R₁, _, _, _, _, m₁, t₁, hm₁, hm₁A, hm₁W, -, -, -, hm₁g, hm₁c⟩ := hT A₁ hTA₁ hA₀₁
  let : Algebra R₁ Ω := ((algebraMap R Ω).comp m₁).toAlgebra
  have hΩ₁ : ∀ r, algebraMap R₁ Ω r = algebraMap R Ω (m₁ r) := fun _ => rfl
  have hR₁ic : IsIntegrallyClosed R₁ := isIntegrallyClosed_of_smooth (A := A₁)
  have hR₁n : IsNoetherianRing R₁ := Algebra.FiniteType.isNoetherianRing A₁ R₁
  let Q₁ := FractionRing R₁
  have hinj₁ : Function.Injective ((algebraMap R Q).comp m₁) := (IsFractionRing.injective R Q).comp hm₁
  let : Algebra Q₁ Q := (IsFractionRing.lift hinj₁).toAlgebra
  have hQ₁ : ∀ r, algebraMap Q₁ Q (algebraMap R₁ Q₁ r) = algebraMap R Q (m₁ r) := fun r => IsFractionRing.lift_algebraMap hinj₁ r
  let : Algebra Q₁ Ω := ((algebraMap Q Ω).comp (algebraMap Q₁ Q)).toAlgebra
  have : IsScalarTower Q₁ Q Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R₁ Q₁ Ω := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply Q₁ Q Ω, hQ₁, ← IsScalarTower.algebraMap_apply R Q Ω]
    rfl
  obtain ⟨hZ₁, ha₁, hb₁⟩ := key R₁ m₁ hm₁ hm₁W Q₁ hQ₁ hΩ₁
  let γ₁ : A₁ := ⟨c, hcA₁⟩
  have hγ₁ : algebraMap R₁ Ω (algebraMap A₁ R₁ γ₁) = algebraMap R Ω (algebraMap O R c) := congrArg (algebraMap R Ω) (hm₁A γ₁)
  obtain ⟨N₁, _, _, _, _, _, _, _, j₁, hj₁, hj₁R, hj₁g, hj₁r⟩ := GaloisDualBasis.exists_normalization hcΩ hab R₁ Q₁
    ⟨algebraMap R₁ Q₁ (algebraMap A₁ R₁ γ₁), by rw [← IsScalarTower.algebraMap_apply R₁ Q₁ Ω, hγ₁]⟩ (hnQ Q₁) ha₁ hb₁ (fun i => hZ₁ _ (hZa i))
    (fun i => hZ₁ _ (hZb i)) (fun i j k => hZ₁ _ (hZaa i j k)) (fun i j g => hZ₁ _ (hZga i j g)) (fun i j g => hZ₁ _ (hZgb i j g))
  have hN₁n : IsNoetherianRing N₁ := IsNoetherianRing.of_finite R₁ N₁
  have haj₁ : ∀ i, a i ∈ j₁.range := fun i => (hj₁r _).2 ⟨ha₁ i, fun k => hZ₁ _ (hZga k i 1)⟩
  have hbj₁ : ∀ i, b i ∈ j₁.range := fun i => (hj₁r _).2 ⟨hb₁ i, fun k => hZ₁ _ (hZgb k i 1)⟩
  have hGu : IsUnit (Nat.card G : N₁) := by
    refine IsUnit.of_mul_eq_one (algebraMap R₁ N₁ (algebraMap A₁ R₁ ⟨ninv, hnA₁⟩)) (hj₁ ?_)
    rw [map_mul, map_natCast, hj₁R, hΩ₁, hm₁A, map_one]
    have h1 := congrArg (algebraMap R Ω) (congrArg (algebraMap O R) hninv)
    rwa [map_mul, map_mul, map_natCast, map_natCast, map_one, map_one] at h1
  let γN : N₁ := algebraMap R₁ N₁ (algebraMap A₁ R₁ γ₁)
  have hγN : j₁ γN = algebraMap R Ω (algebraMap O R c) := (hj₁R _).trans hγ₁
  have hγN0 : γN ≠ 0 := fun h => hcΩ (by rw [← hγN, h, map_zero])
  obtain ⟨M, hM⟩ := Ideal.exists_forall_notMem_maximalIdeal_pow hγN0
  -- the root of `c`
  obtain ⟨x, hx⟩ : ∃ x : O, x ^ (Nat.card G ^ M) = c := by
    have h0 : (Nat.card G : K) ≠ 0 := by
      have := hn.map (algebraMap O K)
      rw [map_natCast] at this
      exact this.ne_zero
    have : NeZero ((Nat.card G ^ M : ℕ) : K) := ⟨by
      rw [Nat.cast_pow]
      exact pow_ne_zero M h0⟩
    obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap O K c) (Nat.card G ^ M)
    have hzint : IsIntegral O z := by
      refine IsIntegral.of_pow (n := Nat.card G ^ M) (pow_pos Nat.card_pos M) ?_
      rw [hz]
      exact isIntegral_algebraMap
    obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hzint
    exact ⟨x, IsFractionRing.injective O K (by rw [map_pow, hz])⟩
  -- the second level
  obtain ⟨g₁, hg₁⟩ := hA₁fg
  obtain ⟨A₂, hA₂fg, hA₂T, hA₂ic, hA₂int⟩ := exists_subalgebra_isIntegrallyClosed_of_isIntegrallyClosed K (g₁ ∪ {x})
  have hA₁₂ : A₁ ≤ A₂ := by
    rw [← hg₁, Algebra.adjoin_le_iff]
    exact fun y hy => hA₂T (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hy)
  have hxA₂ : x ∈ A₂ := hA₂T (by simp)
  have hA₂noeth : IsNoetherianRing A₂ := by
    have : Algebra.FiniteType ℤ A₂ := (Subalgebra.fg_iff_finiteType A₂).1 hA₂fg
    exact Algebra.FiniteType.isNoetherianRing ℤ A₂
  obtain ⟨R₂, _, _, _, _, m₂, t₂, hm₂, hm₂A, hm₂W, hm₂t, hsm₂, hm₂s, hm₂g, hm₂c⟩ := hT A₂ (hTA₁.trans hA₁₂) (hA₀₁.trans hA₁₂)
  rw [het'] at hm₂t hm₂s
  let : Algebra R₂ R := m₂.toAlgebra
  have hRR₂ : ∀ r, algebraMap R₂ R r = m₂ r := fun _ => rfl
  let : Algebra R₂ Ω := ((algebraMap R Ω).comp m₂).toAlgebra
  have hΩ₂ : ∀ r, algebraMap R₂ Ω r = algebraMap R Ω (m₂ r) := fun _ => rfl
  have : IsScalarTower R₂ R Ω := .of_algebraMap_eq fun _ => rfl
  let Q₂ := FractionRing R₂
  have hinj₂ : Function.Injective ((algebraMap R Q).comp m₂) := (IsFractionRing.injective R Q).comp hm₂
  let : Algebra Q₂ Q := (IsFractionRing.lift hinj₂).toAlgebra
  have hQ₂ : ∀ r, algebraMap Q₂ Q (algebraMap R₂ Q₂ r) = algebraMap R Q (m₂ r) := fun r => IsFractionRing.lift_algebraMap hinj₂ r
  let : Algebra Q₂ Ω := ((algebraMap Q Ω).comp (algebraMap Q₂ Q)).toAlgebra
  have : IsScalarTower Q₂ Q Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R₂ Q₂ Ω := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply Q₂ Q Ω, hQ₂, ← IsScalarTower.algebraMap_apply R Q Ω]
    rfl
  obtain ⟨hZ₂, ha₂, hb₂⟩ := key R₂ m₂ hm₂ hm₂W Q₂ hQ₂ hΩ₂
  let γ₂ : A₂ := ⟨c, hA₁₂ hcA₁⟩
  have hγ₂ : m₂ (algebraMap A₂ R₂ γ₂) = algebraMap O R c := hm₂A γ₂
  -- from the first level to the second
  have hm12 : ∀ r, m₁ r ∈ m₂.range := by
    have hle : Subring.closure (algebraMap O R '' A₁ ∪ Set.range fun ρ : R₀ => e (1 ⊗ₜ ρ)) ≤ m₂.range := by
      rw [Subring.closure_le]
      rintro _ (⟨y, hy, rfl⟩ | ⟨ρ, rfl⟩)
      · exact ⟨algebraMap A₂ R₂ ⟨y, hA₁₂ hy⟩, hm₂A _⟩
      · exact hm₂g ρ
    exact fun r => hle (hm₁c r)
  obtain ⟨θ, hθ⟩ := exists_ringHom_of_forall_mem_range m₁ m₂ hm₂ hm12
  have h12 : ∀ y ∈ j₁.range, IsIntegral R₂ y ∧ ∀ i, tr (b i * y) ∈ (algebraMap Q₂ Q).range := by
    intro y hy
    obtain ⟨⟨p, hp, hpy⟩, hy2⟩ := (hj₁r y).1 hy
    refine ⟨⟨p.map θ, hp.map θ, ?_⟩, fun i => ?_⟩
    · rw [Polynomial.eval₂_map]
      have h1 : (algebraMap R₂ Ω).comp θ = algebraMap R₁ Ω := RingHom.ext fun r => by
        rw [RingHom.comp_apply, hΩ₂, hθ, hΩ₁]
      rw [h1]
      exact hpy
    · obtain ⟨p, q, hq, hpq⟩ := (mem_range_fractionRing_iff m₁ hQ₁ _).1 (hy2 i)
      exact (mem_range_fractionRing_iff m₂ hQ₂ _).2 ⟨θ p, θ q, by rwa [hθ], by rw [hθ, hθ, hpq]⟩
  let : Algebra N₁ Ω := j₁.toAlgebra
  let C := integralClosure N₁ Ω
  have hCj : ∀ y : N₁, j₁ y ∈ C := fun y => isIntegral_algebraMap (A := Ω) (x := y)
  have hCm₁ : ∀ r : R₁, algebraMap R Ω (m₁ r) ∈ C := fun r => by
    rw [← hΩ₁, ← hj₁R]
    exact hCj _
  let η : O →+* Ω := (algebraMap R Ω).comp (algebraMap O R)
  have hCA₁ : ∀ y ∈ A₁, η y ∈ C := fun y hy => by
    have h1 := hCm₁ (algebraMap A₁ R₁ ⟨y, hy⟩)
    rwa [hm₁A] at h1
  have hCx : η x ∈ C := by
    have h1 : IsIntegral N₁ (η x ^ (Nat.card G ^ M)) := by
      rw [← map_pow, hx]
      exact hCA₁ c hcA₁
    exact h1.of_pow (pow_pos Nat.card_pos M)
  have hCadj : ∀ y ∈ Algebra.adjoin ℤ (↑(g₁ ∪ {x}) : Set O), η y ∈ C := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Finset.coe_union, Finset.coe_singleton] at hy
      rcases hy with hy | rfl
      · exact hCA₁ y (hg₁ ▸ Algebra.subset_adjoin hy)
      · exact hCx
    | algebraMap k => rw [eq_intCast, map_intCast]; exact intCast_mem C k
    | add y z _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y z _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have hCA₂ : ∀ y ∈ A₂, η y ∈ C := by
    intro y hy
    obtain ⟨p, hp, hpy⟩ := hA₂int y hy
    let ηC : Algebra.adjoin ℤ (↑(g₁ ∪ {x}) : Set O) →+* C := (η.comp (algebraMap _ O)).codRestrict C.toSubring fun z => hCadj z z.2
    have h1 : IsIntegral C (η y) := by
      refine ⟨p.map ηC, hp.map ηC, ?_⟩
      rw [Polynomial.eval₂_map]
      have h2 : (algebraMap C Ω).comp ηC = η.comp (algebraMap _ O) := RingHom.ext fun _ => rfl
      rw [h2, ← Polynomial.hom_eval₂, hpy, map_zero]
    exact isIntegral_trans (R := N₁) (A := C) _ h1
  have h21 : ∀ r : R₂, j₁.IsIntegralElem (algebraMap R₂ Ω r) := by
    intro r
    have hle : Subring.closure (algebraMap O R '' A₂ ∪ Set.range fun ρ : R₀ => e (1 ⊗ₜ ρ)) ≤ C.toSubring.comap (algebraMap R Ω) := by
      rw [Subring.closure_le]
      rintro _ (⟨y, hy, rfl⟩ | ⟨ρ, rfl⟩)
      · exact hCA₂ y hy
      · obtain ⟨r, hr⟩ := hm₁g ρ
        change algebraMap R Ω (e (1 ⊗ₜ ρ)) ∈ C
        rw [← hr]
        exact hCm₁ r
    exact hle (hm₂c r)
  -- the hypersurface
  have hcomap : Ideal.span {t₂} = (Ideal.span {t}).comap m₂ := by
    refine le_antisymm ?_ fun z hz => hm₂s z hz
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hm₂t]
    exact Ideal.mem_span_singleton_self t
  have htp₂ : (Ideal.span {t₂}).IsPrime := hcomap ▸ Ideal.comap_isPrime m₂ (Ideal.span {t})
  have hdomD₂ : IsDomain (R₂ ⧸ Ideal.span {t₂}) := Ideal.Quotient.isDomain _
  let π : (R₂ ⧸ Ideal.span {t₂}) →+* (R ⧸ Ideal.span {t}) := Ideal.quotientMap (Ideal.span {t}) m₂ hcomap.le
  have hπ : Function.Injective π := Ideal.quotientMap_injective' hcomap.ge
  have hπmk : ∀ r, π (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (m₂ r) := fun _ => rfl
  let F := FractionRing (R₂ ⧸ Ideal.span {t₂})
  have hinjF : Function.Injective ((algebraMap (R ⧸ Ideal.span {t}) F').comp π) := (IsFractionRing.injective _ F').comp hπ
  let : Algebra F F' := (IsFractionRing.lift hinjF).toAlgebra
  have hFF : ∀ r : R₂, algebraMap F F' (algebraMap _ F (Ideal.Quotient.mk _ r)) = algebraMap (R ⧸ Ideal.span {t}) F' (Ideal.Quotient.mk _ (m₂ r)) :=
    fun r => IsFractionRing.lift_algebraMap hinjF _
  let S : Subring Ω := (integralClosure R Ω).toSubring
  let ιS : S →+* integralClosure R Ω := S.subtype.codRestrict (integralClosure R Ω) fun y => y.2
  have hS : ∀ y : Ω, IsIntegral R₂ y → y ∈ S := fun y hy => hy.tower_top (A := R)
  let 𝔮₂ : Ideal R₂ := 𝔮.comap m₂
  have ht𝔮₂ : t₂ ∈ 𝔮₂ := by
    rw [Ideal.mem_comap, hm₂t]
    exact ht𝔮
  obtain ⟨N₂, _, _, _, j₂, hj₂, hj₂R, hj₂a, hj₂tr, f, hf, _⟩ := exists_normalization_etale_away hcΩ hab j₁ hj₁ hj₁g haj₁ hbj₁ hGu hγN hM
    (A₂ := A₂) (R₂ := R₂) Q₂ γ₂ (congrArg (algebraMap R Ω) hγ₂) (hnQ Q₂) ha₂ hb₂ (fun i => hZ₂ _ (hZa i)) (fun i => hZ₂ _ (hZb i))
    (fun i j k => hZ₂ _ (hZaa i j k)) (fun i j g => hZ₂ _ (hZga i j g)) (fun i j g => hZ₂ _ (hZgb i j g)) h12 h21 (algebraMap A₂ R₂ ⟨x, hxA₂⟩)
    (by rw [hΩ₂, hm₂A, ← map_pow, ← map_pow, hx]) t₂ (fun h => ht0 (by rw [← hm₂t, h, map_zero]))
    (fun h => hct (by have := map_dvd m₂ h; rwa [hm₂t, hγ₂] at this)) F S hS (s.comp ιS)
    (fun r => by
      rw [hFF, ← hs]
      rfl)
    (fun i => by
      obtain ⟨p, hp⟩ := hm₂W _ (hWu' i)
      obtain ⟨q, hq⟩ := hm₂W _ (hWv' i)
      have h1 := huv' (sa i)
      have h2 := hv' (sa i)
      rw [← hp, ← hq] at h1
      rw [← hq] at h2
      have h3 : algebraMap (R ⧸ Ideal.span {t}) F' (Ideal.Quotient.mk _ (m₂ q)) ≠ 0 := fun h0 =>
        h2 (IsFractionRing.injective (R ⧸ Ideal.span {t}) F' (h0.trans (map_zero _).symm))
      refine ⟨algebraMap (R₂ ⧸ Ideal.span {t₂}) F (Ideal.Quotient.mk _ p) / algebraMap (R₂ ⧸ Ideal.span {t₂}) F (Ideal.Quotient.mk _ q), ?_⟩
      rw [map_div₀, hFF, hFF, ← h1, mul_div_cancel_left₀ _ h3]
      rfl) 𝔮₂ ht𝔮₂
  obtain ⟨R', _, _, hEt, 𝔮', h𝔮', hc𝔮', hφ⟩ := GaloisDualBasis.exists_etale_ringHom hab (R := R) (R₂ := R₂) (N := N₂) j₂ hj₂ hj₂R
    (c₂ := algebraMap A₂ R₂ γ₂) (congrArg (algebraMap R Ω) hγ₂) hj₂a (fun i => ⟨pb i, hpb i, hpb' i⟩) hj₂tr 𝔮 f hf
  refine ⟨R', inferInstance, inferInstance, hEt, 𝔮', h𝔮', hc𝔮', fun T _ τ hτ => hφ T τ ?_⟩
  rw [hRR₂, hγ₂]
  exact hτ

end SGA.SGA1.ExposeXIII
