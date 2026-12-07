/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.Perfect
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothInduction

/-!
# SGA 4 XV 2.1: all the points of the closed fibre

Let `O` be a strictly henselian normal domain with separably closed fraction field `K`, `R` a smooth `O`-algebra and `𝔮` a prime of `R` over the closed point of `O`.
Every principal covering of `R ⊗ K`, with group of order invertible in `O`, has a section on an étale neighbourhood of `𝔮` (`hasEtaleSection_of_smooth`).

* The residue field of `O` is algebraically closed, if `O` is not a field (`isAlgClosed_residueField`). So the closed points of the closed fibre are rational, and
  one can choose coordinates which vanish there. Then `etaleSectionStatement` applies.
* A point which is not closed is a generization of a closed one, and étale maps are open.
-/

universe u

open scoped TensorProduct
open IsLocalRing

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- The residue field of a strictly henselian normal domain with separably closed fraction field is algebraically closed, unless the ring is a field. -/
theorem isAlgClosed_residueField {O K : Type*} [CommRing O] [IsDomain O] [IsStrictlyHenselian O] [IsIntegrallyClosed O] [Field K] [Algebra O K]
    [IsFractionRing O K] [IsSepClosed K] (hO : maximalIdeal O ≠ ⊥) : IsAlgClosed (ResidueField O) := by
  let k := ResidueField O
  obtain ⟨ε, hε, hε0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hO
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have hperf : PerfectRing k p := by
    refine PerfectRing.ofSurjective k p fun x => ?_
    obtain ⟨a, rfl⟩ := residue_surjective x
    rcases hp with _ | hpp
    · exact ⟨residue O a, by rw [frobenius_def, pow_one]⟩
    · by_cases hpK : (p : K) = 0
      · -- the equation `x ^ p + ε x = a` is separable
        obtain ⟨z, hz⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C (k := K) 1 (algebraMap O K ε) (-algebraMap O K a) hpK hpp.two_le
          (fun h => hε0 (IsFractionRing.injective O K (h.trans (map_zero _).symm)))
        have hzint : IsIntegral O z := by
          refine ⟨Polynomial.X ^ p + (Polynomial.C ε * Polynomial.X - Polynomial.C a), ?_, ?_⟩
          · refine Polynomial.monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_))
            · refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_le ε) ?_
              exact_mod_cast hpp.one_lt
            · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
              exact_mod_cast hpp.pos
          · rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
              Polynomial.eval₂_C, ← hz]
            ring
        obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hzint
        have h1 : y ^ p + ε * y = a := IsFractionRing.injective O K (by
          rw [map_add, map_mul, map_pow]
          linear_combination hz)
        refine ⟨residue O y, ?_⟩
        have h2 : residue O ε = 0 := (residue_eq_zero_iff _).2 hε
        rw [frobenius_def, ← h1, map_add, map_mul, h2, zero_mul, add_zero, map_pow]
      · -- the equation `x ^ p = a` is separable
        have : NeZero (p : K) := ⟨hpK⟩
        obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap O K a) p
        have hzint : IsIntegral O z := by
          refine IsIntegral.of_pow hpp.pos ?_
          rw [hz]
          exact isIntegral_algebraMap
        obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hzint
        have h1 : y ^ p = a := IsFractionRing.injective O K (by rw [map_pow, hz])
        exact ⟨residue O y, by rw [frobenius_def, ← map_pow, h1]⟩
  have : PerfectField k := PerfectRing.toPerfectField k p
  infer_instance

section

variable {O : Type u} [CommRing O]

/-- A section near a point of an étale neighbourhood gives one near the point. -/
theorem HasEtaleSection.of_etale {R R₁ : Type u} [CommRing R] [CommRing R₁] [Algebra O R] [Algebra O R₁] [Algebra R R₁] [IsScalarTower O R R₁]
    [Algebra.Etale R R₁] {S S₁ : Type u} [CommRing S] [CommRing S₁] [Algebra R S] [Algebra R₁ S₁] {E E₁ : Type u} [CommRing E] [CommRing E₁] [Algebra S E]
    [Algebra S₁ E₁] (ε : E →+* E₁) (hε : ∀ r, ε (algebraMap S E (algebraMap R S r)) = algebraMap S₁ E₁ (algebraMap R₁ S₁ (algebraMap R R₁ r)))
    {𝔮₁ : Ideal R₁} (h : HasEtaleSection O S₁ E₁ 𝔮₁) : HasEtaleSection O S E (𝔮₁.comap (algebraMap R R₁)) := by
  obtain ⟨R', _, _, _, 𝔮', _, hc, hφ⟩ := h
  let : Algebra R R' := ((algebraMap R₁ R').comp (algebraMap R R₁)).toAlgebra
  have : IsScalarTower R R₁ R' := .of_algebraMap_eq fun _ => rfl
  refine ⟨R', inferInstance, inferInstance, Algebra.Etale.comp R R₁ R', 𝔮', inferInstance, ?_, fun T _ τ hτ => ?_⟩
  · rw [IsScalarTower.algebraMap_eq R R₁ R', ← Ideal.comap_comap, hc]
  · obtain ⟨φ, hφ'⟩ := hφ T τ fun o ho => by
      have h1 := hτ o ho
      rwa [IsScalarTower.algebraMap_apply R R₁ R', ← IsScalarTower.algebraMap_apply O R R₁] at h1
    refine ⟨φ.comp ε, fun r => ?_⟩
    rw [RingHom.comp_apply, hε, hφ', ← IsScalarTower.algebraMap_apply R R₁ R']

/-- A section near a point gives a section near its generizations. -/
theorem HasEtaleSection.of_le {R : Type u} [CommRing R] [Algebra O R] {S : Type u} [CommRing S] [Algebra R S] {E : Type u} [CommRing E] [Algebra S E]
    {𝔮 𝔮₁ : Ideal R} [𝔮.IsPrime] [𝔮₁.IsPrime] (hle : 𝔮 ≤ 𝔮₁) (h : HasEtaleSection O S E 𝔮₁) : HasEtaleSection O S E 𝔮 := by
  obtain ⟨R', _, _, _, 𝔮', _, hc, hφ⟩ := h
  have : 𝔮'.LiesOver 𝔮₁ := ⟨hc.symm⟩
  obtain ⟨P, -, hP, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := 𝔮) (q := 𝔮₁) 𝔮' hle
  exact ⟨R', inferInstance, inferInstance, inferInstance, P, hP, hPo.over.symm, hφ⟩

variable (O) in
/-- The statement depends only on the number of coordinates. -/
theorem EtaleSectionStatement.of_equiv [IsLocalRing O] {σ σ' : Type} (e : σ ≃ σ') (h : EtaleSectionStatement O σ) : EtaleSectionStatement O σ' := by
  intro R _ _ _ _ _ 𝔮 _ h𝔮 hX S _ _ _ E _ _ G _ _ _ _ hE hn
  let f : MvPolynomial σ O →+* R := (algebraMap (MvPolynomial σ' O) R).comp (MvPolynomial.renameEquiv O e).toRingEquiv.toRingHom
  have hf : f.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (MvPolynomial.renameEquiv O e).bijective) (RingHom.etale_algebraMap.2 inferInstance)
  let : Algebra (MvPolynomial σ O) R := f.toAlgebra
  have : IsScalarTower O (MvPolynomial σ O) R := .of_algebraMap_eq fun o => by
    change _ = algebraMap (MvPolynomial σ' O) R (MvPolynomial.renameEquiv O e (algebraMap O _ o))
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  have hEt : Algebra.Etale (MvPolynomial σ O) R := RingHom.etale_algebraMap.1 hf
  refine h R 𝔮 h𝔮 (fun i => ?_) S E G hE hn
  change algebraMap (MvPolynomial σ' O) R (MvPolynomial.renameEquiv O e (MvPolynomial.X i)) ∈ 𝔮
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  exact hX (e i)

variable [IsDomain O] [IsStrictlyHenselian O] [IsIntegrallyClosed O] (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K] [IsSepClosed K]

include K

/-- The statement holds for any number of coordinates. -/
theorem etaleSectionStatement (σ : Type) [Finite σ] : EtaleSectionStatement O σ := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e h => exact EtaleSectionStatement.of_equiv O e h
  | h_empty =>
    intro R _ _ _ _ _ 𝔮 _ h𝔮 _ S _ _ _ E _ _ G _ _ _ _ hE hn
    have h1 : Algebra.Etale O (MvPolynomial PEmpty.{1} O) := Algebra.Etale.of_equiv (MvPolynomial.isEmptyAlgEquiv O PEmpty).symm
    have h2 : Algebra.Etale O R := Algebra.Etale.comp O (MvPolynomial PEmpty.{1} O) R
    exact hasEtaleSection_of_etale K 𝔮 h𝔮 S hE hn
  | h_option h => exact etaleSectionStatement_option K h

/-- The case of a closed point of the closed fibre, when the residue field of `O` is algebraically closed. -/
theorem hasEtaleSection_of_isMaximal [IsAlgClosed (ResidueField O)] {R : Type u} [CommRing R] [Algebra O R] [Algebra.Smooth O R] (𝔮 : Ideal R) [h𝔮m : 𝔮.IsMaximal]
    (h𝔮 : maximalIdeal O ≤ 𝔮.comap (algebraMap O R)) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S] {E : Type u} [CommRing E] [Algebra S E] {G : Type u} [Group G] [Finite G]
    [MulSemiringAction G E] [SMulCommClass G S E] (hE : IsPrincipalCovering S E G) (hn : IsUnit (Nat.card G : O)) : HasEtaleSection O S E 𝔮 := by
  let k := ResidueField O
  -- the point is rational
  let Λ := R ⧸ 𝔮
  let : Field Λ := Ideal.Quotient.field 𝔮
  let β : k →+* Λ := Ideal.Quotient.lift (maximalIdeal O) (algebraMap O Λ) fun o ho => Ideal.Quotient.eq_zero_iff_mem.2 (h𝔮 ho)
  let : Algebra k Λ := β.toAlgebra
  have : IsScalarTower O k Λ := .of_algebraMap_eq fun _ => rfl
  have hft : Algebra.FiniteType k Λ := by
    have : Algebra.FiniteType O Λ := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
    exact Algebra.FiniteType.of_restrictScalars_finiteType O k Λ
  have hfin : Module.Finite k Λ := finite_of_finite_type_of_isJacobsonRing k Λ
  have hbij : Function.Bijective (algebraMap k Λ) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  have hlift : ∀ r : R, ∃ o : O, r - algebraMap O R o ∈ 𝔮 := fun r => by
    obtain ⟨x, hx⟩ := hbij.2 (Ideal.Quotient.mk 𝔮 r)
    obtain ⟨o, rfl⟩ := residue_surjective x
    refine ⟨o, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
    rw [map_sub, ← hx, sub_eq_zero]
    rfl
  -- coordinates
  have hsm : Algebra.IsSmoothAt O 𝔮 := by
    have := Algebra.smoothLocus_eq_univ (R := O) (A := R) ▸ Set.mem_univ (⟨𝔮, inferInstance⟩ : PrimeSpectrum R)
    exact this
  obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := O) (p := 𝔮)
  let Rf := Localization.Away f
  have hdisj : Disjoint (Submonoid.powers f : Set R) (𝔮 : Set R) := (Ideal.disjoint_powers_iff_notMem_of_isPrime _).2 hf
  have hp : (𝔮.map (algebraMap R Rf)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) Rf 𝔮 inferInstance hdisj
  have hu : (𝔮.map (algebraMap R Rf)).comap (algebraMap R Rf) = 𝔮 :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) Rf inferInstance hdisj
  have hliftf : ∀ z : Rf, ∃ o : O, z - algebraMap O Rf o ∈ 𝔮.map (algebraMap R Rf) := fun z => by
    obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f) z
    obtain ⟨o₁, ho₁⟩ := hlift r
    obtain ⟨o₂, ho₂⟩ := hlift s
    have hs𝔮 : (s : R) ∉ 𝔮 := fun h => Set.disjoint_left.1 hdisj s.2 h
    have ho₂u : IsUnit o₂ := by
      by_contra hno
      have h1 : algebraMap O R o₂ ∈ 𝔮 := h𝔮 hno
      exact hs𝔮 (by simpa using add_mem ho₂ h1)
    obtain ⟨v, rfl⟩ := ho₂u
    refine ⟨o₁ * ↑v⁻¹, ?_⟩
    have hus : IsUnit (algebraMap R Rf s) := IsLocalization.map_units Rf s
    refine (Ideal.mul_unit_mem_iff_mem _ hus).1 ?_
    have hm : ∀ x ∈ 𝔮, algebraMap R Rf x ∈ 𝔮.map (algebraMap R Rf) := fun x hx => Ideal.mem_map_of_mem _ hx
    have h1 : algebraMap O Rf (o₁ * ↑v⁻¹) * algebraMap R Rf s =
        algebraMap O Rf o₁ + algebraMap O Rf (o₁ * ↑v⁻¹) * algebraMap R Rf (s - algebraMap O R v) := by
      rw [map_sub, ← IsScalarTower.algebraMap_apply O R Rf, mul_sub, ← map_mul, mul_assoc, Units.inv_mul, mul_one]
      ring
    have h2 : (z - algebraMap O Rf (o₁ * ↑v⁻¹)) * algebraMap R Rf s =
        algebraMap R Rf (r - algebraMap O R o₁) - algebraMap O Rf (o₁ * ↑v⁻¹) * algebraMap R Rf (s - algebraMap O R v) := by
      rw [sub_mul, hs, h1]
      simp only [map_sub, ← IsScalarTower.algebraMap_apply O R Rf]
      ring
    rw [h2]
    exact sub_mem (hm _ ho₁) (Ideal.mul_mem_left _ _ (hm _ ho₂))
  choose c hc using fun i : Fin n => hliftf (algebraMap (MvPolynomial (Fin n) O) Rf (MvPolynomial.X i))
  -- move the point to the origin
  let tr : MvPolynomial (Fin n) O ≃ₐ[O] MvPolynomial (Fin n) O := AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (c i)) (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (c i))
    (by ext i; simp) (by ext i; simp)
  let f₁ : MvPolynomial (Fin n) O →+* Rf := (algebraMap (MvPolynomial (Fin n) O) Rf).comp tr.toRingEquiv.toRingHom
  have hf₁ : f₁.Etale := RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective tr.bijective) (RingHom.etale_algebraMap.2 inferInstance)
  obtain ⟨R₁, _, _, _, _, ⟨e⟩⟩ : ∃ (R₁ : Type u) (_ : CommRing R₁) (_ : Algebra R R₁) (_ : Algebra O R₁) (_ : IsScalarTower O R R₁), Nonempty (R₁ ≃ₐ[R] Rf) :=
    ⟨Rf, inferInstance, inferInstance, inferInstance, inferInstance, ⟨AlgEquiv.refl⟩⟩
  let g : MvPolynomial (Fin n) O →+* R₁ := (e.symm : Rf →+* R₁).comp f₁
  have hg : g.Etale := RingHom.Etale.stableUnderComposition _ _ hf₁ (RingHom.Etale.of_bijective e.symm.bijective)
  let : Algebra (MvPolynomial (Fin n) O) R₁ := g.toAlgebra
  have hEt₁ : Algebra.Etale (MvPolynomial (Fin n) O) R₁ := RingHom.etale_algebraMap.1 hg
  have : IsScalarTower O (MvPolynomial (Fin n) O) R₁ := .of_algebraMap_eq fun o => by
    change _ = e.symm (algebraMap (MvPolynomial (Fin n) O) Rf (tr (algebraMap O _ o)))
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply O (MvPolynomial (Fin n) O) Rf, IsScalarTower.algebraMap_apply O R Rf, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
  have hEtR : Algebra.Etale R R₁ := Algebra.Etale.of_equiv e.symm
  let 𝔮₁ : Ideal R₁ := (𝔮.map (algebraMap R Rf)).comap (e : R₁ →+* Rf)
  have h𝔮₁ : 𝔮₁.IsPrime := Ideal.comap_isPrime _ _
  have h𝔮₁c : 𝔮₁.comap (algebraMap R R₁) = 𝔮 := by
    rw [Ideal.comap_comap]
    have h1 : (e : R₁ →+* Rf).comp (algebraMap R R₁) = algebraMap R Rf := RingHom.ext fun r => e.commutes r
    rw [h1, hu]
  obtain ⟨S₁, _, _, _, E₁, _, _, _, _, ε₁, hE₁, hε₁, -⟩ := exists_covering_baseChange (O := O) (R := R) (D := R₁) S hE hn
  have h1 := etaleSectionStatement K (O := O) (Fin n) R₁ 𝔮₁ (fun o ho => by
      have h2 : algebraMap O R o ∈ 𝔮₁.comap (algebraMap R R₁) := h𝔮₁c.symm ▸ h𝔮 ho
      rwa [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply O R R₁] at h2)
    (fun i => by
      change e (e.symm (algebraMap (MvPolynomial (Fin n) O) Rf (tr (MvPolynomial.X i)))) ∈ 𝔮.map (algebraMap R Rf)
      have h2 : tr (MvPolynomial.X i) = MvPolynomial.X i - MvPolynomial.C (c i) := MvPolynomial.aeval_X _ _
      have h3 : algebraMap (MvPolynomial (Fin n) O) Rf (MvPolynomial.C (c i)) = algebraMap O Rf (c i) :=
        (IsScalarTower.algebraMap_apply O (MvPolynomial (Fin n) O) Rf (c i)).symm
      rw [AlgEquiv.apply_symm_apply, h2, map_sub, h3]
      exact hc i) S₁ E₁ G hE₁ hn
  have h2 := h1.of_etale ε₁ hε₁
  rwa [h𝔮₁c] at h2

/-- SGA 4 XV 2.1, for étale neighbourhoods. Let `O` be a strictly henselian normal domain with separably closed fraction field `K`, `R` a smooth `O`-algebra, `S` the
localization of `R` at the nonzero elements of `O`, and `E` a principal covering of `S` with group of order invertible in `O`. Then `E` has a section near every point
of the closed fibre of `R`. -/
theorem hasEtaleSection_of_smooth {R : Type u} [CommRing R] [Algebra O R] [Algebra.Smooth O R] (𝔮 : Ideal R) [𝔮.IsPrime]
    (h𝔮 : maximalIdeal O ≤ 𝔮.comap (algebraMap O R)) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S] {E : Type u} [CommRing E] [Algebra S E] {G : Type u} [Group G] [Finite G]
    [MulSemiringAction G E] [SMulCommClass G S E] (hE : IsPrincipalCovering S E G) (hn : IsUnit (Nat.card G : O)) : HasEtaleSection O S E 𝔮 := by
  by_cases hO : maximalIdeal O = ⊥
  · -- `O` is a field, and the covering itself is an étale neighbourhood
    have hM : Algebra.algebraMapSubmonoid R (nonZeroDivisors O) ≤ IsUnit.submonoid R := by
      rintro _ ⟨o, ho, rfl⟩
      have h1 : IsUnit o := by
        by_contra hno
        have h2 : o ∈ maximalIdeal O := hno
        rw [hO] at h2
        exact nonZeroDivisors.ne_zero ho h2
      exact h1.map _
    have hbij : Function.Bijective (algebraMap R S) := by
      let e : R ≃ₐ[R] S := IsLocalization.atUnits R (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) hM
      have h1 : (algebraMap R S : R → S) = e := funext fun r => (e.commutes r).symm
      rw [h1]
      exact e.bijective
    have hRS : Algebra.Etale R S := RingHom.etale_algebraMap.1 (RingHom.Etale.of_bijective hbij)
    have hSE := hE.etale
    have hSEi := hE.isInvariant
    have hint := Algebra.IsInvariant.isIntegral S E G
    let : Algebra R E := ((algebraMap S E).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S E := .of_algebraMap_eq fun _ => rfl
    have hRE : Algebra.Etale R E := Algebra.Etale.comp R S E
    let eRS := RingEquiv.ofBijective (algebraMap R S) hbij
    let 𝔮S : Ideal S := 𝔮.comap (eRS.symm : S →+* R)
    have h𝔮S : 𝔮S.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨𝔮', -, h𝔮', hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := E) 𝔮S ⊥ (by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hE.injective]
      exact bot_le)
    refine ⟨E, inferInstance, inferInstance, hRE, 𝔮', h𝔮', ?_, fun T _ τ _ => ⟨τ, fun r => rfl⟩⟩
    rw [IsScalarTower.algebraMap_eq R S E, ← Ideal.comap_comap, hc, Ideal.comap_comap]
    have h1 : (eRS.symm : S →+* R).comp (algebraMap R S) = RingHom.id R := RingHom.ext fun r => eRS.symm_apply_apply r
    rw [h1, Ideal.comap_id]
  · have := isAlgClosed_residueField (K := K) hO
    obtain ⟨𝔮₁, h𝔮₁, hle⟩ := Ideal.exists_le_maximal 𝔮 (Ideal.IsPrime.ne_top inferInstance)
    have h𝔮₁p := h𝔮₁.isPrime
    exact (hasEtaleSection_of_isMaximal K 𝔮₁ (h𝔮.trans (Ideal.comap_mono hle)) S hE hn).of_le hle

end

end SGA.SGA1.ExposeXIII
