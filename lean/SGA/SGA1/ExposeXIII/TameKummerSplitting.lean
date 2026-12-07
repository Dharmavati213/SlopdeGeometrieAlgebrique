/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import SGA.SGA1.ExposeXIII.SectionsThroughPoints
import SGA.SGA1.ExposeXIII.TameGroundField

/-!
# SGA 1, Exposé XIII, 2.0: coverings split by roots of order prime to the characteristic

* `exists_splitting_kummer`: let `K` be a field containing an algebraically closed field, `aᵢ ∈ K` nonzero
  and `nᵢ` prime to the characteristic of `K`. There is a finite extension `M/K` in which the `aᵢ` are
  `nᵢ`-th powers, and whose degree is divisible by no prime number which divides no `nᵢ`.
* `isTameAlgebra_of_forall_algHom`: over a strictly henselian discrete valuation ring with fraction field
  `K`, a finite étale `K`-algebra all of whose factors embed in an extension of degree prime to the
  residue characteristic is tamely ramified (XIII 2.0.1).
* `isTameAlgebra_of_hasSections_kummer`: a covering which becomes trivial, over a strictly henselian
  extension, after adjoining roots of order prime to the residue characteristic is tamely ramified.
* `exists_algHom_of_hasSections`: if a covering has sections through every point after base change to
  `M`, its factors embed in `M`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Polynomial
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section Splitting

/-- Let `K` be a field containing an algebraically closed field `Ω`, `aᵢ ∈ K` nonzero and `nᵢ` nonzero in
`K`. There is a finite extension `M/K` in which each `aᵢ` is an `nᵢ`-th power, and whose degree is not
divisible by a prime number `q` which divides no `nᵢ`. -/
theorem exists_splitting_kummer {I : Type} [Fintype I] (Ω K : Type u) [Field Ω] [IsAlgClosed Ω] [Field K]
    [Algebra Ω K] (a : I → K) (n : I → ℕ) (hn : ∀ i, (n i : K) ≠ 0) (ha : ∀ i, a i ≠ 0) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (_ : FiniteDimensional K M) (α : I → M),
      (∀ i, α i ^ n i = algebraMap K M (a i)) ∧
      ∀ q : ℕ, q.Prime → (∀ i, ¬ q ∣ n i) → ¬ q ∣ Module.finrank K M := by
  classical
  let P : K[X] := ∏ i, (Polynomial.X ^ n i - C (a i))
  let M := P.SplittingField
  have hn0 (i : I) : n i ≠ 0 := fun h ↦ hn i (by rw [h, Nat.cast_zero])
  have hP0 (i : I) : (Polynomial.X ^ n i - C (a i) : K[X]) ≠ 0 :=
    (monic_X_pow_sub_C (a i) (hn0 i)).ne_zero
  have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hP0 i
  -- roots
  have hroot (i : I) : ∃ α : M, α ^ n i = algebraMap K M (a i) := by
    have hs : ((Polynomial.X ^ n i - C (a i) : K[X]).map (algebraMap K M)).Splits := by
      have h₁ : (P.map (algebraMap K M)).Splits := SplittingField.splits P
      refine h₁.of_dvd ?_ (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
      exact (Polynomial.map_ne_zero_iff (algebraMap K M).injective).mpr hPne
    have hdeg : ((Polynomial.X ^ n i - C (a i) : K[X]).map (algebraMap K M)).degree ≠ 0 := by
      rw [degree_map, degree_X_pow_sub_C (Nat.pos_of_ne_zero (hn0 i))]
      exact_mod_cast hn0 i
    obtain ⟨α, hα⟩ := hs.exists_eval_eq_zero hdeg
    refine ⟨α, ?_⟩
    rwa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X, eval_C,
      sub_eq_zero] at hα
  choose α hα using hroot
  refine ⟨M, inferInstance, inferInstance, inferInstance, α, hα, fun q hq hqn hdvd ↦ ?_⟩
  have hadj : Algebra.adjoin K (P.rootSet M) = ⊤ := SplittingField.adjoin_rootSet P
  -- every root of `P` is a root of some `X ^ nᵢ - aᵢ`
  have hrootP (β : M) (hβ : β ∈ P.rootSet M) : ∃ i, β ^ n i = algebraMap K M (a i) := by
    rw [mem_rootSet] at hβ
    obtain ⟨-, hβ⟩ := hβ
    rw [map_prod, Finset.prod_eq_zero_iff] at hβ
    obtain ⟨i, -, hi⟩ := hβ
    refine ⟨i, ?_⟩
    rwa [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hi
  -- `M/K` is a Galois extension
  have hsep : Algebra.IsSeparable K M := by
    have h₁ : IntermediateField.adjoin K (P.rootSet M) = ⊤ :=
      IntermediateField.adjoin_eq_top_of_algebra K (P.rootSet M) hadj
    have h₂ : Algebra.IsSeparable K (IntermediateField.adjoin K (P.rootSet M)) := by
      rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
      intro β hβ
      obtain ⟨i, hi⟩ := hrootP β hβ
      have h₃ : (Polynomial.X ^ n i - C (a i) : K[X]).Separable :=
        separable_X_pow_sub_C (a i) (hn i) (ha i)
      refine h₃.of_dvd (minpoly.dvd K β ?_)
      rw [map_sub, map_pow, aeval_X, aeval_C, hi, sub_self]
    rw [h₁] at h₂
    exact Algebra.IsSeparable.of_algHom K _ (IntermediateField.topEquiv (F := K) (E := M)).symm.toAlgHom
  have hnormal : Normal K M := Normal.of_isSplittingField P
  have hgal : IsGalois K M := ⟨⟩
  -- an automorphism of order `q`
  rw [← IsGalois.card_aut_eq_finrank K M] at hdvd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' q hdvd
  have hpow (β : M) (hβ : β ∈ P.rootSet M) : ∃ i, (σ ^ n i) β = β := by
    obtain ⟨i, hi⟩ := hrootP β hβ
    refine ⟨i, ?_⟩
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_pow (hn0 i)] at hi
      exact ha i ((map_eq_zero _).mp hi.symm)
    let ζ : M := σ β / β
    have hζ : ζ ^ n i = 1 := by
      rw [div_pow, ← map_pow, hi, AlgEquiv.commutes, div_self]
      exact (_root_.map_ne_zero _).mpr (ha i)
    -- `ζ` lies in `Ω`
    let _ : Algebra Ω M := ((algebraMap K M).comp (algebraMap Ω K)).toAlgebra
    have hint : IsIntegral Ω ζ :=
      .of_pow (Nat.pos_of_ne_zero (hn0 i)) (hζ ▸ isIntegral_one)
    obtain ⟨z, hz⟩ : ζ ∈ (algebraMap Ω M).range :=
      minpoly.mem_range_of_degree_eq_one Ω ζ
        (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hint))
    have hσζ : σ ζ = ζ := by
      rw [← hz]
      exact σ.commutes (algebraMap Ω K z)
    have hσβ : σ β = ζ * β := (div_mul_cancel₀ _ hβ0).symm
    have hm (m : ℕ) : (σ ^ m) β = ζ ^ m * β := by
      induction m with
      | zero => rw [pow_zero, pow_zero, one_mul]; rfl
      | succ m ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hσζ, hσβ, pow_succ]
        ring
    rw [hm, hζ, one_mul]
  have hN : σ ^ (∏ i, n i) = 1 := by
    have h₁ : (σ ^ (∏ i, n i) : Gal(M/K)).toAlgHom = AlgHom.id K M := by
      refine AlgHom.ext_of_adjoin_eq_top hadj fun β hβ ↦ ?_
      obtain ⟨i, hi⟩ := hpow β hβ
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
      have h₂ (m : ℕ) : ((σ ^ n i) ^ m) β = β := by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, hi, ih]
      change (σ ^ (∏ i, n i)) β = β
      rw [hc, pow_mul, h₂]
    exact AlgEquiv.ext fun β ↦ congr($h₁ β)
  have hdvdN : q ∣ ∏ i, n i := hσ ▸ orderOf_dvd_of_pow_eq_one hN
  obtain ⟨i, -, hi⟩ := (hq.prime.dvd_finsetProd_iff n).mp hdvdN
  exact hqn i hi

end Splitting

section Tame

/-- XIII 2.0.1: over a strictly henselian discrete valuation ring `R` with fraction field `K`, a finite
étale `K`-algebra `E` is tamely ramified if each of its factors embeds in a finite extension `M` of `K`
whose degree is prime to the residue characteristic. -/
theorem isTameAlgebra_of_forall_algHom {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {E : Type*} [CommRing E] [Algebra K E] [Algebra.Etale K E] [Algebra R E]
    [IsScalarTower R K E] {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
    (hM : ¬ ringChar (ResidueField R) ∣ Module.finrank K M)
    (h : ∀ m : Ideal E, m.IsMaximal → Nonempty ((E ⧸ m) →ₐ[K] M)) : IsTameAlgebra R (K := K) E := by
  intro m hm
  let := Ideal.Quotient.field m
  have : Module.Finite K E := Algebra.FormallyUnramified.finite_of_free K E
  have : FiniteDimensional K (E ⧸ m) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ K m).toLinearMap Ideal.Quotient.mk_surjective
  have : Algebra.FormallyUnramified K (E ⧸ m) := Algebra.FormallyUnramified.comp K E _
  have : Algebra.IsSeparable K (E ⧸ m) := Algebra.FormallyUnramified.isSeparable K _
  rw [isTameExtension_iff_not_dvd_finrank]
  intro hdvd
  obtain ⟨f⟩ := h m hm
  let _ : Algebra (E ⧸ m) M := f.toRingHom.toAlgebra
  have : IsScalarTower K (E ⧸ m) M := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  refine hM (hdvd.trans ?_)
  rw [← Module.finrank_mul_finrank K (E ⧸ m) M]
  exact dvd_mul_right _ _

/-- Let `L` be a `K₀`-algebra and `K₀ → K → M` fields. If `Spec (M ⊗_{K₀} L) ⟶ Spec M` has sections
through every point, each field factor of `K ⊗_{K₀} L` embeds in `M`. -/
theorem exists_algHom_of_hasSections {K₀ K M L : Type u} [Field K₀] [Field K] [Field M] [CommRing L]
    [Algebra K₀ K] [Algebra K M] [Algebra K₀ M] [IsScalarTower K₀ K M] [Algebra K₀ L]
    (h : HasSections (Spec.map (CommRingCat.ofHom (algebraMap M (M ⊗[K₀] L)))))
    (m : Ideal (K ⊗[K₀] L)) (hm : m.IsMaximal) : Nonempty (((K ⊗[K₀] L) ⧸ m) →ₐ[K] M) := by
  let E := K ⊗[K₀] L
  let φ : E →ₐ[K] M ⊗[K₀] L :=
    Algebra.TensorProduct.map (Algebra.ofId K M) (AlgHom.id K₀ L)
  -- a prime of `M ⊗ L` over `m`
  let := Ideal.Quotient.field m
  let e : M ⊗[K] E ≃ₐ[M] M ⊗[K₀] L := Algebra.TensorProduct.cancelBaseChange K₀ K M M L
  have heφ (x : E) : e (1 ⊗ₜ x) = φ x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | tmul c l =>
      change Algebra.TensorProduct.cancelBaseChange K₀ K M M L (1 ⊗ₜ (c ⊗ₜ l)) =
        Algebra.TensorProduct.map (Algebra.ofId K M) (AlgHom.id K₀ L) (c ⊗ₜ l)
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  have hnt : Nontrivial (M ⊗[K] (E ⧸ m)) := inferInstance
  obtain ⟨q, hq⟩ := Ideal.exists_maximal (M ⊗[K] (E ⧸ m))
  let ψ : M ⊗[K₀] L →ₐ[M] M ⊗[K] (E ⧸ m) :=
    (Algebra.TensorProduct.map (AlgHom.id M M) (Ideal.Quotient.mkₐ K m)).comp e.symm.toAlgHom
  have hψφ (x : E) : ψ (φ x) = 1 ⊗ₜ Ideal.Quotient.mk m x := by
    rw [← heφ]
    change Algebra.TensorProduct.map (AlgHom.id M M) (Ideal.Quotient.mkₐ K m) (e.symm (e (1 ⊗ₜ x))) = _
    rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hqp : q.IsPrime := hq.isPrime
  let Q : Spec (.of (M ⊗[K₀] L)) := ⟨q.comap ψ.toRingHom, Ideal.comap_isPrime _ _⟩
  have hQm : Q.asIdeal.comap φ.toRingHom = m := by
    refine (hm.eq_of_le (Ideal.comap_isPrime _ _).ne_top fun x hx ↦ ?_).symm
    change ψ (φ x) ∈ q
    rw [hψφ, Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.tmul_zero]
    exact zero_mem _
  -- a section through it
  obtain ⟨s, hs, x, hx⟩ := h Q
  let σ : CommRingCat.of (M ⊗[K₀] L) ⟶ CommRingCat.of M := Spec.preimage s
  have hσ : Spec.map σ = s := Spec.map_preimage _
  have hσM (y : M) : σ.hom (algebraMap M (M ⊗[K₀] L) y) = y := by
    have h₁ : CommRingCat.ofHom (algebraMap M (M ⊗[K₀] L)) ≫ σ = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hσ, hs, Spec.map_id]
    exact congr($(h₁).hom y)
  have hker : RingHom.ker σ.hom = Q.asIdeal := by
    have h₁ : Spec.map σ x = Q := by rw [hσ]; exact hx
    rw [← h₁]
    change _ = Ideal.comap σ.hom x.asIdeal
    have : x.asIdeal.IsPrime := x.isPrime
    rw [Ideal.eq_bot_of_prime x.asIdeal, ← RingHom.ker_eq_comap_bot]
  let g : E →ₐ[K] M :=
    { σ.hom.comp φ.toRingHom with
      commutes' := fun c ↦ by
        change σ.hom (φ (algebraMap K E c)) = algebraMap K M c
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K M (M ⊗[K₀] L), hσM] }
  refine ⟨Ideal.Quotient.liftₐ m g fun y hy ↦ ?_⟩
  rw [← hQm, ← hker] at hy
  exact hy

/-- **A criterion for tameness.** Let `D → D'` be a weakly étale local homomorphism of discrete valuation
rings, `D'` strictly henselian, with fraction fields `K → K'`, and `L` a finite étale `K`-algebra. Suppose
that `K'` contains an algebraically closed field, and that there are `aᵢ ∈ K'` nonzero and `nᵢ`
invertible in `D'` such that `L` becomes trivial over every field `M ⊇ K'` in which each `aᵢ` is an
`nᵢ`-th power. Then `L` is tamely ramified over `D`. -/
theorem isTameAlgebra_of_hasSections_kummer {D D' K K' L Ω : Type u} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [CommRing D'] [IsDomain D'] [IsDiscreteValuationRing D']
    [HenselianLocalRing D'] [IsSepClosed (ResidueField D')] [Algebra D D'] [IsLocalHom (algebraMap D D')]
    [Algebra.WeaklyEtale D D'] [Field K] [Algebra D K] [IsFractionRing D K] [Field K'] [Algebra D' K']
    [IsFractionRing D' K'] [Algebra K K'] [Algebra D K'] [IsScalarTower D K K'] [IsScalarTower D D' K']
    [CommRing L] [Algebra K L] [Algebra.Etale K L] [Algebra D L] [IsScalarTower D K L] [Field Ω]
    [IsAlgClosed Ω] [Algebra Ω K'] {I : Type} [Fintype I] (a : I → K') (ha : ∀ i, a i ≠ 0) (n : I → ℕ)
    (hn : ∀ i, IsUnit (n i : D'))
    (h : ∀ (M : Type u) [Field M] [Algebra K' M] [Algebra K M] [IsScalarTower K K' M] (α : I → M),
      (∀ i, α i ^ n i = algebraMap K' M (a i)) →
      HasSections (Spec.map (CommRingCat.ofHom (algebraMap M (M ⊗[K] L))))) :
    IsTameAlgebra D (K := K) L := by
  have hn' (i : I) : (n i : K') ≠ 0 := by
    have h₁ := (hn i).map (algebraMap D' K')
    rw [map_natCast] at h₁
    exact h₁.ne_zero
  obtain ⟨M, _, _, _, α, hα, hM⟩ := exists_splitting_kummer Ω K' a n hn' ha
  let _ : Algebra K M := ((algebraMap K' M).comp (algebraMap K K')).toAlgebra
  have hst : IsScalarTower K K' M := .of_algebraMap_eq fun _ ↦ rfl
  have hsec := h M α hα
  have hdeg : ¬ ringChar (ResidueField D') ∣ Module.finrank K' M := by
    rcases CharP.char_is_prime_or_zero (ResidueField D') (ringChar (ResidueField D')) with hp | h0
    · refine hM _ hp fun i hi ↦ ?_
      have h₁ := (hn i).map (residue D')
      rw [map_natCast] at h₁
      exact h₁.ne_zero ((ringChar.spec _ _).mpr hi)
    · rw [h0, zero_dvd_iff]
      exact Module.finrank_pos.ne'
  have h₁ : IsTameAlgebra D' (K := K') (K' ⊗[K] L) :=
    isTameAlgebra_of_forall_algHom hdeg fun m hm ↦ exists_algHom_of_hasSections hsec m hm
  have hm := Algebra.WeaklyEtale.map_maximalIdeal (C := D) (D := D')
  have hFE : Algebra.FormallySmooth (ResidueField D) (ResidueField D') := by
    have hcomap : (maximalIdeal D').comap (algebraMap D D') = maximalIdeal D :=
      ((local_hom_TFAE (algebraMap D D')).out 1 5).mp ‹IsLocalHom (algebraMap D D')›
    have hwe : @Algebra.WeaklyEtale D D' _ _ (algebraMap D D').toAlgebra := by
      have : (algebraMap D D').toAlgebra = (inferInstance : Algebra D D') :=
        Algebra.algebra_ext _ _ fun _ ↦ rfl
      rw [this]
      infer_instance
    have h₂ := formallyEtale_quotientMap_of_weaklyEtale (algebraMap D D') hwe (maximalIdeal D) hcomap
    have h₃ : (Ideal.quotientMap (maximalIdeal D') (algebraMap D D') hcomap.ge) =
        algebraMap (ResidueField D) (ResidueField D') :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)
    have h₄ : (algebraMap (ResidueField D) (ResidueField D')).FormallyEtale := by
      rw [← h₃]
      exact h₂
    have h₅ : Algebra.FormallyEtale (ResidueField D) (ResidueField D') :=
      RingHom.formallyEtale_algebraMap.mp h₄
    infer_instance
  exact IsTameAlgebra.of_baseChange_of_formallySmooth (R' := D') (K' := K') hm h₁

end Tame

end SGA.SGA1.ExposeXIII
