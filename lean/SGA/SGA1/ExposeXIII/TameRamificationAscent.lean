/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameRamification

/-!
# SGA 1, Exposé XIII, 2.0.2: ramification indices under a change of discrete valuation ring

Let `R → R'` be a local homomorphism of discrete valuation rings with fraction fields `K → K'`,
such that `𝔪_R` generates `𝔪_{R'}`, and let `L/K` be a finite separable extension. Every prime `Q`
over `𝔪_R` of the normalization of `R` in `L` has ramification index dividing that of a prime over
`𝔪_{R'}` of the normalization of `R'` in some factor `(K' ⊗_K L)/m` of `K' ⊗_K L`
(`exists_ramificationIdx_dvd_tensorProduct`). This is the ramification-index half of the converse
direction of XIII 2.0.2 (`IsTameExtension.of_isTameAlgebra_tensorProduct`), which needs no
separability of the residue extension of `R'/R`; it is used in mixed characteristic.
-/

namespace SGA.SGA1.ExposeXIII

open IsLocalRing Polynomial
open scoped TensorProduct

/-- In a tower `R → S → W`, `R → R' → W` with `W` flat over `S` and over `R'`, if `𝔪_R` generates
`𝔪_{R'}`, the ramification index over `R` of a prime `Q ⊆ S` over `𝔪_R` divides the ramification
index over `R'` of any prime `Q' ⊆ W` over `Q` and over `𝔪_{R'}`. -/
lemma ramificationIdx_dvd_of_tower {R R' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Algebra R R'] [IsLocalHom (algebraMap R R')]
    (hm : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') {S W : Type*} [CommRing S]
    [CommRing W] [Algebra R S] [Algebra S W] [Algebra R W] [Algebra R' W] [IsScalarTower R S W]
    [IsScalarTower R R' W] [Module.Flat S W] [Module.Flat R' W] (Q : Ideal S) [Q.IsPrime]
    [Q.LiesOver (maximalIdeal R)] (Q' : Ideal W) [Q'.IsPrime] [Q'.LiesOver Q]
    [Q'.LiesOver (maximalIdeal R')] : Q.ramificationIdx R ∣ Q'.ramificationIdx R' := by
  have h1 := Ideal.ramificationIdx_tower (R := R) Q Q'
  have h2 := Ideal.ramificationIdx_tower (R := R) (maximalIdeal R') Q'
  rw [ramificationIdx_maximalIdeal_eq_one hm, one_mul] at h2
  exact ⟨Q'.ramificationIdx S, by rw [← h1, h2]⟩

section Ascent

variable {R R' : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R']
  [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K'] [Algebra K K'] [Algebra R K'] [IsScalarTower R K K']
  [IsScalarTower R R' K']

/-- XIII 2.0.2, ramification indices: let `R → R'` be a local homomorphism of discrete valuation
rings with fraction fields `K → K'`, such that `𝔪_R` generates `𝔪_{R'}` (`hm`), and let `L/K` be a
finite separable extension. For every prime `Q` over `𝔪_R` of the normalization of `R` in `L`
there are a maximal ideal `m` of `K' ⊗_K L` and a prime `Q'` over `𝔪_{R'}` of the normalization of
`R'` in the factor `(K' ⊗_K L)/m` such that `e(Q/𝔪_R)` divides `e(Q'/𝔪_{R'})`. No separability of
the residue extension of `R'/R` is assumed. The factor is `K'(λ L)` for an embedding `λ` of `L`
into a splitting field of the Galois closure of `L` over `K'`, chosen (by transitivity of the Galois
group on the primes over `𝔪_R`) so that a prime over `𝔪_{R'}` lies over `Q`. -/
theorem exists_ramificationIdx_dvd_tensorProduct
    (hm : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (Q : Ideal (integralClosure R L)) [Q.IsPrime] [Q.LiesOver (maximalIdeal R)] :
    ∃ (m : Ideal (K' ⊗[K] L)) (_ : m.IsMaximal),
      letI := Ideal.Quotient.field m
      ∃ (Q' : Ideal (integralClosure R' (K' ⊗[K] L ⧸ m))) (_ : Q'.IsPrime),
        Q'.LiesOver (maximalIdeal R') ∧ Q.ramificationIdx R ∣ Q'.ramificationIdx R' := by
  classical
  -- the Galois closure `N` of `L`, splitting field of a separable polynomial `T`
  obtain ⟨T, hTsep, hTsplit⟩ := IsGalois.is_separable_splitting_field K (galoisClosure K L)
  let ι : galoisClosure K L →ₐ[K] AlgebraicClosure K' := IsAlgClosed.lift
  have hroot (x : AlgebraicClosure K') :
      x ∈ (T.map (algebraMap K K')).rootSet (AlgebraicClosure K') ↔
        x ∈ T.rootSet (AlgebraicClosure K') := by
    rw [mem_rootSet, mem_rootSet, aeval_map_algebraMap,
      Polynomial.map_ne_zero_iff (algebraMap K K').injective]
  let M' : IntermediateField K' (AlgebraicClosure K') :=
    IntermediateField.adjoin K' ((T.map (algebraMap K K')).rootSet (AlgebraicClosure K'))
  have : (T.map (algebraMap K K')).IsSplittingField K' M' :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional K' M' := IsSplittingField.finiteDimensional M'
    (T.map (algebraMap K K'))
  have hιM (x : galoisClosure K L) : ι x ∈ M' := by
    have hx : ι x ∈ ι.range := ⟨x, rfl⟩
    rw [← IsSplittingField.adjoin_rootSet_eq_range (galoisClosure K L) T ι] at hx
    refine Algebra.adjoin_le (S := (M'.restrictScalars K).toSubalgebra) ?_ hx
    intro y hy
    exact IntermediateField.subset_adjoin K' _ ((hroot y).mpr hy)
  let ιM : galoisClosure K L →ₐ[K] M' :=
    { toFun x := ⟨ι x, hιM x⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' x y := Subtype.ext (map_mul ι x y)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' x y := Subtype.ext (map_add ι x y)
      commutes' k := Subtype.ext (ι.commutes k) }
  -- the map of normalizations `φ : R_N → R'_{M'}`
  have hRN : (algebraMap R' (AlgebraicClosure K')).comp (algebraMap R R') =
      ι.toRingHom.comp (algebraMap R (galoisClosure K L)) := by
    ext r
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [IsScalarTower.algebraMap_apply R' K' (AlgebraicClosure K'),
      ← IsScalarTower.algebraMap_apply R R' K', IsScalarTower.algebraMap_apply R K K',
      ← IsScalarTower.algebraMap_apply K K' (AlgebraicClosure K'),
      IsScalarTower.algebraMap_apply R K (galoisClosure K L), ι.commutes]
  have hint (x : integralClosure R (galoisClosure K L)) : IsIntegral R' (ιM x) := by
    have h1 : IsIntegral R' (ι x) := by
      obtain ⟨q, hq, hqx⟩ := x.2
      refine ⟨q.map (algebraMap R R'), hq.map _, ?_⟩
      rw [eval₂_map, hRN]
      have := congrArg ι.toRingHom hqx
      rwa [hom_eval₂, map_zero] at this
    exact (isIntegral_algHom_iff (M'.val.restrictScalars R') Subtype.val_injective).mp h1
  let φ : integralClosure R (galoisClosure K L) →+* integralClosure R' M' :=
    { toFun x := ⟨ιM x, hint x⟩
      map_one' := Subtype.ext (map_one ιM)
      map_mul' x y := Subtype.ext (map_mul ιM x.1 y.1)
      map_zero' := Subtype.ext (map_zero ιM)
      map_add' x y := Subtype.ext (map_add ιM x.1 y.1) }
  have hφR (r : R) : φ (algebraMap R _ r) = algebraMap R' _ (algebraMap R R' r) :=
    Subtype.ext (Subtype.ext (RingHom.congr_fun hRN r).symm)
  -- a prime `P'₀` of `R'_{M'}` over `𝔪_{R'}`, and its trace `P₀` on `R_N`
  have : Algebra.IsIntegral R' (integralClosure R' M') := inferInstance
  have : FaithfulSMul R' (integralClosure R' M') :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      refine Function.Injective.of_comp (f := ((integralClosure R' M').val : _ → M')) ?_
      have : ((integralClosure R' M').val : integralClosure R' M' → M') ∘
          algebraMap R' (integralClosure R' M') = algebraMap K' M' ∘ algebraMap R' K' := by
        ext r
        simp [IsScalarTower.algebraMap_apply R' K' M']
      rw [this]
      exact (algebraMap K' M').injective.comp (IsFractionRing.injective R' K'))
  obtain ⟨P'₀, _, hP'₀⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := integralClosure R' M') (maximalIdeal R')
  have : (P'₀.comap φ).IsPrime := Ideal.comap_isPrime _ _
  have : (P'₀.comap φ).LiesOver (maximalIdeal R) := ⟨by
    ext r
    change r ∈ maximalIdeal R ↔ φ (algebraMap R _ r) ∈ P'₀
    rw [hφR, ← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def P'₀ (maximalIdeal R'),
      IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff, isUnit_map_iff]⟩
  -- a prime `P` of `R_N` over `Q`, conjugate to `P₀`
  let := integralClosure.algebraOfTower R L (galoisClosure K L)
  have : Algebra.IsIntegral (integralClosure R L) (integralClosure R (galoisClosure K L)) :=
    ⟨fun x ↦ (Algebra.IsIntegral.isIntegral (R := R) x).tower_top⟩
  obtain ⟨P, -, _, hPQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := integralClosure R
    (galoisClosure K L)) Q ⊥ (by
      rw [Ideal.comap_bot_of_injective _ (integralClosure.algebraMap_algebraOfTower_injective R L
        (galoisClosure K L))]
      exact bot_le)
  have : P.LiesOver Q := ⟨hPQ.symm⟩
  have : P.LiesOver (maximalIdeal R) := Ideal.LiesOver.trans P Q (maximalIdeal R)
  have := integralClosure.isGaloisGroup R K (galoisClosure K L)
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (maximalIdeal R) P (P'₀.comap φ)
    Gal(galoisClosure K L/K)
  -- the embedding `λ = ιM ∘ τ` of `L` into `M'` and the factor `F' = K'(λ L)` of `K' ⊗_K L`
  let lam : L →ₐ[K] M' :=
    ιM.comp ((τ : galoisClosure K L ≃ₐ[K] galoisClosure K L).toAlgHom.comp
      (IsScalarTower.toAlgHom K L (galoisClosure K L)))
  let F' : IntermediateField K' M' := IntermediateField.adjoin K' (Set.range lam)
  let lam' : L →ₐ[K] F' :=
    { toFun l := ⟨lam l, IntermediateField.subset_adjoin K' _ ⟨l, rfl⟩⟩
      map_one' := Subtype.ext (map_one lam)
      map_mul' x y := Subtype.ext (map_mul lam x y)
      map_zero' := Subtype.ext (map_zero lam)
      map_add' x y := Subtype.ext (map_add lam x y)
      commutes' k := Subtype.ext (lam.commutes k) }
  let Λ : K' ⊗[K] L →ₐ[K'] F' :=
    Algebra.TensorProduct.lift (Algebra.ofId K' F') lam' fun _ _ ↦ Commute.all _ _
  have hΛ : Function.Surjective Λ := by
    have key : ∀ y ∈ Algebra.adjoin K' (Set.range lam), ∃ a, (Λ a : M') = y := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        exact ⟨1 ⊗ₜ l, by simp [Λ, lam']⟩
      | algebraMap c => exact ⟨c ⊗ₜ 1, by simp [Λ]⟩
      | add x y _ _ ihx ihy =>
        obtain ⟨a, ha⟩ := ihx
        obtain ⟨b, hb⟩ := ihy
        exact ⟨a + b, by rw [map_add, IntermediateField.coe_add, ha, hb]⟩
      | mul x y _ _ ihx ihy =>
        obtain ⟨a, ha⟩ := ihx
        obtain ⟨b, hb⟩ := ihy
        exact ⟨a * b, by rw [map_mul, IntermediateField.coe_mul, ha, hb]⟩
    rintro ⟨y, hy⟩
    have hy' : y ∈ F'.toSubalgebra := hy
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := K') x)] at hy'
    obtain ⟨a, ha⟩ := key y hy'
    exact ⟨a, Subtype.ext ha⟩
  -- `m = ker Λ` is maximal and `(K' ⊗_K L)/m ≃ F'`
  have hmax : (RingHom.ker Λ).IsMaximal := RingHom.ker_isMaximal_of_surjective Λ hΛ
  refine ⟨RingHom.ker Λ, hmax, ?_⟩
  let := Ideal.Quotient.field (RingHom.ker Λ)
  let e : (K' ⊗[K] L ⧸ RingHom.ker Λ) ≃ₐ[K'] F' :=
    Ideal.quotientKerAlgEquivOfSurjective hΛ
  -- the prime `Q'` of `W = R'_{F'}` under `P'₀`
  have : IsScalarTower R' F' M' := .of_algebraMap_eq fun _ ↦ rfl
  let := integralClosure.algebraOfTower R' F' M'
  let Q' := P'₀.comap (algebraMap (integralClosure R' F') (integralClosure R' M'))
  have : Q'.IsPrime := Ideal.comap_isPrime _ _
  have : Q'.LiesOver (maximalIdeal R') := ⟨by
    rw [Ideal.over_def P'₀ (maximalIdeal R')]
    change Ideal.comap _ P'₀ = Ideal.comap _ (Ideal.comap _ P'₀)
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]⟩
  -- `W` as an algebra over `S = R_L`
  have hint' (x : integralClosure R L) : IsIntegral R' (lam' x) :=
    (isIntegral_algHom_iff (F'.val.restrictScalars R') Subtype.val_injective).mp
      (hint (τ • algebraMap (integralClosure R L) (integralClosure R (galoisClosure K L)) x))
  let σS : integralClosure R L →+* integralClosure R' F' :=
    { toFun x := ⟨lam' x, hint' x⟩
      map_one' := Subtype.ext (map_one lam')
      map_mul' x y := Subtype.ext (map_mul lam' x.1 y.1)
      map_zero' := Subtype.ext (map_zero lam')
      map_add' x y := Subtype.ext (map_add lam' x.1 y.1) }
  let : Algebra (integralClosure R L) (integralClosure R' F') := σS.toAlgebra
  let : Algebra R (integralClosure R' F') :=
    ((algebraMap R' (integralClosure R' F')).comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' (integralClosure R' F') := .of_algebraMap_eq fun _ ↦ rfl
  have hRA (r : R) : algebraMap R' (AlgebraicClosure K') (algebraMap R R' r) =
      algebraMap K (AlgebraicClosure K') (algebraMap R K r) := by
    rw [IsScalarTower.algebraMap_apply R' K' (AlgebraicClosure K'),
      ← IsScalarTower.algebraMap_apply R R' K', IsScalarTower.algebraMap_apply R K K',
      ← IsScalarTower.algebraMap_apply K K' (AlgebraicClosure K')]
  have : IsScalarTower R (integralClosure R L) (integralClosure R' F') :=
    .of_algebraMap_eq fun r ↦ Subtype.ext (Subtype.ext (by
      have e1 : ((algebraMap R (integralClosure R' F') r : F') : M') =
          algebraMap R' M' (algebraMap R R' r) := rfl
      have e2 : ((algebraMap (integralClosure R L) (integralClosure R' F')
          (algebraMap R (integralClosure R L) r) : F') : M') = lam (algebraMap R L r) := rfl
      rw [e1, e2, IsScalarTower.algebraMap_apply R K L, lam.commutes]
      exact Subtype.ext (hRA r)))
  -- flatness
  have : IsDedekindDomain (integralClosure R L) := integralClosure.isDedekindDomain' R K L
  have hσinj : Function.Injective σS := by
    intro x y hxy
    exact Subtype.ext (lam'.injective (congrArg Subtype.val hxy))
  have : Module.IsTorsionFree (integralClosure R L) (integralClosure R' F') :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hσinj
  have : Module.IsTorsionFree R' (integralClosure R' F') :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      refine Function.Injective.of_comp (f := ((integralClosure R' F').val : _ → F')) ?_
      have : ((integralClosure R' F').val : integralClosure R' F' → F') ∘
          algebraMap R' (integralClosure R' F') = algebraMap K' F' ∘ algebraMap R' K' := by
        ext r
        simp [IsScalarTower.algebraMap_apply R' K' F']
      rw [this]
      exact (algebraMap K' F').injective.comp (IsFractionRing.injective R' K'))
  -- `Q'` lies over `Q`
  have : Q'.LiesOver Q := ⟨by
    ext x
    rw [← hPQ, Ideal.mem_comap, Ideal.mem_comap]
    change _ ↔ algebraMap _ (integralClosure R' M') (σS x) ∈ P'₀
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := τ), hτ, Ideal.mem_comap]
    rfl⟩
  have hdvd : Q.ramificationIdx R ∣ Q'.ramificationIdx R' := ramificationIdx_dvd_of_tower hm Q Q'
  -- transport `Q'` to the normalization of `R'` in `(K' ⊗_K L)/m` along `e`
  let eW : integralClosure R' F' ≃ₐ[R'] integralClosure R' (K' ⊗[K] L ⧸ RingHom.ker Λ) :=
    (e.restrictScalars R').symm.mapIntegralClosure
  refine ⟨Q'.map eW, Ideal.map_isPrime_of_equiv eW, ⟨?_⟩, ?_⟩
  · rw [Ideal.under_map_algEquiv, ← Ideal.over_def Q' (maximalIdeal R')]
  · rwa [Ideal.ramificationIdx_map_algEquiv]

end Ascent

end SGA.SGA1.ExposeXIII
