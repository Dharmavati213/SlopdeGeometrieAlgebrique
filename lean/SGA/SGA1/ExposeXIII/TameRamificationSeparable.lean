/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameRamification
import StacksFrontier.RingTheory.FormallySmooth.Field

/-!
# SGA 1, Exposé XIII, 2.0.2: tameness descends when the residue extension is separable

`IsTameAlgebra.of_baseChange` (XIII 2.0.2, converse direction) asks the residue extension of
`R → R'` to be separable *algebraic*. Here the residue extension is only separable: any extension of
fields `κ → κ'` which is formally smooth, for instance `κ(x)/κ`, or any `κ'/κ` with `κ` perfect. This
is needed for a change of ground field `k → K` with `k` perfect.

The proof of `IsTameExtension.of_isTameAlgebra_tensorProduct_of_formallySmooth` is the one of
`IsTameExtension.of_isTameAlgebra_tensorProduct`; only the argument on residue fields is new
(`isTamelyRamifiedAt_of_tower_of_formallySmooth`).
-/

open IsLocalRing

namespace SGA.SGA1.ExposeXIII

/-- A subextension `M` of a separable (formally smooth) extension `E/k` is separable if it is
algebraic. -/
lemma isSeparable_of_formallySmooth {k M E : Type*} [Field k] [Field M] [Field E] [Algebra k M]
    [Algebra M E] [Algebra k E] [IsScalarTower k M E] [Algebra.IsAlgebraic k M]
    [Algebra.FormallySmooth k E] : Algebra.IsSeparable k M := by
  have hE : Algebra.IsSeparableExtension k E := Algebra.FormallySmooth.isSeparableExtension k E
  refine ⟨fun x ↦ ?_⟩
  let x' : E := algebraMap M E x
  have hx' : IsIntegral k x' := (Algebra.IsIntegral.isIntegral (R := k) x).map
    (IsScalarTower.toAlgHom k M E)
  let F := IntermediateField.adjoin k {x'}
  have hF : FiniteDimensional k F := IntermediateField.adjoin.finiteDimensional hx'
  have : Algebra.EssFiniteType k F := inferInstance
  obtain ⟨s, hs, hsep⟩ :=
    (hE.isSeparablyGenerated F).exists_isTranscendenceBasis_and_isSeparable
  have hs' : IsEmpty s := hs.isEmpty_iff_isAlgebraic.mpr inferInstance
  have hs0 : s = ∅ := Set.isEmpty_coe_sort.mp hs'
  subst hs0
  have hbot : Algebra.IsSeparable k (IntermediateField.adjoin k (∅ : Set F)) := by
    rw [IntermediateField.adjoin_empty]
    infer_instance
  have hkF : Algebra.IsSeparable k F :=
    Algebra.IsSeparable.trans k (IntermediateField.adjoin k (∅ : Set F)) F
  let y : F := ⟨x', IntermediateField.mem_adjoin_simple_self k x'⟩
  have h₁ : (minpoly k y).Separable := hkF.isSeparable k y
  have h₂ : minpoly k (algebraMap F E y) = minpoly k y :=
    minpoly.algebraMap_eq (algebraMap F E).injective y
  have h₃ : minpoly k (algebraMap M E x) = minpoly k x :=
    minpoly.algebraMap_eq (algebraMap M E).injective x
  have h₄ : algebraMap F E y = algebraMap M E x := rfl
  rw [← h₂, h₄, h₃] at h₁
  exact h₁

section BaseChange

open Polynomial

variable {R R' : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R']
  [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K'] [Algebra K K'] [Algebra R K'] [IsScalarTower R K K']
  [IsScalarTower R R' K']

/-- XIII 2.0.2, Serre-style descent of tameness along `R → R'` (compare
`isTamelyRamifiedAt_of_tower`): `𝔪_R` generates `𝔪_{R'}` and the residue extension of `R'/R` is
separable, not necessarily algebraic. -/
theorem isTamelyRamifiedAt_of_tower_of_formallySmooth
    (hm : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    [Algebra.FormallySmooth (ResidueField R) (ResidueField R')] {S W : Type*} [CommRing S]
    [CommRing W] [Algebra R S] [Algebra S W] [Algebra R W] [Algebra R' W] [IsScalarTower R S W]
    [IsScalarTower R R' W] [Module.Flat S W] [Module.Flat R' W] (Q : Ideal S) [Q.IsPrime]
    [Q.LiesOver (maximalIdeal R)] [Algebra.IsIntegral R S] (Q' : Ideal W) [Q'.IsPrime]
    [Q'.LiesOver Q] [Q'.LiesOver (maximalIdeal R')] (h : IsTamelyRamifiedAt R' Q') :
    IsTamelyRamifiedAt R Q := by
  have : Q'.LiesOver (maximalIdeal R) := Ideal.LiesOver.trans Q' Q (maximalIdeal R)
  -- ramification indices
  have h1 := Ideal.ramificationIdx_tower (R := R) Q Q'
  have h2 := Ideal.ramificationIdx_tower (R := R) (maximalIdeal R') Q'
  rw [ramificationIdx_maximalIdeal_eq_one hm, one_mul] at h2
  rw [isTamelyRamifiedAt_iff_of_liesOver R' (maximalIdeal R') Q'] at h
  rw [isTamelyRamifiedAt_iff_of_liesOver R (maximalIdeal R) Q]
  refine ⟨fun he ↦ h.1 ?_, ?_⟩
  · -- the ramification index of `Q` divides that of `Q'` over `R'`
    rw [← natCast_mem_iff_residueField] at he ⊢
    have : ((Q'.ramificationIdx R' : ℕ) : R') = algebraMap R R' (Q'.ramificationIdx R') :=
      (map_natCast _ _).symm
    rw [this, ← hm]
    refine Ideal.mem_map_of_mem _ ?_
    have hdvd : Q.ramificationIdx R ∣ Q'.ramificationIdx R' := ⟨Q'.ramificationIdx S, by
      rw [← h1, h2]⟩
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ he
  · -- the residue extensions
    let := Localization.AtPrime.algebraOfLiesOver (maximalIdeal R) (maximalIdeal R')
    let := Localization.AtPrime.algebraOfLiesOver (maximalIdeal R) Q
    let := Localization.AtPrime.algebraOfLiesOver (maximalIdeal R') Q'
    let := Localization.AtPrime.algebraOfLiesOver Q Q'
    let := Localization.AtPrime.algebraOfLiesOver (maximalIdeal R) Q'
    let κ := (maximalIdeal R).ResidueField
    let κ' := (maximalIdeal R').ResidueField
    have hsep : Algebra.IsSeparable κ' Q'.ResidueField := h.2
    have h₁ : Algebra.FormallyEtale κ' Q'.ResidueField := .of_isSeparable κ' Q'.ResidueField
    let a : Algebra (ResidueField R) Q'.ResidueField :=
      ((algebraMap κ Q'.ResidueField).comp (algebraMap (R ⧸ maximalIdeal R) κ)).toAlgebra
    let a' : Algebra (ResidueField R) κ :=
      (algebraMap (R ⧸ maximalIdeal R) κ).toAlgebra
    let b' : Algebra (ResidueField R') κ' :=
      (algebraMap (R' ⧸ maximalIdeal R') κ').toAlgebra
    let b : Algebra (ResidueField R) κ' :=
      ((algebraMap (ResidueField R') κ').comp
        (algebraMap (ResidueField R) (ResidueField R'))).toAlgebra
    have t₁ : IsScalarTower (ResidueField R) (ResidueField R') κ' := .of_algebraMap_eq fun _ ↦ rfl
    have t₂ : IsScalarTower (ResidueField R) κ Q'.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
    have t₃ : IsScalarTower (ResidueField R) κ' Q'.ResidueField := by
      refine .of_algebraMap_eq fun x ↦ ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have e₁ : algebraMap (ResidueField R) Q'.ResidueField (Ideal.Quotient.mk _ r) =
          algebraMap κ Q'.ResidueField (algebraMap R κ r) := rfl
      have e₂ : algebraMap (ResidueField R) κ' (Ideal.Quotient.mk _ r) =
          algebraMap R' κ' (algebraMap R R' r) := rfl
      rw [e₁, e₂, ← IsScalarTower.algebraMap_apply R' κ' Q'.ResidueField,
        ← IsScalarTower.algebraMap_apply R κ Q'.ResidueField,
        ← IsScalarTower.algebraMap_apply R R' Q'.ResidueField]
    have l : IsLocalization (nonZeroDivisors (R ⧸ maximalIdeal R)) κ := inferInstance
    have l' : IsLocalization (nonZeroDivisors (R' ⧸ maximalIdeal R')) κ' := inferInstance
    have f : Algebra.FormallyEtale (ResidueField R) κ :=
      Algebra.FormallyEtale.of_isLocalization (R := R ⧸ maximalIdeal R)
        (nonZeroDivisors (R ⧸ maximalIdeal R))
    have f' : Algebra.FormallyEtale (ResidueField R') κ' :=
      Algebra.FormallyEtale.of_isLocalization (R := R' ⧸ maximalIdeal R')
        (nonZeroDivisors (R' ⧸ maximalIdeal R'))
    have g₁ : Algebra.FormallySmooth (ResidueField R) κ' := .comp _ (ResidueField R') _
    have g₂ : Algebra.FormallySmooth (ResidueField R) Q'.ResidueField := .comp _ κ' _
    have g₃ : Algebra.FormallySmooth κ Q'.ResidueField :=
      Algebra.FormallySmooth.of_restrictScalars (ResidueField R) κ Q'.ResidueField
    have : Algebra.IsAlgebraic κ Q.ResidueField := inferInstance
    exact isSeparable_of_formallySmooth (E := Q'.ResidueField)

/-- XIII 2.0.2, converse direction, separable residue extension: let `R → R'` be a local
homomorphism of discrete valuation rings such that `𝔪_R` generates `𝔪_{R'}` and the residue
extension is separable, not necessarily algebraic (formally smooth). If `K' ⊗_K L` is tamely ramified
over `R'`, then `L` is tamely ramified over `R`. -/
theorem IsTameExtension.of_isTameAlgebra_tensorProduct_of_formallySmooth
    (hm : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    [Algebra.FormallySmooth (ResidueField R) (ResidueField R')] {L : Type*} [Field L] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (h : IsTameAlgebra R' (K := K') (TensorProduct K K' L)) : IsTameExtension R (K := K) L := by
  classical
  rw [isTameExtension_iff_isTamelyRamifiedOver]
  intro Q _ hQ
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
  have : IsGalois K' M' := IsGalois.of_separable_splitting_field (p := T.map (algebraMap K K'))
    hTsep.map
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
  let Λ : TensorProduct K K' L →ₐ[K'] F' :=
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
  -- `F'` is a factor of `K' ⊗_K L`, hence tamely ramified over `R'`
  have hmax : (RingHom.ker Λ).IsMaximal := RingHom.ker_isMaximal_of_surjective Λ hΛ
  let := Ideal.Quotient.field (RingHom.ker Λ)
  have hq := h (RingHom.ker Λ) hmax
  let e : (TensorProduct K K' L ⧸ RingHom.ker Λ) ≃ₐ[K'] F' :=
    Ideal.quotientKerAlgEquivOfSurjective hΛ
  have : Algebra.IsSeparable K' F' := Algebra.isSeparable_tower_bot_of_isSeparable K' F' M'
  have : FiniteDimensional K' (TensorProduct K K' L ⧸ RingHom.ker Λ) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  have : Algebra.IsSeparable K' (TensorProduct K K' L ⧸ RingHom.ker Λ) :=
    Algebra.IsSeparable.of_algHom K' _ e.toAlgHom
  have hF' : IsTameExtension R' (K := K') F' := IsTameExtension.of_algHom R' e.symm.toAlgHom hq
  -- the prime `Q'` of `W = R'_{F'}` under `P'₀`
  have : IsScalarTower R' F' M' := .of_algebraMap_eq fun _ ↦ rfl
  let := integralClosure.algebraOfTower R' F' M'
  let Q' := P'₀.comap (algebraMap (integralClosure R' F') (integralClosure R' M'))
  have : Q'.IsPrime := Ideal.comap_isPrime _ _
  have : Q'.LiesOver (maximalIdeal R') := ⟨by
    rw [Ideal.over_def P'₀ (maximalIdeal R')]
    change Ideal.comap _ P'₀ = Ideal.comap _ (Ideal.comap _ P'₀)
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]⟩
  have htame' : IsTamelyRamifiedAt R' Q' :=
    (isTameExtension_iff_isTamelyRamifiedOver R' F').mp hF' Q' inferInstance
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
  exact isTamelyRamifiedAt_of_tower_of_formallySmooth hm Q Q' htame'

/-- XIII 2.0.2, algebra level, converse direction: if `𝔪_R` generates `𝔪_{R'}` and the residue
extension is separable (formally smooth, not necessarily algebraic), `L` is tamely ramified over `R`
as soon as `K' ⊗_K L` is tamely ramified over `R'`. -/
theorem IsTameAlgebra.of_baseChange_of_formallySmooth
    (hm : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    [Algebra.FormallySmooth (ResidueField R) (ResidueField R')] {L : Type*} [CommRing L]
    [Algebra K L] [Algebra.Etale K L] [Algebra R L] [IsScalarTower R K L]
    (h : IsTameAlgebra R' (K := K') (TensorProduct K K' L)) : IsTameAlgebra R (K := K) L := by
  intro m hm'
  let := Ideal.Quotient.field m
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  let φ : TensorProduct K K' L →ₐ[K'] TensorProduct K K' (L ⧸ m) :=
    Algebra.TensorProduct.map (AlgHom.id K' K') (Ideal.Quotient.mkₐ K m)
  have hφ : Function.Surjective φ :=
    Algebra.TensorProduct.map_surjective _ _ Function.surjective_id Ideal.Quotient.mk_surjective
  have h' : IsTameAlgebra R' (K := K') (TensorProduct K K' (L ⧸ m)) :=
    IsTameAlgebra.of_surjective (R := R') φ hφ h
  exact IsTameExtension.of_isTameAlgebra_tensorProduct_of_formallySmooth hm h'

end BaseChange

end SGA.SGA1.ExposeXIII
