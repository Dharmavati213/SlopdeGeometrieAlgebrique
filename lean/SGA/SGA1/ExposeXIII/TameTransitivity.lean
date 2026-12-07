/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameRamification

/-!
# SGA 1, Exposé XIII, 2.0.3: an algebra which becomes tame after a tame extension is tame

Let `R ⟶ R'` be a local homomorphism of discrete valuation rings, such that `K' = Frac R'` is a finite separable extension of `K = Frac R` which is tamely ramified over `R`.

* `IsTameAlgebra.of_isTameExtension_of_tensorProduct`: if `K' ⊗ L` is tamely ramified over `R'`, then `L` is tamely ramified over `R`.

The proof uses wild inertia groups. Let `M` be a Galois extension of `K` which contains `K'` and `L`. Let `P` be a prime of the normalization of `R` in `M` which comes from a prime over the
maximal ideal of `R'`. The wild inertia group at `P` fixes `K'`, because `K'` is tame. So it lies in a wild inertia group over `R'`, which fixes every conjugate of `L`. All the wild
inertia groups are conjugate, so they all fix `L`.
-/

universe u

open IsLocalRing Polynomial
open scoped TensorProduct Pointwise

namespace SGA.SGA1.ExposeXIII

variable {R R' : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
  [IsLocalHom (algebraMap R R')] {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K'] [IsFractionRing R' K'] [Algebra K K']
  [Algebra R K'] [IsScalarTower R K K'] [IsScalarTower R R' K'] [FiniteDimensional K K'] [Algebra.IsSeparable K K']

/-- The elements of `K'` integral over `R` lie in `R'`. -/
noncomputable def integralClosureToDVR : integralClosure R K' →+* R' :=
  letI f (x : integralClosure R K') : R' := (IsIntegrallyClosed.isIntegral_iff.1 ((x.2 : IsIntegral R (x : K')).tower_top (A := R'))).choose
  have hf (x : integralClosure R K') : algebraMap R' K' (f x) = x :=
    (IsIntegrallyClosed.isIntegral_iff.1 ((x.2 : IsIntegral R (x : K')).tower_top (A := R'))).choose_spec
  { toFun := f
    map_one' := IsFractionRing.injective R' K' (by rw [hf, map_one]; rfl)
    map_mul' x y := IsFractionRing.injective R' K' (by rw [map_mul, hf, hf, hf]; rfl)
    map_zero' := IsFractionRing.injective R' K' (by rw [hf, map_zero]; rfl)
    map_add' x y := IsFractionRing.injective R' K' (by rw [map_add, hf, hf, hf]; rfl) }

omit [IsDomain R] [IsDiscreteValuationRing R] [IsLocalHom (algebraMap R R')] in
@[simp]
lemma algebraMap_integralClosureToDVR (x : integralClosure R K') : algebraMap R' K' (integralClosureToDVR (R' := R') x) = x :=
  (IsIntegrallyClosed.isIntegral_iff.1 ((x.2 : IsIntegral R (x : K')).tower_top (A := R'))).choose_spec

variable (K) in
include K in
omit [IsLocalHom (algebraMap R R')] in
/-- The ring `R'` is a localization of the normalization of `R` in `K'`: every element becomes integral over `R` after multiplication by a unit of `R'` which is integral over `R`. -/
lemma exists_isUnit_mul_isIntegral (r : R') : ∃ a s : integralClosure R K', IsUnit (integralClosureToDVR (R' := R') s) ∧
    r * integralClosureToDVR (R' := R') s = integralClosureToDVR (R' := R') a := by
  have hinj : Function.Injective (integralClosureToDVR (R := R) (R' := R') (K' := K')) := fun x y h ↦ Subtype.ext (by
    rw [← algebraMap_integralClosureToDVR (R' := R') x, h, algebraMap_integralClosureToDVR])
  have : IsDedekindDomain (integralClosure R K') := integralClosure.isDedekindDomain' R K K'
  have : IsFractionRing (integralClosure R K') K' := integralClosure.isFractionRing_of_finiteDimensional R K K'
  let Q : Ideal (integralClosure R K') := (maximalIdeal R').comap (integralClosureToDVR (R' := R'))
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hunit {s : integralClosure R K'} (hs : s ∉ Q) : IsUnit (integralClosureToDVR (R' := R') s) := by
    by_contra h
    exact hs ((IsLocalRing.mem_maximalIdeal _).2 h)
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := integralClosure R K') (algebraMap R' K' r)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : (b : K') ≠ 0 := fun h ↦ hb0 (Subtype.ext h)
  have hr : r * integralClosureToDVR (R' := R') b = integralClosureToDVR (R' := R') a := IsFractionRing.injective R' K' (by
    rw [map_mul, algebraMap_integralClosureToDVR, algebraMap_integralClosureToDVR, ← hab]
    exact div_mul_cancel₀ (a : K') hbK)
  have hval : ValuationRing (Localization.AtPrime Q) := by
    by_cases h : Q = ⊥
    · have h₁ : IsFractionRing (integralClosure R K') (Localization.AtPrime Q) := by
        have h₂ : Q.primeCompl = nonZeroDivisors (integralClosure R K') := by
          ext x
          rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.mem_primeCompl_iff, h, Ideal.mem_bot]
        change IsLocalization _ _
        rw [← h₂]
        infer_instance
      let := IsFractionRing.toField (integralClosure R K') (K := Localization.AtPrime Q)
      infer_instance
    · have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (integralClosure R K') h (Localization.AtPrime Q)
      infer_instance
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap _ (Localization.AtPrime Q) a) (algebraMap _ (Localization.AtPrime Q) b)
  obtain ⟨⟨c', s⟩, hcs⟩ := IsLocalization.surj Q.primeCompl c
  have hinjQ : Function.Injective (algebraMap (integralClosure R K') (Localization.AtPrime Q)) :=
    IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors
  have hbR : integralClosureToDVR (R' := R') b ≠ 0 := fun h ↦ hb0 (hinj (h.trans (map_zero _).symm))
  rcases hc with hc | hc
  · have h₁ : a * c' = b * s := hinjQ (by rw [map_mul, map_mul, ← hcs, ← mul_assoc, hc])
    have h₀ := congrArg (integralClosureToDVR (R' := R')) h₁
    rw [map_mul, map_mul] at h₀
    have h₂ : r * integralClosureToDVR (R' := R') c' = integralClosureToDVR (R' := R') (s : integralClosure R K') := mul_left_cancel₀ hbR (by
      rw [← h₀, ← hr]
      ring)
    have h₃ : IsUnit (r * integralClosureToDVR (R' := R') c') := h₂ ▸ hunit s.2
    exact ⟨s, c', isUnit_of_mul_isUnit_right h₃, h₂⟩
  · have h₁ : b * c' = a * s := hinjQ (by rw [map_mul, map_mul, ← hcs, ← mul_assoc, hc])
    have h₀ := congrArg (integralClosureToDVR (R' := R')) h₁
    rw [map_mul, map_mul] at h₀
    refine ⟨c', s, hunit s.2, mul_left_cancel₀ hbR ?_⟩
    rw [h₀, ← hr]
    ring

variable (K) in
include K in
omit [IsLocalHom (algebraMap R R')] in
/-- An element of an extension of `K'` which is integral over `R'` becomes integral over `R` after multiplication by a unit of `R'` which is integral over `R`. -/
lemma exists_isUnit_mul_isIntegral_of_isIntegral {M : Type*} [Field M] [Algebra K' M] [Algebra R M] [Algebra R' M] [IsScalarTower R K' M] [IsScalarTower R' K' M]
    {x : M} (hx : IsIntegral R' x) : ∃ s : integralClosure R K', IsUnit (integralClosureToDVR (R' := R') s) ∧ IsIntegral R (algebraMap K' M s * x) := by
  let A := integralClosure R K'
  let : Algebra A R' := (integralClosureToDVR (R := R) (R' := R') (K' := K')).toAlgebra
  let N : Submonoid A := (IsUnit.submonoid R').comap (integralClosureToDVR (R := R) (R' := R') (K' := K'))
  have : IsLocalization N R' := by
    refine ⟨fun s ↦ s.2, fun r ↦ ?_, fun {a b} h ↦ ⟨1, ?_⟩⟩
    · obtain ⟨a, s, hs, h⟩ := exists_isUnit_mul_isIntegral K (R := R) (K' := K') r
      exact ⟨(a, ⟨s, hs⟩), h⟩
    · have h₁ : a = b := Subtype.ext (by
        rw [← algebraMap_integralClosureToDVR (R' := R') a, ← algebraMap_integralClosureToDVR (R' := R') b]
        exact congrArg _ h)
      rw [h₁]
  have h₁ : IsScalarTower A R' M := .of_algebraMap_eq fun a ↦ by
    have h₀ : algebraMap R' M (integralClosureToDVR (R := R) (R' := R') (K' := K') a) = algebraMap K' M (a : K') := by
      rw [IsScalarTower.algebraMap_apply R' K' M, algebraMap_integralClosureToDVR]
    exact h₀.symm
  have h₂ : IsScalarTower R A M := .of_algebraMap_eq fun r ↦ IsScalarTower.algebraMap_apply R K' M r
  obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization N x hx
  have h₃ : IsIntegral R (s • x) := isIntegral_trans (A := A) _ hs
  refine ⟨s, s.2, ?_⟩
  have h₄ : (s • x : M) = algebraMap K' M ((s : A) : K') * x := by
    rw [← Algebra.smul_def]
    rfl
  rwa [h₄] at h₃

/-- **XIII 2.0.3**, the last claim, for a field: a finite separable extension `L` of `K` which becomes tamely ramified after the tamely ramified extension `K'` is tamely
ramified. -/
theorem IsTameExtension.of_isTameExtension_of_tensorProduct (hK' : IsTameExtension R (K := K) K') {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (h : IsTameAlgebra R' (K := K') (TensorProduct K K' L)) : IsTameExtension R (K := K) L := by
  classical
  -- a factor `F` of `K' ⊗ L`, and its Galois closure `M`
  obtain ⟨n, hn⟩ := Ideal.exists_maximal (TensorProduct K K' L)
  let F := TensorProduct K K' L ⧸ n
  let : Field F := Ideal.Quotient.field n
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have : Algebra.Etale K L := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  have : Algebra.Etale K' F := by
    have h₁ : Module.Finite K' (TensorProduct K K' L) := inferInstance
    have h₂ : Algebra.FormallyUnramified K' F := inferInstance
    have h₃ : Module.Finite K' F := Module.Finite.of_surjective (Ideal.Quotient.mkₐ K' n).toLinearMap Ideal.Quotient.mk_surjective
    have h₄ : Algebra.IsSeparable K' F := (Algebra.FormallyUnramified.iff_isSeparable K' F).1 h₂
    exact ⟨Algebra.FormallyEtale.of_isSeparable K' F, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  have hfin : Module.Finite K' F := Module.Finite.of_surjective (Ideal.Quotient.mkₐ K' n).toLinearMap Ideal.Quotient.mk_surjective
  have hsep : Algebra.IsSeparable K' F := (Algebra.FormallyUnramified.iff_isSeparable K' F).1 inferInstance
  have : IsScalarTower K K' F := inferInstance
  have : FiniteDimensional K F := FiniteDimensional.trans K K' F
  have : Algebra.IsSeparable K F := Algebra.IsSeparable.trans K K' F
  let M := galoisClosure K F
  let : Algebra K' M := ((algebraMap F M).comp (algebraMap K' F)).toAlgebra
  have : IsScalarTower K' F M := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K K' M := .of_algebraMap_eq fun k ↦ by
    rw [IsScalarTower.algebraMap_apply K' F M, ← IsScalarTower.algebraMap_apply K K' F, ← IsScalarTower.algebraMap_apply K F M]
  let : Algebra R M := ((algebraMap K M).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K M := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R K' M := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R K K', ← IsScalarTower.algebraMap_apply K K' M, ← IsScalarTower.algebraMap_apply R K M]
  let : Algebra R' M := ((algebraMap K' M).comp (algebraMap R' K')).toAlgebra
  have : IsScalarTower R' K' M := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R' M := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R' K' M, ← IsScalarTower.algebraMap_apply R R' K', ← IsScalarTower.algebraMap_apply R K' M]
  have : IsGalois K' M := IsGalois.tower_top_of_isGalois K K' M
  have : FiniteDimensional K' M := FiniteDimensional.right K K' M
  let j : L →ₐ[K] M := (IsScalarTower.toAlgHom K F M).comp ((Ideal.Quotient.mkₐ K n).comp (Algebra.TensorProduct.includeRight : L →ₐ[K] TensorProduct K K' L))
  let : Algebra L M := j.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun k ↦ (j.commutes k).symm
  have : IsScalarTower R L M := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply K L M, ← IsScalarTower.algebraMap_apply R K M]
  -- a prime over the maximal ideal of `R'`
  have hR'M : Function.Injective (algebraMap R' M) := by
    rw [IsScalarTower.algebraMap_eq R' K' M]
    exact (algebraMap K' M).injective.comp (IsFractionRing.injective R' K')
  have : FaithfulSMul R' (integralClosure R' M) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h ↦ hR'M (congrArg Subtype.val h)
  obtain ⟨P', _, hP'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := integralClosure R' M) (maximalIdeal R')
  have hint (x : integralClosure R M) : IsIntegral R' (x : M) := (x.2 : IsIntegral R (x : M)).tower_top
  let φ : integralClosure R M →+* integralClosure R' M :=
    { toFun x := ⟨x, hint x⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  let P := P'.comap φ
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hφR (r : R) : φ (algebraMap R _ r) = algebraMap R' _ (algebraMap R R' r) := Subtype.ext (IsScalarTower.algebraMap_apply R R' M r)
  have : P.LiesOver (maximalIdeal R) := ⟨by
    ext r
    change r ∈ maximalIdeal R ↔ φ (algebraMap R _ r) ∈ P'
    rw [hφR, ← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def P' (maximalIdeal R'), IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff, isUnit_map_iff]⟩
  -- the wild inertia group at `P` fixes `K'`
  have hfix := (isTameExtension_iff_forall_wildInertia_le_of_isGalois R K' M).1 hK' P hP inferInstance
  have key (τ : Gal(M/K)) (hτ : τ ∈ Ideal.wildInertia Gal(M/K) P) (σ : Gal(M/K)) (l : L) : τ (σ (algebraMap L M l)) = σ (algebraMap L M l) := by
    have hτK (k : K') : τ (algebraMap K' M k) = algebraMap K' M k := (mem_fixingSubgroup_iff _).1 (hfix hτ) _ ⟨k, rfl⟩
    let τ' : Gal(M/K') := AlgEquiv.ofRingEquiv (f := (τ : M ≃ₐ[K] M).toRingEquiv) hτK
    have hτ' (x : M) : τ' x = τ x := rfl
    -- it is in the wild inertia group over `R'`
    have hw : τ' ∈ Ideal.wildInertia Gal(M/K') P' := by
      obtain ⟨h₁, h₂⟩ := hτ
      -- the case of an element which is a multiple of an element integral over `R`
      have hloc (x : integralClosure R' M) : ∃ (u : R') (y : integralClosure R M), u • φ y = x ∧ (x ∈ P' → y ∈ P) := by
        obtain ⟨s, hs, hsx⟩ := exists_isUnit_mul_isIntegral_of_isIntegral K (R := R) (R' := R') (K' := K') x.2
        obtain ⟨u, hu⟩ := hs
        have h₃ : algebraMap K' M s = algebraMap R' M u := by
          rw [hu, IsScalarTower.algebraMap_apply R' K' M, algebraMap_integralClosureToDVR]
        have h₄ : φ ⟨_, hsx⟩ = (u : R') • x := Subtype.ext (by
          rw [Algebra.smul_def]
          exact congrArg (· * (x : M)) h₃)
        refine ⟨(u⁻¹ : R'ˣ), ⟨_, hsx⟩, ?_, fun hx ↦ ?_⟩
        · rw [h₄, smul_smul, Units.inv_mul, one_smul]
        · change φ _ ∈ P'
          rw [h₄]
          exact Submodule.smul_of_tower_mem _ _ hx
      have hsub (u : R') (y : integralClosure R M) : τ' • (u • φ y) - u • φ y = u • φ (τ • y - y) := by
        rw [smul_comm, ← smul_sub, map_sub]
        congr 1
      refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨u, y, rfl, -⟩ := hloc x
        change τ' • (u • φ y) - u • φ y ∈ P'
        rw [hsub]
        exact Submodule.smul_of_tower_mem _ _ (show φ (τ • y - y) ∈ P' from h₁ y)
      · obtain ⟨u, y, rfl, hy⟩ := hloc x
        rw [hsub]
        refine Submodule.smul_of_tower_mem _ _ ?_
        have h₅ : φ (τ • y - y) ∈ (P ^ 2).map φ := Ideal.mem_map_of_mem _ (h₂ y (hy hx))
        rw [Ideal.map_pow] at h₅
        exact Ideal.pow_right_mono Ideal.map_comap_le 2 h₅
    -- the factor `K' ⊗ L` which belongs to `σ`
    let g : TensorProduct K K' L →ₐ[K'] M := Algebra.TensorProduct.lift (Algebra.ofId K' M) ((σ : M ≃ₐ[K] M).toAlgHom.comp (IsScalarTower.toAlgHom K L M))
      fun _ _ ↦ Commute.all _ _
    have hg (l : L) : g (1 ⊗ₜ l) = σ (algebraMap L M l) := by
      simp only [g, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    have hmax : (RingHom.ker g).IsMaximal := isMaximal_ker_of_finite K' g
    let E := TensorProduct K K' L ⧸ RingHom.ker g
    let : Field E := Ideal.Quotient.field (RingHom.ker g)
    let e : E →ₐ[K'] M := Ideal.kerLiftAlg g
    let : Algebra E M := e.toRingHom.toAlgebra
    have : IsScalarTower K' E M := .of_algebraMap_eq fun k ↦ (e.commutes k).symm
    have : IsScalarTower R' E M := .of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R' K' E, ← IsScalarTower.algebraMap_apply K' E M, ← IsScalarTower.algebraMap_apply R' K' M]
    have : FiniteDimensional K' E := Module.Finite.of_surjective (Ideal.Quotient.mkₐ K' (RingHom.ker g)).toLinearMap Ideal.Quotient.mk_surjective
    have : Algebra.IsSeparable K' E := Algebra.IsSeparable.of_algHom K' M e
    have hE := (isTameExtension_iff_forall_wildInertia_le_of_isGalois R' E M).1 (h (RingHom.ker g) hmax) P' inferInstance hP' hw
    have := (mem_fixingSubgroup_iff _).1 hE (σ (algebraMap L M l)) ⟨Ideal.Quotient.mk _ (1 ⊗ₜ l), hg l⟩
    exact this
  -- all the primes are conjugate
  rw [isTameExtension_iff_forall_wildInertia_le_of_isGalois R L M]
  intro P₂ _ _ τ hτ
  have := integralClosure.isGaloisGroup R K M
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (maximalIdeal R) P₂ P Gal(M/K)
  have h₁ := Ideal.conj_mem_wildInertia hτ g
  rw [hg] at h₁
  rw [mem_fixingSubgroup_iff]
  rintro _ ⟨l, rfl⟩
  have h₂ := key _ h₁ g l
  have h₃ : g (τ (algebraMap L M l)) = g (algebraMap L M l) := by
    have h₄ : (g * τ * g⁻¹) (g (algebraMap L M l)) = g (τ (algebraMap L M l)) := by
      change g (τ (g⁻¹ (g (algebraMap L M l)))) = _
      rw [← AlgEquiv.mul_apply g⁻¹ g, inv_mul_cancel]
      rfl
    rw [← h₄, h₂]
  exact g.injective h₃

/-- **XIII 2.0.3**, the last claim: an étale algebra which becomes tamely ramified after a tamely ramified extension is tamely ramified. Here `R'` is a discrete valuation ring of the
tamely ramified extension `K'` which dominates `R`; one such ring is enough. -/
theorem IsTameAlgebra.of_isTameExtension_of_tensorProduct (hK' : IsTameExtension R (K := K) K') {L : Type*} [CommRing L] [Algebra K L] [Algebra.Etale K L] [Algebra R L]
    [IsScalarTower R K L] (h : IsTameAlgebra R' (K := K') (TensorProduct K K' L)) : IsTameAlgebra R (K := K) L := by
  intro m hm
  let := Ideal.Quotient.field m
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  have : Module.Finite K (L ⧸ m) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ K m).toLinearMap Ideal.Quotient.mk_surjective
  have : Algebra.IsSeparable K (L ⧸ m) := (Algebra.FormallyUnramified.iff_isSeparable K (L ⧸ m)).1 inferInstance
  let φ : TensorProduct K K' L →ₐ[K'] TensorProduct K K' (L ⧸ m) := Algebra.TensorProduct.map (AlgHom.id K' K') (Ideal.Quotient.mkₐ K m)
  have hφ : Function.Surjective φ := Algebra.TensorProduct.map_surjective _ _ Function.surjective_id Ideal.Quotient.mk_surjective
  exact IsTameExtension.of_isTameExtension_of_tensorProduct (R' := R') hK' (IsTameAlgebra.of_surjective (R := R') φ hφ h)

end SGA.SGA1.ExposeXIII
