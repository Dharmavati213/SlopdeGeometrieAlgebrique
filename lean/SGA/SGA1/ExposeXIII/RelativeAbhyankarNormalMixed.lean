/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.AbhyankarMixed
import SGA.SGA1.ExposeXIII.RelativeAbhyankarNormalBase
import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE

/-!
# SGA 1, Exposé XIII, 5.5 over a normal base, in every characteristic

`SGA.SGA1.ExposeXIII.RelativeAbhyankarNormalBase` proves XIII.5.5 (existence part) over a
locally noetherian base `S` with normal local rings of equal characteristic: the only use of the
equal characteristic is to see that the exponents `nᵢ` (common multiples of the ramification
indices above the `(fᵢ)`) can be taken prime to the residue characteristic `p` (TAME-8). This
file removes that hypothesis.

Let `A = 𝒪^{sh}_{X,x̄}`, formally étale over `O[tᵢ, u_k]` (`tᵢ ↦ fᵢ`, `O = 𝒪_{S,s}` normal). When
`p ∈ (fᵢ)` the tameness at `(fᵢ)` already gives `nᵢ` prime to `p`. Otherwise, at a prime `P` of
`A` minimal over `(fᵢ, p)`:

* `A_P` is a regular local ring in which `fᵢ` is part of a regular system of parameters, and the
  other `fⱼ` are units (`isRegularLocalRing_localization_of_formallyEtale_aeval`): `O_𝔮 → A_P`
  is flat with regular closed fibre (Stacks 07NQ), of dimension `≥ 1` because `fᵢ` is a
  coordinate, so the dimension formula and `ht P ≤ 2` make `O_𝔮` a discrete valuation ring;
* over the strict henselization `A₁` of `A_P`, XIII.5.3 shows that the ramification indices above
  `(fᵢ)` are prime to the residue characteristic `p` of `A₁`
  (`not_dvd_ramificationIdx_of_isUnit_algebraMap`, the argument of
  `not_dvd_ramificationIdx_of_faithfullyFlat` for a non-local map `A → A₁`).

This gives `exists_ramificationIdx_dvd_notMem_maximalIdeal_of_formallyEtale_aeval`, and the
results of `RelativeAbhyankarNormalLocal` and `RelativeAbhyankarNormalBase` hold without the
equal-characteristic hypothesis:
`exists_etale_kummerAlgebra_of_formallyEtale_aeval_of_isIntegrallyClosed`,
`exists_fEt_kummerAlgebra_of_formallyEtale_aeval_of_isIntegrallyClosed`,
`relativeAbhyankar_of_formallyEtale_aeval_of_isIntegrallyClosed` and
`relativeAbhyankarOver_of_isIntegrallyClosed` (XIII.5.5, existence part, over every locally
noetherian `S` with normal local rings). SGA proves the bound on `nᵢ` by a descent along
`X'₁ → X₁` instead. The uniqueness part of XIII.5.5 is not covered.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing KaehlerDifferential
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section Reduction

set_option synthInstance.maxHeartbeats 100000 in
-- the instance search for the scalar towers over the `A₁_(f₁ₗ)` required by
-- `not_dvd_ramificationIdx_of_isStrictlyHenselian` exceeds the default
set_option maxHeartbeats 400000 in
-- many instance problems over `A`, `A₁`, their localizations and fraction fields
/-- XIII.5.2, the `nᵢ` are prime to `p`, at one prime, along a map to a strictly henselian regular
local ring: let `A` be a noetherian domain, `fᵢ ∈ A` (`i ∈ I`) nonzero generating prime ideals,
`B` a finite étale `A[1/∏ fᵢ]`-algebra tamely ramified along `Σ div fᵢ`, and `A → A₁` an injective
map to a strictly henselian regular local ring such that the images of the `f_{e(k)}` are part of a
regular system of parameters of `A₁`, `(f_{e(k)}) A₁ ∩ A = (f_{e(k)})`, and the other `fⱼ` become
units in `A₁`. Then every prime of the normalization of `A` in `Frac A ⊗_A B` over `(f_{e(k)})`
has ramification index prime to the residue characteristic of `A₁`. This is the argument of
`not_dvd_ramificationIdx_of_faithfullyFlat` (`A → A₁` is not assumed local, `A` not regular). -/
theorem not_dvd_ramificationIdx_of_isUnit_algebraMap {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] (A₁ : Type u) [CommRing A₁] [IsRegularLocalRing A₁]
    [HenselianLocalRing A₁] [IsSepClosed (ResidueField A₁)] [Algebra A A₁] [FaithfulSMul A A₁]
    {I : Type} [Fintype I] (f : I → A) (hne : ∀ j, f j ≠ 0)
    (hfp : ∀ j, (Ideal.span {f j}).IsPrime) {s : ℕ} (e : Fin s → I)
    (he : IsPartOfRegularSystemOfParameters fun k ↦ algebraMap A A₁ (f (e k)))
    (hu : ∀ j, j ∉ Set.range e → IsUnit (algebraMap A A₁ (f j)))
    (hcomap : ∀ k, Ideal.span {f (e k)} =
      (Ideal.span {algebraMap A A₁ (f (e k))}).comap (algebraMap A A₁))
    (Aₕ : Type u) [CommRing Aₕ] [Algebra A Aₕ] [IsLocalization.Away (∏ i, f i) Aₕ]
    (B : Type u) [CommRing B] [Algebra A B] [Algebra Aₕ B] [IsScalarTower A Aₕ B]
    [Module.Finite Aₕ B] [Algebra.Etale Aₕ B] (hB : IsTamelyRamifiedAlong f B) (k : Fin s)
    (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {f (e k)})] :
    ¬ ringChar (ResidueField A₁) ∣ Q.ramificationIdx A := by
  classical
  have hf₁' := he
  obtain ⟨f₁, hf₁e⟩ : ∃ f₁ : Fin s → A₁, (fun k ↦ algebraMap A A₁ (f (e k))) = f₁ := ⟨_, rfl⟩
  rw [hf₁e] at hf₁'
  have hf₁ (l : Fin s) : f₁ l = algebraMap A A₁ (f (e l)) := (congrFun hf₁e l).symm
  have hinj : Function.Injective (algebraMap A A₁) := FaithfulSMul.algebraMap_injective A A₁
  have hprime (l : Fin s) : (Ideal.span {f₁ l}).IsPrime := hf₁'.isPrime_span_singleton l
  have hcomap' (l : Fin s) : Ideal.span {f (e l)} =
      (Ideal.span {f₁ l}).comap (algebraMap A A₁) := by
    rw [hf₁ l]
    exact hcomap l
  -- `E = Frac A ⊗_A B` is finite étale over `K = Frac A`
  have hg0 : ∏ i, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i
  have hπK : IsUnit (algebraMap A (FractionRing A) (∏ i, f i)) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr hg0)
  let : Algebra Aₕ (FractionRing A) := (IsLocalization.Away.lift (∏ i, f i) hπK).toAlgebra
  have : IsScalarTower A Aₕ (FractionRing A) :=
    .of_algebraMap_eq fun a ↦ (IsLocalization.Away.lift_eq _ hπK a).symm
  let eE : FractionRing A ⊗[Aₕ] B ≃ₐ[FractionRing A] FractionRing A ⊗[A] B :=
    AlgEquiv.ofRingEquiv (f := (IsLocalization.algebraTensorEquiv (Submonoid.powers (∏ i, f i))
      Aₕ (FractionRing A) B).toRingEquiv) fun _ ↦ rfl
  have : Algebra.Etale (FractionRing A) (FractionRing A ⊗[A] B) := Algebra.Etale.of_equiv eE
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] B) :=
    Module.Finite.equiv eE.toLinearEquiv
  -- the factor `L = E/M` and the prime `q` of the normalization of `R = A_(fᵢ)` in `L`
  have := hfp (e k)
  have := isDiscreteValuationRing_localization_span_singleton (hne (e k))
  obtain ⟨M, q, _, hq, hqe⟩ :=
    exists_factor_prime_ramificationIdx_eq (Ideal.span {f (e k)}) (FractionRing A ⊗[A] B) Q
  let := Ideal.Quotient.field M.asIdeal
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] B ⧸ M.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (FractionRing A) M.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Algebra.IsSeparable (FractionRing A) (FractionRing A ⊗[A] B ⧸ M.asIdeal) :=
    inferInstance
  -- `R = A_(fᵢ) → R₁ = A₁_(fᵢ)`, a local map of discrete valuation rings with `𝔪_R R₁ = 𝔪_{R₁}`
  have : FaithfulSMul A (FractionRing A₁) := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      rw [IsScalarTower.algebraMap_eq A A₁ (FractionRing A₁)]
      exact (IsFractionRing.injective A₁ _).comp hinj)
  let := FractionRing.liftAlgebra A (FractionRing A₁)
  obtain ⟨_, _⟩ := hf₁'.isDiscreteValuationRing_localization k
  let : Algebra (Localization.AtPrime (Ideal.span {f (e k)}))
      (Localization.AtPrime (Ideal.span {f₁ k})) :=
    (Localization.localRingHom _ _ (algebraMap A A₁) (hcomap' k)).toAlgebra
  have : IsLocalHom (algebraMap (Localization.AtPrime (Ideal.span {f (e k)}))
      (Localization.AtPrime (Ideal.span {f₁ k}))) :=
    Localization.isLocalHom_localRingHom _ _ (algebraMap A A₁) (hcomap' k)
  have : IsFractionRing (Localization.AtPrime (Ideal.span {f (e k)})) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Ideal.span {f (e k)}).primeCompl _ _
  have : IsFractionRing (Localization.AtPrime (Ideal.span {f₁ k})) (FractionRing A₁) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Ideal.span {f₁ k}).primeCompl _ _
  let : Algebra (Localization.AtPrime (Ideal.span {f (e k)})) (FractionRing A₁) :=
    ((algebraMap (FractionRing A) (FractionRing A₁)).comp
      (algebraMap (Localization.AtPrime (Ideal.span {f (e k)})) (FractionRing A))).toAlgebra
  have : IsScalarTower (Localization.AtPrime (Ideal.span {f (e k)})) (FractionRing A)
      (FractionRing A₁) := .of_algebraMap_eq fun _ ↦ rfl
  have hRA : ∀ a : A, algebraMap (Localization.AtPrime (Ideal.span {f₁ k})) (FractionRing A₁)
      (algebraMap (Localization.AtPrime (Ideal.span {f (e k)}))
        (Localization.AtPrime (Ideal.span {f₁ k})) (algebraMap A _ a)) =
      algebraMap (FractionRing A) (FractionRing A₁) (algebraMap A (FractionRing A) a) := by
    intro a
    change algebraMap (Localization.AtPrime (Ideal.span {f₁ k})) (FractionRing A₁)
      (Localization.localRingHom _ _ (algebraMap A A₁) (hcomap' k) (algebraMap A _ a)) = _
    rw [Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing A₁),
      ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower (Localization.AtPrime (Ideal.span {f (e k)}))
      (Localization.AtPrime (Ideal.span {f₁ k})) (FractionRing A₁) := by
    refine .of_algebraMap_eq' (IsLocalization.ringHom_ext (Ideal.span {f (e k)}).primeCompl
      (RingHom.ext fun a ↦ ?_))
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hRA]
    change algebraMap (FractionRing A) (FractionRing A₁) (algebraMap
      (Localization.AtPrime (Ideal.span {f (e k)})) (FractionRing A) (algebraMap A _ a)) = _
    rw [← IsScalarTower.algebraMap_apply A (Localization.AtPrime (Ideal.span {f (e k)}))
      (FractionRing A)]
  have hmi : (maximalIdeal (Localization.AtPrime (Ideal.span {f (e k)}))).map
      (algebraMap (Localization.AtPrime (Ideal.span {f (e k)}))
        (Localization.AtPrime (Ideal.span {f₁ k}))) =
      maximalIdeal (Localization.AtPrime (Ideal.span {f₁ k})) := by
    have hcomp : (algebraMap (Localization.AtPrime (Ideal.span {f (e k)}))
        (Localization.AtPrime (Ideal.span {f₁ k}))).comp (algebraMap A _) =
        (algebraMap A₁ (Localization.AtPrime (Ideal.span {f₁ k}))).comp (algebraMap A A₁) :=
      RingHom.ext fun a ↦ Localization.localRingHom_to_map _ _ (algebraMap A A₁) (hcomap' k) a
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Ideal.span {f (e k)}),
      ← Localization.AtPrime.map_eq_maximalIdeal (I := Ideal.span {f₁ k}), Ideal.map_map, hcomp,
      ← Ideal.map_map, Ideal.map_span, Set.image_singleton, ← hf₁ k]
  -- XIII 2.0.2: `e(q)` divides `e(Q')` for a prime `Q'` over `𝔪_{R₁}` of the normalization of `R₁`
  -- in a factor `F` of `Frac A₁ ⊗_{Frac A} L`
  obtain ⟨m₁, hm₁, Q', _, hQ', hdvd⟩ := exists_ramificationIdx_dvd_tensorProduct
    (R := Localization.AtPrime (Ideal.span {f (e k)}))
    (R' := Localization.AtPrime (Ideal.span {f₁ k}))
    (K := FractionRing A) (K' := FractionRing A₁) hmi q
  let := Ideal.Quotient.field m₁
  have : Algebra.FormallyEtale (FractionRing A) (FractionRing A ⊗[A] B ⧸ M.asIdeal) :=
    .of_isSeparable _ _
  have : Algebra.FinitePresentation (FractionRing A) (FractionRing A ⊗[A] B ⧸ M.asIdeal) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale (FractionRing A) (FractionRing A ⊗[A] B ⧸ M.asIdeal) :=
    ⟨inferInstance, inferInstance⟩
  have : Module.Finite (FractionRing A₁)
      (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (FractionRing A₁) m₁).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Algebra.IsSeparable (FractionRing A₁)
      (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) :=
    inferInstance
  -- tameness of the factor `F` over the `A₁_(f₁ₗ)` (XIII 2.0.2)
  have htame : ∀ l, IsTameAlgebra (Localization.AtPrime (Ideal.span {f₁ l}))
      (K := FractionRing A₁)
      (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) := by
    intro l
    have := hfp (e l)
    have := isDiscreteValuationRing_localization_span_singleton (hne (e l))
    obtain ⟨_, _⟩ := hf₁'.isDiscreteValuationRing_localization l
    have h₀ := isTameAlgebra_of_forall_isTamelyRamifiedAt (Ideal.span {f (e l)})
      (FractionRing A ⊗[A] B) (fun P _ hP ↦ hB (e l) P hP)
    have h₁ := isTameAlgebra_tensorProduct_localization (Ideal.span {f (e l)})
      (Ideal.span {f₁ l}) (hcomap' l) _ h₀
    let φ : FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B) →ₐ[FractionRing A₁]
        (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) :=
      (Ideal.Quotient.mkₐ (FractionRing A₁) m₁).comp (Algebra.TensorProduct.map
        (AlgHom.id (FractionRing A₁) (FractionRing A₁))
        (Ideal.Quotient.mkₐ (FractionRing A) M.asIdeal))
    have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp
      (Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
        Ideal.Quotient.mk_surjective)
    exact IsTameAlgebra.of_surjective φ hφ h₁
  -- `A₁[1/g₁]` and `B' = A₁[1/g₁] ⊗_{A[1/g]} B`: the `fⱼ` are units in `A₁[1/g₁]`
  have hu₁ : IsUnit (((algebraMap A₁ (Localization.Away (∏ l, f₁ l))).comp (algebraMap A A₁))
      (∏ j, f j)) := by
    rw [map_prod]
    refine IsUnit.prod_univ_iff.mpr fun j ↦ ?_
    by_cases hj : j ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hj
      refine isUnit_of_dvd_unit ?_ (IsLocalization.Away.algebraMap_isUnit (∏ l, f₁ l))
      rw [RingHom.comp_apply, ← hf₁ l]
      exact map_dvd (algebraMap A₁ (Localization.Away (∏ l, f₁ l)))
        (Finset.dvd_prod_of_mem f₁ (Finset.mem_univ l))
    · exact (hu j hj).map (algebraMap A₁ (Localization.Away (∏ l, f₁ l)))
  let : Algebra Aₕ (Localization.Away (∏ l, f₁ l)) :=
    (IsLocalization.Away.lift (∏ j, f j) hu₁).toAlgebra
  have : IsScalarTower A Aₕ (Localization.Away (∏ l, f₁ l)) :=
    .of_algebraMap_eq fun a ↦ by
      change _ = IsLocalization.Away.lift _ hu₁ (algebraMap A _ a)
      rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  have hg₁0 : ∏ l, f₁ l ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ hf₁'.ne_zero l
  have hπK₁ : IsUnit (algebraMap A₁ (FractionRing A₁) (∏ l, f₁ l)) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective A₁ _)).mpr hg₁0)
  let : Algebra (Localization.Away (∏ l, f₁ l)) (FractionRing A₁) :=
    (IsLocalization.Away.lift _ hπK₁).toAlgebra
  have : IsScalarTower A₁ (Localization.Away (∏ l, f₁ l)) (FractionRing A₁) :=
    .of_algebraMap_eq fun a ↦ (IsLocalization.Away.lift_eq _ hπK₁ a).symm
  let : Algebra Aₕ (FractionRing A₁) :=
    ((algebraMap (Localization.Away (∏ l, f₁ l)) (FractionRing A₁)).comp
      (algebraMap Aₕ (Localization.Away (∏ l, f₁ l)))).toAlgebra
  have : IsScalarTower Aₕ (Localization.Away (∏ l, f₁ l)) (FractionRing A₁) :=
    .of_algebraMap_eq fun _ ↦ rfl
  -- the map `π : Frac A₁ ⊗_{A₁[1/g₁]} B' → F`
  have : IsScalarTower A Aₕ (FractionRing A₁) :=
    .of_algebraMap_eq fun a ↦ by
      change _ = algebraMap (Localization.Away (∏ l, f₁ l))
        (FractionRing A₁) (algebraMap Aₕ (Localization.Away (∏ l, f₁ l)) (algebraMap A _ a))
      rw [← IsScalarTower.algebraMap_apply A Aₕ (Localization.Away (∏ l, f₁ l)),
        IsScalarTower.algebraMap_apply A A₁ (Localization.Away (∏ l, f₁ l)),
        ← IsScalarTower.algebraMap_apply A₁ (Localization.Away (∏ l, f₁ l)) (FractionRing A₁),
        ← IsScalarTower.algebraMap_apply A A₁ (FractionRing A₁)]
  let β₀ : B →ₐ[A]
      (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) :=
    (((Ideal.Quotient.mkₐ (FractionRing A₁) m₁).restrictScalars A).comp
      ((Algebra.TensorProduct.includeRight (R := FractionRing A) (A := FractionRing A₁)
        (B := FractionRing A ⊗[A] B ⧸ M.asIdeal)).restrictScalars A)).comp
      (((Ideal.Quotient.mkₐ (FractionRing A) M.asIdeal).restrictScalars A).comp
        (Algebra.TensorProduct.includeRight (R := A) (A := FractionRing A) (B := B)))
  let β := algHomOfIsLocalization (S := Aₕ) (Submonoid.powers (∏ j, f j)) β₀
  let ρ : FractionRing A₁ ⊗[Aₕ] B →ₐ[FractionRing A₁]
      (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) β fun _ _ ↦ Commute.all _ _
  let π := ρ.comp (Algebra.TensorProduct.cancelBaseChange Aₕ
    (Localization.Away (∏ l, f₁ l)) (FractionRing A₁) (FractionRing A₁) B).toAlgHom
  have hρ : Function.Surjective ρ :=
    surjective_tensorProductLift_quotient (A := A) M.asIdeal m₁ β fun _ ↦ rfl
  have hπ : Function.Surjective π := hρ.comp (AlgEquiv.surjective _)
  have hcore := not_dvd_ramificationIdx_of_isStrictlyHenselian A₁ f₁ hf₁'
    (Localization.Away (∏ l, f₁ l) ⊗[Aₕ] B)
    (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) π hπ htame k Q'
  intro hp
  rw [← hqe] at hp
  exact hcore (hp.trans hdvd)

end Reduction

section Regular

/-- The Krull dimension of a noetherian local ring is a natural number. -/
lemma exists_natCast_eq_ringKrullDim_of_isLocalRing (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : ∃ n : ℕ, ringKrullDim R = n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Ideal.height_ne_top_of_isPrime (I := maximalIdeal R))
  refine ⟨n, ?_⟩
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hn]
  rfl

/-- A local domain whose maximal ideal is nonzero has dimension `≥ 1`. -/
lemma one_le_ringKrullDim_of_maximalIdeal_ne_bot (R : Type*) [CommRing R] [IsLocalRing R]
    [IsDomain R] (h : maximalIdeal R ≠ ⊥) : 1 ≤ ringKrullDim R := by
  refine Order.one_le_krullDim_iff.mpr ⟨⟨⊥, Ideal.isPrime_bot⟩,
    ⟨maximalIdeal _, (maximalIdeal.isMaximal _).isPrime⟩, ?_⟩
  refine lt_of_le_of_ne bot_le fun h' ↦ h ?_
  exact (congrArg PrimeSpectrum.asIdeal h').symm

variable {O A : Type u} [CommRing O] [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O]
  [CommRing A] [IsNoetherianRing A] [Algebra O A] {I K : Type} (f : I → A) (h : K → A)

/-- XIII.5.5 over a normal base, mixed characteristic: let `A` be formally étale over
`O[tᵢ, u_k]` (`tᵢ ↦ fᵢ`, `O` a noetherian normal domain) and `P` a prime of `A` of height `≤ 2`
containing `fᵢ` and lying over a nonzero prime `𝔮` of `O`. Then `A_P` is a regular local ring
(of dimension `2`) in which `fᵢ` is part of a regular system of parameters, and no other `fⱼ`
lies in `P`. Indeed `O_𝔮 → A_P` is flat with regular closed fibre `F` (Stacks 07NQ), `dim F ≥ 1`
since `fᵢ ∈ P` is a coordinate, so `O_𝔮` is a discrete valuation ring and `F` has dimension `1`
(dimension formula, Stacks 00ON); `A_P` is regular (Stacks 031E), the maximal ideal of `F` is
generated by `fᵢ` since `dfᵢ ≠ 0` at `P`, and `dfⱼ` is not a multiple of `dfᵢ`. -/
theorem isRegularLocalRing_localization_of_formallyEtale_aeval
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallyEtale) (i : I)
    (P : Ideal A) [P.IsPrime] (hiP : f i ∈ P) (hP2 : P.height ≤ 2) (hPO : P.under O ≠ ⊥) :
    IsRegularLocalRing (Localization.AtPrime P) ∧
      IsPartOfRegularSystemOfParameters
        (fun _ : Fin 1 ↦ algebraMap A (Localization.AtPrime P) (f i)) ∧
      ∀ j, j ≠ i → f j ∉ P := by
  classical
  let AP := Localization.AtPrime P
  let Op := Localization.AtPrime (P.under O)
  let _ := Localization.AtPrime.algebraOfLiesOver (P.under O) P
  obtain ⟨hfs, -, -⟩ := linearIndependent_and_span_D_of_formallyEtale_aeval _ hφ
  have : IsLocalHom (algebraMap Op AP) :=
    inferInstanceAs (IsLocalHom (Localization.localRingHom (P.under O) P (algebraMap O A)
      Ideal.LiesOver.over))
  obtain ⟨hflat, hgreg⟩ :=
    Algebra.FormallySmooth.flat_and_isGeometricallyRegular_atPrime (O := O) P
  -- the closed fibre `F = A_P / 𝔪_{O_𝔮} A_P` is a regular local ring
  set J := (maximalIdeal Op).map (algebraMap Op AP) with hJdef
  have : IsRegularRing (_root_.ClosedFibre Op AP) :=
    have := Algebra.IsGeometricallyRegular.isRegularRing (ResidueField Op)
      (ResidueField Op ⊗[Op] AP)
    IsRegularRing.of_ringEquiv (_root_.ClosedFibre.ringEquivTensorProduct Op AP).symm
  have hFreg : IsRegularLocalRing (_root_.ClosedFibre Op AP) :=
    IsRegularLocalRing.of_isRegularRing_of_isLocalRing _
  have : IsDomain (_root_.ClosedFibre Op AP) := IsRegularLocalRing.isDomain _
  have hJ : J = (P.under O).map (algebraMap O AP) := by
    rw [hJdef, ← IsLocalization.AtPrime.map_eq_maximalIdeal (P.under O) Op, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
  have hJm : J ≤ maximalIdeal AP := _root_.ClosedFibre.mapMaximalIdeal_le Op AP
  -- the differentials of the `fⱼ` at the closed point of `A_P`
  have hφP : (MvPolynomial.aeval (R := O) (Sum.elim (fun j ↦ algebraMap A AP (f j))
      (fun k ↦ algebraMap A AP (h k)))).toRingHom.FormallyEtale := by
    have hloc : (algebraMap A AP).FormallyEtale := by
      rw [RingHom.formallyEtale_algebraMap]
      infer_instance
    have heq : (MvPolynomial.aeval (R := O) (Sum.elim (fun j ↦ algebraMap A AP (f j))
        (fun k ↦ algebraMap A AP (h k)))).toRingHom =
        (algebraMap A AP).comp (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun o ↦ ?_) fun v ↦ ?_
      · simp [← IsScalarTower.algebraMap_apply]
      · rcases v with j | k <;> simp
    rw [heq]
    exact hφ.comp hloc
  obtain ⟨-, hli, hsp⟩ := linearIndependent_and_span_D_of_formallyEtale_aeval _ hφP
  let b := (Module.Basis.mk hli hsp.ge).baseChange (ResidueField AP)
  let δ : AP → ResidueField AP ⊗[AP] Ω[AP⁄O] := fun c ↦ (1 : ResidueField AP) ⊗ₜ[AP] D O AP c
  have hδb (j : I) : δ (algebraMap A AP (f j)) = b (Sum.inl j) := by simp [δ, b]
  have hmul (x y : AP) : δ (x * y) =
      algebraMap AP (ResidueField AP) x • δ y + algebraMap AP (ResidueField AP) y • δ x := by
    simp only [δ, Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      algebraMap_smul]
  have hadd (x y : AP) : δ (x + y) = δ x + δ y := by
    simp only [δ, map_add, TensorProduct.tmul_add]
  have hres (x : AP) (hx : x ∈ maximalIdeal AP) : algebraMap AP (ResidueField AP) x = 0 := by
    rw [ResidueField.algebraMap_eq, residue_eq_zero_iff]
    exact hx
  -- `δ` vanishes on `𝔪² + J`
  have hδJ : ∀ x ∈ J, δ x = 0 := by
    intro x hx
    rw [hJ] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨o, -, rfl⟩ := hx
      simp [δ]
    | zero => simp [δ]
    | add x y _ _ hx hy => rw [hadd, hx, hy, add_zero]
    | smul c x hxI hx =>
      rw [smul_eq_mul, hmul, hx, hres x (hJm (hJ ▸ hxI)), smul_zero, zero_smul, add_zero]
  have hδm2 : ∀ x ∈ maximalIdeal AP ^ 2, δ x = 0 := by
    intro x hx
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx (fun a ha c hc ↦ ?_) fun x y hx hy ↦ ?_
    · rw [hmul, hres a ha, hres c hc, zero_smul, zero_smul, add_zero]
    · rw [hadd, hx, hy, add_zero]
  have hδ : ∀ x ∈ maximalIdeal AP ^ 2 ⊔ J, δ x = 0 := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [hadd, hδm2 y hy, hδJ z hz, add_zero]
  -- `fᵢ` is not in `𝔪_F²`
  have hmF : maximalIdeal (_root_.ClosedFibre Op AP) =
      (maximalIdeal AP).map (Ideal.Quotient.mk J) :=
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have hfi : algebraMap A AP (f i) ∈ maximalIdeal AP :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff AP P _).mpr hiP
  have hfiF : Ideal.Quotient.mk J (algebraMap A AP (f i)) ∈
      maximalIdeal (_root_.ClosedFibre Op AP) := by
    rw [hmF]
    exact Ideal.mem_map_of_mem _ hfi
  have hfi2 : Ideal.Quotient.mk J (algebraMap A AP (f i)) ∉
      maximalIdeal (_root_.ClosedFibre Op AP) ^ 2 := by
    intro hm
    rw [hmF, ← Ideal.map_pow, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at hm
    have := hδ _ hm
    rw [hδb] at this
    exact b.ne_zero _ this
  -- dimensions: `dim A_P = dim O_𝔮 + dim F`, `dim A_P ≤ 2`, `dim O_𝔮 ≥ 1`, `dim F ≥ 1`
  have hFne : maximalIdeal (_root_.ClosedFibre Op AP) ≠ ⊥ := fun h0 ↦ hfi2 (by
    have := hfiF
    rw [h0, Ideal.mem_bot] at this
    rw [this]
    exact zero_mem _)
  have : IsDomain Op := IsLocalization.isDomain_localization
    (P.under O).primeCompl_le_nonZeroDivisors
  have hOne : maximalIdeal Op ≠ ⊥ := by
    intro h0
    refine hPO (eq_bot_iff.mpr fun o ho ↦ ?_)
    have ho' : algebraMap O Op o ∈ maximalIdeal Op :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff Op (P.under O) o).mpr ho
    rw [h0, Ideal.mem_bot, map_eq_zero_iff _ (IsLocalization.injective Op
      (P.under O).primeCompl_le_nonZeroDivisors)] at ho'
    rw [ho']
    exact zero_mem _
  have hdim := ringKrullDim_eq_add_ringKrullDim_closedFibre Op AP hflat
  have h1 := one_le_ringKrullDim_of_maximalIdeal_ne_bot Op hOne
  have h2 := one_le_ringKrullDim_of_maximalIdeal_ne_bot (_root_.ClosedFibre Op AP) hFne
  obtain ⟨a, ha⟩ := exists_natCast_eq_ringKrullDim_of_isLocalRing AP
  obtain ⟨c, hc⟩ := exists_natCast_eq_ringKrullDim_of_isLocalRing Op
  obtain ⟨d, hd⟩ := exists_natCast_eq_ringKrullDim_of_isLocalRing (_root_.ClosedFibre Op AP)
  rw [ha, hc, hd] at hdim
  rw [hc] at h1
  rw [hd] at h2
  have e1 : a = c + d := by exact_mod_cast hdim
  have e2 : 1 ≤ c := by exact_mod_cast h1
  have e3 : 1 ≤ d := by exact_mod_cast h2
  have e4 : a ≤ 2 := by
    have h := IsLocalization.AtPrime.ringKrullDim_eq_height P AP
    rw [ha] at h
    have h' : (a : ℕ∞) = P.height := by exact_mod_cast h
    have : (a : ℕ∞) ≤ 2 := h' ▸ hP2
    exact_mod_cast this
  have hOdim : ringKrullDim Op = 1 := by rw [hc]; norm_cast; omega
  have hFdim : ringKrullDim (_root_.ClosedFibre Op AP) = 1 := by rw [hd]; norm_cast; omega
  -- `O_𝔮` is a discrete valuation ring, `A_P` is regular
  have : IsIntegrallyClosed Op := isIntegrallyClosed_of_isLocalization Op (P.under O).primeCompl
    (P.under O).primeCompl_le_nonZeroDivisors
  have hO5 : IsNoetherianRing Op ∧ IsLocalRing Op ∧ IsDomain Op ∧ IsIntegrallyClosed Op ∧
      ringKrullDim Op = 1 := ⟨inferInstance, inferInstance, inferInstance, inferInstance, hOdim⟩
  have hO3 : IsRegularLocalRing Op ∧ ringKrullDim Op = 1 :=
    ((isDiscreteValuationRing_tfae Op).out 5 3).mp hO5
  have hOreg := hO3.1
  have hAPreg : IsRegularLocalRing AP := isRegularLocalRing_of_flat_of_closedFibre Op AP hOreg
    hFreg hflat
  -- `𝔪_F = (fᵢ)`
  have hF3 : IsRegularLocalRing (_root_.ClosedFibre Op AP) ∧
      ringKrullDim (_root_.ClosedFibre Op AP) = 1 := ⟨hFreg, hFdim⟩
  have hF4 : ∃ _ : IsLocalRing (_root_.ClosedFibre Op AP),
      IsNoetherianRing (_root_.ClosedFibre Op AP) ∧ IsDomain (_root_.ClosedFibre Op AP) ∧
        (maximalIdeal (_root_.ClosedFibre Op AP)).IsPrincipal ∧
        maximalIdeal (_root_.ClosedFibre Op AP) ≠ ⊥ :=
    ((isDiscreteValuationRing_tfae (_root_.ClosedFibre Op AP)).out 3 4).mp hF3
  obtain ⟨_, -, -, hFp, -⟩ := hF4
  have hmF1 : maximalIdeal (_root_.ClosedFibre Op AP) =
      Ideal.span {Ideal.Quotient.mk J (algebraMap A AP (f i))} := by
    set t := Submodule.IsPrincipal.generator (maximalIdeal (_root_.ClosedFibre Op AP))
    have ht : Ideal.span {t} = maximalIdeal (_root_.ClosedFibre Op AP) :=
      Submodule.IsPrincipal.span_singleton_generator _
    have htm : t ∈ maximalIdeal (_root_.ClosedFibre Op AP) := by
      rw [← ht]
      exact Ideal.mem_span_singleton_self t
    have hfi' := hfiF
    rw [← ht, Ideal.mem_span_singleton'] at hfi'
    obtain ⟨c, hc⟩ := hfi'
    have hcu : IsUnit c := by
      by_contra hcn
      refine hfi2 ?_
      rw [← hc, pow_two]
      exact Ideal.mul_mem_mul ((mem_maximalIdeal c).mpr hcn) htm
    rw [← hc, Ideal.span_singleton_mul_left_unit hcu, ht]
  -- the other `fⱼ` are not in `P`
  have hfj : ∀ j, j ≠ i → f j ∉ P := by
    intro j hji hjP
    have hjm : algebraMap A AP (f j) ∈ maximalIdeal AP :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff AP P _).mpr hjP
    have hjF : Ideal.Quotient.mk J (algebraMap A AP (f j)) ∈
        maximalIdeal (_root_.ClosedFibre Op AP) := by
      rw [hmF]
      exact Ideal.mem_map_of_mem _ hjm
    rw [hmF1, Ideal.mem_span_singleton'] at hjF
    obtain ⟨c', hc'⟩ := hjF
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
    rw [← map_mul, Ideal.Quotient.eq] at hc'
    have h0 := hδJ _ hc'
    have hsub : δ (c * algebraMap A AP (f i) - algebraMap A AP (f j)) =
        δ (c * algebraMap A AP (f i)) - δ (algebraMap A AP (f j)) := by
      simp only [δ, map_sub, TensorProduct.tmul_sub]
    rw [hsub, sub_eq_zero, hmul, hres _ hfi, zero_smul, add_zero, hδb, hδb] at h0
    have hdep : b (Sum.inl j) ∈ Submodule.span (ResidueField AP) (b '' {Sum.inl i}) := by
      rw [Set.image_singleton, ← h0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact b.linearIndependent.notMem_span_image (s := {Sum.inl i}) (by simpa using hji) hdep
  -- `𝔪_{A_P} = (fᵢ, π)` for a uniformizer `π` of `O_𝔮`
  have hO4 : ∃ _ : IsLocalRing Op, IsNoetherianRing Op ∧ IsDomain Op ∧
      (maximalIdeal Op).IsPrincipal ∧ maximalIdeal Op ≠ ⊥ :=
    ((isDiscreteValuationRing_tfae Op).out 3 4).mp hO3
  obtain ⟨_, -, -, hOp, -⟩ := hO4
  set π := Submodule.IsPrincipal.generator (maximalIdeal Op)
  have hπ : Ideal.span {π} = maximalIdeal Op := Submodule.IsPrincipal.span_singleton_generator _
  have hJπ : J = Ideal.span {algebraMap Op AP π} := by
    rw [hJdef, ← hπ, Ideal.map_span, Set.image_singleton]
  refine ⟨hAPreg, ⟨1, fun _ ↦ algebraMap Op AP π, le_antisymm (fun x hx ↦ ?_) ?_, ?_⟩, hfj⟩
  · have hxF : Ideal.Quotient.mk J x ∈ maximalIdeal (_root_.ClosedFibre Op AP) := by
      rw [hmF]
      exact Ideal.mem_map_of_mem _ hx
    rw [hmF1, Ideal.mem_span_singleton'] at hxF
    obtain ⟨c', hc'⟩ := hxF
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
    rw [← map_mul, Ideal.Quotient.eq, hJπ] at hc'
    have hx' : x = c * algebraMap A AP (f i) - (c * algebraMap A AP (f i) - x) := by ring
    rw [hx']
    have hle : Ideal.span {algebraMap Op AP π} ≤
        Ideal.span (Set.range (fun _ : Fin 1 ↦ algebraMap A AP (f i)) ∪
          Set.range (fun _ : Fin 1 ↦ algebraMap Op AP π)) :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr (Or.inr ⟨0, rfl⟩))
    have hfi' : algebraMap A AP (f i) ∈
        Ideal.span (Set.range (fun _ : Fin 1 ↦ algebraMap A AP (f i)) ∪
          Set.range (fun _ : Fin 1 ↦ algebraMap Op AP π)) :=
      Ideal.subset_span (Or.inl ⟨0, rfl⟩)
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hfi') (hle hc')
  · rw [Ideal.span_le]
    rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact hfi
    · refine hJm ?_
      rw [hJπ]
      exact Ideal.mem_span_singleton_self _
  · rw [ha, Nat.card_unique]
    norm_cast
    omega

end Regular

section Strict

variable {O A : Type u} [CommRing O] [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra O A] {I K : Type}
  (f : I → A) (h : K → A)

/-- XIII.5.5 over a normal base, the `nᵢ` are prime to `p` (TAME-8): let `A` be a noetherian
local ring, formally étale over `O[tᵢ, u_k]` (`tᵢ ↦ fᵢ ∈ 𝔪_A`, `O` a noetherian normal domain),
`B` a finite étale `A[1/∏ fᵢ]`-algebra tamely ramified along `Σ div fᵢ`, and `p` the residue
characteristic of `A`, with `p ∉ (fᵢ)` (otherwise the tameness at `(fᵢ)` already gives the
result). Then every prime of the normalization of `A` in `Frac A ⊗_A B` over `(fᵢ)` has
ramification index prime to `p`. At a prime `P` minimal over `(fᵢ, p)`, `A_P` is regular with
`fᵢ` part of a regular system of parameters and the other `fⱼ` units
(`isRegularLocalRing_localization_of_formallyEtale_aeval`); XIII.5.3 over the strict
henselization of `A_P` (`not_dvd_ramificationIdx_of_isUnit_algebraMap`) bounds the ramification
indices by integers prime to the characteristic `p` of `κ(P)`. -/
theorem not_dvd_ramificationIdx_of_formallyEtale_aeval [Fintype I]
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallyEtale)
    (hf : ∀ i, f i ∈ maximalIdeal A) (Aₕ : Type u) [CommRing Aₕ] [Algebra A Aₕ]
    [IsLocalization.Away (∏ i, f i) Aₕ] (B : Type u) [CommRing B] [Algebra A B] [Algebra Aₕ B]
    [IsScalarTower A Aₕ B] [Module.Finite Aₕ B] [Algebra.Etale Aₕ B]
    (hB : IsTamelyRamifiedAlong f B) (i : I)
    (hp : (ringChar (ResidueField A) : A) ∉ Ideal.span {f i})
    (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {f i})] :
    ¬ ringChar (ResidueField A) ∣ Q.ramificationIdx A := by
  classical
  obtain ⟨⟨hdomA, hicA⟩, hne, hfp, -⟩ := isDomain_and_isPrime_of_formallyEtale_aeval f h hφ hf
  set p := ringChar (ResidueField A) with hpdef
  have hp0 : p ≠ 0 := fun h0 ↦ hp (by rw [h0, Nat.cast_zero]; exact zero_mem _)
  have hpp : p.Prime := (CharP.char_is_prime_or_zero (ResidueField A) p).resolve_right hp0
  have hpm : (p : A) ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_natCast]
    exact ringChar.Nat.cast_ringChar
  -- a prime `P` minimal over `(fᵢ, p)`
  have hle : Ideal.span ({f i, (p : A)} : Set A) ≤ maximalIdeal A := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hf i, hpm⟩
  obtain ⟨P, hPmin, -⟩ := Ideal.exists_minimalPrimes_le hle
  have : P.IsPrime := hPmin.1.1
  have hP2 : P.height ≤ 2 := by
    have hPmin' : P ∈ (Ideal.span ((({f i, (p : A)} : Finset A) : Set A))).minimalPrimes := by
      simpa using hPmin
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hPmin').trans
      (by exact_mod_cast Finset.card_le_two)
  have hiP : f i ∈ P := hPmin.1.2 (Ideal.subset_span (Set.mem_insert _ _))
  have hpP : (p : A) ∈ P := hPmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hPO : P.under O ≠ ⊥ := by
    intro hbot
    have hpO : (p : O) ∈ P.under O := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact hpP
    rw [hbot, Ideal.mem_bot] at hpO
    apply hp
    rw [← map_natCast (algebraMap O A), hpO, map_zero]
    exact zero_mem _
  obtain ⟨hreg, hrsp, hfj⟩ :=
    isRegularLocalRing_localization_of_formallyEtale_aeval f h hφ i P hiP hP2 hPO
  -- the strict henselization `A₁` of `A_P`
  let AP := Localization.AtPrime P
  let A₁ := StrictHenselization AP (AlgebraicClosure (ResidueField AP))
  let _ : Algebra A A₁ := ((algebraMap AP A₁).comp (algebraMap A AP)).toAlgebra
  have : IsScalarTower A AP A₁ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalHom (algebraMap AP (AlgebraicClosure (ResidueField AP))) :=
    IsLocalRing.isLocalHom_algebraMap_of_isScalarTower
  obtain ⟨hreg₁, hrsp₁⟩ := hrsp.map_of_flat (B := A₁) StrictHenselization.map_maximalIdeal
  have hinjP : Function.Injective (algebraMap A AP) :=
    IsLocalization.injective AP P.primeCompl_le_nonZeroDivisors
  have : FaithfulSMul A A₁ := (faithfulSMul_iff_algebraMap_injective A A₁).mpr
    ((FaithfulSMul.algebraMap_injective AP A₁).comp hinjP)
  have hdisj : Disjoint (P.primeCompl : Set A) (Ideal.span {f i} : Set A) := by
    rw [Set.disjoint_left]
    intro x hx hxi
    exact hx ((Ideal.span_singleton_le_iff_mem P).mpr hiP hxi)
  have hcomap : Ideal.span {f i} =
      (Ideal.span {algebraMap A A₁ (f i)}).comap (algebraMap A A₁) := by
    have hmap1 : Ideal.span {algebraMap A AP (f i)} = (Ideal.span {f i}).map (algebraMap A AP) := by
      rw [Ideal.map_span, Set.image_singleton]
    have hmap2 : Ideal.span {algebraMap A A₁ (f i)} =
        (Ideal.span {algebraMap A AP (f i)}).map (algebraMap AP A₁) := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [hmap2, hmap1, IsScalarTower.algebraMap_eq A AP A₁, ← Ideal.comap_comap,
      Ideal.comap_map_eq_self_of_faithfullyFlat]
    exact (IsLocalization.under_map_of_isPrime_disjoint P.primeCompl AP (hfp i) hdisj).symm
  have hu : ∀ j, j ∉ Set.range (fun _ : Fin 1 ↦ i) → IsUnit (algebraMap A A₁ (f j)) := by
    intro j hj
    have hji : j ≠ i := fun e ↦ hj ⟨0, e.symm⟩
    have : IsUnit (algebraMap A AP (f j)) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff AP P (f j)).mpr (hfj j hji)
    exact this.map (algebraMap AP A₁)
  have hcore := not_dvd_ramificationIdx_of_isUnit_algebraMap A₁ f hne hfp (fun _ : Fin 1 ↦ i)
    hrsp₁ hu (fun _ ↦ hcomap) Aₕ B hB 0 Q
  -- the residue characteristic of `A₁` is `p`
  have hchar : ringChar (ResidueField A₁) = p := by
    rw [ringChar_eq_of_ringHom (ResidueField.map (algebraMap AP A₁))]
    refine CharP.ringChar_of_prime_eq_zero hpp ?_
    rw [← map_natCast (residue AP), residue_eq_zero_iff, ← map_natCast (algebraMap A AP)]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff AP P _).mpr hpP
  rwa [hchar] at hcore

/-- XIII.5.5 over a normal base, in every characteristic: with `A`, `B` as in
`not_dvd_ramificationIdx_of_formallyEtale_aeval`, the ramification indices above `(fᵢ)` have a
common multiple prime to the residue characteristic of `A`. -/
theorem exists_ramificationIdx_dvd_notMem_maximalIdeal_of_formallyEtale_aeval [Fintype I]
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallyEtale)
    (hf : ∀ i, f i ∈ maximalIdeal A) (Aₕ : Type u) [CommRing Aₕ] [Algebra A Aₕ]
    [IsLocalization.Away (∏ i, f i) Aₕ] (B : Type u) [CommRing B] [Algebra A B] [Algebra Aₕ B]
    [IsScalarTower A Aₕ B] [Module.Finite Aₕ B] [Algebra.Etale Aₕ B]
    (hB : IsTamelyRamifiedAlong f B) (i : I) :
    ∃ n : ℕ, 0 < n ∧ (n : A) ∉ maximalIdeal A ∧
      ∀ (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime],
        Q.LiesOver (Ideal.span {f i}) → Q.ramificationIdx A ∣ n := by
  classical
  obtain ⟨⟨hdomA, hicA⟩, hne, hfp, -⟩ := isDomain_and_isPrime_of_formallyEtale_aeval f h hφ hf
  -- a common multiple `N` of the ramification indices, nonzero in `κ((fᵢ))`
  obtain ⟨N, hNf, hNdvd⟩ : ∃ N : ℕ, (N : A) ∉ Ideal.span {f i} ∧
      ∀ (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime],
        Q.LiesOver (Ideal.span {f i}) → Q.ramificationIdx A ∣ N := by
    let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    let g : Fin (Fintype.card I) → A := f ∘ e
    have hπ : ∏ i, g i = ∏ i, f i := Equiv.prod_comp e f
    have : IsLocalization.Away (∏ i, g i) Aₕ := hπ ▸ inferInstance
    let ε : Localization.Away (∏ i, g i) ≃ₐ[A] Aₕ :=
      IsLocalization.algEquiv (Submonoid.powers (∏ i, g i)) _ _
    let : Algebra (Localization.Away (∏ i, g i)) Aₕ := ε.toRingEquiv.toRingHom.toAlgebra
    let : Algebra (Localization.Away (∏ i, g i)) B :=
      ((algebraMap Aₕ B).comp (algebraMap (Localization.Away (∏ i, g i)) Aₕ)).toAlgebra
    have : IsScalarTower (Localization.Away (∏ i, g i)) Aₕ B := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower A (Localization.Away (∏ i, g i)) B := .of_algebraMap_eq fun x ↦ by
      change _ = algebraMap Aₕ B (ε (algebraMap A _ x))
      rw [ε.commutes, ← IsScalarTower.algebraMap_apply]
    let ε' : Localization.Away (∏ i, g i) ≃ₐ[Localization.Away (∏ i, g i)] Aₕ :=
      { ε.toRingEquiv with commutes' := fun _ ↦ rfl }
    have : Module.Finite (Localization.Away (∏ i, g i)) Aₕ :=
      Module.Finite.equiv ε'.toLinearEquiv
    have : Algebra.Etale (Localization.Away (∏ i, g i)) Aₕ := Algebra.Etale.of_equiv ε'
    have : Module.Finite (Localization.Away (∏ i, g i)) B := Module.Finite.trans Aₕ B
    have : Algebra.Etale (Localization.Away (∏ i, g i)) B :=
      Algebra.Etale.comp (Localization.Away (∏ i, g i)) Aₕ B
    have hgB : IsTamelyRamifiedAlong g B := fun i Q _ hQ ↦ hB (e i) Q hQ
    have hgne (i : Fin (Fintype.card I)) : g i ≠ 0 := hne (e i)
    have hgp (j : Fin (Fintype.card I)) : (Ideal.span {g j}).IsPrime := hfp (e j)
    have := hgp (e.symm i)
    have := isDiscreteValuationRing_localization_span_singleton (hgne (e.symm i))
    have := exists_ramificationIdx_dvd_of_isTamelyRamifiedAlong g hgne B hgB (e.symm i)
    simpa only [g, Function.comp_apply, Equiv.apply_symm_apply] using this
  have hN0 : N ≠ 0 := fun h0 ↦ hNf (by rw [h0, Nat.cast_zero]; exact zero_mem _)
  have hmem (m : ℕ) : (m : A) ∈ maximalIdeal A ↔ ringChar (ResidueField A) ∣ m := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, ringChar.spec]
  set p := ringChar (ResidueField A) with hpdef
  by_cases hpi : (p : A) ∈ Ideal.span {f i}
  · -- `κ((fᵢ))` has characteristic `p`, so `N` is prime to `p`
    refine ⟨N, Nat.pos_of_ne_zero hN0, fun hNm ↦ hNf ?_, hNdvd⟩
    obtain ⟨k, hk⟩ := (hmem N).mp hNm
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hpi
  · -- the ramification indices are prime to `p`: take the prime-to-`p` part of `N`
    have hp0 : p ≠ 0 := fun h0 ↦ hpi (by rw [h0, Nat.cast_zero]; exact zero_mem _)
    have hpr : p.Prime := (CharP.char_is_prime_or_zero (ResidueField A) p).resolve_right hp0
    refine ⟨N / p ^ N.factorization p, Nat.ordCompl_pos p hN0, ?_, fun Q _ hQ ↦ ?_⟩
    · rw [hmem]
      exact Nat.not_dvd_ordCompl hpr hN0
    · have hcop : Nat.Coprime (Q.ramificationIdx A) (p ^ N.factorization p) :=
        Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hpr).mpr
          (not_dvd_ramificationIdx_of_formallyEtale_aeval f h hφ hf Aₕ B hB i hpi Q))))
      refine hcop.dvd_of_dvd_mul_left ?_
      rw [Nat.ordProj_mul_ordCompl_eq_self]
      exact hNdvd Q hQ

end Strict

section Ring

variable {O A : Type u} [CommRing O] [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra O A] {I K : Type}
  (f : I → A) (h : K → A)

/-- XIII.5.5, ring form, at a strict localization over a normal base, in every characteristic:
let `O` be a noetherian normal domain and `A` a noetherian local `O`-algebra which is formally
étale over `O[tᵢ, u_k]`, `tᵢ ↦ fᵢ ∈ 𝔪_A` (XIII.5.4 for `A = 𝒪^{sh}_{X,x̄}` and `O = 𝒪_{S,s}`). Let
`B` be a finite étale `A[1/∏ fᵢ]`-algebra (any model `Aₕ` of the localization) tamely ramified
along `Σ div fᵢ` (XIII.2.3 c)). Then there are `nᵢ` prime to the residue characteristic and a
finite étale `A' = A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`-algebra `W` which restricts to `A' ⊗_A B` over
`A'[1/∏ fᵢ]`. Same as `exists_etale_kummerAlgebra_of_formallyEtale_aeval` without the
equal-characteristic hypothesis: the `nᵢ` come from
`exists_ramificationIdx_dvd_notMem_maximalIdeal_of_formallyEtale_aeval`. Compared with XIII.5.5,
the tameness is assumed on the discrete valuation rings `A_(fᵢ)`. -/
theorem exists_etale_kummerAlgebra_of_formallyEtale_aeval_of_isIntegrallyClosed [Fintype I]
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallyEtale)
    (hf : ∀ i, f i ∈ maximalIdeal A) (Aₕ : Type u) [CommRing Aₕ] [Algebra A Aₕ]
    [IsLocalization.Away (∏ i, f i) Aₕ] (B : Type u) [CommRing B] [Algebra A B] [Algebra Aₕ B]
    [IsScalarTower A Aₕ B] [Module.Finite Aₕ B] [Algebra.Etale Aₕ B]
    (hB : IsTamelyRamifiedAlong f B) :
    ∃ n : I → ℕ, (∀ i, (n i : A) ∉ maximalIdeal A) ∧
      ∃ (W : Type u) (_ : CommRing W) (_ : Algebra (KummerAlgebra n f) W),
        Module.Finite (KummerAlgebra n f) W ∧ Algebra.Etale (KummerAlgebra n f) W ∧
        ∀ (L : Type u) [CommRing L] [Algebra (KummerAlgebra n f) L]
          [IsLocalization.Away (algebraMap A (KummerAlgebra n f) (∏ i, f i)) L],
          Nonempty (KummerAlgebra n f ⊗[A] B ≃ₐ[KummerAlgebra n f]
            L ⊗[KummerAlgebra n f] W) := by
  classical
  obtain ⟨⟨hdomA, hicA⟩, hne, hfp, hff⟩ := isDomain_and_isPrime_of_formallyEtale_aeval f h hφ hf
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let g : Fin (Fintype.card I) → A := f ∘ e
  have hπ : ∏ i, g i = ∏ i, f i := Equiv.prod_comp e f
  -- `B` as an algebra over `Localization.Away (∏ g)`
  have : IsLocalization.Away (∏ i, g i) Aₕ := hπ ▸ inferInstance
  let ε : Localization.Away (∏ i, g i) ≃ₐ[A] Aₕ :=
    IsLocalization.algEquiv (Submonoid.powers (∏ i, g i)) _ _
  let : Algebra (Localization.Away (∏ i, g i)) Aₕ := ε.toRingEquiv.toRingHom.toAlgebra
  let : Algebra (Localization.Away (∏ i, g i)) B :=
    ((algebraMap Aₕ B).comp (algebraMap (Localization.Away (∏ i, g i)) Aₕ)).toAlgebra
  have : IsScalarTower (Localization.Away (∏ i, g i)) Aₕ B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (Localization.Away (∏ i, g i)) B := .of_algebraMap_eq fun x ↦ by
    change _ = algebraMap Aₕ B (ε (algebraMap A _ x))
    rw [ε.commutes, ← IsScalarTower.algebraMap_apply]
  let ε' : Localization.Away (∏ i, g i) ≃ₐ[Localization.Away (∏ i, g i)] Aₕ :=
    { ε.toRingEquiv with commutes' := fun _ ↦ rfl }
  have : Module.Finite (Localization.Away (∏ i, g i)) Aₕ := Module.Finite.equiv ε'.toLinearEquiv
  have : Algebra.Etale (Localization.Away (∏ i, g i)) Aₕ := Algebra.Etale.of_equiv ε'
  have : Module.Finite (Localization.Away (∏ i, g i)) B := Module.Finite.trans Aₕ B
  have : Algebra.Etale (Localization.Away (∏ i, g i)) B :=
    Algebra.Etale.comp (Localization.Away (∏ i, g i)) Aₕ B
  have hgB : IsTamelyRamifiedAlong g B := fun i Q _ hQ ↦ hB (e i) Q hQ
  have hgne (i : Fin (Fintype.card I)) : g i ≠ 0 := hne (e i)
  have hgp (i : Fin (Fintype.card I)) : (Ideal.span {g i}).IsPrime := hfp (e i)
  have hgf (i j : Fin (Fintype.card I)) (hij : i ≠ j) : g i ∉ Ideal.span {g j} :=
    hff (e i) (e j) (e.injective.ne hij)
  -- common multiples of the ramification indices, prime to the residue characteristic
  have hN :=
    exists_ramificationIdx_dvd_notMem_maximalIdeal_of_formallyEtale_aeval f h hφ hf Aₕ B hB
  choose n hnpos hnm hndvd using hN
  have hle (i : I) : Ideal.span {f i} ≤ maximalIdeal A :=
    (Ideal.span_singleton_le_iff_mem _).mpr (hf i)
  obtain ⟨⟨hdom, hic⟩, hpur⟩ :=
    kummerAlgebra_isDomain_and_hasPurity_of_formallyEtale_aeval f h hφ hf n hnpos
  have hdom' : IsDomain (KummerAlgebra (n ∘ e) g) :=
    MulEquiv.isDomain _ (KummerAlgebra.reindexEquiv e n f).symm.toRingEquiv.toMulEquiv
  have hπ0 : algebraMap A (KummerAlgebra n f) (∏ i, g i) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (KummerAlgebra.injective_algebraMap f hnpos)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hgne i
  obtain ⟨W, _, _, hfin, het, ⟨Φ⟩⟩ := exists_etale_of_forall_isEtaleAt_of_hasPurity (∏ i, g i) B
    (KummerAlgebra n f) hπ0 (fun P _ hP hP2 ↦ hpur P (hπ ▸ hP) hP2) fun q _ hqt hqh ↦
      isEtaleAt_integralClosure_of_isTamelyRamifiedAlong_of_isPrime A g hgne hgp hgf B hgB
        (n ∘ e) (fun i Q _ hQ ↦ hndvd (e i) Q hQ)
        (fun i j h ↦ hnm (e i) (hle (e j) h)) hdom' (KummerAlgebra n f)
        (KummerAlgebra.reindexEquiv e n f) q hqt hqh
  refine ⟨n, hnm, W, _, _, hfin, het, fun L _ _ _ ↦ ?_⟩
  have : IsLocalization.Away (algebraMap A (KummerAlgebra n f) (∏ i, g i)) L :=
    hπ.symm ▸ inferInstance
  let θ : Localization.Away (algebraMap A (KummerAlgebra n f) (∏ i, g i))
      ≃ₐ[KummerAlgebra n f] L :=
    IsLocalization.algEquiv (Submonoid.powers (algebraMap A (KummerAlgebra n f) (∏ i, g i))) _ _
  exact ⟨Φ.trans (Algebra.TensorProduct.congr θ AlgEquiv.refl)⟩

end Ring

section Scheme

open ExposeV

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω]

/-- XIII.5.5 in terms of étale coverings, at a strict localization with étale coordinates, in
every characteristic: let `A` be a noetherian local ring, formally étale over `O[tᵢ, u_k]`
(`tᵢ ↦ aᵢ ∈ 𝔪_A`, `O` a noetherian normal domain), `U₁ = D(∏ aᵢ) ⊆ Spec A` and `V₁` an étale
covering of `U₁` whose ring is tamely ramified along `Σ div aᵢ` (XIII.2.3 c)). Then there are
`nᵢ` prime to the residue characteristic and an étale covering of
`X' = Spec A[Tᵢ]/(Tᵢ^{nᵢ} - aᵢ)` restricting to the inverse image of `V₁` over `U₁`. Same as
`exists_fEt_kummerAlgebra_of_formallyEtale_aeval` without the equal-characteristic
hypothesis. -/
theorem exists_fEt_kummerAlgebra_of_formallyEtale_aeval_of_isIntegrallyClosed {O : Type u}
    [CommRing O] [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O] (A : Type u)
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra O A] {I K : Type} [Fintype I]
    (a : I → A) (h : K → A)
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim a h)).toRingHom.FormallyEtale)
    (ha : ∀ i, a i ∈ maximalIdeal A) (U₁ : (Spec (.of A)).Opens)
    (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i)) (V₁ : FEt (U₁ : Scheme.{u}))
    (hV : letI : Algebra A Γ(V₁.left, ⊤) :=
        ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
      IsTamelyRamifiedAlong a Γ(V₁.left, ⊤)) :
    ∃ n : I → ℕ, (∀ i, (n i : A) ∉ maximalIdeal A) ∧
      ∃ E : FEt (Spec (.of (KummerAlgebra n a))),
        Nonempty ((FEt.pullback ((Spec.map (CommRingCat.ofHom (algebraMap A
            (KummerAlgebra n a)))) ⁻¹ᵁ U₁).ι).obj E ≅
          (FEt.pullback (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ∣_
            U₁)).obj V₁) := by
  classical
  have : IsFinite V₁.hom := V₁.prop.1
  have : Etale V₁.hom := V₁.prop.2
  obtain ⟨e₁, he₁⟩ := exists_iso_spec_away_of_eq_basicOpen (R := .of A) (∏ i, a i) U₁ hU
  have : IsAffine (U₁ : Scheme.{u}) := .of_isIso e₁.hom
  let v : V₁.left ⟶ (U₁ : Scheme.{u}) := V₁.hom
  have : IsAffine V₁.left := isAffine_of_isAffineHom v
  have : IsAffine ((𝟭 Scheme.{u}).obj V₁.left) := this
  let ψ : CommRingCat.of A ⟶ Γ(V₁.left, ⊤) :=
    (Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop
  let ψ₀ : CommRingCat.of (Localization.Away (∏ i, a i)) ⟶ Γ(V₁.left, ⊤) :=
    (Scheme.ΓSpecIso (.of (Localization.Away (∏ i, a i)))).inv ≫ (V₁.hom ≫ e₁.hom).appTop
  let _ : Algebra A Γ(V₁.left, ⊤) := ψ.hom.toAlgebra
  let _ : Algebra (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) := ψ₀.hom.toAlgebra
  have hψ : CommRingCat.ofHom (algebraMap A (Localization.Away (∏ i, a i))) ≫ ψ₀ = ψ := by
    simp only [ψ, ψ₀]
    rw [← he₁, Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, Category.assoc]
  have : IsScalarTower A (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) :=
    .of_algebraMap_eq fun x ↦ congr($(hψ.symm).hom x)
  obtain ⟨h₁, h₂⟩ := finite_and_etale_ΓSpecIso_inv_comp_appTop (V₁.hom ≫ e₁.hom)
  have : Module.Finite (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) :=
    RingHom.finite_algebraMap.mp h₁
  have : Algebra.Etale (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) :=
    RingHom.etale_algebraMap.mp h₂
  obtain ⟨n, hn, W, _, _, _, _, hW⟩ :=
    exists_etale_kummerAlgebra_of_formallyEtale_aeval_of_isIntegrallyClosed a h hφ ha
      (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) hV
  refine ⟨n, hn, ?_⟩
  obtain ⟨Ψ⟩ := hW (Localization.Away (algebraMap A (KummerAlgebra n a) (∏ i, a i)))
  obtain ⟨e', he'⟩ := exists_iso_spec_away_of_eq_basicOpen (R := .of (KummerAlgebra n a))
    (algebraMap A (KummerAlgebra n a) (∏ i, a i))
    (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁) (by
      rw [hU]; rfl)
  let E : FEt (Spec (.of (KummerAlgebra n a))) :=
    (specFunctor (.of (KummerAlgebra n a))).obj
      (Opposite.op (CommAlgCat.FiniteEtale.of (KummerAlgebra n a) W))
  have hE : E.hom = Spec.map (CommRingCat.ofHom (algebraMap (KummerAlgebra n a) W)) := rfl
  -- the two fibre products as spectra of tensor products
  have hQ := (IsPullback.of_hasPullback V₁.hom
    (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ∣_ U₁)).flip.paste_horiz
    (isPullback_morphismRestrict
      (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a)))) U₁).flip
  have hQ' := isPullback_specMap_tensorProduct_of_iso A (KummerAlgebra n a) Γ(V₁.left, ⊤)
    (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a)))) (V₁.hom ≫ U₁.ι)
    (Iso.refl _) V₁.left.isoSpec (by simp)
    (eq_isoSpec_hom_comp_specMap (R := .of A) (V₁.hom ≫ U₁.ι))
  have hP := (IsPullback.of_hasPullback E.hom
    (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁).ι).flip
  have hP' := isPullback_specMap_tensorProduct_of_iso (KummerAlgebra n a)
    (Localization.Away (algebraMap A (KummerAlgebra n a) (∏ i, a i))) W
    (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁).ι E.hom
    e' (Iso.refl _) he'.symm (by rw [Iso.refl_hom, hE]; exact (Category.id_comp _).symm)
  have h3 : e'.inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁).ι =
      Spec.map (CommRingCat.ofHom (algebraMap (KummerAlgebra n a)
        (Localization.Away (algebraMap A (KummerAlgebra n a) (∏ i, a i))))) := by
    rw [← he', Iso.inv_hom_id_assoc]
  have h4 : CommRingCat.ofHom (S := KummerAlgebra n a ⊗[A] Γ(V₁.left, ⊤))
        Algebra.TensorProduct.includeLeftRingHom ≫ Ψ.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap (KummerAlgebra n a)
        (Localization.Away (algebraMap A (KummerAlgebra n a) (∏ i, a i)))) ≫
      CommRingCat.ofHom (S := Localization.Away (algebraMap A (KummerAlgebra n a) (∏ i, a i))
        ⊗[KummerAlgebra n a] W) Algebra.TensorProduct.includeLeftRingHom := by
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    have h := Ψ.commutes x
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply] at h
    exact h
  have h5 := IsPullback.isoIsPullback_inv_fst _ _ hQ hQ'
  have h6 := IsPullback.isoIsPullback_hom_fst _ _ hP hP'
  generalize hQ.isoIsPullback _ _ hQ' = iQ at h5
  generalize hP.isoIsPullback _ _ hP' = iP at h6
  rw [Iso.refl_inv, Category.comp_id] at h5
  have key : (iP ≪≫ Scheme.Spec.mapIso (Ψ.toRingEquiv.toCommRingCatIso).op ≪≫ iQ.symm).hom ≫
      pullback.snd V₁.hom (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ∣_ U₁) =
      pullback.snd E.hom
        (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁).ι := by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a))) ⁻¹ᵁ U₁).ι,
      Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Category.assoc,
      h5, ← h6, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op,
      ← Spec.map_comp, h4, Category.assoc, Category.assoc, h3, ← Spec.map_comp]
  exact ⟨E, ⟨MorphismProperty.Over.isoMk
    (iP ≪≫ Scheme.Spec.mapIso (Ψ.toRingEquiv.toCommRingCatIso).op ≪≫ iQ.symm) key⟩⟩

/-- XIII.5.5 at a geometric point `x̄` of `X` at which the strict localization
`A = 𝒪^{sh}_{X,x̄}` is noetherian and has étale coordinates `tᵢ ↦ fᵢ` (`i ∈ I(x)`) over a
noetherian normal domain `O`, in every characteristic, with the tameness of `V₁` along the `fᵢ`
expressed on `A` (XIII.2.3 c)): there are `nᵢ` prime to the characteristic of `κ(x)` such that
the inverse image of `V₁` extends to an étale covering of `X'₁ = Spec A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`. Same
as `relativeAbhyankar_of_formallyEtale_aeval` without the equal-characteristic hypothesis. -/
theorem relativeAbhyankar_of_formallyEtale_aeval_of_isIntegrallyClosed {ι : Type} [Finite ι]
    (f : ι → Γ(X, ⊤)) (ξ : Spec (.of Ω) ⟶ X) [IsNoetherianRing ξ.strictLocalization]
    {O : Type u} [CommRing O] [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Algebra O ξ.strictLocalization]
    {K : Type} (h : K → ξ.strictLocalization)
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim
      (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
        h)).toRingHom.FormallyEtale)
    (ha : ∀ i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}},
      toStrictLocalizationTop ξ (f i) ∈ maximalIdeal ξ.strictLocalization)
    (V₁ : ExposeV.FEt ((ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i) :
      (Spec ξ.strictLocalization).Opens) : Scheme.{u}))
    (hV : letI : Algebra ξ.strictLocalization Γ(V₁.left, ⊤) :=
        ((Scheme.ΓSpecIso ξ.strictLocalization).inv ≫
          (V₁.hom ≫ Scheme.Opens.ι _).appTop).hom.toAlgebra
      IsTamelyRamifiedAlong
        (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
        Γ(V₁.left, ⊤)) :
    ∃ n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ,
      (∀ i, ¬ ringChar (X.residueField ξ.imagePoint) ∣ n i) ∧
      ∃ E : ExposeV.FEt (Spec (.of (relativeAbhyankarRing ξ f _ n))),
        Nonempty ((ExposeV.FEt.pullback ((Spec.map (CommRingCat.ofHom (algebraMap
            ξ.strictLocalization (relativeAbhyankarRing ξ f _ n)))) ⁻¹ᵁ
              (ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i))).ι).obj E ≅
          (ExposeV.FEt.pullback (Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization
            (relativeAbhyankarRing ξ f _ n))) ∣_
              (ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i)))).obj V₁) := by
  classical
  let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  obtain ⟨n, hn, E, hE⟩ := exists_fEt_kummerAlgebra_of_formallyEtale_aeval_of_isIntegrallyClosed
    ξ.strictLocalization _ h hφ ha _ (fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f) V₁
    hV
  refine ⟨n, fun i hdvd ↦ hn i ?_, E, hE⟩
  let φ : X.residueField ξ.imagePoint →+* ResidueField ξ.strictLocalization :=
    IsLocalRing.ResidueField.map (algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization)
  let _ : Algebra (X.residueField ξ.imagePoint) (ResidueField ξ.strictLocalization) := φ.toAlgebra
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, ringChar.spec,
    ← Algebra.ringChar_eq (X.residueField ξ.imagePoint) (ResidueField ξ.strictLocalization)]
  exact hdvd

end Scheme

section Main

open ExposeV

/-- XIII.5.5 (relative Abhyankar lemma, existence part) over every locally noetherian base `S`
whose local rings are normal domains, in every characteristic (equal or mixed). At a geometric
point `x̄` of `Supp D`, the strict localization `A = 𝒪^{sh}_{X,x̄}` has étale coordinates over
`𝒪_{S,s}` (XIII.5.4, `exists_formallyEtale_aeval_strictLocalization`), the tameness hypothesis on
the geometric fibres gives the tameness of `V₁` at the discrete valuation rings `A_(fᵢ)`
(`isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_isIntegrallyClosed`), and
`relativeAbhyankar_of_formallyEtale_aeval_of_isIntegrallyClosed` applies. The `nᵢ` are prime to
the residue characteristic by XIII.5.3 at the regular local rings `A_P`, `P` minimal over
`(fᵢ, p)` (`exists_ramificationIdx_dvd_notMem_maximalIdeal_of_formallyEtale_aeval`), where SGA
uses a descent along `X'₁ → X₁`. Generalizes `relativeAbhyankarOver_of_isRegular` and
`relativeAbhyankarOver_of_isIntegrallyClosed_of_equalChar`. -/
theorem relativeAbhyankarOver_of_isIntegrallyClosed {S : Scheme.{u}}
    [IsLocallyNoetherian S]
    (hS : ∀ s : S, IsDomain (S.presheaf.stalk s) ∧ IsIntegrallyClosed (S.presheaf.stalk s)) :
    RelativeAbhyankarOver S := by
  classical
  intro X p ι _ f hf Ω _ _ ξ hξ V₁ hV
  have hT := isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_isIntegrallyClosed hS p f hf ξ hξ
    V₁ hV
  have := isNoetherianRing_stalk_of_isStrictNormalCrossings p f hf ξ.imagePoint hξ
  have := isNoetherianRing_strictLocalization ξ
  obtain ⟨_, _⟩ := hS (p ξ.imagePoint)
  let _ : Algebra (S.presheaf.stalk (p ξ.imagePoint)) ξ.strictLocalization :=
    ((algebraMap (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization).comp
      (p.stalkMap ξ.imagePoint).hom).toAlgebra
  obtain ⟨q, h, hφ⟩ := exists_formallyEtale_aeval_strictLocalization p f hf ξ hξ
  exact relativeAbhyankar_of_formallyEtale_aeval_of_isIntegrallyClosed f ξ h hφ
    (fun i ↦ toStrictLocalizationTop_mem_maximalIdeal ξ (f i) i.2) V₁ hT

end Main

end SGA.SGA1.ExposeXIII
