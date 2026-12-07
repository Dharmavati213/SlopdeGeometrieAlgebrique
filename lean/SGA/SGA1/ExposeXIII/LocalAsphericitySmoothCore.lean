/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Dimension.Integral
import SGA.Foundations.Etale.PurityRegularMorphism
import SGA.SGA1.ExposeII.PermanenceSmooth
import SGA.SGA1.ExposeV.InertiaEtale
import SGA.SGA1.ExposeXIII.AbhyankarPurity
import SGA.Foundations.CommAlg.SplitAlongHypersurface

/-!
# SGA 4 XV 3.1: a covering which splits along a hypersurface is étale near it

Let `A` be a noetherian normal domain, `R` a smooth `A`-algebra, and `t ∈ R` such that `R/t` is smooth over `A`. Let `N` be the normalization of `R` in
a Galois extension of its fraction field. Suppose that `N` is étale over `R` outside `c = 0`, for some `c ≠ 0` of `A`, and at the points of codimension
one. If `N` splits along `t = 0`, then `N` is étale over `R` near `t = 0` (`exists_etale_away_of_split`).

This is the second half of the proof of SGA 4 XV 3.1: purity over the points of codimension one of `A`, and then XV 3.2
(`SplitAlongHypersurface.etale_of_split_along_normal`).
-/

universe u

open SGA.SGA1.ExposeV SplitAlongHypersurface

namespace SGA.SGA1.ExposeXIII

section Locus

variable {R N : Type*} [CommRing R] [CommRing N] [Algebra R N]

/-- If a finite algebra is étale at all the points over `P`, it is étale over a neighbourhood of `P`. -/
theorem exists_etale_away_of_forall_isEtaleAt [Algebra.IsIntegral R N] [Algebra.FinitePresentation R N] (P : Ideal R) [P.IsPrime]
    (h : ∀ (Q : Ideal N) [Q.IsPrime], Q.comap (algebraMap R N) = P → Algebra.IsEtaleAt R Q) :
    ∃ f ∉ P, Algebra.Etale R (Localization.Away (algebraMap R N f)) := by
  let Z := PrimeSpectrum.comap (algebraMap R N) '' (Algebra.etaleLocus R N)ᶜ
  have hZ : IsClosed Z := PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap R N)
    (algebraMap_isIntegral_iff.2 inferInstance) _ Algebra.isOpen_etaleLocus.isClosed_compl
  have hP : (⟨P, ‹_›⟩ : PrimeSpectrum R) ∈ Zᶜ := by
    rintro ⟨Q, hQ, e⟩
    exact hQ (h Q.asIdeal (congrArg PrimeSpectrum.asIdeal e))
  obtain ⟨_, ⟨f, rfl⟩, hfP, hfZ⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP hZ.isOpen_compl
  refine ⟨f, hfP, Algebra.basicOpen_subset_etaleLocus_iff_etale.1 fun Q hQ => ?_⟩
  by_contra hcon
  exact hfZ (show PrimeSpectrum.comap (algebraMap R N) Q ∈ PrimeSpectrum.basicOpen f from hQ) ⟨Q, hcon, rfl⟩

variable (M : Submonoid R) (B E : Type*) [CommRing B] [CommRing E] [Algebra R B] [Algebra N E] [Algebra R E] [Algebra B E]
  [IsScalarTower R N E] [IsScalarTower R B E] [IsLocalization M B] [IsLocalization (Algebra.algebraMapSubmonoid N M) E]

include M in
/-- Étaleness at a point does not change by localization. -/
theorem isEtaleAt_localization_iff (Q : Ideal E) [Q.IsPrime] :
    Algebra.IsEtaleAt B Q ↔ Algebra.IsEtaleAt R (Q.under N) := by
  have : IsLocalization.AtPrime (Localization.AtPrime Q) (Q.under N) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Algebra.algebraMapSubmonoid N M) (Localization.AtPrime Q) Q
  have e : Localization.AtPrime (Q.under N) ≃ₐ[N] Localization.AtPrime Q := IsLocalization.algEquiv (Q.under N).primeCompl _ _
  have h1 : Algebra.FormallyEtale R B := Algebra.FormallyEtale.of_isLocalization M
  have h2 : Algebra.FormallyEtale B (Localization.AtPrime Q) ↔ Algebra.FormallyEtale R (Localization.AtPrime Q) :=
    ⟨fun _ => Algebra.FormallyEtale.comp R B _, fun _ => Algebra.FormallyEtale.of_restrictScalars (R := R)⟩
  refine h2.trans ⟨fun _ => ?_, fun _ => ?_⟩
  · exact Algebra.FormallyEtale.of_equiv (e.restrictScalars R).symm
  · exact Algebra.FormallyEtale.of_equiv (e.restrictScalars R)

include M B E in
/-- If the localization is étale, the algebra is étale at the points which remain. -/
theorem isEtaleAt_of_etale_isLocalization [Algebra.Etale B E] (Q : Ideal N) [Q.IsPrime]
    (hQ : Disjoint (M : Set R) (Q.under R)) : Algebra.IsEtaleAt R Q := by
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid N M : Set N) Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hsq
    exact Set.disjoint_left.1 hQ hs hsq
  have hp : (Q.map (algebraMap N E)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ E Q ‹_› hdisj
  have hu : (Q.map (algebraMap N E)).under N = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (Algebra.algebraMapSubmonoid N M) E ‹_› hdisj
  have h1 : Algebra.IsEtaleAt B (Q.map (algebraMap N E)) := by
    have := Algebra.etaleLocus_eq_univ_iff_etale.2 (inferInstance : Algebra.Etale B E)
    exact (this ▸ Set.mem_univ (⟨_, hp⟩ : PrimeSpectrum E) : (⟨_, hp⟩ : PrimeSpectrum E) ∈ Algebra.etaleLocus B E)
  have h2 := (isEtaleAt_localization_iff (N := N) M B E _).1 h1
  have key : ∀ (I : Ideal N) [I.IsPrime], I = Q → Algebra.IsEtaleAt R I → Algebra.IsEtaleAt R Q := by
    rintro I _ rfl h
    exact h
  exact key _ hu h2

end Locus

/-- A smooth domain over a normal domain is normal. -/
theorem isIntegrallyClosed_of_smooth {A R : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing R] [IsDomain R]
    [Algebra A R] [Algebra.Smooth A R] : IsIntegrallyClosed R :=
  IsIntegrallyClosed.of_localization_maximal fun P _ hP =>
    have := hP.isPrime
    (ExposeII.isDomain_and_isIntegrallyClosed_localization_of_smooth (A := A) P).2

section Inertia

variable {R N : Type u} [CommRing R] [CommRing N] [Algebra R N] {G : Type*} [Group G] [Finite G]
  [MulSemiringAction G N] [SMulCommClass G R N] [Algebra.IsInvariant R N G]

/-- A point with trivial inertia is an étale point. -/
theorem isEtaleAt_of_inertia_eq_bot (hinj : Function.Injective (algebraMap R N)) (Q : Ideal N) [Q.IsPrime]
    (hQ : ∀ g ∈ Q.inertia G, g = 1) : Algebra.IsEtaleAt R Q := by
  obtain ⟨s, hs, _⟩ := exists_etale_localization_of_inertia_eq_bot hinj Q hQ
  exact isEtaleAt_of_etale_localization Q s hs

end Inertia

/-- The second half of the proof of SGA 4 XV 3.1. Let `A` be a noetherian normal domain, `R` a smooth `A`-algebra which is a domain, and `t ≠ 0` an
element of `R` such that `R/t` is a domain and smooth over `A`. Let `N` be a finite normal domain over `R` with Galois group `G`, and `c ∈ A` not zero in
`R/t`. Suppose that the inertia groups are trivial at the points where `c ≠ 0` and at the points of codimension one. Let `s` be a map from `N` to
the fraction field of `R/t`, different from all its conjugates. Then `N` is étale over a neighbourhood of any point of `t = 0`. -/
theorem exists_etale_away_of_split {A R N : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [CommRing R] [IsDomain R] [Algebra A R] [Algebra.Smooth A R] [CommRing N] [IsDomain N]
    [IsIntegrallyClosed N] [Algebra R N] [Module.Finite R N] {G : Type*} [Group G] [Finite G] [MulSemiringAction G N]
    [hG : IsGaloisGroup G R N] (hRN : Function.Injective (algebraMap R N))
    (c : A) (t : R) [ht : (Ideal.span {t}).IsPrime] [Algebra.Smooth A (R ⧸ Ideal.span {t})] (ht0 : t ≠ 0)
    (hct : ¬ t ∣ algebraMap A R c)
    (hc : ∀ (Q : Ideal N) [Q.IsPrime], algebraMap R N (algebraMap A R c) ∉ Q → ∀ g ∈ Q.inertia G, g = 1)
    (h1 : ∀ (Q : Ideal N) [Q.IsPrime], Q.height = 1 → ∀ g ∈ Q.inertia G, g = 1)
    (F : Type u) [Field F] [Algebra (R ⧸ Ideal.span {t}) F] [IsFractionRing (R ⧸ Ideal.span {t}) F]
    (s : N →+* F) (hs : ∀ r, s (algebraMap R N r) = algebraMap (R ⧸ Ideal.span {t}) F (Ideal.Quotient.mk _ r))
    (hsg : ∀ g : G, (∀ x, s (g • x) = s x) → g = 1) (𝔮 : Ideal R) [𝔮.IsPrime] (ht𝔮 : t ∈ 𝔮) :
    ∃ f ∉ 𝔮, Algebra.Etale R (Localization.Away (algebraMap R N f)) := by
  have hcomm : SMulCommClass G R N := hG.commutes
  have hinv : Algebra.IsInvariant R N G := hG.isInvariant
  have hRnoeth : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A R
  have hRic : IsIntegrallyClosed R := isIntegrallyClosed_of_smooth (A := A)
  have hdomD : IsDomain (R ⧸ Ideal.span {t}) := Ideal.Quotient.isDomain _
  have hDic : IsIntegrallyClosed (R ⧸ Ideal.span {t}) := isIntegrallyClosed_of_smooth (A := A)
  have hfaith : FaithfulSMul R N := (faithfulSMul_iff_algebraMap_injective R N).2 hRN
  have hfp : Algebra.FinitePresentation R N := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hct (by rw [map_zero]; exact dvd_zero t)
  have hAR : Function.Injective (algebraMap A R) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have h2 := (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) (mem_nonZeroDivisors_of_ne_zero ha0)).right_eq_zero_of_smul
      (x := (1 : R)) (by rw [Algebra.smul_def, mul_one, ha])
    exact one_ne_zero h2
  have hcN : algebraMap R N (algebraMap A R c) ≠ 0 := fun h => hc0 (hAR (hRN (by rw [h, map_zero, map_zero])))
  -- étale at the points over the points of codimension at most one
  have hle1 : ∀ (Q : Ideal N) [Q.IsPrime], (Q.comap (algebraMap R N)).height ≤ 1 → Algebra.IsEtaleAt R Q := by
    intro Q _ hQ
    refine isEtaleAt_of_inertia_eq_bot (G := G) hRN Q ?_
    have hQ' : Q.height ≤ 1 := (Ideal.height_eq_height_under_of_hasGoingDown (R := R) Q).le.trans hQ
    rcases hQ'.lt_or_eq with h | h
    · have hQ0 : Q = ⊥ := Ideal.height_eq_zero_iff_eq_bot.1 (Order.lt_one_iff.1 h)
      exact hc Q (by rw [hQ0]; exact hcN)
    · exact h1 Q h
  -- étale at the points over the points of codimension at most one of `t = 0`
  have hle2 : ∀ (P : Ideal (R ⧸ Ideal.span {t})) [P.IsPrime], P.height ≤ 1 → ∀ (Q : Ideal N) [Q.IsPrime],
      Q.comap (algebraMap R N) = P.comap (Ideal.Quotient.mk _) → Algebra.IsEtaleAt R Q := by
    intro P _ hP Q _ hQ
    by_cases hcQ : algebraMap R N (algebraMap A R c) ∈ Q
    swap
    · exact isEtaleAt_of_inertia_eq_bot (G := G) hRN Q (hc Q hcQ)
    let P' : Ideal R := Q.under R
    have hP' : P' = P.comap (Ideal.Quotient.mk _) := hQ
    have hPA : P'.under A = P.under A := by
      rw [hP']
      rfl
    have hht : (P'.under A).height ≤ 1 := by
      rw [hPA]
      exact (Ideal.height_under_le_height_of_hasGoingDown (R := A) P).trans hP
    have hreg : IsRegularLocalRing (Localization.AtPrime (P'.under A)) := by
      have : IsNoetherianRing (Localization.AtPrime (P'.under A)) :=
        IsLocalization.isNoetherianRing (P'.under A).primeCompl _ inferInstance
      have : IsIntegrallyClosed (Localization.AtPrime (P'.under A)) :=
        isIntegrallyClosed_of_isLocalization _ (P'.under A).primeCompl (P'.under A).primeCompl_le_nonZeroDivisors
      refine IsRegularLocalRing.of_isIntegrallyClosed_of_ringKrullDim_le_one _ ?_
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height (P'.under A)]
      exact_mod_cast hht
    have hsm : Algebra.IsSmoothAt A P' := by
      have := Algebra.smoothLocus_eq_univ (R := A) (A := R) ▸ Set.mem_univ (⟨P', inferInstance⟩ : PrimeSpectrum R)
      exact this
    have hregP : IsRegularLocalRing (Localization.AtPrime P') := (ExposeII.isSmoothAt_permanence (R := A) P').2.1.2 hreg
    let M := P'.primeCompl
    let B := Localization.AtPrime P'
    let E := Localization (Algebra.algebraMapSubmonoid N M)
    have hM : Algebra.algebraMapSubmonoid N M ≤ nonZeroDivisors N := by
      rintro _ ⟨r, hr, rfl⟩
      refine mem_nonZeroDivisors_of_ne_zero fun h0 => hr ?_
      rw [hRN (h0.trans (map_zero _).symm)]
      exact zero_mem _
    have : IsDomain E := IsLocalization.isDomain_localization hM
    have : IsIntegrallyClosed E := isIntegrallyClosed_of_isLocalization (S := E) _ hM
    have hBE : Function.Injective (algebraMap B E) := localizationAlgebra_injective (M := M) (Rₘ := B) (Sₘ := E) hRN
    have hEt : Algebra.Etale B E := by
      refine etale_of_isIntegrallyClosed_of_forall_height_le_one hBE fun Q' _ hQ' => ?_
      refine (isEtaleAt_localization_iff (R := R) (N := N) M B E Q').2 (hle1 _ ?_)
      have e : (Q'.under N).comap (algebraMap R N) = (Q'.comap (algebraMap B E)).under R := by
        simp only [Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      rw [e, IsLocalization.height_under M]
      exact hQ'
    refine isEtaleAt_of_etale_isLocalization M B E Q ?_
    rw [Set.disjoint_left]
    exact fun r hr hr' => hr hr'
  -- localize at `𝔮`
  refine exists_etale_away_of_forall_isEtaleAt 𝔮 fun Q _ hQ => ?_
  let M := 𝔮.primeCompl
  let B := Localization.AtPrime 𝔮
  let E := Localization (Algebra.algebraMapSubmonoid N M)
  have hMR : M ≤ nonZeroDivisors R := 𝔮.primeCompl_le_nonZeroDivisors
  have hM : Algebra.algebraMapSubmonoid N M ≤ nonZeroDivisors N := by
    rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => hr ?_
    rw [hRN (h0.trans (map_zero _).symm)]
    exact zero_mem _
  have : IsDomain E := IsLocalization.isDomain_localization hM
  have : IsIntegrallyClosed E := isIntegrallyClosed_of_isLocalization (S := E) _ hM
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_isLocalization (S := B) _ hMR
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing M _ inferInstance
  have hBE : Function.Injective (algebraMap B E) := localizationAlgebra_injective (M := M) (Rₘ := B) (Sₘ := E) hRN
  have : FaithfulSMul B E := (faithfulSMul_iff_algebraMap_injective B E).2 hBE
  have : Module.IsTorsionFree B E := inferInstance
  suffices hEt : Algebra.Etale B E by
    refine isEtaleAt_of_etale_isLocalization M B E Q ?_
    rw [Set.disjoint_left]
    intro r hr hr'
    exact hr (hQ ▸ hr')
  -- the quotient of `B` by `t`, which is a localization of `R/t`
  let tB : B := algebraMap R B t
  let D := R ⧸ Ideal.span {t}
  have hmap : (Ideal.span {t}).map (algebraMap R B) = Ideal.span {tB} := by rw [Ideal.map_span, Set.image_singleton]
  have hdisj : Disjoint (M : Set R) (Ideal.span {t} : Ideal R) := by
    rw [Set.disjoint_left]
    exact fun r hr hr' => hr ((Ideal.span_singleton_le_iff_mem _).2 ht𝔮 hr')
  have hpB : (Ideal.span {tB}).IsPrime := hmap ▸ IsLocalization.isPrime_of_isPrime_disjoint M B _ ht hdisj
  have huB : (Ideal.span {tB}).under R = Ideal.span {t} := by
    rw [← hmap]
    exact IsLocalization.under_map_of_isPrime_disjoint M B ht hdisj
  let DB := B ⧸ Ideal.span {tB}
  let j : D →+* DB := Ideal.quotientMap (Ideal.span {tB}) (algebraMap R B) huB.ge
  let : Algebra D DB := j.toAlgebra
  have hdomDB : IsDomain DB := Ideal.Quotient.isDomain _
  let MD : Submonoid D := M.map (Ideal.Quotient.mk (Ideal.span {t}))
  have hMD : MD ≤ nonZeroDivisors D := by
    rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
    exact Set.disjoint_left.1 hdisj hr (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have hlocD : IsLocalization MD DB :=
    IsLocalization.of_surjective (S := B) M (Ideal.Quotient.mk (Ideal.span {t})) Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (Ideal.span {tB}))
      Ideal.Quotient.mk_surjective (by ext r; rfl) (by rw [Ideal.mk_ker, Ideal.mk_ker, hmap])
  have hicDB : IsIntegrallyClosed DB := isIntegrallyClosed_of_isLocalization (S := DB) MD hMD
  let : Algebra DB F := IsLocalization.localizationAlgebraOfSubmonoidLe DB F MD (nonZeroDivisors D) hMD
  have : IsScalarTower D DB F := IsLocalization.localization_isScalarTower_of_submonoid_le DB F MD (nonZeroDivisors D) hMD
  have hfrF : IsFractionRing DB F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization MD DB F
  let : Algebra B F := ((algebraMap DB F).comp (Ideal.Quotient.mk (Ideal.span {tB}))).toAlgebra
  have : IsScalarTower B DB F := .of_algebraMap_eq fun _ => rfl
  have hRF : ∀ r : R, algebraMap B F (algebraMap R B r) = algebraMap D F (Ideal.Quotient.mk _ r) := fun r => by
    rw [IsScalarTower.algebraMap_apply D DB F]
    rfl
  -- the fraction fields
  let K := FractionRing R
  let L := FractionRing N
  let : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := inferInstance
  let : MulSemiringAction G L := IsFractionRing.mulSemiringAction G N L
  have hGKL : IsGaloisGroup G K L := IsGaloisGroup.to_isFractionRing_of_isIntegral G R N K L
  have hfin : FiniteDimensional K L := IsGaloisGroup.finiteDimensional G K L
  have hgal : IsGalois K L := IsGaloisGroup.isGalois G K L
  have : IsFractionRing B K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M B K
  let : Algebra E L := IsLocalization.localizationAlgebraOfSubmonoidLe E L (Algebra.algebraMapSubmonoid N M) (nonZeroDivisors N) hM
  have : IsScalarTower N E L :=
    IsLocalization.localization_isScalarTower_of_submonoid_le E L (Algebra.algebraMapSubmonoid N M) (nonZeroDivisors N) hM
  have : IsFractionRing E L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Algebra.algebraMapSubmonoid N M) E L
  let : Algebra B L := ((algebraMap K L).comp (algebraMap B K)).toAlgebra
  have : IsScalarTower B K L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B E L := by
    refine .of_algebraMap_eq' (IsLocalization.ringHom_ext M (RingHom.ext fun r => ?_))
    change algebraMap K L (algebraMap B K (algebraMap R B r)) = algebraMap E L (algebraMap B E (algebraMap R B r))
    rw [← IsScalarTower.algebraMap_apply R B K, ← IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply R B E,
      IsScalarTower.algebraMap_apply R N E, ← IsScalarTower.algebraMap_apply N E L, ← IsScalarTower.algebraMap_apply R N L]
  -- the maps to `F`
  have hunit : ∀ (g : G) (z : Algebra.algebraMapSubmonoid N M), IsUnit ((s.comp (MulSemiringAction.toRingHom G N g)) z) := by
    rintro g ⟨_, r, hr, rfl⟩
    have e : (s.comp (MulSemiringAction.toRingHom G N g)) (algebraMap R N r) = algebraMap D F (Ideal.Quotient.mk _ r) := by
      rw [← hs]
      exact congrArg s (smul_algebraMap g r)
    rw [e]
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have h2 : Ideal.Quotient.mk (Ideal.span {t}) r = 0 := IsFractionRing.injective D F (h0.trans (map_zero _).symm)
    exact Set.disjoint_left.1 hdisj hr (Ideal.Quotient.eq_zero_iff_mem.1 h2)
  let σ₀ : G → E →+* F := fun g => IsLocalization.lift (hunit g)
  have hσ₀ : ∀ (g : G) (x : N), σ₀ g (algebraMap N E x) = s (g • x) := fun g x => IsLocalization.lift_eq (hunit g) x
  let σ : G → E →ₐ[B] F := fun g =>
    { σ₀ g with
      commutes' := fun b => by
        have h2 : (σ₀ g).comp (algebraMap B E) = algebraMap B F := by
          refine IsLocalization.ringHom_ext M (RingHom.ext fun r => ?_)
          change σ₀ g (algebraMap B E (algebraMap R B r)) = algebraMap B F (algebraMap R B r)
          rw [hRF, ← IsScalarTower.algebraMap_apply R B E, IsScalarTower.algebraMap_apply R N E, hσ₀, smul_algebraMap, hs]
        exact RingHom.congr_fun h2 b }
  have hσ : Function.Injective σ := by
    intro g h hgh
    have h2 : ∀ x : N, s (g • x) = s (h • x) := fun x => by
      rw [← hσ₀, ← hσ₀]
      exact DFunLike.congr_fun hgh (algebraMap N E x)
    have h3 := hsg (g * h⁻¹) fun x => by rw [mul_smul, h2, smul_inv_smul]
    exact mul_inv_eq_one.1 h3
  -- étaleness in codimension one
  have hfpE : Algebra.FinitePresentation B E := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hEt1: ∀ P : Ideal B, P.IsPrime → P.height = 1 →
      ∃ f ∉ P, Algebra.FormallyEtale B (Localization.Away (algebraMap B E f)) := by
    intro P hP hP1
    obtain ⟨f, hf, _⟩ := exists_etale_away_of_forall_isEtaleAt (N := E) P fun Q' _ hQ' => by
      refine (isEtaleAt_localization_iff (R := R) (N := N) M B E Q').2 (hle1 _ ?_)
      have e : (Q'.under N).comap (algebraMap R N) = P.under R := by
        rw [← hQ']
        simp only [Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      rw [e, IsLocalization.height_under M, hP1]
    exact ⟨f, hf, inferInstance⟩
  have hEt2 : ∀ P : Ideal DB, P.IsPrime → P.height ≤ 1 →
      ∃ f : B, Ideal.Quotient.mk _ f ∉ P ∧ Algebra.FormallyEtale B (Localization.Away (algebraMap B E f)) := by
    intro P hP hP1
    obtain ⟨f, hf, _⟩ := exists_etale_away_of_forall_isEtaleAt (N := E) (P.comap (Ideal.Quotient.mk (Ideal.span {tB}))) fun Q' _ hQ' => by
      refine (isEtaleAt_localization_iff (R := R) (N := N) M B E Q').2 (hle2 (P.under D) ?_ _ ?_)
      · rw [IsLocalization.height_under MD]
        exact hP1
      · have e : (Q'.under N).comap (algebraMap R N) = (Q'.comap (algebraMap B E)).under R := by
          simp only [Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        rw [e, hQ']
        rfl
    exact ⟨f, hf, inferInstance⟩
  let : Fintype G := Fintype.ofFinite G
  have htB : tB ∈ Ring.jacobson B := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B 𝔮 t).2 ht𝔮
  have htB0 : tB ≠ 0 := fun h => ht0 (IsLocalization.injective B hMR (h.trans (map_zero _).symm))
  exact etale_of_split_along_normal K L tB htB htB0 F σ hσ
    (by rw [← Nat.card_eq_fintype_card, IsGaloisGroup.card_eq_finrank G K L]) hEt2 hEt1

end SGA.SGA1.ExposeXIII
