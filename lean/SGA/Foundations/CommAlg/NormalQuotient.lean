/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.Normal
import SGA.SGA2.ExposeV.HomologicalRegularityCriterion

/-!
# A local ring is normal if its quotient by a regular element is normal

`IsIntegrallyClosed.of_quotient_span_singleton`: let `C` be a noetherian local domain and `t ≠ 0` an
element of the maximal ideal such that `C/tC` is a normal domain. Then `C` is normal. (EGA IV
5.12.7.)

`IsLocalRing.isDomain_of_quotient_span_singleton`: it is enough that `t` is not a zero divisor: then
`C` is a domain.

The proof of the first theorem checks that `C_P` is normal for every prime ideal `P` associated to
some `C/bC` with `b ≠ 0`. If `t ∈ P`, then `P = tC`. Otherwise let `Q` be a minimal prime ideal over
`P + tC` and `E = C_Q`. If `dim E/tE ≤ 1`, then `E` is regular. If `dim E/tE ≥ 2`, there is a
regular sequence `t, u, v` in `E`, and this contradicts the fact that `P` is associated to `E/bE`
(`IsLocalRing.colon_ne_of_regular`, an argument with the ideal `(bE : P)` only).
-/

universe u

open IsLocalRing

/-- A prime ideal which is associated to `C/bC` and contains a prime element `t` is `tC`. -/
theorem Ideal.eq_span_singleton_of_mem_associatedPrimes {C : Type*} [CommRing C] [IsDomain C]
    [IsNoetherianRing C] {t b : C} (ht : Prime t) (hb : b ≠ 0) {P : Ideal C}
    (hP : P ∈ associatedPrimes C (C ⧸ Ideal.span {b})) (htP : t ∈ P) : P = Ideal.span {t} := by
  obtain ⟨a, ha, hPa⟩ := exists_eq_colon_of_mem_associatedPrimes hP
  refine le_antisymm (fun u hu ↦ ?_) ((Ideal.span_singleton_le_iff_mem P).mpr htP)
  rw [Ideal.mem_span_singleton]
  by_contra htu
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((hPa t).mp htP)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp ((hPa u).mp hu)
  have h₁ : u * c = t * d := by
    apply mul_right_cancel₀ hb
    linear_combination u * hc - t * hd
  obtain ⟨e, he⟩ := (ht.dvd_or_dvd ⟨d, h₁⟩).resolve_left htu
  refine ha (Ideal.mem_span_singleton'.mpr ⟨e, ?_⟩)
  apply mul_left_cancel₀ ht.ne_zero
  rw [← hc, he]
  ring

/-- Let `E` be a noetherian local domain with a regular sequence `t, u, v` in the maximal ideal such
that `t` is a prime element. A prime ideal `P` which does not contain `t`, and such that the maximal
ideal is the only prime ideal over `P + tE`, is not of the form `(bE : a)`, with `b ≠ 0` and
`a ∉ bE`. -/
theorem IsLocalRing.colon_ne_of_regular {E : Type*} [CommRing E] [IsDomain E]
    [IsNoetherianRing E] [IsLocalRing E] {t u v a b : E} (ht : Prime t) (hb : b ≠ 0)
    (htu : ¬ t ∣ u) (hum : u ∈ maximalIdeal E) (hvm : v ∈ maximalIdeal E)
    (htm : t ∈ maximalIdeal E)
    (hv : ∀ x, v * x ∈ Ideal.span {t, u} → x ∈ Ideal.span {t, u}) {P : Ideal E} [P.IsPrime]
    (htP : t ∉ P) (hmin : maximalIdeal E ≤ (P ⊔ Ideal.span {t}).radical)
    (ha : a ∉ Ideal.span {b}) (hPa : ∀ r, r ∈ P ↔ r * a ∈ Ideal.span {b}) : False := by
  have hbP : b ∈ P := (hPa b).mpr (Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self b))
  -- an element of `P` which is not divisible by `t`
  obtain ⟨p, hpP, hp⟩ : ∃ p ∈ P, ¬ t ∣ p := by
    by_contra! h
    have hle : P ≤ Ideal.span {t} * P := fun x hx ↦ by
      obtain ⟨y, rfl⟩ := h x hx
      have hy : y ∈ P := (‹P.IsPrime›.mem_or_mem hx).resolve_left htP
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hy
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {t}) P
      (IsNoetherian.noetherian P) hle (((Ideal.span_singleton_le_iff_mem _).mpr htm).trans
        (IsLocalRing.maximalIdeal_le_jacobson _))
    rw [hbot] at hbP
    exact hb hbP
  -- the ideal `(bE : P)`
  let I : Ideal E := (Ideal.span {b}).colon P
  have hI (x : E) : x ∈ I ↔ ∀ q ∈ P, ∃ c, c * b = q * x := by
    rw [Submodule.mem_colon]
    refine forall₂_congr fun q _ ↦ ?_
    rw [smul_eq_mul, mul_comm, Ideal.mem_span_singleton']
  have haI : a ∈ I := (hI a).mpr fun q hq ↦ Ideal.mem_span_singleton'.mp ((hPa q).mp hq)
  have hbI : b ∈ I := (hI b).mpr fun q _ ↦ ⟨q, rfl⟩
  -- multiplication by `t` is injective on `I/bE`
  have hreg (c : E) (hc : c ∈ I) (htc : ∃ e, e * b = t * c) : ∃ e, e * b = c := by
    obtain ⟨e, he⟩ := htc
    obtain ⟨f, hf⟩ := (hI c).mp hc p hpP
    have h₁ : t * f = p * e := by
      apply mul_right_cancel₀ hb
      linear_combination t * hf - p * he
    obtain ⟨e', rfl⟩ := (ht.dvd_or_dvd ⟨f, h₁.symm⟩).resolve_left hp
    refine ⟨e', mul_left_cancel₀ ht.ne_zero ?_⟩
    rw [← he]
    ring
  -- an element `y` of `I`, not in `J = bE + tI`, with `𝔪 y ⊆ J`
  let J : Ideal E := Ideal.span {b} ⊔ Ideal.span {t} * I
  have hJI : J ≤ I := sup_le ((Ideal.span_singleton_le_iff_mem I).mpr hbI) Ideal.mul_le_right
  have hJ (x : E) (hx : x ∈ J) : ∃ e, ∃ z ∈ I, x = b * e + t * z := by
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.mp hx₁
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp hx₂
    exact ⟨e, z, hz, by ring⟩
  have hIJ : ¬ I ≤ J := fun h ↦ by
    have hle : I ≤ Ideal.span {b} := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian I)
        (((Ideal.span_singleton_le_iff_mem _).mpr htm).trans
          (IsLocalRing.maximalIdeal_le_jacobson _)) h
    exact ha (hle haI)
  obtain ⟨y, hyI, hyJ, hmy⟩ : ∃ y ∈ I, y ∉ J ∧ ∀ m ∈ maximalIdeal E, m * y ∈ J := by
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hmin (IsNoetherian.noetherian _)
    have hNI : maximalIdeal E ^ N * I ≤ J := by
      refine (Ideal.mul_mono_left hN).trans ?_
      rw [Ideal.sup_mul]
      refine sup_le (Ideal.mul_le.mpr fun q hq x hx ↦ ?_) le_sup_right
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton'.mpr ((hI x).mp hx q hq))
    classical
    have hex : ∃ n, maximalIdeal E ^ n * I ≤ J := ⟨N, hNI⟩
    have hspec := Nat.find_spec hex
    have hpos : Nat.find hex ≠ 0 := fun h ↦ by
      rw [h, pow_zero, one_mul] at hspec
      exact hIJ hspec
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hlt : ¬ maximalIdeal E ^ n * I ≤ J := Nat.find_min hex (by omega)
    obtain ⟨y, hy, hyJ⟩ := SetLike.not_le_iff_exists.mp hlt
    refine ⟨y, Ideal.mul_le_right hy, hyJ, fun m hm ↦ hspec ?_⟩
    rw [hn, pow_succ', mul_assoc]
    exact Ideal.mul_mem_mul hm hy
  obtain ⟨e₁, y₁, hy₁, h₁⟩ := hJ _ (hmy u hum)
  obtain ⟨e₂, y₂, hy₂, h₂⟩ := hJ _ (hmy v hvm)
  have hw : u * y₂ - v * y₁ ∈ I := I.sub_mem (I.mul_mem_left _ hy₂) (I.mul_mem_left _ hy₁)
  obtain ⟨w, hw⟩ := hreg _ hw ⟨v * e₁ - u * e₂, by linear_combination u * h₂ - v * h₁⟩
  have h₃ : v * e₁ = t * w + u * e₂ := by
    apply mul_left_cancel₀ hb
    linear_combination -(v * h₁) + u * h₂ - t * hw
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp (hv e₁ (by
    rw [h₃]
    exact Ideal.mem_span_pair.mpr ⟨w, e₂, by ring⟩))
  -- `y' = y - bβ` is divisible by `t`
  have h₄ : u * (y - b * β) = t * (b * α + y₁) := by
    linear_combination h₁ - b * hαβ
  obtain ⟨s, hs⟩ := (ht.dvd_or_dvd ⟨_, h₄⟩).resolve_left htu
  have hus : u * s = b * α + y₁ := by
    apply mul_left_cancel₀ ht.ne_zero
    rw [← h₄, hs]
    ring
  have hsI : s ∈ I := (hI s).mpr fun q hq ↦ by
    obtain ⟨g, hg⟩ := (hI _).mp (I.sub_mem hyI (I.mul_mem_right β hbI)) q hq
    obtain ⟨h, hh⟩ := (hI _).mp (I.add_mem (I.mul_mem_right α hbI) hy₁) q hq
    have h₅ : u * g = t * h := by
      apply mul_right_cancel₀ hb
      linear_combination u * hg - t * hh + q * h₄
    obtain ⟨g', rfl⟩ := (ht.dvd_or_dvd ⟨h, h₅⟩).resolve_left htu
    refine ⟨g', mul_left_cancel₀ ht.ne_zero ?_⟩
    rw [hs] at hg
    linear_combination hg
  refine hyJ (Submodule.mem_sup.mpr ⟨b * β, Ideal.mem_span_singleton'.mpr ⟨β, by ring⟩, t * s,
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hsI, ?_⟩)
  linear_combination -hs

/-- A noetherian local ring `C` with a nonzerodivisor `t` in the maximal ideal such that `C/tC` is a
domain is a domain. -/
theorem IsLocalRing.isDomain_of_quotient_span_singleton {C : Type*} [CommRing C]
    [IsNoetherianRing C] [IsLocalRing C] {t : C} (ht : IsSMulRegular C t)
    [hp : (Ideal.span {t}).IsPrime] : IsDomain C := by
  -- every element which is not zero is `tⁿ c` with `t ∤ c`
  have key (a : C) (ha : a ≠ 0) : ∃ n c, a = t ^ n * c ∧ c ∉ Ideal.span {t} := by
    by_contra! h
    have hall (n : ℕ) : a ∈ Ideal.span {t} ^ n := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
      induction n with
      | zero => exact ⟨a, by simp⟩
      | succ n ih =>
        obtain ⟨c, hc⟩ := ih
        obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp (h n c (by rw [← hc, mul_comm]))
        exact ⟨d, by rw [← hc]; ring⟩
    have hinf := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {t}) hp.ne_top
    exact ha ((Submodule.mem_bot C).mp (hinf ▸ Submodule.mem_iInf _ |>.mpr hall))
  have : NoZeroDivisors C := ⟨fun {a b} hab ↦ by
    by_contra! h
    obtain ⟨n, c, rfl, hc⟩ := key a h.1
    obtain ⟨m, d, rfl, hd⟩ := key b h.2
    have h₁ : t ^ (n + m) • (c * d) = 0 := by
      rw [smul_eq_mul, ← hab]
      ring
    have h₂ : c * d = 0 := (ht.pow (n + m)) (h₁.trans (smul_zero _).symm)
    exact (hp.mem_or_mem (h₂ ▸ (Ideal.span {t}).zero_mem : c * d ∈ _)).elim hc hd⟩
  exact NoZeroDivisors.to_isDomain C

/-- A normal noetherian local domain of dimension at most one is regular. -/
theorem IsRegularLocalRing.of_isIntegrallyClosed_of_height_le_one {E : Type u} [CommRing E]
    [IsDomain E] [IsNoetherianRing E] [IsLocalRing E] [IsIntegrallyClosed E]
    (h : (maximalIdeal E).height ≤ 1) : IsRegularLocalRing E := by
  have hpr : (maximalIdeal E).IsPrincipal := by
    have key : (IsIntegrallyClosed E ∧ ∀ P : Ideal E, P ≠ ⊥ → P.IsPrime → P = maximalIdeal E) ↔
        (maximalIdeal E).IsPrincipal :=
      (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain E).out 4 5
    refine key.mp ⟨inferInstance, fun P hP hPp ↦ ?_⟩
    by_contra hne
    have hlt : P < maximalIdeal E := lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hPp.ne_top) hne
    have h₁ : P.height < (maximalIdeal E).height :=
      Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
    have h₀ : (⊥ : Ideal E).height < P.height :=
      Ideal.height_strict_mono_of_isPrime_of_isPrime (bot_lt_iff_ne_bot.mpr hP)
    have h₂ : P.height < 1 := lt_of_lt_of_le h₁ h
    rw [Order.lt_one_iff] at h₂
    rw [h₂] at h₀
    exact not_lt_zero h₀
  have : IsPrincipalIdealRing E :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain E).out 1 5).mpr hpr
  infer_instance

/-- EGA IV 5.12.7: let `C` be a noetherian local domain and `t ≠ 0` an element of its maximal ideal
such that `C/tC` is a normal domain. Then `C` is normal. -/
theorem IsIntegrallyClosed.of_quotient_span_singleton {C : Type u} [CommRing C] [IsDomain C]
    [IsNoetherianRing C] [IsLocalRing C] {t : C} (htm : t ∈ maximalIdeal C) (ht0 : t ≠ 0)
    [hp : (Ideal.span {t}).IsPrime] [IsIntegrallyClosed (C ⧸ Ideal.span {t})] :
    IsIntegrallyClosed C := by
  have hpr : Prime t := (Ideal.span_singleton_prime ht0).mp hp
  refine IsIntegrallyClosed.of_forall_associatedPrimes fun b hb P _ hP ↦ ?_
  by_cases htP : t ∈ P
  · -- `P = tC`
    have hPt := Ideal.eq_span_singleton_of_mem_associatedPrimes hpr hb hP htP
    have : IsNoetherianRing (Localization.AtPrime P) :=
      IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
    have hmax : (maximalIdeal (Localization.AtPrime P)).IsPrincipal := by
      have h₁ : P.map (algebraMap C (Localization.AtPrime P)) =
          Ideal.span {algebraMap C (Localization.AtPrime P) t} := by
        rw [← Set.image_singleton, ← Ideal.map_span]
        exact congrArg _ hPt
      rw [← Localization.AtPrime.map_eq_maximalIdeal, h₁]
      exact ⟨_, rfl⟩
    have : IsPrincipalIdealRing (Localization.AtPrime P) :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 1 5).mpr hmax
    infer_instance
  -- a minimal prime ideal `Q` over `P + tC`
  obtain ⟨a, ha, hPa⟩ := exists_eq_colon_of_mem_associatedPrimes hP
  have hne : P ⊔ Ideal.span {t} ≠ ⊤ := fun h ↦ by
    have : P ⊔ Ideal.span {t} ≤ maximalIdeal C := sup_le
      (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›))
      ((Ideal.span_singleton_le_iff_mem _).mpr htm)
    rw [h] at this
    exact (Ideal.IsPrime.ne_top inferInstance) (top_le_iff.mp this)
  obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes hne
  have := hQ.1.1
  have hPQ : P ≤ Q := le_sup_left.trans hQ.1.2
  have htQ : t ∈ Q := hQ.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self t))
  let E := Localization.AtPrime Q
  have : IsNoetherianRing E := IsLocalization.isNoetherianRing Q.primeCompl E inferInstance
  have hinj : Function.Injective (algebraMap C E) :=
    IsLocalization.injective E Q.primeCompl_le_nonZeroDivisors
  -- `E/tE` is normal
  let t' : E := algebraMap C E t
  have ht' : t' ≠ 0 := (map_ne_zero_iff _ hinj).mpr ht0
  have htm' : t' ∈ maximalIdeal E := (IsLocalization.AtPrime.to_map_mem_maximal_iff E Q t).mpr htQ
  have hmap : (Ideal.span {t}).map (algebraMap C E) = Ideal.span {t'} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hdisj : Disjoint (Q.primeCompl : Set C) (Ideal.span {t} : Ideal C) := by
    rw [Set.disjoint_left]
    exact fun x hx hxt ↦ hx ((Ideal.span_singleton_le_iff_mem Q).mpr htQ hxt)
  have hprime : (Ideal.span {t'}).IsPrime := by
    rw [← hmap]
    exact IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl E _ hp hdisj
  have hnorm : IsIntegrallyClosed (E ⧸ Ideal.span {t'}) := by
    have h₁ : IsIntegrallyClosed (E ⧸ (Ideal.span {t}).map (algebraMap C E)) := by
      have : (Ideal.map (algebraMap C E) (Ideal.span {t})).IsPrime := hmap ▸ hprime
      refine isIntegrallyClosed_of_isLocalization (R := C ⧸ Ideal.span {t})
        (M := Algebra.algebraMapSubmonoid (C ⧸ Ideal.span {t}) Q.primeCompl) _ ?_
      rintro _ ⟨x, hx, rfl⟩
      refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
      exact Set.disjoint_left.mp hdisj hx (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    exact IsIntegrallyClosed.of_equiv (Ideal.quotEquivOfEq hmap)
  suffices hE : IsIntegrallyClosed E by
    -- `C_P` is a localization of `E`
    have hle : Q.primeCompl ≤ P.primeCompl := fun x hx hxP ↦ hx (hPQ hxP)
    let _ : Algebra E (Localization.AtPrime P) :=
      IsLocalization.localizationAlgebraOfSubmonoidLe E (Localization.AtPrime P)
        Q.primeCompl P.primeCompl hle
    have : IsScalarTower C E (Localization.AtPrime P) :=
      IsLocalization.localization_isScalarTower_of_submonoid_le E (Localization.AtPrime P)
        Q.primeCompl P.primeCompl hle
    have : IsLocalization (P.primeCompl.map (algebraMap C E)) (Localization.AtPrime P) :=
      IsLocalization.isLocalization_of_submonoid_le E (Localization.AtPrime P)
        Q.primeCompl P.primeCompl hle
    refine isIntegrallyClosed_of_isLocalization (R := E)
      (M := P.primeCompl.map (algebraMap C E)) _ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hinj).mpr
      fun h0 ↦ hx (h0 ▸ P.zero_mem))
  have hloc : IsLocalRing (E ⧸ Ideal.span {t'}) :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  by_cases hht : (maximalIdeal (E ⧸ Ideal.span {t'})).height ≤ 1
  · have := IsRegularLocalRing.of_isIntegrallyClosed_of_height_le_one hht
    have hreg : IsRegularLocalRing E :=
      SGA.SGA2.ExposeV.isRegularLocalRing_of_regular_principal_quotient t' htm'
        (IsSMulRegular.of_ne_zero ht')
    infer_instance
  -- a regular sequence `t, u, v`
  exfalso
  let D := E ⧸ Ideal.span {t'}
  let π : E →+* D := Ideal.Quotient.mk (Ideal.span {t'})
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hmaxD (x : E) : π x ∈ maximalIdeal D ↔ x ∈ maximalIdeal E := by
    have : IsLocalHom π := IsLocalHom.of_surjective π hπ
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  obtain ⟨u', hu', hu'0⟩ : ∃ u' ∈ maximalIdeal D, u' ≠ 0 := by
    by_contra! h
    have hbot : maximalIdeal D = ⊥ := le_bot_iff.mp fun x hx ↦ h x hx
    rw [hbot, Ideal.height_bot] at hht
    exact hht zero_le_one
  obtain ⟨u, rfl⟩ := hπ u'
  -- the maximal ideal of `D` is not associated to `D/uD`
  obtain ⟨v', hv', hv'reg⟩ : ∃ v' ∈ maximalIdeal D, ∀ x, v' * x ∈ Ideal.span {π u} →
      x ∈ Ideal.span {π u} := by
    by_contra! h
    have hsub : (maximalIdeal D : Set D) ⊆
        ⋃ q ∈ associatedPrimes D (D ⧸ Ideal.span {π u}), (q : Set D) := fun r hr ↦ by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      obtain ⟨x, hx, hxu⟩ := h r hr
      refine ⟨Ideal.Quotient.mk _ x, fun h0 ↦ hxu (Ideal.Quotient.eq_zero_iff_mem.mp h0), ?_⟩
      exact (Submodule.Quotient.mk_eq_zero (Ideal.span {π u})).mpr hx
    have hfin : (associatedPrimes D (D ⧸ Ideal.span {π u})).Finite := associatedPrimes.finite D _
    obtain ⟨q, hq, hmq⟩ := (Ideal.subset_union_prime_finite hfin ⊥ ⊥
      fun q hq _ _ ↦ hq.isPrime).mp hsub
    have hqm : q = maximalIdeal D :=
      le_antisymm (IsLocalRing.le_maximalIdeal hq.isPrime.ne_top) hmq
    rw [hqm] at hq
    exact hht (IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes hu'0 hq).le
  obtain ⟨v, rfl⟩ := hπ v'
  let P' := P.map (algebraMap C E)
  have hP'disj : Disjoint (Q.primeCompl : Set C) (P : Set C) := by
    rw [Set.disjoint_left]
    exact fun x hx hxP ↦ hx (hPQ hxP)
  have hP' : P'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl E _ ‹_› hP'disj
  have hcomap : P'.comap (algebraMap C E) = P :=
    IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl E ‹_› hP'disj
  have hb' : algebraMap C E b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  have hmapb : (Ideal.span {b}).map (algebraMap C E) = Ideal.span {algebraMap C E b} := by
    rw [Ideal.map_span, Set.image_singleton]
  refine colon_ne_of_regular (a := algebraMap C E a) (u := u) (v := v)
    ((Ideal.span_singleton_prime ht').mp hprime) hb' ?_ ((hmaxD u).mp hu') ((hmaxD v).mp hv')
    htm' ?_ (P := P') ?_ ?_ ?_ ?_
  · intro htu
    exact hu'0 (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr htu))
  · -- `v` is regular modulo `(t, u)`
    intro x hx
    have key (y : E) : y ∈ Ideal.span {t', u} ↔ π y ∈ Ideal.span {π u} := by
      rw [Ideal.mem_span_pair, Ideal.mem_span_singleton']
      constructor
      · rintro ⟨c, d, rfl⟩
        refine ⟨π d, ?_⟩
        have h0 : π t' = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t')
        rw [map_add, map_mul, map_mul, h0, mul_zero, zero_add]
      · rintro ⟨d', hd'⟩
        obtain ⟨d, rfl⟩ := hπ d'
        rw [← map_mul, ← sub_eq_zero, ← map_sub] at hd'
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hd')
        exact ⟨-c, d, by linear_combination -hc⟩
    rw [key] at hx ⊢
    rw [map_mul] at hx
    exact hv'reg _ hx
  · intro h
    have : t ∈ P'.comap (algebraMap C E) := h
    rw [hcomap] at this
    exact htP this
  · -- `Q` is minimal over `P + tC`
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun q hq ↦ ?_
    have := hq.2
    have hqQ : q.comap (algebraMap C E) ≤ Q := by
      have h₁ := Ideal.comap_mono (f := algebraMap C E) (IsLocalRing.le_maximalIdeal hq.2.ne_top)
      exact h₁.trans (IsLocalization.AtPrime.under_maximalIdeal E Q).le
    have hq' : P ⊔ Ideal.span {t} ≤ q.comap (algebraMap C E) := by
      refine sup_le (Ideal.map_le_iff_le_comap.mp (le_sup_left.trans hq.1)) ?_
      rw [Ideal.span_singleton_le_iff_mem]
      exact hq.1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self t'))
    have hQq : Q ≤ q.comap (algebraMap C E) := hQ.2 ⟨inferInstance, hq'⟩ hqQ
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_le_iff_le_comap.mpr hQq
  · intro h
    rw [← hmapb, IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl] at h
    obtain ⟨m, hm, hma⟩ := h
    exact hm (hPQ ((hPa m).mpr hma))
  · intro r
    obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl r
    rw [IsLocalization.mk'_mem_map_algebraMap_iff, ← hmapb, ← IsLocalization.mk'_one (M :=
      Q.primeCompl) E a, ← IsLocalization.mk'_mul, IsLocalization.mk'_mem_map_algebraMap_iff]
    refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
    rw [hPa, mul_assoc]
