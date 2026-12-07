/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.Completion
import SGA.SGA1.ExposeIII.FlatFibre

/-!
# SGA 1, Exposé III, 1.4–1.7 for local rings which need not be complete

SGA defines "`B` is formally smooth over `A`" (III.1.1) for a local homomorphism `A → B` of
noetherian local rings, with finite residue extension, by a condition on the completions `Â → B̂`.
In Lean this is `FormallySmoothLocal Â B̂`. Here 1.4, 1.5, 1.6 and 1.7 are proved for this
definition; the files `LocalComponents`, `PowerSeriesStructure` and `FlatFibre` have them for
complete rings.

* `AdicFormallySmooth.of_forall_isMaximal`: the lifting property can be checked at the maximal
  ideals; no completeness is needed;
* `formallySmoothLocal_completion_localization`: III.1.4 (i);
* `formallySmoothLocal_completion_of_localization`: III.1.4 (ii);
* `formallySmoothLocal_completion_iff_exists_algEquiv`: III.1.5;
* `exists_algEquiv_completion_localization`: III.1.6;
* `formallySmoothLocal_completion_iff_flat_and_fiber`: III.1.7.

`Â → B̂` is the map `completionRingHom`.
-/

universe u v

open IsLocalRing TensorProduct

namespace SGA.SGA1.ExposeIII

section Maximal

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]

/-- The lifting property for the `I`-adic topology, with `B ⧸ I` artinian, can be checked for the
`P`-adic topologies, where `P` runs through the maximal ideals which contain `I`. -/
theorem AdicFormallySmooth.of_forall_isMaximal {I : Ideal B} [IsArtinianRing (B ⧸ I)]
    (h : ∀ P : Ideal B, P.IsMaximal → I ≤ P → AdicFormallySmooth R P) :
    AdicFormallySmooth R I := by
  classical
  intro C _ _ J hJ f ⟨n, hn⟩
  -- the maximal ideals which contain `I`
  let _ := Fintype.ofFinite (MaximalSpectrum (B ⧸ I))
  let P (i : MaximalSpectrum (B ⧸ I)) : Ideal B := i.asIdeal.comap (Ideal.Quotient.mk I)
  have hPmax (i) : (P i).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hIP (i) : I ≤ P i := by
    intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  have hPinj (i j) (hij : i ≠ j) : P i ≠ P j := fun h ↦ hij <| MaximalSpectrum.ext <|
    Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective h
  -- a power of their product lies in `I ^ n`
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := B ⧸ I)
  have hprod : (∏ i, P i) ^ N ≤ I := by
    have hle : (∏ i, P i).map (Ideal.Quotient.mk I) ≤ Ideal.jacobson ⊥ := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.jacobson, Submodule.mem_sInf]
      rintro M ⟨-, hM⟩
      have hle' : ∏ i, P i ≤ P ⟨M, hM⟩ :=
        Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ (⟨M, hM⟩ : MaximalSpectrum (B ⧸ I))))
      exact hle' hx
    intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hx' := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hx
    rw [Ideal.map_pow] at hx'
    have := Ideal.pow_right_mono hle N hx'
    rwa [hN] at this
  set M := N * n
  have hker : ⨅ i ∈ (Finset.univ : Finset (MaximalSpectrum (B ⧸ I))), P i ^ M ≤
      RingHom.ker f := by
    rw [← Ideal.prod_eq_iInf_of_pairwise_isCoprime, Finset.prod_pow]
    · rw [pow_mul]
      exact (Ideal.pow_right_mono hprod n).trans hn
    · intro i _ j _ hij
      exact (Ideal.isCoprime_of_isMaximal (hPinj i j hij)).pow
  have hmemker {x : B} (hx : ∀ i, x ∈ P i ^ M) : f x = 0 :=
    RingHom.mem_ker.mp (hker (by simpa [Ideal.mem_iInf] using hx))
  -- elements which are `1` near one of them and `0` near the others
  have hcop : Pairwise (Function.onFun IsCoprime fun i ↦ P i ^ M) := fun i j hij ↦
    (Ideal.isCoprime_of_isMaximal (hPinj i j hij)).pow
  choose e he using fun i ↦ Ideal.pi_quotient_surjective hcop
    (fun j ↦ if i = j then (1 : B ⧸ P j ^ M) else 0)
  have he0 (i j) (hij : i ≠ j) : Ideal.Quotient.mk (P j ^ M) (e i) = 0 := by
    rw [he i j]
    simp [hij]
  have hfe : CompleteOrthogonalIdempotents fun i ↦ f (e i) := by
    refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
    · rw [IsIdempotentElem, ← map_mul, ← sub_eq_zero, ← map_sub]
      refine hmemker fun j ↦ ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, he i j]
      split_ifs <;> simp
    · change f (e i) * f (e j) = 0
      rw [← map_mul]
      refine hmemker fun k ↦ ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      by_cases hik : i = k
      · rw [he0 j k (fun hjk ↦ hij (hik.trans hjk.symm)), mul_zero]
      · rw [he0 i k hik, zero_mul]
    · rw [← map_sum, ← sub_eq_zero, ← map_one f, ← map_sub]
      refine hmemker fun k ↦ ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, map_one,
        Finset.sum_congr rfl fun i _ ↦ he i k]
      simp
  -- lift the idempotents to `C`
  have hnil : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk J), IsNilpotent x := by
    intro x hx
    rw [Ideal.mk_ker] at hx
    obtain ⟨m, hm⟩ := hJ
    exact ⟨m, by have := Ideal.pow_mem_pow hx m; rwa [hm, Ideal.zero_eq_bot, Ideal.mem_bot] at this⟩
  obtain ⟨c, hc, hce⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker
    (Ideal.Quotient.mk J) hnil hfe fun i ↦ Ideal.Quotient.mk_surjective _
  have hce' (i) : Ideal.Quotient.mk J (c i) = f (e i) := congr_fun hce i
  -- the factors of `C`
  let K (i) : Ideal C := Ideal.span {1 - c i}
  let q (i) : C ⧸ J →ₐ[R] (C ⧸ K i) ⧸ J.map (Ideal.Quotient.mk (K i)) :=
    Ideal.quotientMapₐ _ (Ideal.Quotient.mkₐ R (K i)) Ideal.le_comap_map
  have hq (i) (x : C) : q i (Ideal.Quotient.mk J x) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk (K i) x) := rfl
  have hqe (i) : q i (f (e i)) = 1 := by
    rw [← hce' i, hq, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (J.map (Ideal.Quotient.mk (K i)))),
      ← map_one (Ideal.Quotient.mk (K i)), ← map_sub, ← map_sub]
    have : Ideal.Quotient.mk (K i) (c i - 1) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, ← neg_mem_iff, neg_sub]
      exact Ideal.mem_span_singleton_self _
    rw [this, map_zero]
  let f' (i) : B →ₐ[R] (C ⧸ K i) ⧸ J.map (Ideal.Quotient.mk (K i)) := (q i).comp f
  have hJi (i) : IsNilpotent (J.map (Ideal.Quotient.mk (K i))) := by
    obtain ⟨m, hm⟩ := hJ
    exact ⟨m, by rw [← Ideal.map_pow, hm, Ideal.zero_eq_bot, Ideal.map_bot]; rfl⟩
  choose g hg using fun i ↦ h (P i) (hPmax i) (hIP i) (J.map (Ideal.Quotient.mk (K i))) (hJi i)
    (f' i) ⟨M, fun b hb ↦ by
      rw [RingHom.mem_ker]
      change q i (f b) = 0
      have h0 : f (e i * b) = 0 := hmemker fun j ↦ by
        by_cases hij : i = j
        · exact hij ▸ Ideal.mul_mem_left _ _ hb
        · exact Ideal.mul_mem_right _ _ (Ideal.Quotient.eq_zero_iff_mem.mp (he0 i j hij))
      have h1 : q i (f (e i * b)) = q i (f b) := by rw [map_mul, map_mul, hqe, one_mul]
      rw [← h1, h0, map_zero]⟩
  have hg' (i) (b : B) : Ideal.Quotient.mk _ (g i b) = q i (f b) := congr($(hg i) b)
  -- recombine
  let Φ : C →ₐ[R] ∀ i, C ⧸ K i := AlgHom.pi fun i ↦ Ideal.Quotient.mkₐ R (K i)
  have hΦ : Function.Bijective Φ := hc.bijective_pi
  let Φe := AlgEquiv.ofBijective Φ hΦ
  let G : B →ₐ[R] ∀ i, C ⧸ K i := AlgHom.pi g
  refine ⟨Φe.symm.toAlgHom.comp G, AlgHom.ext fun b ↦ ?_⟩
  set y := Φe.symm (G b)
  have hy (i) : Ideal.Quotient.mk (K i) y = g i b := by
    have : Φ y = G b := Φe.apply_symm_apply (G b)
    exact congr_fun this i
  set z := Ideal.Quotient.mk J y - f b
  have hz (i) : Ideal.Quotient.mk J (c i) * z = 0 := by
    have hqz : q i z = 0 := by
      rw [map_sub, hq, hy, hg', sub_self]
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective z
    rw [← hw, hq, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hqz
    obtain ⟨w', hw', hww'⟩ := hqz
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hww'
    obtain ⟨t, ht⟩ := hww'
    have hcw : c i * w = c i * w' := by
      have : c i * (w' - w) = 0 := by
        rw [← ht, mul_left_comm, mul_sub, mul_one, (hc.idem i).eq, sub_self, mul_zero]
      linear_combination -this
    rw [← hw, ← map_mul, hcw, Ideal.Quotient.eq_zero_iff_mem]
    exact J.mul_mem_left _ hw'
  have : z = 0 := by
    have hsum : (∑ i, Ideal.Quotient.mk J (c i)) * z = 0 := by
      rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ ↦ hz i
    rwa [← map_sum, hc.complete, map_one, one_mul] at hsum
  simpa [z, sub_eq_zero] using this

end Maximal

section Localization

variable {R : Type u} {B : Type u} [CommRing R] [CommRing B] [Algebra R B]

/-- The lifting property of `B` at a maximal ideal `P` is the lifting property of the local ring
`B_P`, since `B ⧸ Pⁿ ≅ B_P ⧸ P_Pⁿ`. -/
theorem adicFormallySmooth_localization_atPrime_iff (P : Ideal B) [P.IsMaximal] :
    AdicFormallySmooth R (maximalIdeal (Localization.AtPrime P)) ↔ AdicFormallySmooth R P := by
  let φ : B →ₐ[R] Localization.AtPrime P := IsScalarTower.toAlgHom R B _
  let e (n : ℕ) := IsLocalization.AtPrime.equivQuotMaximalIdealPow P (Localization.AtPrime P) n
  have he (n : ℕ) (x : B) : e n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (φ x) :=
    IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk P _ n x
  have hsurj (n : ℕ) : Function.Surjective ((Ideal.Quotient.mk
      (maximalIdeal (Localization.AtPrime P) ^ n)).comp (φ : B →+* Localization.AtPrime P)) := by
    intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((e n).symm y)
    refine ⟨x, ?_⟩
    rw [RingHom.comp_apply]
    change Ideal.Quotient.mk _ (φ x) = y
    rw [← he, hx, AlgEquiv.apply_symm_apply]
  have hker (n : ℕ) : (maximalIdeal (Localization.AtPrime P) ^ n).comap φ = P ^ n := by
    ext x
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← he, map_eq_zero_iff _ (e n).injective,
      Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨AdicFormallySmooth.of_quotientPowEquiv φ hsurj hker,
    AdicFormallySmooth.of_quotientPowEquiv' φ hsurj hker⟩

end Localization

section Main

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
  [IsLocalHom (algebraMap A B)]

/-- The completion of `A` for its maximal ideal. -/
local notation "Â" => AdicCompletion (maximalIdeal A) A

/-- The completion of `B` for its maximal ideal. -/
local notation "B̂" => AdicCompletion (maximalIdeal B) B

attribute [local instance] completionAlgebra

section LocalComponents

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (A' : Type u) [CommRing A'] [Algebra A A'] [IsLocalRing A'] [Module.Finite A A']

variable {A B}

omit [IsNoetherianRing A] [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
  [IsLocalRing A'] in
/-- The local components of `A' ⊗[A] B` are noetherian. -/
lemma isNoetherianRing_localization_tensorProduct (P : Ideal (A' ⊗[A] B)) [P.IsMaximal] :
    IsNoetherianRing (Localization.AtPrime P) := by
  have := finite_tensorProduct_right A A' B
  have : IsNoetherianRing (A' ⊗[A] B) := IsNoetherianRing.of_finite B _
  exact IsLocalization.isNoetherianRing P.primeCompl _ inferInstance

attribute [local instance] isNoetherianRing_localization_tensorProduct
  isLocalHom_algebraMap_localization finite_residueField_localization

omit [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalHom (algebraMap A B)]
  [IsLocalRing A'] in
/-- III.1.4 (i), (ii), for the lifting property and any local rings `A`, `B`: if `A'` is finite
and local over `A`, then `A' ⊗ B` is formally smooth over `A'` for the topology of `𝔫` if and only
if its local components are formally smooth over `A'`. -/
theorem adicFormallySmooth_tensorProduct_iff :
    AdicFormallySmooth A'
        ((maximalIdeal B).map (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B)) ↔
      ∀ (P : Ideal (A' ⊗[A] B)) [P.IsMaximal],
        AdicFormallySmooth A' (maximalIdeal (Localization.AtPrime P)) := by
  have := finite_tensorProduct_right A A' B
  have hart : IsArtinianRing ((A' ⊗[A] B) ⧸
      (maximalIdeal B).map (algebraMap B (A' ⊗[A] B))) := isArtinianRing_quotient_map_maximalIdeal
  refine ⟨fun h P _ ↦ ?_, fun h ↦ ?_⟩
  · rw [adicFormallySmooth_localization_atPrime_iff]
    exact h.mono (map_maximalIdeal_le_of_isMaximal A' P)
  · change AdicFormallySmooth A' ((maximalIdeal B).map (algebraMap B (A' ⊗[A] B)))
    exact AdicFormallySmooth.of_forall_isMaximal fun P hP _ ↦
      (adicFormallySmooth_localization_atPrime_iff P).mp (h P)

/-- III.1.4 (i): let `A → B` be a local homomorphism of noetherian local rings with finite residue
extension, and `A'` a finite local `A`-algebra. If `B` is formally smooth over `A` (III.1.1, a
condition on the completions), then the local components of `A' ⊗[A] B` (its localizations at its
maximal ideals) are formally smooth over `A'`. -/
theorem formallySmoothLocal_completion_localization [Module.Finite A (ResidueField B)]
    (h : FormallySmoothLocal Â B̂) (P : Ideal (A' ⊗[A] B)) [P.IsMaximal] :
    FormallySmoothLocal (AdicCompletion (maximalIdeal A') A')
      (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)) := by
  have : IsNoetherianRing A' := IsNoetherianRing.of_finite A A'
  rw [formallySmoothLocal_completion_iff] at h ⊢
  exact (adicFormallySmooth_tensorProduct_iff A').mp (h.baseChange A') P

/-- III.1.4 (ii): let `A → B` be a local homomorphism of noetherian local rings with finite residue
extension, and `A'` a finite free local `A`-algebra. If the local components of `A' ⊗[A] B` are
formally smooth over `A'` (III.1.1, a condition on the completions), then `B` is formally smooth
over `A`. -/
theorem formallySmoothLocal_completion_of_localization [Module.Finite A (ResidueField B)]
    [Module.Free A A']
    (h : ∀ (P : Ideal (A' ⊗[A] B)) [P.IsMaximal],
      FormallySmoothLocal (AdicCompletion (maximalIdeal A') A')
        (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P))) :
    FormallySmoothLocal Â B̂ := by
  have : IsNoetherianRing A' := IsNoetherianRing.of_finite A A'
  rw [formallySmoothLocal_completion_iff]
  refine AdicFormallySmooth.of_baseChange_of_free A'
    ((adicFormallySmooth_tensorProduct_iff A').mpr fun P _ ↦ ?_)
  rw [← formallySmoothLocal_completion_iff]
  exact h P

end LocalComponents

section Trivial

omit [IsNoetherianRing A] in
/-- If the residue extension of `B` over `A` is trivial, then so is that of `B̂` over `Â`. -/
lemma exists_sub_mem_maximalIdeal_completion
    (htriv : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) (y : B̂) :
    ∃ x : Â, y - algebraMap Â B̂ x ∈ maximalIdeal B̂ := by
  obtain ⟨b, hb⟩ := surjective_algebraMap_completion B 1 (Ideal.Quotient.mk _ y)
  rw [RingHom.comp_apply, Ideal.Quotient.eq, pow_one] at hb
  obtain ⟨a, ha⟩ := htriv b
  refine ⟨algebraMap A Â a, ?_⟩
  have hab : algebraMap Â B̂ (algebraMap A Â a) = algebraMap B B̂ (algebraMap A B a) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have h1 : algebraMap B B̂ (b - algebraMap A B a) ∈ maximalIdeal B̂ := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.mem_map_of_mem _ ha
  rw [map_sub] at h1
  have : y - algebraMap B B̂ (algebraMap A B a) =
      (algebraMap B B̂ b - algebraMap B B̂ (algebraMap A B a)) - (algebraMap B B̂ b - y) := by ring
  rw [hab, this]
  exact sub_mem h1 hb

variable {A B}

/-- III.1.5: let `A → B` be a local homomorphism of noetherian local rings with trivial residue
extension. Then `B` is formally smooth over `A` if and only if `B̂` is isomorphic to a power series
ring over `Â`. -/
theorem formallySmoothLocal_completion_iff_exists_algEquiv
    (htriv : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) :
    FormallySmoothLocal Â B̂ ↔ ∃ n, Nonempty (B̂ ≃ₐ[Â] MvPowerSeries (Fin n) Â) :=
  formallySmoothLocal_iff_exists_algEquiv (exists_sub_mem_maximalIdeal_completion A B htriv)

end Trivial

section ResidueTrivial

variable {A B}

attribute [local instance] isNoetherianRing_localization_tensorProduct
  isLocalHom_algebraMap_localization finite_residueField_localization

/-- III.1.6, for a given `A'`: let `A → B` be a local homomorphism of noetherian local rings with
finite residue extension, and `A'` a finite local `A`-algebra such that the residue extensions of
`A' ⊗[A] B` over `A'` are trivial. If `B` is formally smooth over `A`, then the completions of the
local components of `A' ⊗[A] B` are power series rings over the completion of `A'`. -/
theorem exists_algEquiv_completion_localization_of_residue_trivial
    [Module.Finite A (ResidueField B)] (h : FormallySmoothLocal Â B̂) (A' : Type u) [CommRing A']
    [Algebra A A'] [IsLocalRing A'] [Module.Finite A A'] (P : Ideal (A' ⊗[A] B)) [P.IsMaximal]
    (hA' : ∀ x : A' ⊗[A] B, ∃ a' : A', x - algebraMap A' (A' ⊗[A] B) a' ∈ P) :
    ∃ n, Nonempty (AdicCompletion (maximalIdeal (Localization.AtPrime P))
        (Localization.AtPrime P) ≃ₐ[AdicCompletion (maximalIdeal A') A']
      MvPowerSeries (Fin n) (AdicCompletion (maximalIdeal A') A')) := by
  have : IsNoetherianRing A' := IsNoetherianRing.of_finite A A'
  refine (formallySmoothLocal_completion_iff_exists_algEquiv fun y ↦ ?_).mp
    (formallySmoothLocal_completion_localization A' h P)
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal P (Localization.AtPrime P)).symm
      (Ideal.Quotient.mk _ y))
  rw [RingEquiv.eq_symm_apply, IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk,
    Ideal.Quotient.eq] at hx
  obtain ⟨a', ha'⟩ := hA' x
  refine ⟨a', ?_⟩
  have h1 : algebraMap (A' ⊗[A] B) (Localization.AtPrime P)
      (x - algebraMap A' (A' ⊗[A] B) a') ∈ maximalIdeal (Localization.AtPrime P) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
    exact Ideal.mem_map_of_mem _ ha'
  rw [map_sub, ← IsScalarTower.algebraMap_apply] at h1
  have h2 := sub_mem h1 hx
  rwa [sub_sub_sub_cancel_left] at h2

/-- III.1.6: if `B` is formally smooth over `A` (local homomorphism of noetherian local rings,
finite residue extension), there is a finite free local `A`-algebra `A'` such that the completions
of the local components of `A' ⊗[A] B` are power series rings over the completion of `A'`. SGA
writes these completions as the local components of the completion of `A' ⊗[A] B`. -/
theorem exists_algEquiv_completion_localization [Module.Finite A (ResidueField B)]
    (h : FormallySmoothLocal Â B̂) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : IsLocalRing A')
      (_ : Module.Finite A A'), Module.Free A A' ∧ ∀ (P : Ideal (A' ⊗[A] B)) [P.IsMaximal],
        ∃ n, Nonempty (AdicCompletion (maximalIdeal (Localization.AtPrime P))
            (Localization.AtPrime P) ≃ₐ[AdicCompletion (maximalIdeal A') A']
          MvPowerSeries (Fin n) (AdicCompletion (maximalIdeal A') A')) := by
  obtain ⟨A', _, _, _, _, _, hA'⟩ := exists_finite_free_residue_trivial (A := A) (B := B)
  exact ⟨A', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun P _ ↦ exists_algEquiv_completion_localization_of_residue_trivial h A' P (hA' P ‹_›)⟩

end ResidueTrivial

section ClosedFibre

attribute [local instance] Algebra.TensorProduct.rightAlgebra

omit [IsNoetherianRing A] [IsNoetherianRing B] in
/-- The closed fibre `B / 𝔪B = k ⊗[A] B` is a local ring. -/
lemma isLocalRing_closedFibre : IsLocalRing (ResidueField A ⊗[A] B) := by
  have : Nontrivial (ResidueField A ⊗[A] B) := RingHom.domain_nontrivial
    (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A (ResidueField A) (ResidueField B))
      (IsScalarTower.toAlgHom A B (ResidueField B)) fun _ _ ↦ Commute.all _ _ :
        ResidueField A ⊗[A] B →+* ResidueField B)
  exact .of_surjective'
    (Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B).toRingHom
    (Algebra.TensorProduct.includeRight_surjective _ residue_surjective)

omit [IsNoetherianRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] in
/-- The closed fibre `B / 𝔪B = k ⊗[A] B` is noetherian. -/
lemma isNoetherianRing_closedFibre : IsNoetherianRing (ResidueField A ⊗[A] B) :=
  isNoetherianRing_of_surjective B _
    (Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B).toRingHom
    (Algebra.TensorProduct.includeRight_surjective _ residue_surjective)

attribute [local instance] isLocalRing_closedFibre isNoetherianRing_closedFibre

omit [IsNoetherianRing A] [IsNoetherianRing B] in
/-- The maximal ideal of the closed fibre `k ⊗[A] B` is generated by the maximal ideal of `B`. -/
lemma map_maximalIdeal_closedFibre :
    (maximalIdeal B).map
        (Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B) =
      maximalIdeal (ResidueField A ⊗[A] B) := by
  have hs : Function.Surjective
      (Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B) :=
    Algebra.TensorProduct.includeRight_surjective _ residue_surjective
  have hc : (maximalIdeal (ResidueField A ⊗[A] B)).comap
      (Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B) = maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ hs)
  rw [← hc]
  exact Ideal.map_comap_of_surjective _ hs _

omit [IsNoetherianRing A] [IsNoetherianRing B] in
/-- The residue field `k` maps to the closed fibre by a local homomorphism. -/
lemma isLocalHom_closedFibre :
    IsLocalHom (algebraMap (ResidueField A) (ResidueField A ⊗[A] B)) :=
  ⟨fun a ha ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, map_zero] at ha
    exact not_isUnit_zero ha⟩

omit [IsNoetherianRing A] [IsNoetherianRing B] in
/-- The residue extension of the closed fibre over `k` is finite if that of `B` over `A` is. -/
lemma finite_residueField_closedFibre [Module.Finite A (ResidueField B)] :
    Module.Finite (ResidueField A) (ResidueField (ResidueField A ⊗[A] B)) := by
  have hs : Function.Surjective
      (Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B) :=
    Algebra.TensorProduct.includeRight_surjective _ residue_surjective
  let r : B →ₐ[A] ResidueField (ResidueField A ⊗[A] B) :=
    (IsScalarTower.toAlgHom A (ResidueField A ⊗[A] B) _).comp Algebra.TensorProduct.includeRight
  have hrs : Function.Surjective r := residue_surjective.comp hs
  have hr : maximalIdeal B ≤ RingHom.ker r := by
    intro x hx
    rw [RingHom.mem_ker]
    change residue _ ((Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B) x) = 0
    rw [residue_eq_zero_iff, ← map_maximalIdeal_closedFibre]
    exact Ideal.mem_map_of_mem _ hx
  have : Module.Finite A (B ⧸ maximalIdeal B) := ‹Module.Finite A (ResidueField B)›
  have hfin : Module.Finite A (ResidueField (ResidueField A ⊗[A] B)) :=
    Module.Finite.of_surjective (Ideal.Quotient.liftₐ (maximalIdeal B) r hr).toLinearMap
      fun y ↦ by
        obtain ⟨b, rfl⟩ := hrs y
        exact ⟨Ideal.Quotient.mk _ b, rfl⟩
  exact Module.Finite.of_restrictScalars_finite A _ _

/-- If the closed fibre of `B` over `A` has the lifting property over the residue field, then so
does the closed fibre of `B̂` over `Â`. -/
theorem adicFormallySmooth_closedFibre_completion
    (h : AdicFormallySmooth (ResidueField A) ((maximalIdeal B).map
      (Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B))) :
    AdicFormallySmooth (ResidueField Â) ((maximalIdeal B̂).map
      (Algebra.TensorProduct.includeRight : B̂ →ₐ[Â] ResidueField Â ⊗[Â] B̂)) := by
  intro C _ _ J hJ f ⟨n, hn⟩
  obtain ⟨m, hm⟩ := hJ
  let ρ : ResidueField A →+* ResidueField Â := ResidueField.map (algebraMap A Â)
  let : Algebra (ResidueField A) C := ((algebraMap (ResidueField Â) C).comp ρ).toAlgebra
  let : Algebra A C := ((algebraMap (ResidueField A) C).comp (residue A)).toAlgebra
  have : IsScalarTower A (ResidueField A) C := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra Â C := ((algebraMap (ResidueField Â) C).comp (residue Â)).toAlgebra
  have : IsScalarTower Â (ResidueField Â) C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A Â C := IsScalarTower.of_algebraMap_eq fun a ↦ rfl
  have hC0 (x : Â) (hx : x ∈ maximalIdeal Â) : algebraMap Â C x = 0 := by
    change algebraMap (ResidueField Â) C (residue Â x) = 0
    rw [(residue_eq_zero_iff x).mpr hx, map_zero]
  -- the restriction of `f` to `B̂`, and then to `B`
  let f₁ : B̂ →ₐ[Â] C ⧸ J := (f.restrictScalars Â).comp Algebra.TensorProduct.includeRight
  let f₂ : B →ₐ[A] C ⧸ J := (f₁.restrictScalars A).comp (IsScalarTower.toAlgHom A B B̂)
  let f₀ : ResidueField A ⊗[A] B →ₐ[ResidueField A] C ⧸ J :=
    Algebra.TensorProduct.lift (Algebra.ofId (ResidueField A) _) f₂ fun _ _ ↦ Commute.all _ _
  have hf₀ (b : B) : f₀ (1 ⊗ₜ b) = f₁ (algebraMap B B̂ b) := by
    simp only [f₀, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hf₁ (y : B̂) (hy : y ∈ maximalIdeal B̂ ^ n) : f₁ y = 0 := by
    refine RingHom.mem_ker.mp (hn ?_)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hy
  have hBn (k : ℕ) (b : B) (hb : b ∈ maximalIdeal B ^ k) :
      algebraMap B B̂ b ∈ maximalIdeal B̂ ^ k := by
    rwa [← comap_maximalIdeal_pow_completion B k, Ideal.mem_comap] at hb
  obtain ⟨g₀, hg₀⟩ := h J ⟨m, hm⟩ f₀ ⟨n, by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change f₀ (1 ⊗ₜ b) = 0
    rw [hf₀, hf₁ _ (hBn n b hb)]⟩
  let g : B →ₐ[A] C := (g₀.restrictScalars A).comp Algebra.TensorProduct.includeRight
  have hg (b : B) : Ideal.Quotient.mk J (g b) = f₁ (algebraMap B B̂ b) := by
    rw [← hf₀]
    exact congr($hg₀ (1 ⊗ₜ b))
  -- `g` kills a power of the maximal ideal, so it extends to `B̂`
  have hgJ : (maximalIdeal B ^ n).map g ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, hg, hf₁ _ (hBn n b hb)]
  set N := n * (m + 1) + 1
  have hgN : maximalIdeal B ^ N ≤ RingHom.ker g := by
    refine (Ideal.pow_le_pow_right (Nat.le_succ _)).trans ?_
    rw [← Ideal.map_eq_bot_iff_le_ker, pow_mul, Ideal.map_pow, eq_bot_iff]
    refine (Ideal.pow_right_mono hgJ (m + 1)).trans ?_
    rw [pow_succ, hm, Ideal.zero_eq_bot, Ideal.bot_mul]
  let gN : B ⧸ maximalIdeal B ^ N →+* C := Ideal.Quotient.lift _ (g : B →+* C) fun b hb ↦ hgN hb
  let ĝ : B̂ →+* C := gN.comp (AdicCompletion.evalₐ (maximalIdeal B) N : B̂ →+* _)
  have hĝ (b : B) : ĝ (algebraMap B B̂ b) = g b := by
    simp only [ĝ, RingHom.comp_apply, RingHom.coe_coe, AdicCompletion.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of]
    rfl
  have hĝ0 (y : B̂) (hy : y ∈ maximalIdeal B̂ ^ N) : ĝ y = 0 := by
    rw [AdicCompletion.maximalIdeal_eq_map, ← SGA.SGA1.ExposeIV.ker_evalₐ_eq_pow _
      (maximalIdeal B).fg_of_isNoetherianRing N, RingHom.mem_ker] at hy
    change gN (AdicCompletion.evalₐ (maximalIdeal B) N y) = 0
    rw [hy, map_zero]
  -- it is `Â`-linear
  have hĝA (x : Â) : ĝ (algebraMap Â B̂ x) = algebraMap Â C x := by
    obtain ⟨a, ha⟩ := surjective_algebraMap_completion A N (Ideal.Quotient.mk _ x)
    rw [RingHom.comp_apply, Ideal.Quotient.eq] at ha
    have h1 : algebraMap Â B̂ (algebraMap A Â a - x) ∈ maximalIdeal B̂ ^ N := by
      have : (maximalIdeal Â ^ N).map (algebraMap Â B̂) ≤ maximalIdeal B̂ ^ N := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (map_maximalIdeal_completion_le A B) N
      exact this (Ideal.mem_map_of_mem _ ha)
    have h2 : algebraMap Â C (algebraMap A Â a - x) = 0 :=
      hC0 _ (Ideal.pow_le_self (Nat.succ_ne_zero _) ha)
    have h3 : ĝ (algebraMap Â B̂ x) = ĝ (algebraMap Â B̂ (algebraMap A Â a)) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub, ← neg_sub, map_neg, map_neg, hĝ0 _ h1, neg_zero]
    have h4 : algebraMap Â C x = algebraMap Â C (algebraMap A Â a) := by
      rw [← sub_eq_zero, ← map_sub, ← neg_sub, map_neg, h2, neg_zero]
    rw [h3, h4, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B B̂, hĝ,
      g.commutes, ← IsScalarTower.algebraMap_apply]
  let ĝ' : B̂ →ₐ[Â] C := { ĝ with commutes' := hĝA }
  let G : ResidueField Â ⊗[Â] B̂ →ₐ[ResidueField Â] C :=
    Algebra.TensorProduct.lift (Algebra.ofId (ResidueField Â) C) ĝ' fun _ _ ↦ Commute.all _ _
  refine ⟨G, Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun y ↦ ?_)⟩
  change Ideal.Quotient.mk J (G (1 ⊗ₜ y)) = f₁ y
  have hG : G (1 ⊗ₜ y) = ĝ y := by
    simp only [G, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  obtain ⟨b, hb⟩ := surjective_algebraMap_completion B N (Ideal.Quotient.mk _ y)
  rw [RingHom.comp_apply, Ideal.Quotient.eq] at hb
  have hle : maximalIdeal B̂ ^ N ≤ maximalIdeal B̂ ^ n := Ideal.pow_le_pow_right
    ((Nat.le_mul_of_pos_right n m.succ_pos).trans (Nat.le_succ _))
  have h3 : ĝ y = ĝ (algebraMap B B̂ b) := by
    rw [← sub_eq_zero, ← map_sub, ← neg_sub, map_neg, hĝ0 _ hb, neg_zero]
  have h4 : f₁ y = f₁ (algebraMap B B̂ b) := by
    rw [← sub_eq_zero, ← map_sub, ← neg_sub, map_neg, hf₁ _ (hle hb), neg_zero]
  rw [hG, h3, h4, hĝ, hg]

/-- III.1.7, for the lifting property: let `A → B` be a local homomorphism of noetherian local rings
with finite residue extension. Then `B` is formally smooth over `A` if and only if `B` is flat over
`A` and `B / 𝔪B = k ⊗[A] B` has the lifting property III.2.1 (iii) over `k`. -/
theorem adicFormallySmooth_iff_flat_and_closedFibre [Module.Finite A (ResidueField B)] :
    AdicFormallySmooth A (maximalIdeal B) ↔ Module.Flat A B ∧
      AdicFormallySmooth (ResidueField A) (maximalIdeal (ResidueField A ⊗[A] B)) := by
  rw [← map_maximalIdeal_closedFibre]
  refine ⟨fun h ↦ ⟨?_, h.baseChange _⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · exact flat_of_formallySmoothLocal_completion A B
      ((formallySmoothLocal_completion_iff A B).mpr h)
  · have := finite_residueField_completion A B
    have hle : (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B :=
      Ideal.map_le_iff_le_comap.mpr fun a ha ↦ Ideal.mem_comap.mpr (map_nonunit _ a ha)
    have hflat : Module.Flat Â B̂ := SGA.SGA1.ExposeIV.flat_completion_of_flat (M := B)
      (maximalIdeal A) (maximalIdeal B) hle (completionRingHom A B) (evalₐ_completionRingHom A B)
    exact (formallySmoothLocal_completion_iff A B).mp
      (formallySmoothLocal_of_flat_of_fiber (adicFormallySmooth_closedFibre_completion A B h))

attribute [local instance] isLocalHom_closedFibre

/-- III.1.7: let `A → B` be a local homomorphism of noetherian local rings with finite residue
extension. Then `B` is formally smooth over `A` if and only if `B` is flat over `A` and `B / 𝔪B`
(written `k ⊗[A] B`) is formally smooth over `k`. Both formal smoothness conditions are those of
III.1.1, on completions. -/
theorem formallySmoothLocal_completion_iff_flat_and_fiber [Module.Finite A (ResidueField B)] :
    FormallySmoothLocal Â B̂ ↔ Module.Flat A B ∧
      FormallySmoothLocal (AdicCompletion (maximalIdeal (ResidueField A)) (ResidueField A))
        (AdicCompletion (maximalIdeal (ResidueField A ⊗[A] B)) (ResidueField A ⊗[A] B)) := by
  have := finite_residueField_closedFibre A B
  rw [formallySmoothLocal_completion_iff, formallySmoothLocal_completion_iff,
    adicFormallySmooth_iff_flat_and_closedFibre]

end ClosedFibre

end Main

end SGA.SGA1.ExposeIII
