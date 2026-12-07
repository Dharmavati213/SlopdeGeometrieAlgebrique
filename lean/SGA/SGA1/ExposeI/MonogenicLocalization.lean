/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeI.StandardEtale

/-!
# SGA 1, Exposé I, I.7.9–I.7.10: the two lemmas of the proof of I.7.6

SGA proves the local structure theorem I.7.6 from two lemmas about a finite algebra `B` over a
ring `A` and a maximal ideal `𝔫` of `B`.

* I.7.9 (`bijective_localRingHom_adjoin_singleton`): if `A` is local, `u ∈ B` lies in every
  maximal ideal of `B` other than `𝔫` but not in `𝔫`, and the image of `u` generates
  `B_𝔫/𝔪B_𝔫`, then `A[u]_{𝔫 ∩ A[u]} → B_𝔫` is an isomorphism. SGA does not state `u ∉ 𝔫`, but
  its proof uses it, and the lemma is false without it (see the docstring).
* I.7.10 (`exists_monic_aeval_eq_zero_and_aeval_derivative_notMem`): if `B = A[u]` is unramified
  over `A` at a prime `𝔫`, then `u` is a root of a monic `F ∈ A[t]` with `F'(u) ∉ 𝔫`. SGA
  reduces to the fibre over the closed point of a local ring `A`; the proof here goes through
  `Ω¹_{B/A} = B dt / (G'(u) dt, G(u) = 0)` and works over any ring `A` and at any prime.
-/

universe u

namespace SGA.SGA1.ExposeI

open Algebra Polynomial TensorProduct KaehlerDifferential IsLocalRing

section Localization

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- I.7.9, first step of the proof: if `B` is integral over `A` and `u ∈ B` lies in every maximal
ideal of `B` except `𝔫`, then `𝔫` is the only prime of `B` over `𝔫 ∩ A[u]`. -/
theorem primesOver_under_adjoin_singleton [Algebra.IsIntegral A B] (n : Ideal B) [n.IsMaximal]
    {u : B} (hun : u ∉ n) (hu : ∀ n' : Ideal B, n'.IsMaximal → n' ≠ n → u ∈ n') :
    (n.under (Algebra.adjoin A {u})).primesOver B = {n} := by
  set S' := Algebra.adjoin A {u}
  have : Algebra.IsIntegral S' B := Algebra.IsIntegral.tower_top A
  have : (n.under S').IsMaximal := Ideal.IsMaximal.of_isMaximal_liesOver n (n.under S')
  refine Set.ext fun q ↦ ⟨fun ⟨hq, hqn⟩ ↦ ?_, fun e ↦ ?_⟩
  · by_contra hne
    have hqmax : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q (n.under S')
    have h : (⟨u, Algebra.self_mem_adjoin_singleton A u⟩ : S') ∈ q.under S' := hu q hqmax hne
    rw [← q.over_def (n.under S')] at h
    exact hun h
  · rw [Set.mem_singleton_iff] at e
    subst e
    exact ⟨inferInstance, ⟨rfl⟩⟩

/-- I.7.9: let `A` be a local ring with maximal ideal `𝔪`, `B` a finite `A`-algebra, `𝔫` a maximal
ideal of `B` and `u ∈ B` an element that lies in every maximal ideal of `B` other than `𝔫`, does
not lie in `𝔫`, and whose image generates the algebra `B_𝔫/𝔪B_𝔫`. Put `B' = A[u]` and
`𝔫' = 𝔫 ∩ B'`. Then `B'_{𝔫'} → B_𝔫` is an isomorphism.

Differences from SGA: "generates `B_𝔫/𝔪B_𝔫` as an algebra over `k = A/𝔪`" is stated as
generation as an `A`-algebra, which is the same thing. The hypothesis `u ∉ 𝔫` is not in SGA's
statement; SGA's proof uses it ("`𝔮` does not contain `u`"), and without it the lemma fails: for
`A = k` a field, `B = k[x]/(x²) × k[y]/(y³)`, `𝔫 = (x) × k[y]/(y³)` and `u = (x, y)`, the map
`B'_{𝔫'} = k[t]/(t³) → B_𝔫 = k[x]/(x²)` is not injective. -/
theorem bijective_localRingHom_adjoin_singleton [IsLocalRing A] [Module.Finite A B]
    (n : Ideal B) [n.IsMaximal] {u : B} (hun : u ∉ n)
    (hu : ∀ n' : Ideal B, n'.IsMaximal → n' ≠ n → u ∈ n')
    (hgen : Algebra.adjoin A {Ideal.Quotient.mk
      ((maximalIdeal A).map (algebraMap A (Localization.AtPrime n)))
      (algebraMap B (Localization.AtPrime n) u)} = ⊤) :
    Function.Bijective (Localization.localRingHom (n.under (Algebra.adjoin A {u})) n
      (algebraMap (Algebra.adjoin A {u}) B) rfl) := by
  set S' := Algebra.adjoin A {u}
  set Q' := n.under S'
  set Bn := Localization.AtPrime n
  set I := (maximalIdeal A).map (algebraMap A Bn)
  have hprimes : Q'.primesOver B = {n} := primesOver_under_adjoin_singleton n hun hu
  have : Module.Finite S' B := .of_restrictScalars_finite A _ _
  refine ⟨Localization.localRingHom_injective_of_primesOver_eq_singleton hprimes, ?_⟩
  let := Localization.AtPrime.algebraOfLiesOver Q' n
  have := Localization.finite_of_primesOver_eq_singleton hprimes
  have htower (y : S') : algebraMap (Localization.AtPrime Q') Bn (algebraMap S' _ y) =
      algebraMap S' Bn y :=
    (Localization.localRingHom_to_map Q' n (algebraMap S' B) rfl y).trans
      (IsScalarTower.algebraMap_apply S' B Bn y).symm
  -- `𝔪 B_𝔫 ⊆ 𝔫' B_𝔫`, since `𝔫'` lies over `𝔪`
  have hI : I ≤ (maximalIdeal (Localization.AtPrime Q')).map (algebraMap _ Bn) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have hn : n.under A = maximalIdeal A :=
      eq_maximalIdeal (Ideal.IsMaximal.of_isMaximal_liesOver n (n.under A))
    have h : algebraMap A Bn a = algebraMap (Localization.AtPrime Q') Bn
        (algebraMap S' _ (algebraMap A S' a)) := by
      rw [htower, ← IsScalarTower.algebraMap_apply]
    rw [Ideal.mem_comap, h]
    refine Ideal.mem_map_of_mem _ ?_
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q']
    change algebraMap S' B (algebraMap A S' a) ∈ n
    rw [← IsScalarTower.algebraMap_apply]
    exact hn.ge ha
  -- Nakayama: it suffices that `B_𝔫 = im(B'_{𝔫'}) + 𝔫' B_𝔫`
  change Function.Surjective (Algebra.linearMap (Localization.AtPrime Q') Bn)
  rw [← LinearMap.range_eq_top, ← top_le_iff]
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _)
  rintro x -
  let u' : S' := ⟨u, Algebra.self_mem_adjoin_singleton A u⟩
  have hx : Ideal.Quotient.mk I x ∈
      Algebra.adjoin A {Ideal.Quotient.mk I (algebraMap B Bn u)} := hgen ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, hp⟩ := hx
  have hp' : Ideal.Quotient.mk I (algebraMap S' Bn (aeval u' p)) = Ideal.Quotient.mk I x := by
    rw [← hp]
    exact (aeval_algHom_apply ((Ideal.Quotient.mkₐ A I).comp (IsScalarTower.toAlgHom A S' Bn))
      u' p).symm
  rw [Ideal.Quotient.eq] at hp'
  have hx' : x = algebraMap (Localization.AtPrime Q') Bn (algebraMap S' _ (aeval u' p)) -
      (algebraMap S' Bn (aeval u' p) - x) := by
    rw [htower]
    ring
  rw [hx']
  refine Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ?_)
  rw [Ideal.smul_top_eq_map]
  exact hI hp'

end Localization

section Monic

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- I.7.2, a complement: if `B` is generated over `A` by `u` and `x du = 0` in `Ω¹_{B/A}`, then
`x = G'(u)` for some `G ∈ A[t]` with `G(u) = 0`. -/
theorem exists_aeval_eq_zero_and_aeval_derivative_eq {u : B}
    (hsurj : Function.Surjective (aeval u : A[X] →ₐ[A] B)) {x : B} (hx : x • D A B u = 0) :
    ∃ G : A[X], aeval u G = 0 ∧ aeval u (derivative G) = x := by
  let : Algebra A[X] B := (aeval u).toRingHom.toAlgebra
  have : IsScalarTower A A[X] B := .of_algebraMap_eq fun a ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have halg : algebraMap A[X] B = (aeval u).toRingHom := rfl
  -- `x ⊗ dt` lies in the kernel of `B ⊗ Ω_{A[t]} → Ω_B`, i.e. in the image of `I/I²`
  have h0 : mapBaseChange A A[X] B (x ⊗ₜ D A A[X] X) = 0 := by
    rw [mapBaseChange_tmul, map_D, halg]
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] using hx
  obtain ⟨c, hc⟩ := (exact_kerCotangentToTensor_mapBaseChange A A[X] B hsurj _).mp h0
  obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ c
  rw [kerCotangentToTensor_toCotangent] at hc
  -- identify `B ⊗_{A[t]} Ω_{A[t]/A}` with `B` via the basis `dt`
  let ι : B ⊗[A[X]] Ω[A[X]⁄A] →ₗ[B] B :=
    (AlgebraTensorModule.rid A[X] B B).toLinearMap ∘ₗ
      (LinearEquiv.baseChange A[X] B _ _ (polynomialEquiv A)).toLinearMap
  have hι (b : B) (g : A[X]) : ι (b ⊗ₜ D A A[X] g) = aeval u (derivative g) * b := by
    simp [ι, polynomialEquiv_D, Algebra.smul_def, halg]
  have h := congr(ι $hc)
  rw [hι, hι, mul_one, derivative_X, map_one, one_mul] at h
  exact ⟨y.1, RingHom.mem_ker.mp y.2, h⟩

/-- I.7.10: let `B` be a finite `A`-algebra generated by an element `u`, and `𝔫` a prime of `B`
such that `B_𝔫` is unramified over `A`. Then there is a monic `F ∈ A[t]` with `F(u) = 0` and
`F'(u) ∉ 𝔫`. (SGA takes `𝔫` maximal.) -/
theorem exists_monic_aeval_eq_zero_and_aeval_derivative_notMem [Module.Finite A B] {u : B}
    (hu : Algebra.adjoin A {u} = ⊤) (q : Ideal B) [q.IsPrime] [Algebra.IsUnramifiedAt A q] :
    ∃ F : A[X], F.Monic ∧ aeval u F = 0 ∧ aeval u (derivative F) ∉ q := by
  have hsurj : Function.Surjective (aeval u : A[X] →ₐ[A] B) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact hu
  -- some `s ∉ 𝔫` kills `du`, and `s = G'(u)` with `G(u) = 0`
  have hq : (⟨q, ‹_›⟩ : PrimeSpectrum B) ∈ unramifiedLocus A B := ‹Algebra.IsUnramifiedAt A q›
  rw [unramifiedLocus_eq_compl_support, Set.mem_compl_iff, Module.notMem_support_iff'] at hq
  obtain ⟨s, hsq, hs⟩ := hq (D A B u)
  obtain ⟨G, hG, hG'⟩ := exists_aeval_eq_zero_and_aeval_derivative_eq hsurj hs
  -- make `G` monic by adding a high power of a monic polynomial killing `u`
  have : Nontrivial B := nontrivial_of_ne (0 : B) 1 fun h ↦
    ‹q.IsPrime›.ne_top ((Ideal.eq_top_iff_one q).mpr (h ▸ q.zero_mem))
  have hint : IsIntegral A u := Algebra.IsIntegral.isIntegral u
  have hM : (minpoly A u).Monic := minpoly.monic hint
  refine ⟨minpoly A u ^ (G.natDegree + 2) + G, ?_, by simp [hG], ?_⟩
  · refine (hM.pow _).add_of_left (degree_lt_degree ?_)
    rw [hM.natDegree_pow]
    have := minpoly.natDegree_pos hint
    nlinarith
  · rw [derivative_add, derivative_pow, map_add, hG']
    simpa using hsq

/-- I.7.1 and I.7.10: a finite `A`-algebra `B` generated by `u` is unramified at a prime `𝔫` iff
`u` is a root of a monic `F ∈ A[t]` with `F'(u) ∉ 𝔫`. -/
theorem isUnramifiedAt_iff_exists_monic_aeval_derivative_notMem [Module.Finite A B] {u : B}
    (hu : Algebra.adjoin A {u} = ⊤) (q : Ideal B) [q.IsPrime] :
    Algebra.IsUnramifiedAt A q ↔
      ∃ F : A[X], F.Monic ∧ aeval u F = 0 ∧ aeval u (derivative F) ∉ q :=
  ⟨fun _ ↦ exists_monic_aeval_eq_zero_and_aeval_derivative_notMem hu q,
    fun ⟨_, _, hF, hF'⟩ ↦ isUnramifiedAt_of_aeval_derivative_notMem hu hF q hF'⟩

end Monic

end SGA.SGA1.ExposeI
