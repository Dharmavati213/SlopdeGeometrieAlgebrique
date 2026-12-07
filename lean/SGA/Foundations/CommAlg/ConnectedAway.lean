/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Connectedness of a principal open subset and of a finite covering

* `PrimeSpectrum.connectedSpace_of_isLocalization_away`: if `Spec D` is connected and all local
  rings of `D` are domains, then `Spec D[1/g]` is connected for every nonzerodivisor `g`.
* `ConnectedSpace.of_isOpenMap_of_isClosedMap`: a space over a connected space, by an open and
  closed map with one connected fibre, is connected.
-/

open TopologicalSpace

/-- A space over a connected space `Y`, by a continuous, open and closed map one of whose fibres is
connected, is connected. -/
theorem ConnectedSpace.of_isOpenMap_of_isClosedMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ConnectedSpace Y] {φ : X → Y} (ho : IsOpenMap φ) (hc : IsClosedMap φ)
    {η : Y} (hη : IsConnected (φ ⁻¹' {η})) : ConnectedSpace X := by
  have key : ∀ s : Set X, IsClopen s → s.Nonempty → (φ ⁻¹' {η} ∩ s).Nonempty := by
    intro s hs hne
    have h : φ '' s = Set.univ := IsClopen.eq_univ ⟨hc s hs.1, ho s hs.2⟩ (hne.image φ)
    obtain ⟨x, hx, rfl⟩ := h ▸ Set.mem_univ η
    exact ⟨x, rfl, hx⟩
  have : PreconnectedSpace X := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    rcases s.eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · refine Or.inr (Set.compl_empty_iff.1 (Set.not_nonempty_iff_eq_empty.1 fun h' ↦ ?_))
      obtain ⟨x, hx, hx'⟩ := key sᶜ hs.compl h'
      exact hx' (hη.isPreconnected.subset_isClopen hs (key s hs h) hx)
  exact { toNonempty := ⟨hη.nonempty.some⟩ }

namespace PrimeSpectrum

/-- The spectrum of a nontrivial ring whose only idempotents are `0` and `1` is connected. -/
theorem connectedSpace_of_forall_isIdempotentElem {R : Type*} [CommRing R] [Nontrivial R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : ConnectedSpace (PrimeSpectrum R) := by
  have : PreconnectedSpace (PrimeSpectrum R) := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    obtain ⟨⟨e, he⟩, h'⟩ := (isIdempotentElemEquivClopens (R := R)).surjective ⟨s, hs⟩
    have h'' : (basicOpen e : Set (PrimeSpectrum R)) = s := congr_arg Clopens.carrier h'
    rw [← h'']
    rcases h e he with he' | he' <;> simp [he']
  exact { toNonempty := inferInstance }

/-- The only idempotents of a ring with connected spectrum are `0` and `1`. -/
theorem eq_zero_or_one_of_isIdempotentElem_of_connected {R : Type*} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hs : IsClopen (basicOpen e : Set (PrimeSpectrum R)) :=
    (isIdempotentElemEquivClopens (R := R) ⟨e, he⟩).isClopen
  rcases _root_.isClopen_iff.1 hs with h | h
  · refine Or.inl ?_
    have h' : isIdempotentElemEquivClopens (R := R) ⟨e, he⟩ =
        isIdempotentElemEquivClopens ⟨0, .zero⟩ := Clopens.ext (by
      rw [coe_isIdempotentElemEquivClopens_apply, coe_isIdempotentElemEquivClopens_apply, h]
      simp)
    exact congr_arg Subtype.val ((isIdempotentElemEquivClopens (R := R)).injective h')
  · refine Or.inr ?_
    have h' : isIdempotentElemEquivClopens (R := R) ⟨e, he⟩ =
        isIdempotentElemEquivClopens ⟨1, .one⟩ := Clopens.ext (by
      rw [coe_isIdempotentElemEquivClopens_apply, coe_isIdempotentElemEquivClopens_apply, h]
      simp)
    exact congr_arg Subtype.val ((isIdempotentElemEquivClopens (R := R)).injective h')

/-- If `Spec D` is connected and the local rings of `D` are domains, then `Spec D[1/g]` is connected
for every nonzerodivisor `g` of `D`: an idempotent of `D[1/g]` lies in `D`, since it does so near
each point. -/
theorem connectedSpace_of_isLocalization_away {D : Type*} [CommRing D]
    [ConnectedSpace (PrimeSpectrum D)]
    (hD : ∀ (q : Ideal D) [q.IsPrime], IsDomain (Localization.AtPrime q)) {g : D}
    (hg : g ∈ nonZeroDivisors D) (E : Type*) [CommRing E] [Algebra D E]
    [IsLocalization.Away g E] : ConnectedSpace (PrimeSpectrum E) := by
  have : Nontrivial D := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    have : IsEmpty (PrimeSpectrum D) := inferInstance
    exact this.false (Classical.arbitrary (PrimeSpectrum D))
  have hinj : Function.Injective (algebraMap D E) :=
    IsLocalization.injective E (Submonoid.powers_le.2 hg)
  have : Nontrivial E := hinj.nontrivial
  refine connectedSpace_of_forall_isIdempotentElem fun e he ↦ ?_
  -- the elements `d` with `d e ∈ D` form an ideal, which is not contained in any maximal ideal
  let J : Ideal D :=
    (LinearMap.range (Algebra.linearMap D E)).comap (LinearMap.toSpanSingleton D E e)
  have hJ (d : D) : d ∈ J ↔ ∃ c, algebraMap D E c = algebraMap D E d * e := by
    rw [← Algebra.smul_def]
    exact Iff.rfl
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj g e
  have hu : IsUnit (algebraMap D E g) := IsLocalization.Away.algebraMap_isUnit g
  -- an element of `D` killing `a` kills `e`, if it kills it in a localization
  have key : ∀ (e' : E) (a' : D), e' * algebraMap D E g ^ k = algebraMap D E a' →
      ∀ s : D, s * a' = 0 → algebraMap D E s * e' = 0 := by
    intro e' a' h s hs
    have h' : algebraMap D E s * e' * algebraMap D E g ^ k = 0 := by
      rw [mul_assoc, h, ← map_mul, hs, map_zero]
    exact (hu.pow k).mul_left_eq_zero.1 h'
  have hJtop : J = ⊤ := by
    by_contra hJ'
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ'
    have := hD m
    let L := Localization.AtPrime m
    let F := FractionRing L
    have hgL : algebraMap D L g ≠ 0 := by
      intro h
      obtain ⟨⟨s, hs⟩, hsg⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl L g).1 h
      have : s = 0 := (mem_nonZeroDivisors_iff.1 hg).2 s hsg
      exact hs (this ▸ m.zero_mem)
    have hgF : IsUnit (algebraMap D F g) := by
      rw [IsScalarTower.algebraMap_apply D L F]
      exact IsUnit.mk0 _ (by simpa using hgL)
    let φ : E →+* F := IsLocalization.Away.lift g hgF
    have hφ (d : D) : φ (algebraMap D E d) = algebraMap D F d := IsLocalization.Away.lift_eq g hgF d
    -- if `φ e' = 0` then `e'` is killed by an element outside `m`
    have hzero : ∀ (e' : E) (a' : D), e' * algebraMap D E g ^ k = algebraMap D E a' → φ e' = 0 →
        ∃ s ∉ m, algebraMap D E s * e' = 0 := by
      intro e' a' h h'
      have h₁ : algebraMap D F a' = 0 := by rw [← hφ, ← h, map_mul, h', zero_mul]
      have h₂ : algebraMap D L a' = 0 := by
        rw [IsScalarTower.algebraMap_apply D L F] at h₁
        simpa using h₁
      obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl L a').1 h₂
      exact ⟨s, hs, key e' a' h s hsa⟩
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (he.map φ) with h | h
    · obtain ⟨s, hs, hse⟩ := hzero e a ha h
      exact hs (hJm ((hJ s).2 ⟨0, by rw [map_zero, hse]⟩))
    · obtain ⟨s, hs, hse⟩ := hzero (1 - e) (g ^ k - a) (by
        rw [sub_mul, ha, one_mul, map_sub, map_pow]) (by rw [map_sub, map_one, h, sub_self])
      rw [mul_sub, mul_one, sub_eq_zero] at hse
      exact hs (hJm ((hJ s).2 ⟨s, hse⟩))
  obtain ⟨c, hc⟩ := (hJ 1).1 (hJtop ▸ Submodule.mem_top)
  rw [map_one, one_mul] at hc
  have hc' : IsIdempotentElem c := hinj (by rw [map_mul, hc, he])
  rcases eq_zero_or_one_of_isIdempotentElem_of_connected hc' with rfl | rfl
  · exact Or.inl (by rw [← hc, map_zero])
  · exact Or.inr (by rw [← hc, map_one])

end PrimeSpectrum
