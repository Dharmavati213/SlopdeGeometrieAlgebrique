/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.RegularLocus
import SGA.Foundations.CommAlg.MonicLocalization
import SGA.Foundations.CommAlg.StandardEtaleResidueField
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# SGA 3, Exposé XIV, 2.9, (C₂) ⇒ (C₁) and (C'₁) over an affine base

`exists_isCartanSubalgebra_monicLocalization`: under (C₂), `L` has a Cartan subalgebra locally for
the fpqc topology. The covering is `Spec A⟨X⟩ → Spec A` (`SGA.Foundations.MonicLocalization`,
faithfully flat), refined by basic open sets of `Spec A⟨X⟩`: all residue fields of `A⟨X⟩` are
infinite, so every fibre of `A⟨X⟩ ⊗ L` has a regular element, and 2.11 b) applies at every point.
(C₂) passes to `A⟨X⟩ ⊗ L` along the Lie isomorphisms `A'' ⊗_{A⟨X⟩} (A⟨X⟩ ⊗ L) ≅ A'' ⊗ L`; for this,
quasi-regular sections, regular sections and Cartan subalgebras are transported along isomorphisms
of Lie algebras (`IsQuasiRegular.map_lieEquiv`, `IsRegularSection.map_lieEquiv`,
`IsCartanSubalgebra.map_lieEquiv`).

Also **(C₂) ⇒ (C'₁)** (`exists_etale_isCartanSubalgebra`): every point `s` has an étale
neighbourhood `Spec B_h → Spec A` over which `L` has a Cartan subalgebra; if `k(s)` is finite, `B`
is a standard étale algebra with a large residue field over `s`
(`SGA.Foundations.exists_standardEtalePair_le_card`), so that the fibre has a regular element
(`LieAlgebra.exists_isRegular_of_finrank_le_card`). Both use
`exists_isCartanSubalgebra_away_baseChange`.
-/

universe u

open TensorProduct

namespace SGA.SGA3.ExposeXIV

section Transport

variable {A : Type u} [CommRing A] {L L' : Type u} [LieRing L] [LieAlgebra A L] [LieRing L']
  [LieAlgebra A L'] [Module.Finite A L] [Module.Finite A L']

/-- A Lie isomorphism maps quasi-regular sections to quasi-regular sections. -/
theorem IsQuasiRegular.map_lieEquiv (u : L ≃ₗ⁅A⁆ L') {a : L} (ha : IsQuasiRegular A a) :
    IsQuasiRegular A (u a) := fun p ↦
  (LieAlgebra.isRegular_lieEquiv_iff (lieEquivBaseChange p.asIdeal.ResidueField u)
    ((1 : p.asIdeal.ResidueField) ⊗ₜ[A] a)).2 (ha p)

/-- A Lie isomorphism maps Cartan subalgebras to Cartan subalgebras. -/
theorem IsCartanSubalgebra.map_lieEquiv
    (u : L ≃ₗ⁅A⁆ L') {D : LieSubalgebra A L} (hD : IsCartanSubalgebra A D) :
    IsCartanSubalgebra A (D.map u.toLieHom) := by
  obtain ⟨⟨π, hπ, hrange⟩, hfib⟩ := hD
  let e : L ≃ₗ[A] L' := u.toLinearEquiv
  refine ⟨⟨e.toLinearMap ∘ₗ π ∘ₗ e.symm.toLinearMap, ?_, ?_⟩, fun p ↦ ?_⟩
  · change (e.toLinearMap ∘ₗ π ∘ₗ e.symm.toLinearMap) * (e.toLinearMap ∘ₗ π ∘ₗ e.symm.toLinearMap) =
      e.toLinearMap ∘ₗ π ∘ₗ e.symm.toLinearMap
    refine LinearMap.ext fun x ↦ ?_
    change e (π (e.symm (e (π (e.symm x))))) = e (π (e.symm x))
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg e congr($(hπ.eq) (e.symm x))
  · rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, hrange]
    rfl
  · have h := IsCartanOverClosure.map_lieEquiv (lieEquivBaseChange p.asIdeal.ResidueField u)
      (hfib p)
    convert h using 1
    apply LieSubalgebra.toSubmodule_injective
    change ((D.toSubmodule.map (u.toLieHom : L →ₗ[A] L')).baseChange _) =
      (D.toSubmodule.baseChange _).map _
    rw [baseChange_map_submodule]
    rfl

/-- A Lie isomorphism maps regular sections to regular sections. -/
theorem IsRegularSection.map_lieEquiv
    (u : L ≃ₗ⁅A⁆ L') {a : L} (ha : IsRegularSection A a) : IsRegularSection A (u a) := by
  obtain ⟨hq, D, hD, haD⟩ := ha
  exact ⟨hq.map_lieEquiv u, D.map u.toLieHom, hD.map_lieEquiv u, ⟨a, haD, rfl⟩⟩

end Transport

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L]
  [Module.Finite A L] [Module.Projective A L]

/-- Under (C₂), for any `A`-algebra `B` and any point `Q` of `Spec B` at which the fibre of `B ⊗ L`
has a regular element, `B ⊗ L` has a Cartan subalgebra over some `D(h) ∋ Q`. -/
theorem exists_isCartanSubalgebra_away_baseChange
    (h0 : IsLocallyConstant fun s : PrimeSpectrum A ↦
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L))
    (hC2 : ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L),
      IsQuasiRegular A' a → IsRegularSection A' a)
    (B : Type u) [CommRing B] [Algebra A B] (Q : PrimeSpectrum B)
    {x : Q.asIdeal.ResidueField ⊗[B] (B ⊗[A] L)}
    (hx : LieAlgebra.IsRegular Q.asIdeal.ResidueField x) :
    ∃ h ∉ Q.asIdeal, ∃ D : LieSubalgebra (Localization.Away h)
        (Localization.Away h ⊗[B] (B ⊗[A] L)), IsCartanSubalgebra (Localization.Away h) D := by
  have h0B : IsLocallyConstant fun q : PrimeSpectrum B ↦
      LieAlgebra.rank q.asIdeal.ResidueField (q.asIdeal.ResidueField ⊗[B] (B ⊗[A] L)) := by
    convert h0.comp_continuous (PrimeSpectrum.continuous_comap (algebraMap A B)) using 1
    funext q
    exact rank_fibre_baseChange B q
  have hC2B (A'' : Type u) [CommRing A''] [Algebra B A''] (a : A'' ⊗[B] (B ⊗[A] L))
      (ha : IsQuasiRegular A'' a) : IsRegularSection A'' a := by
    let : Algebra A A'' := ((algebraMap B A'').comp (algebraMap A B)).toAlgebra
    have : IsScalarTower A B A'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let e := cancelBaseChangeLieEquiv A B A'' L
    have := (hC2 A'' (e a) (ha.map_lieEquiv e)).map_lieEquiv e.symm
    rwa [LieEquiv.symm_apply_apply] at this
  exact exists_isCartanSubalgebra_away h0B hC2B Q hx

/-- **XIV 2.9, (C₂) ⇒ (C₁)** over an affine base: under (C₂), `L` has a Cartan subalgebra locally
for the fpqc topology. Over the faithfully flat `A`-algebra `B = A⟨X⟩` (`A[X]` localized at the
monic polynomials), every point has a basic open neighbourhood `D(h)` over which `B ⊗ L` has a
Cartan subalgebra: the residue fields of `B` are infinite, so 2.11 b) applies at every point. -/
theorem exists_isCartanSubalgebra_monicLocalization
    (h0 : IsLocallyConstant fun s : PrimeSpectrum A ↦
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L))
    (hC2 : ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L),
      IsQuasiRegular A' a → IsRegularSection A' a)
    (Q : PrimeSpectrum (SGA.Foundations.MonicLocalization A)) :
    ∃ h ∉ Q.asIdeal, ∃ D : LieSubalgebra (Localization.Away h)
        (Localization.Away h ⊗[SGA.Foundations.MonicLocalization A]
          (SGA.Foundations.MonicLocalization A ⊗[A] L)),
      IsCartanSubalgebra (Localization.Away h) D := by
  have : Infinite Q.asIdeal.ResidueField :=
    SGA.Foundations.infinite_residueField_monicLocalization Q
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular (R := Q.asIdeal.ResidueField)
    (L := Q.asIdeal.ResidueField ⊗[SGA.Foundations.MonicLocalization A]
      (SGA.Foundations.MonicLocalization A ⊗[A] L))
  exact exists_isCartanSubalgebra_away_baseChange h0 hC2 _ Q hx


/-- **XIV 2.9, (C₂) ⇒ (C'₁)** over an affine base: under (C₂), `L` has a Cartan subalgebra locally
for the étale topology. For every point `s` there are an étale `A`-algebra `B`, a point `Q` of
`Spec B` over `s` and `h ∉ Q` such that `B_h ⊗ L` has a Cartan subalgebra. If `k(s)` is infinite,
`B = A`; otherwise `B` is a standard étale algebra with `k(Q)` large enough
(`SGA.Foundations.exists_standardEtalePair_le_card`) for the fibre to have a regular element. -/
theorem exists_etale_isCartanSubalgebra
    (h0 : IsLocallyConstant fun s : PrimeSpectrum A ↦
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L))
    (hC2 : ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L),
      IsQuasiRegular A' a → IsRegularSection A' a)
    (s : PrimeSpectrum A) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B), Algebra.Etale A B ∧
      ∃ Q : PrimeSpectrum B, Q.asIdeal.comap (algebraMap A B) = s.asIdeal ∧
        ∃ h ∉ Q.asIdeal, ∃ D : LieSubalgebra (Localization.Away h)
          (Localization.Away h ⊗[B] (B ⊗[A] L)), IsCartanSubalgebra (Localization.Away h) D := by
  by_cases hfin : Finite s.asIdeal.ResidueField
  · set N := Module.finrank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L)
    obtain ⟨P, Q, hQ, hN⟩ := SGA.Foundations.exists_standardEtalePair_le_card s N
    -- the fibre at `Q` has dimension `N`
    have hdim : Module.finrank Q.asIdeal.ResidueField
        (Q.asIdeal.ResidueField ⊗[P.Ring] (P.Ring ⊗[A] L)) = N := by
      have e1 := Module.rankAtStalk_eq (M := P.Ring ⊗[A] L) Q
      have e2 := Module.rankAtStalk_baseChange (R := A) (M := L) (S := P.Ring) Q
      have e3 := Module.rankAtStalk_eq (M := L) s
      have hQs : Q.comap (algebraMap A P.Ring) = s := PrimeSpectrum.ext hQ
      rw [hQs] at e2
      exact (e1.symm.trans e2).trans e3
    have hcard : (Module.finrank Q.asIdeal.ResidueField
        (Q.asIdeal.ResidueField ⊗[P.Ring] (P.Ring ⊗[A] L)) : Cardinal) ≤
        Cardinal.mk Q.asIdeal.ResidueField := by
      rw [hdim]
      by_cases hQfin : Finite Q.asIdeal.ResidueField
      · have := Fintype.ofFinite Q.asIdeal.ResidueField
        rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card]
        exact_mod_cast hN
      · have : Infinite Q.asIdeal.ResidueField := not_finite_iff_infinite.1 hQfin
        exact (Cardinal.natCast_lt_aleph0 (n := N)).le.trans (Cardinal.aleph0_le_mk _)
    obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular_of_finrank_le_card
      (R := Q.asIdeal.ResidueField) (Q.asIdeal.ResidueField ⊗[P.Ring] (P.Ring ⊗[A] L)) hcard
    obtain ⟨h, hh, D, hD⟩ := exists_isCartanSubalgebra_away_baseChange h0 hC2 P.Ring Q hx
    exact ⟨P.Ring, inferInstance, inferInstance, inferInstance, Q, hQ, h, hh, D, hD⟩
  · have : Infinite s.asIdeal.ResidueField := not_finite_iff_infinite.1 hfin
    obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular (R := s.asIdeal.ResidueField)
      (L := s.asIdeal.ResidueField ⊗[A] (A ⊗[A] L))
    obtain ⟨h, hh, D, hD⟩ := exists_isCartanSubalgebra_away_baseChange h0 hC2 A s hx
    exact ⟨A, inferInstance, inferInstance, inferInstance, s, by simp, h, hh, D, hD⟩

end SGA.SGA3.ExposeXIV
