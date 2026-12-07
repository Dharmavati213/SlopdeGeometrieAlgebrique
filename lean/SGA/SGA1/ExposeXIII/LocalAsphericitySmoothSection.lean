/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.TrivialIdempotents
import SGA.SGA1.ExposeXIII.AffineLinePrimeToP
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothStrict
import SGA.SGA1.ExposeXIII.ProLQuotient
import SGA.SGA1.ExposeXIII.SchemeFundamentalGroup

/-!
# Coverings with sections, and the maximal pro-`L` quotient of the fundamental group

Let `S` be a normal domain, not necessarily noetherian. Suppose that the integral closure of `S` in every Galois extension of its fraction field, with group an
`L`-group, has a section over `S` as soon as it is étale over `S`. Then `π₁^L` of `Spec S` is trivial (`subsingleton_proLQuotient_of_forall_section`).
-/

universe u

open scoped TensorProduct
open CategoryTheory PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.CohomologyAux

namespace SGA.SGA1.ExposeXIII

/-- Let `A` be étale over a normal domain `S` with fraction field `Q`, with no idempotents except `0` and `1`. Then `Q ⊗ A` is a field. -/
theorem isField_tensorProduct_of_etale {S A : Type u} [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [CommRing A] [Nontrivial A] [Algebra S A]
    [Algebra.Etale S A] (hA : TrivialIdempotents A) (Q : Type u) [Field Q] [Algebra S Q] [IsFractionRing S Q] : IsField (Q ⊗[S] A) := by
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[S] Q ⊗[S] A) :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective S Q)
  have hnt : Nontrivial (Q ⊗[S] A) := hinj.nontrivial
  have hfin : Module.Finite Q (Q ⊗[S] A) := Algebra.FormallyUnramified.finite_of_free Q _
  have hart : IsArtinianRing (Q ⊗[S] A) := IsArtinianRing.of_finite Q _
  have hred : IsReduced (Q ⊗[S] A) := Algebra.FormallyUnramified.isReduced_of_field Q _
  have hic : IsIntegrallyClosedIn A (A ⊗[S] Q) := ExposeI.isIntegrallyClosedIn_tensor_fractionRing Q
  let c : Q ⊗[S] A ≃ₐ[S] A ⊗[S] Q := Algebra.TensorProduct.comm S Q A
  have hloc : IsLocalRing (Q ⊗[S] A) := by
    refine isLocalRing_of_trivialIdempotents fun e he => ?_
    have he' : IsIdempotentElem (c e) := he.map c
    have hint : IsIntegral A (c e) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (by simp), ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, sq, he'.eq, sub_self]
    obtain ⟨a, ha⟩ := hic.isIntegral_iff.1 hint
    have hca : c (Algebra.TensorProduct.includeRight a) = algebraMap A (A ⊗[S] Q) a := Algebra.TensorProduct.comm_tmul _ _ _
    have hae : (Algebra.TensorProduct.includeRight : A →ₐ[S] Q ⊗[S] A) a = e := c.injective (by rw [hca, ha])
    have hid : IsIdempotentElem a := hinj (by rw [map_mul, hae, he.eq])
    rcases hA a hid with rfl | rfl
    · exact Or.inl (by rw [← hae, map_zero])
    · exact Or.inr (by rw [← hae, map_one])
  exact IsArtinianRing.isField_of_isReduced_of_isLocalRing _

/-- Let `S` be a normal domain with fraction field `Q`. Suppose that the integral closure of `S` in any finite Galois extension of `Q` with group an `L`-group has a section
over `S`, if it is étale over `S`. Then the maximal pro-`L` quotient of the fundamental group of `Spec S` is trivial, at every geometric point. -/
theorem subsingleton_proLQuotient_of_forall_section {S : Type u} [CommRing S] [IsDomain S] [IsIntegrallyClosed S] (L : Set ℕ) (Q : Type u) [Field Q]
    [Algebra S Q] [IsFractionRing S Q]
    (h : ∀ (Ω : Type u) [Field Ω] [Algebra Q Ω] [FiniteDimensional Q Ω] [IsGalois Q Ω] [Algebra S Ω] [IsScalarTower S Q Ω]
      [Algebra.Etale S (integralClosure S Ω)], IsLGroup L Gal(Ω/Q) → ∃ φ : integralClosure S Ω →+* S, ∀ r, φ (algebraMap S _ r) = r)
    (Ω' : Type u) [Field Ω'] [IsSepClosed Ω'] (z : Spec (.of Ω') ⟶ Spec (.of S)) : Subsingleton (ProLQuotient L (FundamentalGroup z)) := by
  let := ExposeV.algebraOfPoint (CommRingCat.of S) Ω' z
  let F := ExposeV.fiberFunctor S Ω'
  -- open normal subgroups of `L`-index
  have key : ∀ (N : Subgroup (Aut F)) [N.Normal], IsOpen (N : Set (Aut F)) → IsLIndex L N → N = ⊤ := by
    intro N _ ho hL
    obtain ⟨X, hXc, hXg, hcard⟩ := exists_isGalois_card_fiber_eq_index F N ho
    let A := X.unop
    have hconn : ConnectedSpace (PrimeSpectrum A.obj) := (ExposeV.isConnected_op_iff_connectedSpace S A).mp hXc
    have hnt : Nontrivial A.obj := by
      obtain ⟨p⟩ : Nonempty (PrimeSpectrum A.obj) := inferInstance
      exact p.nontrivial
    have hidem : TrivialIdempotents A.obj := fun e he => by
      rcases isClopen_iff.1 (PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩) with h1 | h1
      · left
        have h2 : IsNilpotent e := (PrimeSpectrum.basicOpen_eq_bot_iff e).1 (TopologicalSpace.Opens.ext h1)
        exact he.eq_zero_of_isNilpotent h2
      · right
        have h2 : IsUnit e := by
          by_contra hno
          obtain ⟨P, hP, heP⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hno)
          have h3 : (⟨P, hP.isPrime⟩ : PrimeSpectrum A.obj) ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A.obj)) := h1 ▸ Set.mem_univ _
          exact h3 heP
        exact h2.mul_left_cancel (by rw [he.eq, mul_one])
    obtain ⟨x⟩ := nonempty_fiber_of_isConnected F X
    have hAut : Nat.card (A.obj ≃ₐ[S] A.obj) = N.index := by
      rw [← Nat.card_congr (autOpEquivAlgEquiv A), Nat.card_congr (evaluationEquivOfIsGalois F X x), hcard]
    -- the field
    obtain ⟨Ω, _, _, ⟨e⟩⟩ : ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra Q Ω), Nonempty (Q ⊗[S] A.obj ≃ₐ[Q] Ω) :=
      ⟨Q ⊗[S] A.obj, (isField_tensorProduct_of_etale hidem Q).toField, inferInstance, ⟨AlgEquiv.refl⟩⟩
    have hAf : Module.Finite S A.obj := inferInstance
    have hfd : FiniteDimensional Q Ω := Module.Finite.equiv e.toLinearEquiv
    have hrank : Module.finrank Q Ω = N.index := by
      rw [← e.toLinearEquiv.finrank_eq]
      have h1 := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := Q) (M := Q ⊗[S] A.obj)) default
      rw [Module.rankAtStalk_baseChange] at h1
      have h2 := ExposeV.card_fiber_eq_rankAtStalk S Ω' A (PrimeSpectrum.comap (algebraMap S Q) default)
      rw [h1] at h2
      exact_mod_cast h2.symm.trans hcard
    let : Algebra S Ω := ((algebraMap Q Ω).comp (algebraMap S Q)).toAlgebra
    have : IsScalarTower S Q Ω := .of_algebraMap_eq fun _ => rfl
    let ι : A.obj →ₐ[S] Ω := (e.toAlgHom.restrictScalars S).comp Algebra.TensorProduct.includeRight
    have hι : Function.Injective ι := e.injective.comp (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective S Q))
    have hdomA : IsDomain A.obj := hι.isDomain ι.toRingHom
    have hicA : IsIntegrallyClosed A.obj := ExposeI.isIntegrallyClosed_of_etale (A := S)
    -- the automorphisms
    let θ : (A.obj ≃ₐ[S] A.obj) → Gal(Ω/Q) := fun σ => (e.symm.trans (Algebra.TensorProduct.congr AlgEquiv.refl σ)).trans e
    have hθι : ∀ σ a, θ σ (ι a) = ι (σ a) := fun σ a => by
      change e (Algebra.TensorProduct.congr AlgEquiv.refl σ (e.symm (e ((1 : Q) ⊗ₜ a)))) = e ((1 : Q) ⊗ₜ σ a)
      rw [AlgEquiv.symm_apply_apply]
      rfl
    have hθ : Function.Injective θ := fun σ σ' hσ => AlgEquiv.ext fun a => hι (by rw [← hθι, ← hθι, hσ])
    have hcardle : Module.finrank Q Ω ≤ Nat.card Gal(Ω/Q) := by
      rw [hrank, ← hAut]
      exact Nat.card_le_card_of_injective θ hθ
    have hcardeq : Nat.card Gal(Ω/Q) = Module.finrank Q Ω := le_antisymm (by
      rw [Nat.card_eq_fintype_card]
      exact AlgEquiv.card_le) hcardle
    have hgal : IsGalois Q Ω := IsGalois.of_card_aut_eq_finrank Q Ω hcardeq
    -- the integral closure
    have hint : ∀ ω : Ω, IsIntegral S ω ↔ ω ∈ ι.range := by
      intro ω
      constructor
      · intro hω
        have hic : IsIntegrallyClosedIn A.obj (A.obj ⊗[S] Q) := ExposeI.isIntegrallyClosedIn_tensor_fractionRing Q
        let c : Ω ≃ₐ[S] A.obj ⊗[S] Q := (e.symm.restrictScalars S).trans (Algebra.TensorProduct.comm S Q A.obj)
        have h1 : IsIntegral A.obj (c ω) := (hω.map c).tower_top
        obtain ⟨a, ha⟩ := hic.isIntegral_iff.1 h1
        refine ⟨a, c.injective ?_⟩
        rw [← ha]
        change Algebra.TensorProduct.comm S Q A.obj (e.symm (e ((1 : Q) ⊗ₜ a))) = _
        rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.comm_tmul]
        rfl
      · rintro ⟨a, rfl⟩
        exact (Algebra.IsIntegral.isIntegral (R := S) a).map ι
    let ε : A.obj ≃ₐ[S] integralClosure S Ω := AlgEquiv.ofBijective (ι.codRestrict (integralClosure S Ω) fun a => (hint _).2 ⟨a, rfl⟩)
      ⟨fun a a' haa => hι (congrArg Subtype.val haa), fun w => by
        obtain ⟨a, ha⟩ := (hint w).1 w.2
        exact ⟨a, Subtype.ext ha⟩⟩
    have hEt : Algebra.Etale S (integralClosure S Ω) := Algebra.Etale.of_equiv ε
    -- the section
    have hLG : IsLGroup L Gal(Ω/Q) := ⟨inferInstance, fun p hp hd => hL.2 p hp (by rwa [hcardeq, hrank] at hd)⟩
    obtain ⟨φ, hφ⟩ := h Ω hLG
    let s : A.obj →+* S := φ.comp (ε : A.obj →+* integralClosure S Ω)
    have hs : ∀ r : S, s (algebraMap S A.obj r) = r := fun r => by
      change φ (ε (algebraMap S A.obj r)) = r
      rw [ε.commutes, hφ]
    have hsinj : Function.Injective s := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      by_contra ha0
      obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := S) a
      obtain ⟨r, hr, hr0⟩ := (Algebra.IsIntegral.isIntegral (R := S) a).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha0)
      obtain ⟨b, hb⟩ := hr0
      have h1 := hs r
      rw [hb, map_mul, ha, zero_mul] at h1
      exact hr h1.symm
    have hone : ∀ σ : A.obj ≃ₐ[S] A.obj, σ = 1 := fun σ => AlgEquiv.ext fun a => by
      have h1 : a = algebraMap S A.obj (s a) := hsinj (by rw [hs])
      rw [h1, AlgEquiv.commutes, AlgEquiv.commutes]
    have hcard1 : N.index = 1 := by
      rw [← hAut]
      have : Subsingleton (A.obj ≃ₐ[S] A.obj) := ⟨fun σ σ' => by rw [hone σ, hone σ']⟩
      exact Nat.card_of_subsingleton 1
    exact Subgroup.index_eq_one.mp hcard1
  have htop : proLKernel L (Aut F) = ⊤ := eq_top_iff.mpr fun σ _ => mem_proLKernel.mpr fun N hN ho hL => by
    have := key N ho hL
    rw [this]
    trivial
  -- transport to the fundamental group
  let ψ := ExposeV.autContinuousMulEquiv (ExposeV.specEquivalence (CommRingCat.of S)).inverse (ExposeV.FEt.fiberSpecIso (CommRingCat.of S) Ω' z).symm
  have h1 : proLKernel L (Aut F) ≤ (proLKernel L (ExposeV.etaleFundamentalGroup Ω' z)).comap ψ.toMonoidHom := proLKernel_le_comap _ ψ.toMonoidHom ψ.continuous
  rw [htop, top_le_iff] at h1
  have h2 : proLKernel L (FundamentalGroup z) = ⊤ := by
    refine eq_top_iff.mpr fun γ _ => ?_
    have h3 : ψ.symm γ ∈ (proLKernel L (ExposeV.etaleFundamentalGroup Ω' z)).comap ψ.toMonoidHom := by
      rw [h1]
      trivial
    rw [Subgroup.mem_comap] at h3
    convert h3
    exact (ψ.apply_symm_apply γ).symm
  exact QuotientGroup.subsingleton_iff.2 h2

end SGA.SGA1.ExposeXIII
