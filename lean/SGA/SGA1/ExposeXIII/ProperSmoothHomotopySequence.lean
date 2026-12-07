/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1FiniteFibres
import SGA.SGA1.ExposeXIII.HomotopySequenceSemidirect
import SGA.SGA1.ExposeXIII.LocalAsphericitySmooth
import SGA.SGA1.ExposeXIII.ProperHomotopySequence
import SGA.SGA1.ExposeXIII.ZeroAcyclicFlat

/-!
# SGA 1, Exposé XIII, 4.4, second part

Let `S` be a connected locally noetherian scheme, and `f : X ⟶ S` a proper and smooth morphism, with connected geometric fibres and a section. Let `L` be the set of the primes
which are invertible on `S`. Then the sequence `1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact (`properSmoothHomotopyExactSequence`).

This is XIII 4.3. Its hypotheses hold: smooth morphisms are locally `1`-aspherical (SGA 4 XV 2.1), proper morphisms are cohomologically proper (XIII 1.4), flat morphisms with
connected geometric fibres are `0`-acyclic, and `H¹(X_s, C)` is finite (X.2.12).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (isSheaf_locConstGroup)

namespace SGA.SGA1.ExposeXIII

/-- A smooth morphism is locally `1`-aspherical for the primes invertible on the base. -/
theorem isLocallyOneAspherical_of_smooth_base {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] : IsLocallyOneAspherical (primesInvertibleOn S) f :=
  (localAsphericitySmoothStatement f).isLocallyAcyclicFor

/-- **XIII 4.4, second part**: let `f : X ⟶ S` be proper and smooth, with connected geometric fibres and a section, and `S` connected and locally noetherian. Let `L` be the set
of the primes which are invertible on `S`. For every geometric point `s` of `S` (with values in an algebraically closed field) and every geometric point `a` of `X_s`, the
sequence `1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact. SGA does not suppose that `S` is locally noetherian, and supposes `f` of finite presentation. -/
theorem properSmoothHomotopyExactSequence : ProperSmoothHomotopyExactSequenceStatement.{u} := by
  intro X S f _ _ _ _ _ o ho Ω₀ _ _ s Ω _ _ a
  have hconn : ConnectedSpace ↥(pullback f s) := GeometricallyConnected.geometrically_connectedSpace s _ _ (IsPullback.of_hasPullback f s)
  refine isProLShortExact_of_section_of_isLocallyNoetherian isZeroAcyclic_of_geometricallyConnected (isLocallyOneAspherical_of_smooth_base f) ho
    (fun C _ hC => ?_) (fun C _ hC Ω' _ _ ξ => ?_) s a
  · have hfin : Finite C := hC.1
    exact isCohomologicallyProperLEOneGroup_of_isProper (𝟙 S) f (isSheaf_locConstGroup X C) (isIndFiniteGroup_locConstGroup (C := C) X)
  · have hfin : Finite C := hC.1
    exact finite_fibre_directImageR1_of_isProper f C Ω' ξ

/-- **XIII 4.5** for proper and smooth `f`: with the hypotheses of `properSmoothHomotopyExactSequence`, if `a` lies on the section, then `π'₁(X, a)` is the semidirect product of
`π₁^L(X_s, a)` by `π₁(S, a)`, and the action is given by the section. -/
theorem exists_semidirectProduct_of_isProper_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f] [GeometricallyConnected f] [IsLocallyNoetherian S]
    [ConnectedSpace S] {o : S ⟶ X} (ho : o ≫ f = 𝟙 S) {Ω₀ : Type u} [Field Ω₀] [IsAlgClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (a : Spec (.of Ω) ⟶ pullback f s) (ha : ((a ≫ pullback.fst f s) ≫ f) ≫ o = a ≫ pullback.fst f s) :
    ∃ (hex : IsProLShortExact (primesInvertibleOn S) (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)))
      (w : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) →* FundamentalGroup (a ≫ pullback.fst f s)),
      (FundamentalGroup.map f (a ≫ pullback.fst f s)).comp w = MonoidHom.id _ ∧
      w.range = ((ExposeV.FEt.fiberCongr Ω ha).conjAut.toMonoidHom.comp (FundamentalGroup.map o ((a ≫ pullback.fst f s) ≫ f))).range ∧
      ∃ (φ : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) →* MulAut (ProLQuotient (primesInvertibleOn S) (FundamentalGroup a)))
        (e : ProLQuotient (primesInvertibleOn S) (FundamentalGroup a) ⋊[φ] FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) ≃*
          PrimeQuotient (primesInvertibleOn S) (FundamentalGroup.map f (a ≫ pullback.fst f s))),
        (∀ y, e (SemidirectProduct.inl y) = proLToPrimeQuotient (primesInvertibleOn S) (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f _)
          (FundamentalGroup.continuous_map _ _) hex.1.1 y) ∧
        ∀ c, e (SemidirectProduct.inr c) = QuotientGroup.mk (w c) := by
  have hex := properSmoothHomotopyExactSequence f o ho Ω₀ s Ω a
  have hsub : ExposeIX.Submersive f := inferInstance
  have hX : ConnectedSpace X := ExposeIX.connectedSpace_of_submersive f
  obtain ⟨w, hw, hr, φ, e, h₁, h₂⟩ := exists_semidirectProduct_of_section_fundamentalGroup ho s a ha hex
  exact ⟨hex, w, hw, hr, φ, e, h₁, h₂⟩

end SGA.SGA1.ExposeXIII
