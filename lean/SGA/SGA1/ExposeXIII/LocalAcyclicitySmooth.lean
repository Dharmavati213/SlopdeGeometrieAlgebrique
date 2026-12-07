/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicityFlatReduced
import SGA.Foundations.Etale.LocalAcyclicityMilnorOfBaseChange
import SGA.Foundations.Smooth.GeometricallyReduced
import SGA.SGA1.ExposeXIII.LocalAcyclicity

/-!
# SGA 4 XV 4.1, and SGA 4 XV 2.1 in degree `0`

The proof of XIII.3.3 uses two results of SGA 4 XV on local acyclicity, recorded in
`SGA.SGA1.ExposeXIII.LocalAcyclicity`:

* SGA 4 XV 4.1 (`LocalAcyclicityFlatReducedStatement`): a flat morphism locally of finite
  presentation with geometrically reduced fibres is universally locally `0`-acyclic, in the
  Milnor-fibre form of SGA 4 XV 1.11. We prove it
  (`SGA.SGA1.ExposeXIII.localAcyclicityFlatReducedStatement`) from its base-change form, which is
  Stacks 0EYS
  (`Scheme.Hom.isUniversallyZeroAcyclicBaseChange_of_flat_of_geometricallyReduced`,
  from Axiom's Stacks Project library), through the comparison of the two forms
  `AlgebraicGeometry.Scheme.Hom.IsUniversallyZeroAcyclicBaseChange.isUniversallyLocallyZeroAcyclic`.
  The Milnor fibres are connected at all geometric points `t̄`, not only the algebraic ones.
* SGA 4 XV 2.1 (`LocalAsphericitySmoothStatement`): a smooth morphism is universally locally
  `1`-aspherical for the primes invertible on the base. Its degree-`0` part follows from XV 4.1
  (`SGA.SGA1.ExposeXIII.isUniversallyLocallyZeroAcyclic_of_smooth`), and the statement is reduced
  to the triviality of the maximal pro-`L` quotients of the fundamental groups of the Milnor
  fibres (`SGA.SGA1.ExposeXIII.localAsphericitySmoothStatement_of_forall_subsingleton`). That
  non-abelian degree-`1` part is not proved: Axiom's Stacks Project library has the local
  acyclicity of smooth morphisms (Stacks 0GJQ) only for abelian coefficients `ℤ/n`, and the
  vanishing of `H¹(-, ℤ/ℓ)` for `ℓ ∈ L` does not kill the finite `L`-groups that are perfect.

We also record smooth base change in degree `0` for sheaves of sets (SGA 4 XVI 1.1), with no
hypothesis on the other morphism (`SGA.SGA1.ExposeXIII.isIso_etaleBaseChangeMap_of_smooth`; Stacks
0EYS), and the degree-`0` step of the proof of XIII.3.3 for flat morphisms with geometrically
reduced fibres (`SGA.SGA1.ExposeXIII.exists_isUniversallyLocallyZeroAcyclic_of_flat`).

## References

* [SGA 4, Exposé XV, 1.11, 2.1, 4.1; Exposé XVI, 1.1][sga4]
* [Stacks Project, Tag 0EYS](https://stacks.math.columbia.edu/tag/0EYS)
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXIII

/-- SGA 4 XV 4.1 (input of XIII.3.3 and, for `f` locally of finite presentation, of XIII.1.17): a
flat morphism locally of finite presentation with geometrically reduced fibres is universally
locally `0`-acyclic (Milnor-fibre form). Proved from the base-change form (Stacks 0EYS). -/
theorem localAcyclicityFlatReducedStatement : LocalAcyclicityFlatReducedStatement.{u} :=
  fun _ _ f _ _ _ ↦
    (Scheme.Hom.isUniversallyZeroAcyclicBaseChange_of_flat_of_geometricallyReduced
      f).isUniversallyLocallyZeroAcyclic

/-- SGA 4 XV 2.1 in degree `0`: a smooth morphism is universally locally `0`-acyclic (its Milnor
fibres, and those of its base changes, are nonempty and connected). The degree-`1` part,
`LocalAsphericitySmoothStatement`, is not proved. -/
theorem isUniversallyLocallyZeroAcyclic_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] :
    f.IsUniversallyLocallyZeroAcyclic :=
  localAcyclicityFlatReducedStatement f

/-- SGA 4 XV 2.1 reduced to its non-abelian degree-`1` part: since smooth morphisms are
universally locally `0`-acyclic (`isUniversallyLocallyZeroAcyclic_of_smooth`),
`LocalAsphericitySmoothStatement` holds as soon as, for every smooth `f : X ⟶ S`, the maximal
pro-`L` quotient (`L` the primes invertible on `S`) of the fundamental group of every Milnor fibre
of every base change of `f` is trivial, at every geometric point. -/
theorem localAsphericitySmoothStatement_of_forall_subsingleton
    (h : ∀ ⦃X S : Scheme.{u}⦄ (f : X ⟶ S) [Smooth f], f.IsUniversallyLocallyAcyclicFor
      fun Z ↦ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z),
        Subsingleton (ProLQuotient (primesInvertibleOn S) (FundamentalGroup z))) :
    LocalAsphericitySmoothStatement.{u} :=
  fun _ _ f _ _ _ g g' f' hsq Ω _ _ x K _ _ t ht ↦
    ⟨isUniversallyLocallyZeroAcyclic_of_smooth f g g' f' hsq Ω x K t ht,
      h f g g' f' hsq Ω x K t ht⟩

/-- SGA 4 XVI 1.1 in degree `0` (smooth base change for sheaves of sets): for a cartesian square
`X' = X ×_Y Y'` with `g : Y' ⟶ Y` smooth, the base change morphism `g^* f_* F ⟶ f'_* h^* F` is an
isomorphism for every étale sheaf of sets `F` on `X`. There is no hypothesis on `f` (SGA asks `f`
quasi-compact and quasi-separated); this is Stacks 0EYS. -/
theorem isIso_etaleBaseChangeMap_of_smooth {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} (hsq : IsPullback h f' f g) [Smooth g]
    (F : Sheaf X.smallEtaleTopology (Type u)) :
    IsIso ((Scheme.etaleBaseChangeMap hsq.w).app F) :=
  Scheme.isIso_etaleBaseChangeMap_of_flat_of_geometricallyReduced hsq.flip F

/-- XIII.3.3, the degree-`0` step of the proof ("`f` is universally locally `0`-acyclic"), for `f`
flat, locally of finite presentation, with geometrically reduced fibres, with `S₁ = S`. SGA reduces
to this case by generic flatness and generic separability after a radicial extension of `S`,
which are not formalized here. -/
theorem exists_isUniversallyLocallyZeroAcyclic_of_flat {X S : Scheme.{u}} [Nonempty S]
    (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] [GeometricallyReduced f] :
    ∃ S₁ : S.Opens, (S₁ : Set S).Nonempty ∧
      (pullback.snd f S₁.ι).IsUniversallyLocallyZeroAcyclic :=
  ⟨⊤, Set.univ_nonempty, (localAcyclicityFlatReducedStatement f).of_isPullback
    (IsPullback.of_hasPullback f (⊤ : S.Opens).ι)⟩

end SGA.SGA1.ExposeXIII
