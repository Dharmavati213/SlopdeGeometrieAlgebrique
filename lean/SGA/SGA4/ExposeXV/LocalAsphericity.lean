/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocalAsphericitySmooth

/-!
# SGA 4 XV 2.1 for sheaves of sets and of groups

Let `g : X ⟶ Y` be a smooth morphism, and `L` the set of the primes which are not residue characteristics of `X`. Then `g` is locally `0`-acyclic, and locally
`1`-aspherical for `L` (`isUniversallyLocallyOneAspherical_of_smooth`).

The proof is in `SGA.SGA1.ExposeXIII.LocalAsphericitySmooth*`. It is not the proof of SGA. SGA reduces to the affine line over an excellent henselian ring (2.5, 2.6, 3.1),
and uses Abhyankar's lemma, purity and 3.2. Here:

* the base is made noetherian by descending equations, so no excellent ring is needed;
* instead of Abhyankar's lemma, we add to the base a root of high order of an equation of the ramification;
* the induction is on the number of coordinates, and does not use that local acyclicity is transitive (1.13).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open SGA.SGA1.ExposeXIII

-- As in `SGA.Foundations.StrictLocalizationFunctorial`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXV

/-- XV.2.1 for sheaves of sets: a smooth morphism is locally `0`-acyclic. (SGA does not say "universally".) -/
theorem isUniversallyLocallyZeroAcyclic_of_smooth {X Y : Scheme.{u}} (g : X ⟶ Y) [Smooth g] : g.IsUniversallyLocallyZeroAcyclic :=
  SGA.SGA1.ExposeXIII.isUniversallyLocallyZeroAcyclic_of_smooth g

/-- **XV.2.1 for sheaves of groups**: a smooth morphism `g : X ⟶ Y` is locally `1`-aspherical for the set `L` of the primes which are not residue characteristics
of `X`. As in SGA, local asphericity is about the fibres of `X̃ ⟶ Ỹ` at the algebraic geometric points of `Ỹ` (XV.1.11, with 1.10 (i)), where `X̃`, `Ỹ` are the strict
localizations; `1`-aspherical means connected, with no nontrivial principal Galois covering whose group is an `L`-group. SGA does not say "universally": here it means
that the same holds for all base changes of `g`, for the same set `L`. -/
theorem isUniversallyLocallyOneAspherical_of_smooth {X Y : Scheme.{u}} (g : X ⟶ Y) [Smooth g] :
    IsUniversallyLocallyOneAspherical (primesInvertibleOn X) g := by
  intro Y' X' h h' g' hsq
  have hg' : Smooth g' := MorphismProperty.of_isPullback hsq ‹_›
  intro Ω _ _ ξ K _ _ t ht
  refine isOneAspherical_milnorFibre g' ξ t ht _ fun ℓ hℓ => ?_
  have h1 : IsUnit (ℓ : ξ.strictLocalization) := isUnit_natCast_strictLocalization h' ξ hℓ
  have h2 : IsLocalHom (strictLocalizationHom g' ξ).hom := isLocalHom_strictLocalizationHom g' ξ
  have h3 : IsUnit ((strictLocalizationHom g' ξ).hom (ℓ : (ξ ≫ g').strictLocalization)) := by
    rw [map_natCast]
    exact h1
  exact h2.map_nonunit _ h3

/-- XV.2.1 for `g` itself. -/
theorem isLocallyOneAspherical_of_smooth {X Y : Scheme.{u}} (g : X ⟶ Y) [Smooth g] : IsLocallyOneAspherical (primesInvertibleOn X) g :=
  (isUniversallyLocallyOneAspherical_of_smooth g).isLocallyAcyclicFor

/-- XV.2.5, for a strictly henselian ring `A` and any strictly henselian algebra in place of `A{t}`: let `A → B` be a local and flat homomorphism of strictly henselian
rings, such that every finite subset of `B` lies in the image of a smooth `A`-algebra over which `B` is flat (for `B = A{t}`, take the étale algebras over `A[t]`). Let `K` be
a separably closed field, algebraic over a residue field of `A`. If `B ⊗_A K` is connected (it is, for `B = A{t}`: XV.4.1), it is `1`-aspherical for the primes which are
invertible in `A`. In SGA the ring `A` is henselian, not strictly. -/
theorem isOneAspherical_geometricFibre {A B : Type u} [CommRing A] [CommRing B] [IsStrictlyHenselian A] [IsStrictlyHenselian B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hU : ∀ W : Finset B, ∃ (Y : Type u) (_ : CommRing Y) (_ : Algebra A Y) (_ : Algebra.Smooth A Y) (m : Y →ₐ[A] B),
      (m : Y →+* B).Flat ∧ ∀ w ∈ W, w ∈ Set.range m)
    {K : Type u} [Field K] [IsSepClosed K] [Algebra A K] (halg : ∀ z : K, ∃ p : Polynomial A, p.map (algebraMap A K) ≠ 0 ∧ Polynomial.aeval z p = 0)
    (hconn : ConnectedSpace (PrimeSpectrum (TensorProduct A B K))) :
    IsOneAspherical {ℓ | IsUnit (ℓ : A)} (Spec (.of (TensorProduct A B K))) :=
  isOneAspherical_spec_tensorProduct hU halg hconn _ fun _ h => h

end SGA.SGA4.ExposeXV
