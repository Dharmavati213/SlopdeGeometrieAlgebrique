/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXV.AsphericalMorphisms

/-!
# SGA 4 XVI 1.5, second half, for sheaves of sets and of groups

Let `k ⊂ K` be separably closed fields, and `L` the set of the primes which are invertible in `k`. Then `Spec K → Spec k` is universally `1`-aspherical for `L`: for every
`k`-scheme `X`, the morphism `X_K → X` is `1`-aspherical for `L` (`isOneAsphericalMorphism_fieldExtension`). The first half of XVI 1.5 is
`isUniversallyLocallyOneAspherical_of_perfectField`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup
open SGA.SGA4.ExposeXV

namespace SGA.SGA4.ExposeXVI

/-- **XVI.1.5**, second half, for sheaves of sets and of groups: let `k ⊂ K` be separably closed fields, and `X` a scheme over `k`. Then `X_K ⟶ X` is `1`-aspherical for the
set of the primes which are invertible in `k`. As `X` is any scheme over `k`, this says that `Spec K ⟶ Spec k` is universally `1`-aspherical. -/
theorem isOneAsphericalMorphism_fieldExtension {k K : Type u} [Field k] [IsSepClosed k] [Field K] [IsSepClosed K] [Algebra k K] {X X' : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} {h : X' ⟶ X} {f' : X' ⟶ Spec (.of K)} (hsq : IsPullback h f' f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    IsOneAsphericalMorphism (primesInvertibleOn (Spec (.of k))) h := by
  intro U U' e _ e' h' hU F hF hL
  have h₁ : IsPullback h' (e' ≫ f') (e ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k K))) := hU.flip.paste_vert hsq
  exact ⟨restrictsBijectively_of_isSepClosed h₁ _, bijective_H1_of_isSepClosed h₁ hF hL⟩

end SGA.SGA4.ExposeXVI
