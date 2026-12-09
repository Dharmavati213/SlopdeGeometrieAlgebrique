/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.CompactSupport

/-!
# SGA 4 XVII 5.1.16: the long exact sequence of an open subscheme and its closed complement

`exists_distTriang_derivedLowerShriekUnbounded_openClosed` (`CompactSupport`, Stacks 0GKP) gives an
exact triangle `Rg_!(K|_U) → Rf_! K → Rh_!(K|_Z) → Rg_!(K|_U)[1]`. Its cohomology sheaves form a long
exact sequence (`exists_exact_homologySequence_openClosed`):
`⋯ → Hⁿ Rg_!(K|_U) → Hⁿ Rf_! K → Hⁿ Rh_!(K|_Z) → Hⁿ⁺¹ Rg_!(K|_U) → Hⁿ⁺¹ Rf_! K → Hⁿ⁺¹ Rh_!(K|_Z)`.
The maps are those of the triangle; they are not identified with SGA's maps.
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVII

variable (Λ : Type r) [Ring Λ] {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f]
  (j : CompactificationOf (Over.mk f)) {U Z : Scheme.{u}} (jU : U ⟶ X) [IsOpenImmersion jU]
  (i : Z ⟶ X) [IsClosedImmersion i]

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-- **XVII.5.1.16**, the long exact sequence: for `U ⊆ X` open with closed complement `Z`, there is
an exact triangle `Rg_!(K|_U) → Rf_! K → Rh_!(K|_Z) → ⋯` on `D(Y_ét, Λ)`, and for every `n` the
sequence `Hⁿ Rg_!(K|_U) → Hⁿ Rf_! K → Hⁿ Rh_!(K|_Z) → Hⁿ⁺¹ Rg_!(K|_U) → Hⁿ⁺¹ Rf_! K → Hⁿ⁺¹ Rh_!(K|_Z)`
of cohomology sheaves is exact. -/
theorem exists_exact_homologySequence_openClosed
    (hij : Set.range jU.base = (Set.range i.base)ᶜ)
    (K : DerivedCategory (EtaleModules.{u, r} Λ X)) :
    ∃ (a : (derivedLowerShriekUnbounded.{u, r} (jU ≫ f) (j.restrictOpen jU) Λ).obj
          ((etaleModuleRestriction.{u, r} Λ jU).mapDerivedCategory.obj K) ⟶
        (derivedLowerShriekUnbounded.{u, r} f j Λ).obj K)
      (b : (derivedLowerShriekUnbounded.{u, r} f j Λ).obj K ⟶
        (derivedLowerShriekUnbounded.{u, r} (i ≫ f) (j.restrictClosed i) Λ).obj
          ((etaleModuleInverseImage.{u, r} Λ i).mapDerivedCategory.obj K))
      (c : (derivedLowerShriekUnbounded.{u, r} (i ≫ f) (j.restrictClosed i) Λ).obj
          ((etaleModuleInverseImage.{u, r} Λ i).mapDerivedCategory.obj K) ⟶
        ((derivedLowerShriekUnbounded.{u, r} (jU ≫ f) (j.restrictOpen jU) Λ).obj
          ((etaleModuleRestriction.{u, r} Λ jU).mapDerivedCategory.obj K))⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk a b c ∈ distTriang _ ∧
        ∀ (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁),
          ((DerivedCategory.homologyFunctor (EtaleModules.{u, r} Λ Y) 0).homologySequenceComposableArrows₅
            (Pretriangulated.Triangle.mk a b c) n₀ n₁ h).Exact := by
  obtain ⟨a, b, c, hT⟩ := exists_distTriang_derivedLowerShriekUnbounded_openClosed Λ j jU i hij K
  exact ⟨a, b, c, hT, fun n₀ n₁ h ↦
    (DerivedCategory.homologyFunctor _ 0).homologySequenceComposableArrows₅_exact _ hT n₀ n₁ h⟩

end SGA.SGA4.ExposeXVII
