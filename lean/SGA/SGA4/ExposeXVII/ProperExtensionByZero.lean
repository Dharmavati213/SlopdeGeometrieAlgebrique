/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIso

/-!
# SGA 4, Exposé XVII, 5.1.6: extension by zero and direct image along a proper morphism

Take a cartesian square: `f : X → Y` is proper, `i : V → Y` is an open immersion, `b : U → X` is its
base change, and `f' : U → V`. For a complex `K` on `U` with torsion cohomology sheaves,
`i_! Rf'_* K → Rf_* b_! K` is an isomorphism: `isIso_extensionByZero_directImage`.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVII

attribute [local instance] HasDerivedCategory.standard

/-- XVII.5.1.6: for a cartesian square with `f : X → Y` proper and `i : V → Y` an open immersion,
the map `i_! Rf'_* K → Rf_* b_! K` is an isomorphism, for every `K` in `D⁺(U, Λ)` with torsion
cohomology sheaves. (SGA: `Λ` is a sheaf of torsion rings on the base. Here it is a ring, and `K` is
bounded below.) -/
theorem isIso_extensionByZero_directImage (Λ : Type) [Ring Λ] {X Y U V : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] (i : V ⟶ Y) [IsOpenImmersion i] (b : U ⟶ X) [IsOpenImmersion b] (f' : U ⟶ V)
    (sq : IsPullback b f' f i) (K : (isTorsionPlus.{u, 0} Λ U).FullSubcategory) :
    IsIso ((etaleModuleDerivedExtensionByZeroDirectImageMapOfIsProper Λ f i b f' sq).app K) :=
  isIso_etaleModuleDerivedExtensionByZeroDirectImageMapOfIsProper_app Λ f i b f' sq K

end SGA.SGA4.ExposeXVII
