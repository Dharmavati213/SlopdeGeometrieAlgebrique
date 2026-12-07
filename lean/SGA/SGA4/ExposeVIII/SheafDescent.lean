/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SurjectiveInverseImageFaithful
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SheafDescentIntegralSurjectiveUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SheafDescentProperSurjectiveUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SheafDescentFppfCoveringUnconditional
import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.RepresentableSeparablyClosedInverseImage

/-!
# SGA 4, Exposé VIII, 2.5, 9.1 and 9.4: inverse images and descent of étale sheaves of sets

* 2.5: for an extension `k'/k` of separably closed fields, the inverse image of étale sheaves from
  `Spec k` to `Spec k'` is an equivalence (`isEquivalence_inverseImage_of_isSepClosed`).
* 9.1, first part: if `f` is surjective, `f^*` is faithful and conservative
  (`faithful_inverseImage_of_surjective`, `reflectsIsomorphisms_inverseImage_of_surjective`).
* 9.4 a), b), c): if `f : X → Y` is surjective, and `f` is integral, or proper, or flat and locally
  of finite presentation, then a sheaf on `Y` is the same as a sheaf on `X` with a descent datum.
  The sheaves are on Stacks' bounded étale site, inside a big étale site `B` which contains `X` and
  `Y`. (It has the same sheaves as the étale site, `SmallEtale.sheafEquiv`.)

Missing: 9.1, second part (`f` universally submersive), 9.2, 9.3, 9.4 d) (`Y` discrete).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeVIII

/-- VIII.2.5: for an extension `k'/k` of separably closed fields, the inverse image of étale sheaves
of sets from `Spec k` to `Spec k'` is an equivalence. (The sheaves have values in the next
universe.) -/
theorem isEquivalence_inverseImage_of_isSepClosed (k k' : Type u) [Field k] [IsSepClosed k]
    [Field k'] [IsSepClosed k'] [Algebra k k'] :
    (smallEtaleInverseImage.{u, 0}
      (Spec.map (CommRingCat.ofHom (algebraMap k k')))).IsEquivalence :=
  isEquivalence_smallEtaleInverseImage_of_isSepClosed k k'

section Faithful

/-- A left adjoint is faithful if all maps of the unit are monomorphisms. -/
theorem _root_.CategoryTheory.Adjunction.faithful_of_mono_unit {C D : Type*} [Category C]
    [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (h : ∀ G, Mono (adj.unit.app G)) :
    L.Faithful :=
  adj.faithful_L_of_mono_unit_app

/-- A faithful functor out of a balanced category reflects isomorphisms. -/
theorem _root_.CategoryTheory.Functor.reflectsIsomorphisms_of_faithful {C D : Type*} [Category C]
    [Category D] (L : C ⥤ D) (hL : L.Faithful) (hC : Balanced C) : L.ReflectsIsomorphisms :=
  inferInstance

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f]

/-- VIII.9.1, first part: if `f` is surjective, the inverse image of étale sheaves of sets along `f`
is faithful. (The sheaves have values in the next universe.) -/
theorem faithful_inverseImage_of_surjective : (smallEtaleInverseImage.{u, 0} f).Faithful :=
  (smallEtaleInverseImageAdjunction.{u, 0} f).faithful_of_mono_unit
    (mono_smallEtaleUnit_of_surjective.{0, u} f)

/-- VIII.9.1, first part: if `f` is surjective, the inverse image of étale sheaves of sets along `f`
is conservative: a map which becomes an isomorphism on `X` is an isomorphism on `Y`. (The
sheaves have values in the next universe.) -/
theorem reflectsIsomorphisms_inverseImage_of_surjective :
    (smallEtaleInverseImage.{u, 0} f).ReflectsIsomorphisms :=
  (smallEtaleInverseImage.{u, 0} f).reflectsIsomorphisms_of_faithful
    (faithful_inverseImage_of_surjective f) SheafOfTypes.balanced

end Faithful

section Descent

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : X ⟶ Y) [Surjective (B.inclusion.map f)]

/-- VIII.9.4 a) (Stacks 0GEZ): an integral surjective morphism is of effective descent for étale
sheaves of sets. -/
theorem isEquivalence_descent_of_isIntegralHom [IsIntegralHom (B.inclusion.map f)] :
    (smallEtaleSheafDescentFunctor B f).IsEquivalence :=
  smallEtaleSheafDescentFunctor_isEquivalence_of_isIntegralHom_of_surjective B f

/-- VIII.9.4 b) (Stacks 0GF0): a proper surjective morphism is of effective descent for étale
sheaves of sets. -/
theorem isEquivalence_descent_of_isProper [IsProper (B.inclusion.map f)] :
    (smallEtaleSheafDescentFunctor B f).IsEquivalence :=
  smallEtaleSheafDescentFunctor_isEquivalence_of_isProper_of_surjective B f

/-- VIII.9.4 c) (Stacks 0GF2): a flat surjective morphism, locally of finite presentation, is of
effective descent for étale sheaves of sets. (Stacks' functor here is
`smallEtaleSheafDescentFunctorGeneral`, which is built in the same way as the one in a) and
b).) -/
theorem isEquivalence_descent_of_flat [Flat (B.inclusion.map f)]
    [LocallyOfFinitePresentation (B.inclusion.map f)] :
    (smallEtaleSheafDescentFunctorGeneral B f).IsEquivalence :=
  smallEtaleSheafDescentFunctor_isEquivalence_of_fppf_unconditional B f

end Descent

end SGA.SGA4.ExposeVIII
