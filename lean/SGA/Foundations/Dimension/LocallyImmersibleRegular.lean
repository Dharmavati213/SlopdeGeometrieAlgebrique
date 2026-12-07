/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import StacksFrontier.AlgebraicGeometry.RecoveryCatenary.Stalk
import StacksFrontier.AlgebraicGeometry.Chow.Setup.CohenMacaulayBase
import StacksFrontier.RingTheory.CohenMacaulay.Witnesses
import StacksFrontier.RingTheory.Dualizing.Gorenstein
import StacksFrontier.RingTheory.Dualizing.DualizingComplexes.EssentiallyFiniteType
import StacksFrontier.RingTheory.LocalCohomology.CutoffCompletionSerreTransport
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizationCoherentFormal.FinitenessDepthCriterionDualizing

/-!
# Schemes locally immersible in a regular scheme

A scheme `X` is *locally immersible in a regular scheme* if every point has an open
neighbourhood `V` with an immersion `V ⟶ X'` into a locally noetherian scheme `X'` whose local
rings are regular. This is the hypothesis of the finiteness theorem of SGA 2 VIII (and of SGA 2
XI, XII). The Stacks Project replaces it by "universally catenary, with formal fibres of the
local rings satisfying `(Sₙ)`" ([Stacks, Tag 0BJY]); this file proves that the first hypothesis
implies the second:

* `AlgebraicGeometry.Scheme.IsLocallyImmersibleInRegular.exists_surjective_stalk`: every local
  ring of `X` is a quotient of a regular local ring;
* `AlgebraicGeometry.Scheme.IsLocallyImmersibleInRegular.isUniversallyCatenary`: `X` is
  universally catenary (a regular local ring is Cohen–Macaulay, hence universally catenary,
  [Stacks, Tag 00NM]; quotients inherit this, [Stacks, Tag 00NK]; universal catenarity is a
  condition on the local rings, [Stacks, Tag 02JA]);
* `AlgebraicGeometry.Scheme.IsLocallyImmersibleInRegular.formalFibersHavePropertySk`: the formal
  fibres of every local ring of `X` satisfy `(Sₙ)` for every `n` (a quotient of a regular local
  ring has a dualizing complex, [Stacks, Tag 0A7K]; its formal fibres are Gorenstein,
  [Stacks, Tag 0AWY], hence Cohen–Macaulay).

Stacks' `LocallyHasDualizingComplex` (a dualizing complex on every affine open) is not used:
it is stronger, since a regular ring of infinite Krull dimension (Nagata) has none.

## References

* [SGA 2, Exp. VIII, 2.1]
* [Stacks Project, Tag 0BJY](https://stacks.math.columbia.edu/tag/0BJY)
* [Stacks Project, Tag 0AWY](https://stacks.math.columbia.edu/tag/0AWY)
-/

universe u

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme

/-- A scheme `X` is *locally immersible in a regular scheme* if every point `x` has an open
neighbourhood `V` and an immersion `V ⟶ X'` into a locally noetherian scheme all of whose local
rings are regular (SGA 2 VIII.2.1). -/
def IsLocallyImmersibleInRegular (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ (V : X.Opens) (_ : x ∈ V) (X' : Scheme.{u}) (_ : IsLocallyNoetherian X')
    (f : V.toScheme ⟶ X'), IsImmersion f ∧ ∀ y : X', IsRegularLocalRing (X'.presheaf.stalk y)

namespace IsLocallyImmersibleInRegular

variable {X : Scheme.{u}} (hX : IsLocallyImmersibleInRegular X)
include hX

/-- The local rings of a scheme locally immersible in a regular scheme are quotients of regular
local rings. -/
theorem exists_surjective_stalk (x : X) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularLocalRing R)
      (π : R →+* X.presheaf.stalk x), Function.Surjective π := by
  obtain ⟨V, hxV, X', _, f, hf, hreg⟩ := hX x
  let v : V.toScheme := ⟨x, hxV⟩
  have hsurj : Function.Surjective (f.stalkMap v) := f.stalkMap_surjective v
  let e := asIso (V.ι.stalkMap v)
  refine ⟨X'.presheaf.stalk (f.base v), inferInstance, hreg _,
    (f.stalkMap v ≫ e.inv).hom, ?_⟩
  rw [CommRingCat.hom_comp]
  exact (ConcreteCategory.bijective_of_isIso e.inv).2.comp hsurj

/-- **A scheme locally immersible in a regular scheme is universally catenary.** Its local rings
are quotients of regular, hence Cohen–Macaulay, local rings ([Stacks, Tag 00NM],
[Stacks, Tag 00NK]), and universal catenarity is a condition on the local rings
([Stacks, Tag 02JA]). -/
theorem isUniversallyCatenary [IsLocallyNoetherian X] : IsUniversallyCatenary X := by
  refine (isUniversallyCatenary_iff_stalk_isUniversallyCatenary X).mpr fun x => ?_
  obtain ⟨R, _, _, π, hπ⟩ := hX.exists_surjective_stalk x
  exact Ring.IsUniversallyCatenary.of_surjective hπ
    (Ring.IsUniversallyCatenary.of_isCohenMacaulayLocalRing
      (IsRegularLocalRing.isCohenMacaulayLocalRing R))

/-- The local rings of a scheme locally immersible in a regular scheme have dualizing complexes
([Stacks, Tag 0AWX] for the regular local ring, [Stacks, Tag 0A7K] for its quotient). -/
theorem exists_isDualizingComplex_stalk [IsLocallyNoetherian X] (x : X) :
    ∃ K : DerivedCategory (ModuleCat.{u} (X.presheaf.stalk x)), Dualizing.IsDualizingComplex K := by
  obtain ⟨R, _, _, π, hπ⟩ := hX.exists_surjective_stalk x
  let _ : Algebra R (X.presheaf.stalk x) := π.toAlgebra
  have hEss : IsEssentiallyOfFiniteType R (X.presheaf.stalk x)
      (algebraMap R (X.presheaf.stalk x)) :=
    ⟨X.presheaf.stalk x, inferInstance, inferInstance,
      Algebra.FiniteType.of_surjective (Algebra.ofId R (X.presheaf.stalk x)) hπ,
      IsUnit.submonoid _, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨_, L, hL⟩ := Dualizing.exists_isDualizingComplex_of_isEssentiallyOfFiniteType hEss _
    (Dualizing.IsRegularLocalRing.isGorensteinLocalRing R)
  exact ⟨L, hL⟩

/-- **The formal fibres of the local rings of a scheme locally immersible in a regular scheme
satisfy `(Sₙ)` for every `n`**: they are Gorenstein ([Stacks, Tag 0AWY]), hence
Cohen–Macaulay. This is the hypothesis on formal fibres of [Stacks, Tag 0BJY]. -/
theorem formalFibersHavePropertySk [IsLocallyNoetherian X] (x : X) (n : ℕ) :
    Stacks.LocalCohomology.FormalFibersHavePropertySk (X.presheaf.stalk x) n := by
  obtain ⟨K, hK⟩ := hX.exists_isDualizingComplex_stalk x
  have h := Stacks.Algebraization.formalFibersHavePropertySk_of_isDualizingComplex K hK
    (IsLocalRing.closedPoint _) n
  have hunit : (closedPoint (X.presheaf.stalk x)).asIdeal.primeCompl ≤
      IsUnit.submonoid (X.presheaf.stalk x) := fun y hy => IsLocalRing.notMem_maximalIdeal.mp hy
  exact (Stacks.LocalCohomology.formalFibersHavePropertySk_iff_of_ringEquiv
    (IsLocalization.atUnits (X.presheaf.stalk x) _ hunit
      (S := Localization.AtPrime (closedPoint (X.presheaf.stalk x)).asIdeal)).toRingEquiv.symm
    n).mp h

end IsLocallyImmersibleInRegular

end AlgebraicGeometry.Scheme
