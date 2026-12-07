/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeV.EquivalenceRelations
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.InvariantModuliSpace
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.InvariantQuotientSchemes

/-!
# SGA 3, Exposé V, Theorem 4.1 for affine groupoids

Let `X₁ ⇉ X₀` be a groupoid (not necessarily an equivalence relation) with `X₀` affine and `d₁`
finite locally free. The quotient is the spectrum of the ring `B` of functions `a` on `X₀` with
`d₀^* a = d₁^* a`, and `p : X₀ ⟶ Spec B` is the canonical morphism. The results are Stacks
03BJ, 03BL, 0DUP, 0DUR, recorded under SGA's numbers.

Missing: the cokernel in the category of ringed spaces, openness of `p`, the surjectivity of
`X₁ ⟶ X₀ ×_Y X₀` at points of the fibre product (`quotientMap_eq_iff` gives it for pairs of points
of `X₀`), and the case where `X₀` is not affine.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids Stacks.Morphisms
  AlgebraicGeometry.GroupoidScheme

namespace SGA.SGA3.ExposeV

variable {S : Scheme.{u}} (G : GroupoidScheme S) [IsAffine G.objects.left]
  [IsFiniteLocallyFree G.source.left]

/-- V.4.1: if `X₀` is affine and `d₁` finite locally free, `X₁` is affine. -/
theorem isAffine_arrows : IsAffine G.arrows.left := isAffine_of_isAffineHom G.source.left

variable [IsAffine G.arrows.left] [IsFiniteLocallyFree G.target.left]

/-- V.4.1, step a) of the proof in the affine case: the functions on `X₀` are integral over the
invariant functions. -/
theorem isIntegral_invariantFunctions : (Subring.subtype (invariantRing G)).IsIntegral :=
  isIntegral_invariantRing G

/-- V.4.1 (i), affine case: `p : X₀ ⟶ Spec B` is the cokernel of `(d₀, d₁)` in the category of
schemes. (SGA says schemes over `S`; here there is no base.) -/
theorem existsUnique_comp_quotientMap {T : Scheme.{u}} (g : G.objects.left ⟶ T)
    (hg : G.target.left ≫ g = G.source.left ≫ g) :
    ∃! h : Spec (.of (invariantRing G)) ⟶ T, objectsToInvariantSpectrum G ≫ h = g :=
  existsUnique_comp_objectsToInvariantSpectrum_scheme G g hg

/-- V.4.1 (ii), affine case: `p` is integral. -/
theorem isIntegralHom_quotientMap : IsIntegralHom (objectsToInvariantSpectrum G) :=
  isIntegralHom_objectsToInvariantSpectrum G

/-- V.4.1 (i), affine case: `p` is surjective. -/
theorem surjective_quotientMap : Surjective (objectsToInvariantSpectrum G) :=
  ⟨surjective_objectsToInvariantSpectrum G⟩

/-- V.4.1 (iii), affine case, on points of `X₀`: two points of `X₀` have the same image in the
quotient iff they are the target and the source of a point of `X₁`. (SGA's (iii) says more: every
point of `X₀ ×_Y X₀` comes from `X₁`.) -/
theorem quotientMap_eq_iff (x y : G.objects.left) :
    objectsToInvariantSpectrum G x = objectsToInvariantSpectrum G y ↔
      ∃ r : G.arrows.left, G.target.left r = x ∧ G.source.left r = y :=
  base_objectsToInvariantSpectrum_eq_iff G x y

end SGA.SGA3.ExposeV
