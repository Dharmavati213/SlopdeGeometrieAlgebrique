/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

/-!
# The local rings of the reduced closure of a point

Let `x` be a point of a scheme `X`, and let `Y` be the closure of `x`, with its reduced structure: the closed subscheme cut out by the
ideal of functions that vanish on the closure (`Scheme.IdealSheafData.vanishingIdeal`). Let `y` be a point of `Y`. The local ring
`𝒪_{X,y}` has a prime `𝔭` that belongs to `x`: the inverse image of the maximal ideal of `𝒪_{X,x}`. This file proves that
`𝒪_{Y,y} = 𝒪_{X,y} ⧸ 𝔭`.

* `AlgebraicGeometry.Scheme.range_reducedClosureι`: the points of `Y` are the points of the closure of `x`.
* `AlgebraicGeometry.Scheme.ker_stalkMap_reducedClosureι`: the map `𝒪_{X,y} → 𝒪_{Y,y}` has kernel `𝔭`.
* `AlgebraicGeometry.Scheme.exists_reducedClosureι_stalkEquiv`: `𝒪_{X,y} ⧸ 𝔭 ≅ 𝒪_{Y,y}`.

The proof works on an affine open `U` that contains `y`. There the ideal of `Y` is the prime `𝔮` of `x` in `Γ(U)`, and `𝒪_{X,y}` is a
localization of `Γ(U)`. Both `𝔭` and the image of `𝔮` are primes of `𝒪_{X,y}` whose inverse image in `Γ(U)` is `𝔮`, so they are equal.
-/

universe u

open CategoryTheory TopologicalSpace IsLocalRing

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (x : X)

/-- The reduced closure of a point `x`: the closure of `x`, with its reduced structure. -/
noncomputable abbrev reducedClosure : Scheme.{u} :=
  (IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))).subscheme

/-- The closed immersion of the reduced closure of `x` into `X`. -/
noncomputable abbrev reducedClosureι : reducedClosure x ⟶ X :=
  (IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))).subschemeι

/-- The points of the reduced closure of `x` are the points of the closure of `x`. -/
theorem range_reducedClosureι : Set.range (reducedClosureι x) = closure ({x} : Set X) := by
  rw [IdealSheafData.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal]
  rfl

/-- On an affine open `U` that contains `x`, the ideal of the reduced closure of `x` is the prime of `x` in `Γ(U)`. -/
theorem vanishingIdeal_closure_singleton_ideal (U : X.affineOpens) (hxU : x ∈ U.1) :
    (IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))).ideal U = (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal := by
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have hpre : U.2.fromSpec.base ⁻¹' closure ({x} : Set X) = closure {U.2.primeIdealOf ⟨x, hxU⟩} := by
    have hs : U.2.fromSpec.base ⁻¹' ({x} : Set X) = {U.2.primeIdealOf ⟨x, hxU⟩} := by
      ext p
      change U.2.fromSpec.base p = x ↔ p = U.2.primeIdealOf ⟨x, hxU⟩
      constructor
      · intro hp
        apply U.2.fromSpec.isOpenEmbedding.injective
        exact hp.trans (U.2.fromSpec_primeIdealOf ⟨x, hxU⟩).symm
      · rintro rfl
        exact U.2.fromSpec_primeIdealOf ⟨x, hxU⟩
    rw [U.2.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage U.2.fromSpec.continuous, hs]
    rfl
  rw [IdealSheafData.vanishingIdeal_ideal]
  exact (congrArg PrimeSpectrum.vanishingIdeal hpre).trans
    ((PrimeSpectrum.vanishingIdeal_closure _).trans (PrimeSpectrum.vanishingIdeal_singleton _))

/-- The map `𝒪_{X,y} → 𝒪_{Y,y}`, for `Y` the reduced closure of `x` and `y` a point of `Y`, has kernel the prime of `x`: the inverse
image of the maximal ideal of `𝒪_{X,x}`. -/
theorem ker_stalkMap_reducedClosureι (z : reducedClosure x) (h : x ⤳ reducedClosureι x z) :
    RingHom.ker ((reducedClosureι x).stalkMap z).hom =
      (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom := by
  set y := reducedClosureι x z
  rw [← IdealSheafData.stalk_ker_of_isClosedImmersion, IdealSheafData.ker_subschemeι]
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hxU : x ∈ U := h.mem_open U.isOpen hyU
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U, hU⟩ hyU, vanishingIdeal_closure_singleton_ideal x ⟨U, hU⟩ hxU]
  let : Algebra Γ(X, U) (X.presheaf.stalk y) := X.presheaf.algebra_section_stalk ⟨y, hyU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk y) (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := hU.isLocalization_stalk ⟨y, hyU⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := hU.isLocalization_stalk ⟨x, hxU⟩
  set P := (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom
  have hcomap : P.comap (X.presheaf.germ U y hyU).hom = (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    rw [Ideal.comap_comap, ← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
    exact IsLocalization.AtPrime.under_maximalIdeal (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  rw [← hcomap]
  exact IsLocalization.map_under (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl (X.presheaf.stalk y) P

/-- `𝒪_{Y,y} = 𝒪_{X,y} ⧸ 𝔭`: let `x ⤳ y` in `X`, let `Y` be the reduced closure of `x`, and let `𝔭` be the prime of `x` in `𝒪_{X,y}`
(the inverse image of the maximal ideal of `𝒪_{X,x}`). Then `y` is a point of `Y`, and its local ring there is `𝒪_{X,y} ⧸ 𝔭`. -/
theorem exists_reducedClosureι_stalkEquiv {y : X} (h : x ⤳ y) :
    ∃ z : reducedClosure x, reducedClosureι x z = y ∧
      Nonempty (X.presheaf.stalk y ⧸ (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom ≃+*
        (reducedClosure x).presheaf.stalk z) := by
  have hy : y ∈ Set.range (reducedClosureι x) := by
    rw [range_reducedClosureι]
    exact specializes_iff_mem_closure.1 h
  obtain ⟨z, rfl⟩ := hy
  refine ⟨z, rfl, ⟨(Ideal.quotEquivOfEq (ker_stalkMap_reducedClosureι x z h).symm).trans ?_⟩⟩
  exact RingHom.quotientKerEquivOfSurjective ((reducedClosureι x).stalkMap_surjective z)

end AlgebraicGeometry.Scheme
