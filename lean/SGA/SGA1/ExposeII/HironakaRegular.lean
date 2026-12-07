/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HironakaCompletion
import SGA.SGA1.ExposeII.Hironaka

/-!
# SGA 1, Exposé II, 2.5 and 2.6, for every regular local ring `𝒪_y`

`Hironaka.lean` proves II.2.5 and the sufficiency in II.2.6 (in the corrected form: `𝒪_x` is a
domain) when `𝒪_y` is a Nagata ring, and states them without this condition. Here the two statements
are proved.

* `isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat_of_regular`,
  `multiplicityOneNormalFibreStatement`: II.2.5.
* `mem_smoothLocus_of_multiplicityOne_of_regular`, `smoothOfMultiplicityOneStatement`: II.2.6.

The algebra is
`IsRegularLocalRing.isPrime_map_maximalIdeal_and_isIntegrallyClosed_and_flat_of_regular`.
-/

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace SGA.SGA1.ExposeII

variable {X Y : Scheme.{u}}

/-- II.2.5 at a point `z` of the fibre `f⁻¹(y)`, with image `x` in `X`; see
`isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat_of_regular`. -/
theorem isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat_of_regular_of_fiberι_eq
    (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y) (z : f.fiber y) (x : X)
    (hzx : f.fiberι y z = x) [IsRegularLocalRing (Y.presheaf.stalk (f x))]
    [IsDomain (X.presheaf.stalk x)]
    (hmult : ∀ x' : X, x' ⤳ x → f x' = f x →
      ringKrullDim ((f.fiber (f x')).presheaf.stalk (f.asFiber x')) = 0 →
        ringKrullDim (X.presheaf.stalk x') = ringKrullDim (Y.presheaf.stalk (f x')) ∧
          (maximalIdeal (Y.presheaf.stalk (f x'))).map (f.stalkMap x').hom =
            maximalIdeal (X.presheaf.stalk x'))
    (hrad : (nilradical ((f.fiber y).presheaf.stalk z)).IsPrime)
    (hnorm : IsIntegrallyClosed
      ((f.fiber y).presheaf.stalk z ⧸ nilradical ((f.fiber y).presheaf.stalk z))) :
    IsDomain ((f.fiber y).presheaf.stalk z) ∧ IsIntegrallyClosed ((f.fiber y).presheaf.stalk z) ∧
      IsIntegrallyClosed (X.presheaf.stalk x) ∧ (f.stalkMap x).hom.Flat := by
  subst hzx
  set x := f.fiberι y z
  let := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Algebra.EssFiniteType (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    LocallyOfFiniteType.stalkMap f x
  let φ : X.presheaf.stalk x →+* (f.fiber y).presheaf.stalk z := ((f.fiberι y).stalkMap z).hom
  have hφ : Function.Surjective φ := ExposeI.stalkMap_fiberι_surjective f y z
  have hker : RingHom.ker φ = fibreIdeal f x := ExposeI.ker_stalkMap_fiberι f y z
  have hrad' : (fibreIdeal f x).radical =
      (nilradical ((f.fiber y).presheaf.stalk z)).comap φ := by
    rw [nilradical, Ideal.comap_radical, Ideal.zero_eq_bot, ← RingHom.ker_eq_comap_bot, hker]
  let ψ := (Ideal.Quotient.mk (nilradical ((f.fiber y).presheaf.stalk z))).comp φ
  have hψ : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hφ
  have hkerψ : RingHom.ker ψ = (fibreIdeal f x).radical := by
    rw [hrad', ← RingHom.comap_ker, Ideal.mk_ker]
  have hnorm' : IsIntegrallyClosed (X.presheaf.stalk x ⧸ (fibreIdeal f x).radical) :=
    IsIntegrallyClosed.of_equiv ((Ideal.quotEquivOfEq hkerψ.symm).trans
      (RingHom.quotientKerEquivOfSurjective hψ)).symm
  have hmult' : ∀ (q : Ideal (X.presheaf.stalk x)) [q.IsPrime], q ∈ (fibreIdeal f x).minimalPrimes →
      ringKrullDim (Localization.AtPrime q) = ringKrullDim (Y.presheaf.stalk (f x)) ∧
      (fibreIdeal f x).map (algebraMap _ (Localization.AtPrime q)) =
        maximalIdeal (Localization.AtPrime q) := by
    intro q _ hq
    obtain ⟨x', h, rfl⟩ := exists_generizationPrime_eq q
    have hfx := apply_eq_of_fibreIdeal_le f h hq.1.2
    obtain ⟨hd, hm⟩ := hmult x' h hfx (ringKrullDim_stalk_fiber_eq_zero f h hq)
    exact multiplicityOne_localization f h hfx _ rfl hd hm
  obtain ⟨hJ, hO, hflat⟩ :=
    IsRegularLocalRing.isPrime_map_maximalIdeal_and_isIntegrallyClosed_and_flat_of_regular hmult'
      (hrad'.symm ▸ Ideal.comap_isPrime _ _) hnorm'
  have hdom : IsDomain ((f.fiber y).presheaf.stalk z) :=
    have : IsDomain (X.presheaf.stalk x ⧸ fibreIdeal f x) := Ideal.Quotient.isDomain _
    Function.Injective.isDomain (ExposeI.stalkFiberEquiv f y z).symm.toRingHom
      (ExposeI.stalkFiberEquiv f y z).symm.injective
  refine ⟨hdom, ?_, hO, hflat⟩
  have : nilradical ((f.fiber y).presheaf.stalk z) = ⊥ := nilradical_eq_zero _
  exact IsIntegrallyClosed.of_equiv ((Ideal.quotEquivOfEq this).trans (RingEquiv.quotientBot _))

/-- II.2.5, at a point, for `𝒪_x` a domain: let `f : X ⟶ Y` be locally of finite type and `x ∈ X`,
`y = f(x)`, such that `𝒪_y` is regular and `𝒪_x` is a domain. Suppose that every component of
`f⁻¹(y)` through `x` has multiplicity one and that `f⁻¹(y)_red` is normal at `x`. Then `f⁻¹(y)` is
normal at `x`, `𝒪_x` is normal, and `f` is flat at `x`.

Differences with SGA: SGA asks `X` reduced and `f` dominant instead of `𝒪_x` a domain, which is not
enough (see the module docstring of `Hironaka.lean`). The statement is about one point `x`, so it
makes the hypotheses only at `x`. `Y` need not be locally noetherian. -/
theorem isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat_of_regular
    (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) [IsRegularLocalRing (Y.presheaf.stalk (f x))]
    [IsDomain (X.presheaf.stalk x)]
    (hmult : ∀ x' : X, x' ⤳ x → f x' = f x →
      ringKrullDim ((f.fiber (f x')).presheaf.stalk (f.asFiber x')) = 0 →
        ringKrullDim (X.presheaf.stalk x') = ringKrullDim (Y.presheaf.stalk (f x')) ∧
          (maximalIdeal (Y.presheaf.stalk (f x'))).map (f.stalkMap x').hom =
            maximalIdeal (X.presheaf.stalk x'))
    (hrad : (nilradical ((f.fiber (f x)).presheaf.stalk (f.asFiber x))).IsPrime)
    (hnorm : IsIntegrallyClosed ((f.fiber (f x)).presheaf.stalk (f.asFiber x) ⧸
      nilradical ((f.fiber (f x)).presheaf.stalk (f.asFiber x)))) :
    IsDomain ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) ∧
      IsIntegrallyClosed ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) ∧
      IsIntegrallyClosed (X.presheaf.stalk x) ∧ (f.stalkMap x).hom.Flat :=
  isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat_of_regular_of_fiberι_eq f (f x)
    (f.asFiber x) x (f.fiberι_asFiber x) hmult hrad hnorm

/-- II.2.5 in the corrected form of `MultiplicityOneNormalFibreStatement`. -/
theorem multiplicityOneNormalFibreStatement : MultiplicityOneNormalFibreStatement.{u} :=
  fun _ _ f _ _ x _ _ hmult hrad hnorm ↦
    isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat_of_regular f x hmult hrad hnorm

/-- II.2.6, sufficiency, for `𝒪_x` a domain: let `f : X ⟶ Y` be locally of finite presentation and
`y ∈ Y` such that `𝒪_y` is regular and `𝒪_x` is a domain at every point `x` over `y`. If the
components of `f⁻¹(y)` have multiplicity one and `f⁻¹(y)_red` is smooth over `κ(y)`, then `f` is
smooth at every point over `y`.

Differences with SGA: SGA asks `X` reduced and `f` dominant instead of `𝒪_x` a domain along the
fibre, which is not enough (see the module docstring of `Hironaka.lean`). -/
theorem mem_smoothLocus_of_multiplicityOne_of_regular (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (y : Y) [IsRegularLocalRing (Y.presheaf.stalk y)]
    (hdom : ∀ x, f x = y → IsDomain (X.presheaf.stalk x))
    (hmult : ∀ x' : X, f x' = y →
      ringKrullDim ((f.fiber (f x')).presheaf.stalk (f.asFiber x')) = 0 →
        ringKrullDim (X.presheaf.stalk x') = ringKrullDim (Y.presheaf.stalk (f x')) ∧
          (maximalIdeal (Y.presheaf.stalk (f x'))).map (f.stalkMap x').hom =
            maximalIdeal (X.presheaf.stalk x'))
    (hsm : Smooth ((f.fiber y).reductionι ≫ f.fiberToSpecResidueField y)) (x : X) (hx : f x = y) :
    x ∈ f.smoothLocus := by
  subst hx
  set F := f.fiber (f x)
  have := hsm
  have hred : ∀ w : F.reduction, IsDomain (F.reduction.presheaf.stalk w) ∧
      IsIntegrallyClosed (F.reduction.presheaf.stalk w) := fun w ↦
    ((permanence_of_mem_smoothLocus (F.reductionι ≫ f.fiberToSpecResidueField (f x)) w
      (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial)).2.2).mpr
      (isDomain_and_isIntegrallyClosed_stalk_spec_residueField _ _)
  have h25 : ∀ z : F, IsDomain (F.presheaf.stalk z) := by
    intro z
    have e : f (f.fiberι (f x) z) = f x := ExposeI.apply_fiberι f (f x) z
    have : IsRegularLocalRing (Y.presheaf.stalk (f (f.fiberι (f x) z))) := by
      rw [e]; infer_instance
    have : IsDomain (X.presheaf.stalk (f.fiberι (f x) z)) := hdom _ e
    obtain ⟨hz, hn⟩ := isPrime_nilradical_and_isIntegrallyClosed_of_reduction F hred z
    exact (isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat_of_regular_of_fiberι_eq f (f x) z _
      rfl (fun x' _ hx' ↦ hmult x' (hx'.trans e)) hz hn).1
  have hflat : (f.stalkMap x).hom.Flat := by
    have := hdom x rfl
    obtain ⟨hz, hn⟩ := isPrime_nilradical_and_isIntegrallyClosed_of_reduction F hred (f.asFiber x)
    exact (isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat_of_regular f x
      (fun x' _ hx' ↦ hmult x' hx') hz hn).2.2.2
  have : ∀ z : F, _root_.IsReduced (F.presheaf.stalk z) := fun z ↦ by
    have := h25 z; infer_instance
  have : IsReduced F := isReduced_of_isReduced_stalk F
  have : Surjective F.reductionι := ⟨F.surjective_reductionι⟩
  have : IsIso F.reductionι := isIso_of_isClosedImmersion_of_surjective _
  have : Smooth (f.fiberToSpecResidueField (f x)) := by
    rw [show f.fiberToSpecResidueField (f x) =
      inv F.reductionι ≫ F.reductionι ≫ f.fiberToSpecResidueField (f x) by simp]
    infer_instance
  have hsmF := InfinitesimalLifting.smoothAt_of_smooth (f.fiberToSpecResidueField (f x))
    (f.asFiber x)
  have h12 := (Stacks.Tag01V9NumericalCriterion.smoothAt_tfae f x).out 1 2
  exact (Stacks.SmoothAtJacobian.condition1_iff_mem_smoothLocus f x).mp
    (h12.mpr (And.intro hflat hsmF))

/-- II.2.6, sufficiency, in the corrected form of `SmoothOfMultiplicityOneStatement`. -/
theorem smoothOfMultiplicityOneStatement : SmoothOfMultiplicityOneStatement.{u} :=
  fun _ _ f _ _ y _ hdom hmult hsm x hx ↦
    mem_smoothLocus_of_multiplicityOne_of_regular f y hdom hmult hsm x hx

end SGA.SGA1.ExposeII
