/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeI.FiberStalk
import SGA.SGA1.ExposeII.PermanenceSmooth
import SGA.Foundations.CommAlg.HironakaLemma
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import StacksFrontier.AlgebraicGeometry.Scheme.Reduction
import StacksFrontier.AlgebraicGeometry.FibreDimension.IntegralReduction
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.CommonAffineOpenOfStalks
import StacksFrontier.AlgebraicGeometry.NumericalCriterion.Basic
import StacksFrontier.AlgebraicGeometry.SmoothAtJacobian.StalkCriterion

/-!
# SGA 1, Exposé II, II.2.5–II.2.6: fibres whose components have multiplicity one

Let `f : X ⟶ Y` be of finite type, `y ∈ Y` with `𝒪_y` regular. A component of `f⁻¹(y)` with
generic point `x'` has *multiplicity 1* if `dim 𝒪_{x'} = dim 𝒪_y` and `𝔪_y 𝒪_{x'} = 𝔪_{x'}`.
II.2.5 (Hironaka, EGA IV 5.12.10): if the components of `f⁻¹(y)` have multiplicity 1 and
`f⁻¹(y)_red` is normal, then `f⁻¹(y)` is reduced, hence normal, and `X` is normal and flat over `Y`
along `f⁻¹(y)`. II.2.6: `f` is then smooth along `f⁻¹(y)` iff, in addition, `f⁻¹(y)_red` is smooth
over `κ(y)`.

**SGA's hypotheses are too weak.** SGA asks only that `X` be reduced and `f` dominant. EGA IV
5.12.10 assumes the local ring `𝒪_x` integral, and EGA IV 5.12.9 shows why: over a discrete
valuation ring `A` with uniformizer `t`, `X = V(w) ∪ V(u, w - t) ⊂ 𝔸²_A = Spec A[u, w]` is reduced,
both components dominate `Spec A`, the closed fibre is the `u`-line with an embedded point at the
origin, its only component has multiplicity 1 and its reduction is smooth; but `X` is not normal
and the fibre is not reduced at the origin, so II.2.5 and the sufficiency in II.2.6 fail there.
Our statements assume `𝒪_x` a domain at the points `x` concerned.

## Main results

* `isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat`: II.2.5 at a point `x` of the fibre,
  assuming `𝒪_x` a domain and `𝒪_y` a Nagata ring (which holds when `Y` is of finite type over
  a field, `ℤ`, or any Nagata ring). The local algebra is EGA IV 5.12.10
  (`IsRegularLocalRing.isPrime_map_maximalIdeal_and_isIntegrallyClosed_and_flat` in
  `SGA.Foundations.CommAlg.HironakaLemma`); this file translates fibres and their components into
  the local ring `𝒪_x / 𝔪_y 𝒪_x` and its minimal primes.
* `mem_smoothLocus_of_multiplicityOne`: the sufficiency in II.2.6, with the same extra
  hypotheses. The necessity is
  `ringKrullDim_stalk_eq_and_map_maximalIdeal_eq_of_mem_smoothLocus` (`FibreMultiplicity.lean`).
* `MultiplicityOneNormalFibreStatement`, `SmoothOfMultiplicityOneStatement`: II.2.5 and the
  sufficiency in II.2.6 with `𝒪_x` integral but without the Nagata hypothesis (statements only).
  The missing step is EGA's: the `S₂`-ification of a quotient of a regular local ring is finite
  (EGA IV 5.10.17, 5.11.6), which replaces the finiteness of the normalization.
-/

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace SGA.SGA1.ExposeII

variable {X Y : Scheme.{u}}

section Generization

/-- The prime of `𝒪_{X,x}` attached to a generization `x'` of `x`: the inverse image of the
maximal ideal of `𝒪_{X,x'}`. -/
noncomputable abbrev generizationPrime {x x' : X} (h : x' ⤳ x) : Ideal (X.presheaf.stalk x) :=
  (maximalIdeal (X.presheaf.stalk x')).comap (X.presheaf.stalkSpecializes h).hom

/-- The point of `Spec 𝒪_{X,x}` attached to a generization `x'` of `x` is sent to `x'`. -/
lemma fromSpecStalk_generizationPrime {x x' : X} (h : x' ⤳ x) :
    X.fromSpecStalk x ⟨generizationPrime h, Ideal.comap_isPrime _ _⟩ = x' := by
  have := congrArg (fun g ↦ g (closedPoint (X.presheaf.stalk x')))
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)
  simp only [Scheme.fromSpecStalk_closedPoint] at this
  exact Eq.trans rfl this

/-- Every prime of `𝒪_{X,x}` is the prime attached to a generization of `x`. -/
lemma exists_generizationPrime_eq {x : X} (q : Ideal (X.presheaf.stalk x)) [q.IsPrime] :
    ∃ (x' : X) (h : x' ⤳ x), generizationPrime h = q := by
  set x' := X.fromSpecStalk x ⟨q, inferInstance⟩
  have h : x' ⤳ x := by
    have : x' ∈ Set.range (X.fromSpecStalk x) := ⟨_, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  refine ⟨x', h, ?_⟩
  have := fromSpecStalk_generizationPrime h
  have hinj := (X.fromSpecStalk x).isEmbedding.injective
  exact congrArg PrimeSpectrum.asIdeal (hinj this)

end Generization

section Glue

variable (f : X ⟶ Y)

/-- `𝔪_y 𝒪_x`, the ideal of the fibre through `x` in the local ring `𝒪_x`, `y = f(x)`. -/
noncomputable abbrev fibreIdeal (x : X) : Ideal (X.presheaf.stalk x) :=
  (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom

/-- The specialization map between the stalks at two equal points is surjective. -/
lemma stalkSpecializes_surjective_of_eq {y y' : Y} (h : y' ⤳ y) (e : y' = y) :
    Function.Surjective (Y.presheaf.stalkSpecializes h) := by
  subst e
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact fun a ↦ ⟨a, rfl⟩

/-- For a generization `x'` of `x` in the same fibre, `𝔪_y 𝒪_{x'}` is the image of `𝔪_y 𝒪_x`. -/
lemma map_fibreIdeal_stalkSpecializes {x x' : X} (h : x' ⤳ x) (hfx : f x' = f x) :
    (fibreIdeal f x).map (X.presheaf.stalkSpecializes h).hom = fibreIdeal f x' := by
  have hc := f.stalkSpecializes_stalkMap x' x h
  rw [fibreIdeal, Ideal.map_map, ← CommRingCat.hom_comp, ← hc, CommRingCat.hom_comp,
    ← Ideal.map_map, map_maximalIdeal_of_surjective _
      (stalkSpecializes_surjective_of_eq _ hfx)]

/-- A generization `x'` of `x` whose prime contains `𝔪_y 𝒪_x` lies in the fibre of `x`. -/
lemma apply_eq_of_fibreIdeal_le {x x' : X} (h : x' ⤳ x)
    (hle : fibreIdeal f x ≤ generizationPrime h) : f x' = f x := by
  have h1 : Y.fromSpecStalk (f x)
      (Spec.map (f.stalkMap x) ⟨generizationPrime h, Ideal.comap_isPrime _ _⟩) =
        f (X.fromSpecStalk x ⟨generizationPrime h, Ideal.comap_isPrime _ _⟩) :=
    congrArg (fun g ↦ g ⟨generizationPrime h, Ideal.comap_isPrime _ _⟩)
      (Scheme.SpecMap_stalkMap_fromSpecStalk f (x := x))
  rw [fromSpecStalk_generizationPrime] at h1
  rw [← h1]
  have : Spec.map (f.stalkMap x) ⟨generizationPrime h, Ideal.comap_isPrime _ _⟩ =
      closedPoint (Y.presheaf.stalk (f x)) := by
    refine PrimeSpectrum.ext ?_
    refine ((maximalIdeal.isMaximal _).eq_of_le (Ideal.comap_isPrime _ _).ne_top ?_).symm
    exact Ideal.map_le_iff_le_comap.mp hle
  rw [this, Scheme.fromSpecStalk_closedPoint]

/-- The local ring of the fibre of `f` at `x` is `𝒪_x / 𝔪_y 𝒪_x`, so they have the same
dimension. -/
lemma ringKrullDim_stalk_fiber_eq (y : Y) (z : f.fiber y) (x : X) (h : f.fiberι y z = x) :
    ringKrullDim ((f.fiber y).presheaf.stalk z) =
      ringKrullDim (X.presheaf.stalk x ⧸ fibreIdeal f x) := by
  subst h
  exact (ringKrullDim_eq_of_ringEquiv (ExposeI.stalkFiberEquiv f y z)).symm

/-- If the prime of a generization `x'` of `x` is minimal over `𝔪_y 𝒪_x`, then `x'` is the generic
point of an irreducible component of its fibre: the local ring of the fibre at `x'` has
dimension `0`. -/
lemma ringKrullDim_stalk_fiber_eq_zero {x x' : X} (h : x' ⤳ x)
    (hq : generizationPrime h ∈ (fibreIdeal f x).minimalPrimes) :
    ringKrullDim ((f.fiber (f x')).presheaf.stalk (f.asFiber x')) = 0 := by
  have hfx := apply_eq_of_fibreIdeal_le f h hq.1.2
  rw [ringKrullDim_stalk_fiber_eq f _ _ _ (f.fiberι_asFiber x')]
  have hJ' : fibreIdeal f x' ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (map_maximalIdeal_le _)
  have : Nontrivial (X.presheaf.stalk x' ⧸ fibreIdeal f x') := Ideal.Quotient.nontrivial_iff.mpr hJ'
  rw [← ringKrullDimZero_iff_ringKrullDim_eq_zero,
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
  intro P hP
  have hPp : P.IsPrime := hP.1.1
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  have hle : P.under (X.presheaf.stalk x) ≤ generizationPrime h :=
    Ideal.comap_mono (le_maximalIdeal hPp.ne_top)
  have hcomap : P.under (X.presheaf.stalk x) = generizationPrime h := by
    refine le_antisymm hle (hq.2 ⟨Ideal.comap_isPrime _ _, ?_⟩ hle)
    rw [← Ideal.map_le_iff_le_comap]
    exact (map_fibreIdeal_stalkSpecializes f h hfx).le.trans hP.1.2
  have hP : P = maximalIdeal _ := calc
    P = (P.under (X.presheaf.stalk x)).map (algebraMap _ _) :=
      (IsLocalization.map_under (generizationPrime h).primeCompl _ P).symm
    _ = ((maximalIdeal (X.presheaf.stalk x')).under (X.presheaf.stalk x)).map
        (algebraMap _ _) := by rw [hcomap]; rfl
    _ = maximalIdeal _ := IsLocalization.map_under (generizationPrime h).primeCompl _ _
  rw [hP]
  exact maximalIdeal.isMaximal _

/-- The multiplicity-one condition at a generization `x'` of `x` in the fibre of `x`, transported
to the localization of `𝒪_x` at the prime of `x'`. -/
lemma multiplicityOne_localization {x x' : X} (h : x' ⤳ x) (hfx : f x' = f x)
    (q : Ideal (X.presheaf.stalk x)) [q.IsPrime] (hq : generizationPrime h = q)
    (hdim : ringKrullDim (X.presheaf.stalk x') = ringKrullDim (Y.presheaf.stalk (f x')))
    (hmax : fibreIdeal f x' = maximalIdeal (X.presheaf.stalk x')) :
    ringKrullDim (Localization.AtPrime q) = ringKrullDim (Y.presheaf.stalk (f x)) ∧
      (fibreIdeal f x).map (algebraMap _ (Localization.AtPrime q)) =
        maximalIdeal (Localization.AtPrime q) := by
  subst hq
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  let e : Localization.AtPrime (generizationPrime h) ≃ₐ[X.presheaf.stalk x] X.presheaf.stalk x' :=
    IsLocalization.algEquiv (generizationPrime h).primeCompl _ _
  refine ⟨?_, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, hdim, hfx]
  · have hc : (e.symm : X.presheaf.stalk x' →+* _).comp (algebraMap _ (X.presheaf.stalk x')) =
        algebraMap _ (Localization.AtPrime (generizationPrime h)) :=
      RingHom.ext fun a ↦ e.symm.commutes a
    rw [← hc, ← Ideal.map_map]
    change ((fibreIdeal f x).map (X.presheaf.stalkSpecializes h).hom).map _ = _
    rw [map_fibreIdeal_stalkSpecializes f h hfx, hmax]
    exact map_maximalIdeal_of_surjective _ e.symm.surjective

end Glue

/-- II.2.5 at a point `z` of the fibre `f⁻¹(y)`, with image `x` in `X`; see
`isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat` for the hypotheses and how they differ
from SGA's. -/
theorem isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat_of_fiberι_eq
    (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y) (z : f.fiber y) (x : X)
    (hzx : f.fiberι y z = x) [IsRegularLocalRing (Y.presheaf.stalk (f x))]
    [IsNagataRing (Y.presheaf.stalk (f x))] [IsDomain (X.presheaf.stalk x)]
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
  -- the reduction map `𝒪_x → 𝒪_x / 𝔪_y 𝒪_x ≅ 𝒪_{f⁻¹(y), z}`
  let φ : X.presheaf.stalk x →+* (f.fiber y).presheaf.stalk z :=
    ((f.fiberι y).stalkMap z).hom
  have hφ : Function.Surjective φ := ExposeI.stalkMap_fiberι_surjective f y z
  have hker : RingHom.ker φ = fibreIdeal f x := ExposeI.ker_stalkMap_fiberι f y z
  have hrad' : (fibreIdeal f x).radical =
      (nilradical ((f.fiber y).presheaf.stalk z)).comap φ := by
    rw [nilradical, Ideal.comap_radical, Ideal.zero_eq_bot, ← RingHom.ker_eq_comap_bot, hker]
  -- `𝒪_x / √(𝔪_y 𝒪_x) ≅ 𝒪_{f⁻¹(y), z} / nil`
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
    IsRegularLocalRing.isPrime_map_maximalIdeal_and_isIntegrallyClosed_and_flat hmult'
      (hrad'.symm ▸ Ideal.comap_isPrime _ _) hnorm'
  have hdom : IsDomain ((f.fiber y).presheaf.stalk z) :=
    have : IsDomain (X.presheaf.stalk x ⧸ fibreIdeal f x) := Ideal.Quotient.isDomain _
    Function.Injective.isDomain (ExposeI.stalkFiberEquiv f y z).symm.toRingHom
      (ExposeI.stalkFiberEquiv f y z).symm.injective
  refine ⟨hdom, ?_, hO, hflat⟩
  have : nilradical ((f.fiber y).presheaf.stalk z) = ⊥ := nilradical_eq_zero _
  exact IsIntegrallyClosed.of_equiv ((Ideal.quotEquivOfEq this).trans (RingEquiv.quotientBot _))

/-- II.2.5, at a point, for `𝒪_x` integral and `𝒪_y` a Nagata ring: let `f : X ⟶ Y` be locally
of finite type and `x ∈ X` with `y = f(x)` such that `𝒪_y` is a regular local ring and a Nagata
ring, and `𝒪_x` is a domain. Suppose that every component of `f⁻¹(y)` through `x` has
multiplicity one, i.e. every generization `x'` of `x` which is the generic point of a component of
`f⁻¹(y)` (`dim 𝒪_{f⁻¹(y),x'} = 0`) has `dim 𝒪_{x'} = dim 𝒪_y` and `𝔪_y 𝒪_{x'} = 𝔪_{x'}`, and that
`f⁻¹(y)_red` is normal at `x`, i.e. the local ring `𝒪_{f⁻¹(y),x}` modulo its nilradical (the
local ring of `f⁻¹(y)_red` at `x`) is an integrally closed domain. Then `𝒪_{f⁻¹(y),x}` is an
integrally closed domain (so `f⁻¹(y)` is reduced and normal at `x`), `𝒪_x` is integrally closed,
and `f` is flat at `x`.

Differences with SGA: SGA asks `X` reduced and `f` dominant instead of `𝒪_x` integral, which is
not enough (see the module docstring); `𝒪_y` Nagata is added (the proof uses the finiteness of the
normalization of `𝒪_x`); and the statement is pointwise, so it assumes the hypotheses only on the
components through `x` and at `x`, and gives the conclusions at `x`. `Y` need not be locally
noetherian. Without the Nagata hypothesis this is `MultiplicityOneNormalFibreStatement`. -/
theorem isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat
    (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) [IsRegularLocalRing (Y.presheaf.stalk (f x))]
    [IsNagataRing (Y.presheaf.stalk (f x))] [IsDomain (X.presheaf.stalk x)]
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
  isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat_of_fiberι_eq f (f x) (f.asFiber x) x
    (f.fiberι_asFiber x) hmult hrad hnorm

section ReducedFibre

/-- The local rings of the spectrum of a field are integrally closed domains (they are fields). -/
lemma isDomain_and_isIntegrallyClosed_stalk_spec_residueField (y : Y)
    (p : Spec (Y.residueField y)) :
    IsDomain ((Spec (Y.residueField y)).presheaf.stalk p) ∧
      IsIntegrallyClosed ((Spec (Y.residueField y)).presheaf.stalk p) := by
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsLocalization.AtPrime ((Spec (Y.residueField y)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ p
  have hM : p.asIdeal.primeCompl ≤ IsUnit.submonoid (Y.residueField y) := fun s hs ↦
    isUnit_iff_ne_zero.mpr fun h ↦ hs (h ▸ p.asIdeal.zero_mem)
  let e := IsLocalization.atUnits _ p.asIdeal.primeCompl
    (S := (Spec (Y.residueField y)).presheaf.stalk p) hM
  exact ⟨Function.Injective.isDomain e.symm.toRingHom e.symm.injective,
    IsIntegrallyClosed.of_equiv e.toRingEquiv⟩

/-- The kernel of the map from the local ring of a scheme to the local ring of its reduction is
the nilradical. -/
lemma ker_stalkMap_reductionι (F : Scheme.{u}) (w : F.reduction) :
    RingHom.ker (F.reductionι.stalkMap w).hom = nilradical (F.presheaf.stalk (F.reductionι w)) := by
  refine le_antisymm (ker_stalkMap_le_nilradical_of_genericPoints _ w fun θ _ hθ ↦ ?_)
    fun a ha ↦ ?_
  · let e := Scheme.reductionHomeo F
    refine ⟨e.symm θ, ?_, e.apply_symm_apply θ⟩
    have := hθ.map e.symm.continuous
    rwa [show e.symm (F.reductionι w) = w from e.symm_apply_apply w] at this
  · rw [RingHom.mem_ker]
    exact (mem_nilradical.mp ha).map _ |>.eq_zero

/-- If the reduction of a scheme `F` has normal local rings, then at every point the nilradical of
the local ring of `F` is prime with integrally closed quotient. -/
lemma isPrime_nilradical_and_isIntegrallyClosed_of_reduction (F : Scheme.{u})
    (h : ∀ w : F.reduction, IsDomain (F.reduction.presheaf.stalk w) ∧
      IsIntegrallyClosed (F.reduction.presheaf.stalk w)) (z : F) :
    (nilradical (F.presheaf.stalk z)).IsPrime ∧
      IsIntegrallyClosed (F.presheaf.stalk z ⧸ nilradical (F.presheaf.stalk z)) := by
  obtain ⟨w, rfl⟩ := F.surjective_reductionι z
  obtain ⟨_, _⟩ := h w
  have hs := F.reductionι.stalkMap_surjective w
  rw [← ker_stalkMap_reductionι]
  exact ⟨RingHom.ker_isPrime _,
    IsIntegrallyClosed.of_equiv (RingHom.quotientKerEquivOfSurjective hs).symm⟩

end ReducedFibre

/-- II.2.6, sufficiency, for `𝒪_x` integral and `𝒪_y` a Nagata ring: let `f : X ⟶ Y` be locally
of finite presentation (for `Y` locally noetherian: of finite type) and `y ∈ Y` such that `𝒪_y` is
a regular local ring and a Nagata ring and `𝒪_x` is a domain at every point `x` over `y`. If the
components of `f⁻¹(y)` have multiplicity one (as in
`isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat`) and the reduced fibre `f⁻¹(y)_red`
(Stacks' `Scheme.reduction` of `f.fiber y`) is smooth over `κ(y)`, then `f` is smooth at every
point over `y`.

Differences with SGA: SGA asks `X` reduced and `f` dominant instead of `𝒪_x` integral along the
fibre, which is not enough (see the module docstring), and `𝒪_y` Nagata is added. The necessity
is `ringKrullDim_stalk_eq_and_map_maximalIdeal_eq_of_mem_smoothLocus`. Without the Nagata
hypothesis this is `SmoothOfMultiplicityOneStatement`.

Proof: `f⁻¹(y)_red` is smooth over a field, so normal (II.3.1); II.2.5 at every point of the fibre
shows that the fibre is reduced, hence equal to `f⁻¹(y)_red` and smooth over `κ(y)`, and that `f`
is flat at `x`; conclude by II.2.1 (Stacks 01V9). -/
theorem mem_smoothLocus_of_multiplicityOne (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (y : Y) [IsRegularLocalRing (Y.presheaf.stalk y)]
    [IsNagataRing (Y.presheaf.stalk y)] (hdom : ∀ x, f x = y → IsDomain (X.presheaf.stalk x))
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
  -- the local rings of the reduced fibre are normal (II.3.1 over the field `κ(y)`)
  have hred : ∀ w : F.reduction, IsDomain (F.reduction.presheaf.stalk w) ∧
      IsIntegrallyClosed (F.reduction.presheaf.stalk w) := fun w ↦
    ((permanence_of_mem_smoothLocus (F.reductionι ≫ f.fiberToSpecResidueField (f x)) w
      (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial)).2.2).mpr
      (isDomain_and_isIntegrallyClosed_stalk_spec_residueField _ _)
  -- II.2.5 at every point of the fibre
  have h25 : ∀ z : F, IsDomain (F.presheaf.stalk z) := by
    intro z
    have e : f (f.fiberι (f x) z) = f x := ExposeI.apply_fiberι f (f x) z
    have : IsRegularLocalRing (Y.presheaf.stalk (f (f.fiberι (f x) z))) := by
      rw [e]; infer_instance
    have : IsNagataRing (Y.presheaf.stalk (f (f.fiberι (f x) z))) := by
      rw [e]; infer_instance
    have : IsDomain (X.presheaf.stalk (f.fiberι (f x) z)) := hdom _ e
    obtain ⟨hz, -⟩ := isPrime_nilradical_and_isIntegrallyClosed_of_reduction F hred z
    exact (isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat_of_fiberι_eq f (f x) z _ rfl
      (fun x' _ hx' ↦ hmult x' (hx'.trans e)) hz
      (isPrime_nilradical_and_isIntegrallyClosed_of_reduction F hred z).2).1
  have hflat : (f.stalkMap x).hom.Flat := by
    have := hdom x rfl
    obtain ⟨hz, hn⟩ := isPrime_nilradical_and_isIntegrallyClosed_of_reduction F hred (f.asFiber x)
    exact (isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat f x
      (fun x' _ hx' ↦ hmult x' hx') hz hn).2.2.2
  -- the fibre is reduced, hence equal to its reduction, hence smooth over `κ(y)`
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

section Statements

/-- II.2.5 (statement only), corrected and pointwise: as
`isDomain_stalk_fiber_and_isIntegrallyClosed_and_flat` (which proves it when `𝒪_y` is a Nagata
ring), with SGA's standing hypothesis that `Y` is locally noetherian, and without the Nagata
hypothesis. SGA's "`X` reduced and `f` dominant" is replaced by "`𝒪_x` a domain", without which
the statement is false (see the module docstring). -/
def MultiplicityOneNormalFibreStatement : Prop :=
  ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y) [LocallyOfFiniteType f] [IsLocallyNoetherian Y] (x : X),
    IsRegularLocalRing (Y.presheaf.stalk (f x)) → IsDomain (X.presheaf.stalk x) →
    (∀ x' : X, x' ⤳ x → f x' = f x →
      ringKrullDim ((f.fiber (f x')).presheaf.stalk (f.asFiber x')) = 0 →
        ringKrullDim (X.presheaf.stalk x') = ringKrullDim (Y.presheaf.stalk (f x')) ∧
          (maximalIdeal (Y.presheaf.stalk (f x'))).map (f.stalkMap x').hom =
            maximalIdeal (X.presheaf.stalk x')) →
    (nilradical ((f.fiber (f x)).presheaf.stalk (f.asFiber x))).IsPrime →
    IsIntegrallyClosed ((f.fiber (f x)).presheaf.stalk (f.asFiber x) ⧸
      nilradical ((f.fiber (f x)).presheaf.stalk (f.asFiber x))) →
    IsDomain ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) ∧
      IsIntegrallyClosed ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) ∧
      IsIntegrallyClosed (X.presheaf.stalk x) ∧ (f.stalkMap x).hom.Flat

/-- II.2.6, sufficiency (statement only), corrected: as `mem_smoothLocus_of_multiplicityOne`
(which proves it when `𝒪_y` is a Nagata ring), with `Y` locally noetherian and without the Nagata
hypothesis. SGA's "`X` reduced and `f` dominant" is replaced by "`𝒪_x` a domain at the points over
`y`", without which the statement is false (see the module docstring). -/
def SmoothOfMultiplicityOneStatement : Prop :=
  ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y) [LocallyOfFinitePresentation f] [IsLocallyNoetherian Y]
    (y : Y), IsRegularLocalRing (Y.presheaf.stalk y) →
    (∀ x, f x = y → IsDomain (X.presheaf.stalk x)) →
    (∀ x' : X, f x' = y →
      ringKrullDim ((f.fiber (f x')).presheaf.stalk (f.asFiber x')) = 0 →
        ringKrullDim (X.presheaf.stalk x') = ringKrullDim (Y.presheaf.stalk (f x')) ∧
          (maximalIdeal (Y.presheaf.stalk (f x'))).map (f.stalkMap x').hom =
            maximalIdeal (X.presheaf.stalk x')) →
    Smooth ((f.fiber y).reductionι ≫ f.fiberToSpecResidueField y) →
    ∀ x, f x = y → x ∈ f.smoothLocus

end Statements

end SGA.SGA1.ExposeII
