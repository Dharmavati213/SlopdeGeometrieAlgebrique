/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.LocalRingsExcellent
import SGA.SGA1.ExposeXII.AnalyticGluing
import SGA.SGA1.ExposeXII.MorphismComparisonScheme
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.RingTheory.RegularRing.GlobalDimension

/-!
# SGA 1, Exposé XII, 2.1 (iv), (vi), (vii), (viii): `X` is regular (normal, reduced) iff `X^an` is

XII.2.1 says that a `ℂ`-scheme `X` locally of finite type is (iv) regular, (vi) normal,
(vii) reduced, (viii) of dimension `n` if and only if `X^an` is. An analytic space is regular
(resp. reduced, normal) when all its local rings are regular (resp. reduced, normal domains), its
dimension is the supremum of the dimensions of its local rings, and this is how the properties of
`X^an` are stated here.

SGA reduces to the closed points of `X` by the openness of the reduced and normal loci of the
excellent scheme `X`. Here the reduction uses only that every point of the Jacobson scheme `X`
specializes to a closed point `y`, so that its local ring is a localization of `𝒪_{X, y}`
(`forall_stalk_of_forall_mem_closedPoints`). At a closed point `φ(x)` the comparison of
`𝒪_{X, φ(x)}` with `𝒪_{X^an, x}` is `IsComparisonHom.isReduced_iff` and
`IsComparisonHom.isDomain_and_isIntegrallyClosed_iff` (`LocalRingsExcellent.lean`).

* `LocallyRingedSpaceComparison.isReduced_iff_forall_isReduced_stalk_of_comparison`,
  `LocallyRingedSpaceComparison.isNormal_iff_forall_stalk_of_comparison`: for an abstract
  comparison morphism `φ : X' → X` reaching every closed point of `X`, with `X` locally of finite
  type over a field;
* `AnalyticGluing.isReduced_iff_forall_isReduced_stalk_analyticSpace`,
  `AnalyticGluing.isNormal_iff_forall_stalk_analyticSpace`: XII.2.1 (vii), (vi) for separated `X`
  (the analytic space `X^an` is constructed for separated `X` only);
* `AffineAnalytification.isReduced_iff_forall_isReduced_stalk`,
  `AffineAnalytification.isNormal_iff_forall_stalk`: XII.2.1 (vii), (vi) for `X = Spec A`;
* `AnalyticGluing.forall_isRegularLocalRing_stalk_iff_forall_stalk_analyticSpace`,
  `AnalyticGluing.topologicalKrullDim_eq_iSup_ringKrullDim_stalk_analyticSpace`: XII.2.1 (iv),
  (viii) for separated `X` (no excellence is needed for these two);
* `AnalyticGluing.isMaximalCohenMacaulay_stalk_analyticSpace_iff`: XII.2.1 (ii) at a point.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry IsLocalRing

namespace SGA.SGA1.ExposeXII

namespace LocallyRingedSpaceComparison

/-- In a Jacobson scheme every point specializes to a closed point, so a property of rings that
is invariant under isomorphism and passes to localizations at primes holds for all local rings as
soon as it holds for the local rings at closed points. -/
theorem forall_stalk_of_forall_mem_closedPoints {X : Scheme.{u}} [JacobsonSpace X]
    (P : ∀ (R : Type u) [CommRing R], Prop)
    (hequiv : ∀ (R S : Type u) [CommRing R] [CommRing S], (R ≃+* S) → P R → P S)
    (hloc : ∀ (R : Type u) [CommRing R] (p : Ideal R) [p.IsPrime],
      P R → P (Localization.AtPrime p))
    (h : ∀ y ∈ closedPoints X, P (X.presheaf.stalk y)) (x : X) : P (X.presheaf.stalk x) := by
  obtain ⟨y, hy, hycl⟩ := nonempty_inter_closedPoints (Z := closure {x})
    ⟨x, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  have hxU : x ∈ U := hxy.mem_open U.isOpen hyU
  let px := hU.primeIdealOf ⟨x, hxU⟩
  let py := hU.primeIdealOf ⟨y, hyU⟩
  have hle : px.asIdeal ≤ py.asIdeal := by
    refine (PrimeSpectrum.le_iff_specializes px py).mpr ?_
    exact ((subtype_specializes_iff (⟨x, hxU⟩ : U) ⟨y, hyU⟩).mpr hxy).map
      hU.isoSpec.hom.continuous
  let S := X.presheaf.stalk y
  let T := X.presheaf.stalk x
  let algS : Algebra Γ(X, U) S := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hyU⟩
  let algT : Algebra Γ(X, U) T := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have : IsLocalization.AtPrime S py.asIdeal := hU.isLocalization_stalk ⟨y, hyU⟩
  have : IsLocalization.AtPrime T px.asIdeal := hU.isLocalization_stalk ⟨x, hxU⟩
  have hdisj : Disjoint (py.asIdeal.primeCompl : Set Γ(X, U)) px.asIdeal :=
    Set.disjoint_left.mpr fun a ha hax ↦ ha (hle hax)
  let q : Ideal S := px.asIdeal.map (algebraMap Γ(X, U) S)
  have hq : q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint py.asIdeal.primeCompl S _ px.isPrime hdisj
  have hqc : q.comap (algebraMap Γ(X, U) S) = px.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint py.asIdeal.primeCompl S px.isPrime hdisj
  have : IsLocalization.AtPrime (Localization.AtPrime q) px.asIdeal := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      py.asIdeal.primeCompl (Localization.AtPrime q) q
    convert this
    exact hqc.symm
  exact hequiv _ _
    (IsLocalization.algEquiv px.asIdeal.primeCompl (Localization.AtPrime q) T).toRingEquiv
    (hloc S q (h y hycl))

variable {K : Type u} [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K)) [LocallyOfFiniteType sX]
  {X' : LocallyRingedSpace.{u}} {φ : X' ⟶ X.toLocallyRingedSpace}

include sX in
/-- The local rings of a scheme locally of finite type over a field are excellent
(EGA IV 7.8.3 (ii), (iii)). -/
theorem isExcellent_stalk_of_field (x : X) : IsExcellent (X.presheaf.stalk x) :=
  isExcellent_stalk_of_locallyOfFiniteType
    ((isExcellent_of_standard_classes_and_finiteType.{u, u}).1 K) sX x

include sX in
/-- XII.2.1 (vii) at a point: for a comparison morphism `φ : X' → X` to a scheme locally of finite
type over a field, `𝒪_{X, φ(x')}` is reduced if and only if `𝒪_{X', x'}` is. -/
theorem isReduced_stalk_iff_of_comparison (hφ : IsComparison φ) (x' : X') :
    IsReduced (X.presheaf.stalk (φ.base x')) ↔ IsReduced (X'.presheaf.stalk x') :=
  have := hφ.isNoetherianRing_stalk x'
  have := hφ.isNoetherianRing_stalk_base x'
  (hφ.isComparisonHom x').isReduced_iff (isExcellent_stalk_of_field sX (φ.base x'))

include sX in
/-- XII.2.1 (vi) at a point: for a comparison morphism `φ : X' → X` to a scheme locally of finite
type over a field, `𝒪_{X, φ(x')}` is a normal domain if and only if `𝒪_{X', x'}` is. -/
theorem isDomain_and_isIntegrallyClosed_stalk_iff_of_comparison (hφ : IsComparison φ) (x' : X') :
    IsDomain (X.presheaf.stalk (φ.base x')) ∧ IsIntegrallyClosed (X.presheaf.stalk (φ.base x')) ↔
      IsDomain (X'.presheaf.stalk x') ∧ IsIntegrallyClosed (X'.presheaf.stalk x') :=
  have := hφ.isNoetherianRing_stalk x'
  have := hφ.isNoetherianRing_stalk_base x'
  (hφ.isComparisonHom x').isDomain_and_isIntegrallyClosed_iff
    (isExcellent_stalk_of_field sX (φ.base x'))

/-- XII.2.1 (ii) at a point: for a comparison morphism `φ : X' → X`, `𝒪_{X, φ(x')}` is
Cohen–Macaulay if and only if `𝒪_{X', x'}` is. -/
theorem isMaximalCohenMacaulay_stalk_iff_of_comparison (hφ : IsComparison φ) (x' : X') :
    Module.IsMaximalCohenMacaulay (X.presheaf.stalk (φ.base x'))
        (X.presheaf.stalk (φ.base x')) ↔
      Module.IsMaximalCohenMacaulay (X'.presheaf.stalk x') (X'.presheaf.stalk x') :=
  have := hφ.isNoetherianRing_stalk x'
  have := hφ.isNoetherianRing_stalk_base x'
  (hφ.isComparisonHom x').isMaximalCohenMacaulay_iff

include sX in
/-- XII.2.1 (vii) for an abstract comparison morphism: let `X` be a scheme locally of finite type
over a field and `φ : X' → X` a comparison morphism reaching every closed point of `X` (e.g.
`X^an → X`). Then `X` is reduced if and only if all local rings of `X'` are reduced. -/
theorem isReduced_iff_forall_isReduced_stalk_of_comparison (hφ : IsComparison φ)
    (hrange : closedPoints X ⊆ Set.range φ.base) :
    IsReduced X ↔ ∀ x', IsReduced (X'.presheaf.stalk x') := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace sX
  refine ⟨fun _ x' ↦ (isReduced_stalk_iff_of_comparison sX hφ x').mp inferInstance, fun h ↦ ?_⟩
  have key : ∀ x : X, IsReduced (X.presheaf.stalk x) :=
    forall_stalk_of_forall_mem_closedPoints (fun R _ ↦ IsReduced R)
      (fun R S _ _ e _ ↦ isReduced_of_injective e.symm.toRingHom e.symm.injective)
      (fun R _ p _ _ ↦ inferInstance) fun y hy ↦ by
        obtain ⟨x', rfl⟩ := hrange hy
        exact (isReduced_stalk_iff_of_comparison sX hφ x').mpr (h x')
  exact isReduced_of_isReduced_stalk X

include sX in
/-- XII.2.1 (vi) for an abstract comparison morphism: let `X` be a scheme locally of finite type
over a field and `φ : X' → X` a comparison morphism reaching every closed point of `X` (e.g.
`X^an → X`). Then `X` is normal if and only if all local rings of `X'` are normal domains. -/
theorem isNormal_iff_forall_stalk_of_comparison (hφ : IsComparison φ)
    (hrange : closedPoints X ⊆ Set.range φ.base) :
    IsNormal X ↔
      ∀ x', IsDomain (X'.presheaf.stalk x') ∧ IsIntegrallyClosed (X'.presheaf.stalk x') := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace sX
  refine ⟨fun hX x' ↦ (isDomain_and_isIntegrallyClosed_stalk_iff_of_comparison sX hφ x').mp
    ⟨hX.stalk_isDomain _, hX.stalk_normal _⟩, fun h ↦ ?_⟩
  have key : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) :=
    forall_stalk_of_forall_mem_closedPoints (fun R _ ↦ IsDomain R ∧ IsIntegrallyClosed R)
      (fun R S _ _ e ⟨_, _⟩ ↦ ⟨e.symm.toMulEquiv.isDomain _, .of_equiv e⟩)
      (fun R _ p _ ⟨_, _⟩ ↦ IsNormalRing.of_isIntegrallyClosed R p) fun y hy ↦ by
        obtain ⟨x', rfl⟩ := hrange hy
        exact (isDomain_and_isIntegrallyClosed_stalk_iff_of_comparison sX hφ x').mpr (h x')
  exact ⟨fun x ↦ (key x).1, fun x ↦ (key x).2⟩

omit [LocallyOfFiniteType sX] in
/-- XII.2.1 (iv) at a point: for a comparison morphism `φ : X' → X`, `𝒪_{X, φ(x')}` is regular if
and only if `𝒪_{X', x'}` is. -/
theorem isRegularLocalRing_stalk_iff_of_comparison (hφ : IsComparison φ) (x' : X') :
    IsRegularLocalRing (X.presheaf.stalk (φ.base x')) ↔
      IsRegularLocalRing (X'.presheaf.stalk x') := by
  have := hφ.isNoetherianRing_stalk x'
  have := hφ.isNoetherianRing_stalk_base x'
  algebraize [(φ.stalkMap x').hom]
  have : IsLocalHom (algebraMap (X.presheaf.stalk (φ.base x')) (X'.presheaf.stalk x')) :=
    inferInstanceAs (IsLocalHom (φ.stalkMap x').hom)
  have : Module.Flat (X.presheaf.stalk (φ.base x')) (X'.presheaf.stalk x') :=
    (hφ.isComparisonHom x').flat
  exact ExposeI.isRegularLocalRing_iff_of_flat (hφ.isComparisonHom x').map_maximalIdeal

omit [LocallyOfFiniteType sX] in
/-- XII.2.1 (viii) at a point: for a comparison morphism `φ : X' → X`, `𝒪_{X, φ(x')}` and
`𝒪_{X', x'}` have the same dimension. -/
theorem ringKrullDim_stalk_eq_of_comparison (hφ : IsComparison φ) (x' : X') :
    ringKrullDim (X.presheaf.stalk (φ.base x')) = ringKrullDim (X'.presheaf.stalk x') := by
  have := hφ.isNoetherianRing_stalk x'
  have := hφ.isNoetherianRing_stalk_base x'
  algebraize [(φ.stalkMap x').hom]
  have : IsLocalHom (algebraMap (X.presheaf.stalk (φ.base x')) (X'.presheaf.stalk x')) :=
    inferInstanceAs (IsLocalHom (φ.stalkMap x').hom)
  have : Module.Flat (X.presheaf.stalk (φ.base x')) (X'.presheaf.stalk x') :=
    (hφ.isComparisonHom x').flat
  exact ExposeI.ringKrullDim_eq_of_flat_of_map_maximalIdeal
    (hφ.isComparisonHom x').map_maximalIdeal

omit [LocallyOfFiniteType sX] in
/-- XII.2.1 (iv) for an abstract comparison morphism: let `X` be a Jacobson scheme and
`φ : X' → X` a comparison morphism reaching every closed point of `X` (e.g. `X^an → X`). Then
`X` is regular if and only if all local rings of `X'` are regular. -/
theorem forall_isRegularLocalRing_stalk_iff_of_comparison [JacobsonSpace X]
    (hφ : IsComparison φ) (hrange : closedPoints X ⊆ Set.range φ.base) :
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ↔
      ∀ x', IsRegularLocalRing (X'.presheaf.stalk x') := by
  refine ⟨fun h x' ↦ (isRegularLocalRing_stalk_iff_of_comparison hφ x').mp (h _), fun h ↦ ?_⟩
  refine forall_stalk_of_forall_mem_closedPoints (fun R _ ↦ IsRegularLocalRing R)
    (fun R S _ _ e _ ↦ IsRegularLocalRing.of_ringEquiv e) (fun R _ p _ _ ↦ ?_) fun y hy ↦ ?_
  · have : IsRegularRing R := ((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).mp ‹_›
    infer_instance
  · obtain ⟨x', rfl⟩ := hrange hy
    exact (isRegularLocalRing_stalk_iff_of_comparison hφ x').mpr (h x')

omit [LocallyOfFiniteType sX] in
/-- XII.2.1 (viii) for an abstract comparison morphism: let `X` be a Jacobson scheme and
`φ : X' → X` a comparison morphism reaching every closed point of `X` (e.g. `X^an → X`). Then
the dimension of `X` is the supremum of the dimensions of the local rings of `X'` (which is the
dimension of the analytic space `X' = X^an`). -/
theorem topologicalKrullDim_eq_iSup_ringKrullDim_stalk_of_comparison [JacobsonSpace X]
    (hφ : IsComparison φ) (hrange : closedPoints X ⊆ Set.range φ.base) :
    topologicalKrullDim X = ⨆ x' : X', ringKrullDim (X'.presheaf.stalk x') := by
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun x' ↦ ?_)
  · refine forall_stalk_of_forall_mem_closedPoints
      (fun R _ ↦ ringKrullDim R ≤ ⨆ x' : X', ringKrullDim (X'.presheaf.stalk x'))
      (fun R S _ _ e h ↦ (ringKrullDim_eq_of_ringEquiv e).symm.trans_le h)
      (fun R _ p _ h ↦ le_trans ?_ h) (fun y hy ↦ ?_) x
    · rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
      exact Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top ‹_›)
    · obtain ⟨x', rfl⟩ := hrange hy
      rw [ringKrullDim_stalk_eq_of_comparison hφ x']
      exact le_iSup (fun x' : X' ↦ ringKrullDim (X'.presheaf.stalk x')) x'
  · rw [← ringKrullDim_stalk_eq_of_comparison hφ x']
    exact le_iSup (fun x : X ↦ ringKrullDim (X.presheaf.stalk x)) (φ.base x')

end LocallyRingedSpaceComparison

namespace AnalyticGluing

open LocallyRingedSpaceComparison

variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

variable {X} in
/-- XII.2.1 (vii) at a point: `𝒪_{X, φ(x)}` is reduced if and only if `𝒪_{X^an, x}` is. -/
theorem isReduced_stalk_analyticSpace_iff (x : analyticSpace X) :
    IsReduced (X.presheaf.stalk ((toScheme X).base x)) ↔
      IsReduced ((analyticSpace X).presheaf.stalk x) :=
  isReduced_stalk_iff_of_comparison (X ↘ Spec (.of ℂ)) isComparison_toScheme x

variable {X} in
/-- XII.2.1 (vi) at a point: `𝒪_{X, φ(x)}` is a normal domain if and only if `𝒪_{X^an, x}`
is. -/
theorem isDomain_and_isIntegrallyClosed_stalk_analyticSpace_iff (x : analyticSpace X) :
    IsDomain (X.presheaf.stalk ((toScheme X).base x)) ∧
        IsIntegrallyClosed (X.presheaf.stalk ((toScheme X).base x)) ↔
      IsDomain ((analyticSpace X).presheaf.stalk x) ∧
        IsIntegrallyClosed ((analyticSpace X).presheaf.stalk x) :=
  isDomain_and_isIntegrallyClosed_stalk_iff_of_comparison (X ↘ Spec (.of ℂ))
    isComparison_toScheme x

variable {X} in
/-- XII.2.1 (ii) at a point: `𝒪_{X, φ(x)}` is Cohen–Macaulay if and only if `𝒪_{X^an, x}`
is. -/
theorem isMaximalCohenMacaulay_stalk_analyticSpace_iff (x : analyticSpace X) :
    Module.IsMaximalCohenMacaulay (X.presheaf.stalk ((toScheme X).base x))
        (X.presheaf.stalk ((toScheme X).base x)) ↔
      Module.IsMaximalCohenMacaulay ((analyticSpace X).presheaf.stalk x)
        ((analyticSpace X).presheaf.stalk x) :=
  isMaximalCohenMacaulay_stalk_iff_of_comparison isComparison_toScheme x

variable {X} in
/-- XII.2.1 (iv) at a point: `𝒪_{X, φ(x)}` is regular if and only if `𝒪_{X^an, x}` is. -/
theorem isRegularLocalRing_stalk_analyticSpace_iff (x : analyticSpace X) :
    IsRegularLocalRing (X.presheaf.stalk ((toScheme X).base x)) ↔
      IsRegularLocalRing ((analyticSpace X).presheaf.stalk x) :=
  isRegularLocalRing_stalk_iff_of_comparison isComparison_toScheme x

variable {X} in
/-- XII.2.1 (viii) at a point: `𝒪_{X, φ(x)}` and `𝒪_{X^an, x}` have the same dimension. -/
theorem ringKrullDim_stalk_analyticSpace (x : analyticSpace X) :
    ringKrullDim (X.presheaf.stalk ((toScheme X).base x)) =
      ringKrullDim ((analyticSpace X).presheaf.stalk x) :=
  ringKrullDim_stalk_eq_of_comparison isComparison_toScheme x

/-- XII.2.1 (iv): a separated `ℂ`-scheme `X` locally of finite type is regular (all its local
rings are regular) if and only if `X^an` is. (SGA does not assume `X` separated; `X^an` is
constructed here for separated `X` only.) -/
theorem forall_isRegularLocalRing_stalk_iff_forall_stalk_analyticSpace :
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ↔
      ∀ x : analyticSpace X, IsRegularLocalRing ((analyticSpace X).presheaf.stalk x) :=
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  forall_isRegularLocalRing_stalk_iff_of_comparison isComparison_toScheme
    range_toScheme_base.symm.subset

/-- XII.2.1 (viii): the dimension of a separated `ℂ`-scheme `X` locally of finite type is the
dimension of `X^an`, the supremum of the dimensions of the local rings of `X^an`. (SGA states
"`X` is of dimension `n` iff `X^an` is"; `X^an` is constructed here for separated `X` only.) -/
theorem topologicalKrullDim_eq_iSup_ringKrullDim_stalk_analyticSpace :
    topologicalKrullDim X =
      ⨆ x : analyticSpace X, ringKrullDim ((analyticSpace X).presheaf.stalk x) :=
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  topologicalKrullDim_eq_iSup_ringKrullDim_stalk_of_comparison isComparison_toScheme
    range_toScheme_base.symm.subset

/-- XII.2.1 (vii): a separated `ℂ`-scheme `X` locally of finite type is reduced if and only if
`X^an` is reduced, i.e. all its local rings are reduced. (SGA does not assume `X` separated;
`X^an` is constructed here for separated `X` only.) -/
theorem isReduced_iff_forall_isReduced_stalk_analyticSpace :
    IsReduced X ↔ ∀ x : analyticSpace X, IsReduced ((analyticSpace X).presheaf.stalk x) :=
  isReduced_iff_forall_isReduced_stalk_of_comparison (X ↘ Spec (.of ℂ)) isComparison_toScheme
    range_toScheme_base.symm.subset

/-- XII.2.1 (vi): a separated `ℂ`-scheme `X` locally of finite type is normal if and only if
`X^an` is normal, i.e. all its local rings are normal domains. (SGA does not assume `X`
separated; `X^an` is constructed here for separated `X` only.) -/
theorem isNormal_iff_forall_stalk_analyticSpace :
    IsNormal X ↔ ∀ x : analyticSpace X, IsDomain ((analyticSpace X).presheaf.stalk x) ∧
      IsIntegrallyClosed ((analyticSpace X).presheaf.stalk x) :=
  isNormal_iff_forall_stalk_of_comparison (X ↘ Spec (.of ℂ)) isComparison_toScheme
    range_toScheme_base.symm.subset

end AnalyticGluing

namespace AffineAnalytification

open LocallyRingedSpaceComparison

variable (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FinitePresentation ℂ A]

/-- XII.2.1 (vii), affine case: a `ℂ`-algebra `A` of finite type is reduced if and only if all
local rings of `Spec(A)^an` are reduced. -/
theorem isReduced_iff_forall_isReduced_stalk :
    IsReduced A ↔ ∀ x : affineAnalytification ℂ A,
      IsReduced ((affineAnalytification ℂ A).presheaf.stalk x) :=
  (affine_isReduced_iff (.of A)).symm.trans
    (isReduced_iff_forall_isReduced_stalk_of_comparison (structureMorphism A)
      (isComparison_affineToSpec ℂ A) (range_affineToSpec_base A).symm.subset)

/-- XII.2.1 (vi), affine case: for a `ℂ`-algebra `A` of finite type, `Spec A` is normal if and
only if all local rings of `Spec(A)^an` are normal domains. -/
theorem isNormal_iff_forall_stalk :
    IsNormal (Spec (.of A)) ↔ ∀ x : affineAnalytification ℂ A,
      IsDomain ((affineAnalytification ℂ A).presheaf.stalk x) ∧
        IsIntegrallyClosed ((affineAnalytification ℂ A).presheaf.stalk x) :=
  isNormal_iff_forall_stalk_of_comparison (structureMorphism A)
    (isComparison_affineToSpec ℂ A) (range_affineToSpec_base A).symm.subset

end AffineAnalytification

end SGA.SGA1.ExposeXII
