/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.LocalRingsSerre
import StacksFrontier.AlgebraicGeometry.Properties.Serre
import StacksFrontier.RingTheory.CohenMacaulay.Localization
import StacksFrontier.RingTheory.Depth.RingEquiv

/-!
# SGA 1, Exposé XII, 2.1 (ii), (iii), (v): `X` is Cohen–Macaulay, `(Sₙ)`, `(Rₙ)` iff `X^an` is

Let `X` be a scheme locally of finite type over `ℂ`. XII.2.1 says that `X` is (ii) Cohen–Macaulay,
(iii) satisfies `(Sₙ)`, (v) satisfies `(Rₙ)` if and only if `X^an` does. For `X^an` the property
means that all the local rings have it. A ring satisfies `(Sₙ)` (resp. `(Rₙ)`) when its localizations
at all prime ideals satisfy the condition on depth (resp. regularity).

`LocalRingsSerre.lean` compares the local rings of `X^an` with those of `X` at the closed points. Here
we pass from the closed points to all points. Every point of `X` specializes to a closed point, and the
three properties pass to localizations.

* `hasPropertySk_iff_forall_stalk`, `isRegularInCodimension_iff_forall_stalk`: a scheme satisfies
  `(Sₙ)` (resp. `(Rₙ)`) if and only if all its local rings do.
* `AnalyticGluing.forall_isMaximalCohenMacaulay_iff`, `AnalyticGluing.hasPropertySk_iff`,
  `AnalyticGluing.isRegularInCodimension_iff`: XII.2.1 (ii), (iii), (v).
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry IsLocalRing

namespace SGA.SGA1.ExposeXII

/-! ### Rings -/

section Rings

/-- The condition of `(Sₖ)` at one local ring is invariant under isomorphism. -/
lemma min_le_depth_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (e : A ≃+* B) {k : ℕ}
    (h : min (k : WithBot ℕ∞) (ringKrullDim A) ≤
      (Module.depth A (maximalIdeal A) A : WithBot ℕ∞)) :
    min (k : WithBot ℕ∞) (ringKrullDim B) ≤
      (Module.depth B (maximalIdeal B) B : WithBot ℕ∞) := by
  rwa [← ringKrullDim_eq_of_ringEquiv e, ← Module.depth_self_eq_of_ringEquiv e]

variable {R S : Type u} [CommRing R] [CommRing S]

theorem _root_.HasSerreCondition.of_ringEquiv' {k : ℕ} (h : HasSerreCondition R k) (e : R ≃+* S) : HasSerreCondition S k := by
  intro p _
  exact min_le_depth_of_ringEquiv (Localization.localRingEquiv (p.comap e) p e rfl)
    (h (p.comap e))

theorem _root_.HasPropertyRk.of_ringEquiv' {k : ℕ} (h : HasPropertyRk R k) (e : R ≃+* S) :
    HasPropertyRk S k := by
  intro p _ hp
  have := h (p.comap e) (by rwa [← RingEquiv.height_comap e p] at hp)
  exact IsRegularLocalRing.of_ringEquiv (Localization.localRingEquiv (p.comap e) p e rfl)

/-- The localization of `R_p` at a prime ideal `q` is the localization of `R` at the inverse image of
`q`. -/
def localizationLocalizationEquiv (p : Ideal R) [p.IsPrime] (q : Ideal (Localization.AtPrime p))
    [q.IsPrime] : Localization.AtPrime (q.comap (algebraMap R (Localization.AtPrime p))) ≃+*
      Localization.AtPrime q :=
  haveI : IsLocalization.AtPrime (Localization.AtPrime q)
      (q.comap (algebraMap R (Localization.AtPrime p))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization p.primeCompl _ q
  (IsLocalization.algEquiv (q.comap (algebraMap R (Localization.AtPrime p))).primeCompl _
    _).toRingEquiv

theorem _root_.HasSerreCondition.localization' {k : ℕ} (h : HasSerreCondition R k) (p : Ideal R) [p.IsPrime] :
    HasSerreCondition (Localization.AtPrime p) k :=
  fun q _ ↦ min_le_depth_of_ringEquiv (localizationLocalizationEquiv p q) (h _)

theorem _root_.HasPropertyRk.localization' {k : ℕ} (h : HasPropertyRk R k) (p : Ideal R)
    [p.IsPrime] : HasPropertyRk (Localization.AtPrime p) k := by
  intro q _ hq
  rw [← IsLocalization.height_under p.primeCompl] at hq
  have := h (q.comap (algebraMap R (Localization.AtPrime p))) hq
  exact IsRegularLocalRing.of_ringEquiv (localizationLocalizationEquiv p q)

/-- A local ring is its own localization at the maximal ideal. -/
def localizationMaximalIdealEquiv (R : Type u) [CommRing R] [IsLocalRing R] :
    Localization.AtPrime (maximalIdeal R) ≃+* R :=
  (IsLocalization.atUnits R (maximalIdeal R).primeCompl (fun x hx ↦ by
    have : x ∉ maximalIdeal R := hx
    exact (IsLocalRing.notMem_maximalIdeal).mp this)).toRingEquiv.symm

end Rings

/-! ### Schemes -/

section Schemes

variable {X : Scheme.{u}}

/-- The localization of a local ring `𝒪_{X, y}` at a prime ideal is the local ring of `X` at a
point. -/
theorem exists_localization_stalk_equiv (y : X) (q : Ideal (X.presheaf.stalk y)) [q.IsPrime] :
    ∃ x : X, Nonempty (Localization.AtPrime q ≃+* X.presheaf.stalk x) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let S := X.presheaf.stalk y
  let algS : Algebra Γ(X, U) S := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hyU⟩
  have : IsLocalization.AtPrime S (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y, hyU⟩
  let p : Ideal Γ(X, U) := q.comap (algebraMap Γ(X, U) S)
  have hp : p.IsPrime := inferInstance
  let x : U := hU.isoSpec.inv (⟨p, hp⟩ : PrimeSpectrum Γ(X, U))
  have hx : hU.primeIdealOf x = ⟨p, hp⟩ := by
    change (hU.isoSpec.inv ≫ hU.isoSpec.hom) (⟨p, hp⟩ : PrimeSpectrum Γ(X, U)) = _
    rw [Iso.inv_hom_id]
    rfl
  let T := X.presheaf.stalk x.1
  let algT : Algebra Γ(X, U) T := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have hT : IsLocalization.AtPrime T p := by
    have := hU.isLocalization_stalk x
    rwa [hx] at this
  have hL : IsLocalization.AtPrime (Localization.AtPrime q) p :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl (Localization.AtPrime q) q
  exact ⟨x.1, ⟨(IsLocalization.algEquiv p.primeCompl (Localization.AtPrime q) T).toRingEquiv⟩⟩

/-- A scheme satisfies `(Sₖ)` if and only if all its local rings do. -/
theorem hasPropertySk_iff_forall_stalk [IsLocallyNoetherian X] (k : ℕ) :
    HasPropertySk X k ↔ ∀ x : X, HasSerreCondition (X.presheaf.stalk x) k := by
  rw [hasPropertySk_iff]
  refine ⟨fun h x q _ ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x', ⟨e⟩⟩ := exists_localization_stalk_equiv x q
    exact min_le_depth_of_ringEquiv e.symm (h x')
  · exact min_le_depth_of_ringEquiv (localizationMaximalIdealEquiv _) (h x (maximalIdeal _))

/-- A scheme satisfies `(Rₖ)` if and only if all its local rings do. -/
theorem isRegularInCodimension_iff_forall_stalk (k : ℕ) :
    IsRegularInCodimension X k ↔ ∀ x : X, HasPropertyRk (X.presheaf.stalk x) k := by
  refine ⟨fun h x q _ hq ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x', ⟨e⟩⟩ := exists_localization_stalk_equiv x q
    have hd : ringKrullDim (X.presheaf.stalk x') ≤ (k : WithBot ℕ∞) := by
      rw [← ringKrullDim_eq_of_ringEquiv e, IsLocalization.AtPrime.ringKrullDim_eq_height q]
      exact_mod_cast hq
    have := h x' hd
    exact IsRegularLocalRing.of_ringEquiv e.symm
  · have hd : (maximalIdeal (X.presheaf.stalk x)).height ≤ (k : ℕ∞) := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at hx
      exact_mod_cast hx
    have := h x (maximalIdeal _) hd
    exact IsRegularLocalRing.of_ringEquiv (localizationMaximalIdealEquiv _)

end Schemes

/-! ### Comparison morphisms -/

namespace LocallyRingedSpaceComparison

variable {X : Scheme.{u}} {X' : LocallyRingedSpace.{u}} {φ : X' ⟶ X.toLocallyRingedSpace}

/-- XII.2.1 (ii) for an abstract comparison morphism: let `X` be a locally noetherian Jacobson scheme
and `φ : X' → X` a comparison morphism reaching every closed point of `X` (e.g. `X^an → X`). Then all
local rings of `X` are Cohen–Macaulay if and only if all local rings of `X'` are. -/
theorem forall_isMaximalCohenMacaulay_iff_of_comparison [JacobsonSpace X] [IsLocallyNoetherian X]
    (hφ : IsComparison φ) (hrange : closedPoints X ⊆ Set.range φ.base) :
    (∀ x : X, Module.IsMaximalCohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x)) ↔
      ∀ x', Module.IsMaximalCohenMacaulay (X'.presheaf.stalk x') (X'.presheaf.stalk x') := by
  refine ⟨fun h x' ↦ (isMaximalCohenMacaulay_stalk_iff_of_comparison hφ x').mp (h _), fun h x ↦ ?_⟩
  let P (R : Type u) [CommRing R] : Prop :=
    ∃ _ : IsLocalRing R, IsNoetherianRing R ∧ Module.IsMaximalCohenMacaulay R R
  have hP : P (X.presheaf.stalk x) := by
    refine forall_stalk_of_forall_mem_closedPoints P (fun R S _ _ e ⟨_, _, hR⟩ ↦ ?_)
      (fun R _ p _ ⟨_, _, hR⟩ ↦ ?_) (fun y hy ↦ ?_) x
    · have : IsLocalRing S := e.isLocalRing
      exact ⟨inferInstance, isNoetherianRing_of_ringEquiv R e,
        (Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv e).mp hR⟩
    · exact ⟨inferInstance, inferInstance, hR.of_isLocalization_atPrime p _⟩
    · obtain ⟨x', rfl⟩ := hrange hy
      exact ⟨inferInstance, inferInstance,
        (isMaximalCohenMacaulay_stalk_iff_of_comparison hφ x').mpr (h x')⟩
  exact hP.choose_spec.2

variable {K : Type u} [Field K] (sX : X ⟶ Spec (.of K)) [LocallyOfFiniteType sX]

include sX in
/-- XII.2.1 (iii) for an abstract comparison morphism: let `X` be a scheme locally of finite type over
a field and `φ : X' → X` a comparison morphism reaching every closed point of `X`. Then `X` satisfies
`(Sₖ)` if and only if all local rings of `X'` do. -/
theorem forall_hasSerreCondition_iff_of_comparison (hφ : IsComparison φ)
    (hrange : closedPoints X ⊆ Set.range φ.base) (k : ℕ) :
    (∀ x : X, HasSerreCondition (X.presheaf.stalk x) k) ↔ ∀ x', HasSerreCondition (X'.presheaf.stalk x') k := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace sX
  have key (x' : X') := hasSerreCondition_stalk_iff_of_comparison sX hφ x' k
  refine ⟨fun h x' ↦ (key x').mp (h _), fun h ↦ ?_⟩
  refine forall_stalk_of_forall_mem_closedPoints (fun R _ ↦ HasSerreCondition R k)
    (fun R S _ _ e h ↦ h.of_ringEquiv' e) (fun R _ p _ h ↦ h.localization' p) fun y hy ↦ ?_
  obtain ⟨x', rfl⟩ := hrange hy
  exact (key x').mpr (h x')

include sX in
/-- XII.2.1 (v) for an abstract comparison morphism: let `X` be a scheme locally of finite type over a
field and `φ : X' → X` a comparison morphism reaching every closed point of `X`. Then `X` satisfies
`(Rₖ)` if and only if all local rings of `X'` do. -/
theorem forall_hasPropertyRk_iff_of_comparison (hφ : IsComparison φ)
    (hrange : closedPoints X ⊆ Set.range φ.base) (k : ℕ) :
    (∀ x : X, HasPropertyRk (X.presheaf.stalk x) k) ↔
      ∀ x', HasPropertyRk (X'.presheaf.stalk x') k := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace sX
  have key (x' : X') := hasPropertyRk_stalk_iff_of_comparison sX hφ x' k
  refine ⟨fun h x' ↦ (key x').mp (h _), fun h ↦ ?_⟩
  refine forall_stalk_of_forall_mem_closedPoints (fun R _ ↦ HasPropertyRk R k)
    (fun R S _ _ e h ↦ h.of_ringEquiv' e) (fun R _ p _ h ↦ h.localization' p) fun y hy ↦ ?_
  obtain ⟨x', rfl⟩ := hrange hy
  exact (key x').mpr (h x')

end LocallyRingedSpaceComparison

/-! ### XII.2.1 -/

namespace AnalyticGluing

open LocallyRingedSpaceComparison

variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

/-- XII.2.1 (ii): a separated `ℂ`-scheme `X` locally of finite type is Cohen–Macaulay (all its local
rings are) if and only if `X^an` is. (SGA does not assume `X` separated; `X^an` is constructed here
for separated `X` only.) -/
theorem forall_isMaximalCohenMacaulay_iff :
    (∀ x : X, Module.IsMaximalCohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x)) ↔
      ∀ x : analyticSpace X, Module.IsMaximalCohenMacaulay ((analyticSpace X).presheaf.stalk x)
        ((analyticSpace X).presheaf.stalk x) :=
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  forall_isMaximalCohenMacaulay_iff_of_comparison isComparison_toScheme
    range_toScheme_base.symm.subset

/-- XII.2.1 (iii): a separated `ℂ`-scheme `X` locally of finite type satisfies `(Sₖ)` if and only if
`X^an` does, that is, all its local rings satisfy `(Sₖ)` (at all their prime ideals). (SGA does not
assume `X` separated; `X^an` is constructed here for separated `X` only.) -/
theorem hasPropertySk_iff (k : ℕ) [IsLocallyNoetherian X] :
    HasPropertySk X k ↔ ∀ x : analyticSpace X, HasSerreCondition ((analyticSpace X).presheaf.stalk x) k :=
  (hasPropertySk_iff_forall_stalk k).trans
    (forall_hasSerreCondition_iff_of_comparison (X ↘ Spec (.of ℂ)) isComparison_toScheme
      range_toScheme_base.symm.subset k)

/-- XII.2.1 (v): a separated `ℂ`-scheme `X` locally of finite type satisfies `(Rₖ)` (it is regular in
codimension `≤ k`) if and only if `X^an` does, that is, all its local rings satisfy `(Rₖ)` (at all
their prime ideals). (SGA does not assume `X` separated; `X^an` is constructed here for separated `X`
only.) -/
theorem isRegularInCodimension_iff (k : ℕ) :
    IsRegularInCodimension X k ↔
      ∀ x : analyticSpace X, HasPropertyRk ((analyticSpace X).presheaf.stalk x) k :=
  (isRegularInCodimension_iff_forall_stalk k).trans
    (forall_hasPropertyRk_iff_of_comparison (X ↘ Spec (.of ℂ)) isComparison_toScheme
      range_toScheme_base.symm.subset k)

end AnalyticGluing

end SGA.SGA1.ExposeXII
