/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeI.Fundamental
import SGA.SGA1.ExposeXII.InjectiveConverse
import SGA.SGA1.ExposeXII.MonomorphismComparison
import SGA.SGA1.ExposeXII.MorphismComparisonOpenImmersion

/-!
# SGA 1, XII.3.1 (ix) and (xi), with no condition that `f` is quasi-compact

Let `f : X ⟶ Y` be a morphism of separated schemes locally of finite type over `ℂ`.

* `isOpenImmersion_iff_analyticMap` (XII.3.1 (xi)): `f` is an open immersion if and only if `f^an` is.
* `isIso_iff_analyticMap` (XII.3.1 (ix)): `f` is an isomorphism if and only if `f^an` is.

`MorphismComparisonIso` and `MorphismComparisonOpenImmersion` ask in addition that `f` is quasi-compact.
SGA does not. The proof is the one of SGA: if `f^an` is an open immersion, then `f` is étale
(XII.3.1 (iii)) and radicial (XII.3.1 (vii)), so it is an open immersion by I.5.1.

SGA does not ask `X` and `Y` to be separated; here `X^an` is built for separated `X` only.
-/

open CategoryTheory AlgebraicGeometry Set

noncomputable section

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

/-- **XII.3.1 (xi)**: `f` is an open immersion if and only if `f^an` is an open immersion. SGA does not
ask `X` and `Y` to be separated. -/
theorem isOpenImmersion_iff_analyticMap :
    IsOpenImmersion f ↔ LocallyRingedSpace.IsOpenImmersion (analyticMap f) := by
  refine ⟨fun _ ↦ isOpenImmersion_analyticMap f, fun h ↦ ?_⟩
  have : Etale f := by
    refine (etale_iff_forall_analyticMap f).mpr fun x ↦ ?_
    have hbij : Function.Bijective ((analyticMap f).stalkMap x).hom :=
      ConcreteCategory.bijective_of_isIso ((analyticMap f).stalkMap x)
    exact ⟨RingHom.Flat.of_bijective hbij, IsLocalRing.map_maximalIdeal_of_surjective _ hbij.2⟩
  have : UniversallyInjective f :=
    universallyInjective_of_injective_analyticMap f h.base_open.injective
  exact ExposeI.isOpenImmersion_of_etale_of_universallyInjective f

/-- **XII.3.1 (ix)**: `f` is an isomorphism if and only if `f^an` is an isomorphism. SGA does not ask `X`
and `Y` to be separated. -/
theorem isIso_iff_analyticMap : IsIso f ↔ IsIso (analyticMap f) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ?_⟩
  have hopen : IsOpenImmersion f := (isOpenImmersion_iff_analyticMap f).mpr inferInstance
  have : IsIso (analyticMap f).base :=
    inferInstanceAs (IsIso (LocallyRingedSpace.forgetToTop.map (analyticMap f)))
  have hsurj : Function.Surjective (analyticMap f).base :=
    (ConcreteCategory.bijective_of_isIso (analyticMap f).base).2
  -- the image is open and contains all closed points
  have hJ : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (Y ↘ Spec (.of ℂ))
  have hrange : range f = univ := by
    by_contra hne
    have hcl : IsClosed (range f)ᶜ := f.isOpenEmbedding.isOpen_range.isClosed_compl
    have hne' : ((range f)ᶜ).Nonempty := nonempty_compl.2 hne
    have h1 : ((range f)ᶜ ∩ closedPoints Y).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have h2 := closure_inter_closedPoints hcl
      rw [hemp, closure_empty] at h2
      exact hne'.ne_empty h2.symm
    obtain ⟨y, hy, hyc⟩ := h1
    rw [← range_toScheme_base] at hyc
    obtain ⟨z, rfl⟩ := hyc
    have h3 : z ∈ range (analyticMap f).base := hsurj z
    rw [range_analyticMap_base] at h3
    exact hy h3
  have : Surjective f := ⟨range_eq_univ.1 hrange⟩
  exact (isIso_iff_isOpenImmersion_and_surjective f).mpr ⟨hopen, this⟩

end AnalyticGluing

end SGA.SGA1.ExposeXII
