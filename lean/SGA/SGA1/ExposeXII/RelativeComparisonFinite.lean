/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesBaseChangeFinite
import SGA.SGA1.ExposeXII.AnalyticFiniteDirectImage

/-!
# SGA 1, XII.4.2 for `p = 0` and `f` finite

For a `ℂ`-morphism `f : X' ⟶ X` and an `𝒪_{X'}`-module `F`, the map `θ₀ : (f_* F)^an ⟶ f^an_* F^an` of XII.4.1
is the base change map of the square `X'^an, X^an, X', X`
(`LocallyRingedSpace.Modules.baseChangeMap (analyticMap_toScheme f)`).

If `f` is finite and `F` is quasi-coherent, then `θ₀` is an isomorphism (`isIso_baseChangeMap_analyticMap`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open LocallyRingedSpace.Modules

variable {X X' : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [X'.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))] [IsSeparated (X' ↘ Spec (.of ℂ))]
  (f : X' ⟶ X) [f.IsOver (Spec (.of ℂ))]

/-- XII.4.2 for `p = 0` and `f` finite: `θ₀ : (f_* F)^an ⟶ f^an_* F^an` is an isomorphism for every
quasi-coherent `F`.

Differences from SGA: `X` and `X'` are separated over `ℂ`, and `f` is finite. SGA supposes that `f` is proper
and that `F` is coherent. -/
theorem isIso_baseChangeMap_analyticMap [IsFinite f] (F : X'.Modules) [F.IsQuasicoherent] :
    IsIso (baseChangeMap (analyticMap_toScheme f) F) := by
  have : T2Space (analyticSpace X').toPresheafedSpace := t2Space_analyticSpace
  refine isIso_baseChangeMap _ F (isFiniteMap_analyticMap f).1.isClosedMap
    (isFiniteMap_analyticMap f).2 fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((toScheme X).base x)) isOpen_univ
  have hx : x ∈ analyticOpen U := hxU
  have : ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom f _
  refine ⟨U, hx, isBaseChangePullbackUnitGerm_toScheme ((Scheme.Modules.pushforward f).obj F) hU hx,
    fun y ↦ ?_, isPushout_fiberSectionGerms_analyticMap f hU hx⟩
  exact isBaseChangePullbackUnitGerm_toScheme F (hU.preimage f) _

end SGA.SGA1.ExposeXII.AnalyticGluing
