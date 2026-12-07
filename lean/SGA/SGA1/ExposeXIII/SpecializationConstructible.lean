/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionsPushforward
import SGA.SGA1.ExposeXIII.ConstantAlongSpecializations

/-!
# SGA 1, Exposé XIII, 1.16, for sheaves of sets

Let `f : X ⟶ S` be universally locally `0`-acyclic, and `F` a locally constant sheaf of sets on `X` such that `(F, f)` is cohomologically
proper in dimension `≤ 0`.

* `isConstantAlongSpecializations_pushforward`: the specialization maps of `f_* F` are bijective (XIII 1.14, the map `a₀`).
* `isLocallyConstantFiniteSheaf_pushforward`: if `f_* F` is constructible, it is locally constant with finite values (XIII 1.16).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap RestrictsBijectively IsLocallyConstantSheaf
  IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : Sheaf X.smallEtaleTopology (Type u)}

/-- The base change map of a cohomologically proper sheaf is an isomorphism. -/
lemma IsCohomologicallyProperLEZero.isIso_etaleBaseChangeMap (hfF : IsCohomologicallyProperLEZero (𝟙 S) f F) {X' S' : Scheme.{u}}
    {t : S' ⟶ S} {h : X' ⟶ X} {f' : X' ⟶ S'} (hX : IsPullback h f' f t) : IsIso ((etaleBaseChangeMap hX.w).app F) :=
  hfF t (𝟙 _) t h f' (IsPullback.of_vert_isIso ⟨by simp⟩) hX

/-- **XIII 1.14, the map `a₀`, for sheaves of sets**: let `f` be universally locally `0`-acyclic, and `F` a locally constant sheaf of sets on
`X`, such that `(F, f)` is cohomologically proper in dimension `≤ 0`. Then the specialization maps `(f_* F)_{s̄₂} ⟶ (f_* F)_{s̄₁}` are
bijective. SGA assumes that `f` is locally `0`-acyclic. -/
theorem isConstantAlongSpecializations_pushforward (hF : IsLocallyConstantSheaf F) (hfF : IsCohomologicallyProperLEZero (𝟙 S) f F)
    (hf : f.IsUniversallyLocallyZeroAcyclic) : IsConstantAlongSpecializations ((etalePushforward f).obj F) := by
  intro Ω _ _ s K _ _ t
  let a := s.fromSpecStrictLocalization
  let XA := pullback f a
  let gA : XA ⟶ X := pullback.fst f a
  let fA : XA ⟶ Spec s.strictLocalization := pullback.snd f a
  have hA : IsPullback gA fA f a := IsPullback.of_hasPullback f a
  have hK : IsPullback (pullback.fst fA t) (pullback.snd fA t) fA t := IsPullback.of_hasPullback fA t
  have h₁ : IsIso ((etaleBaseChangeMap hA.w).app F) := hfF.isIso_etaleBaseChangeMap hA
  have hfA : IsCohomologicallyProperLEZero (𝟙 (Spec s.strictLocalization)) fA ((etalePullback gA).obj F) :=
    hfF.baseChange (IsPullback.of_vert_isIso ⟨by simp⟩ : IsPullback a (𝟙 _) (𝟙 S) a) hA
  have h₂ : IsIso ((etaleBaseChangeMap hK.w).app ((etalePullback gA).obj F)) := hfA.isIso_etaleBaseChangeMap hK
  have h₃ : RestrictsBijectively t ((etalePushforward fA).obj ((etalePullback gA).obj F)) :=
    RestrictsBijectively.pushforward hK.w _ (restrictsBijectively_specialization hF hfF hf hA hK)
  exact h₃.of_iso (asIso ((etaleBaseChangeMap hA.w).app F)).symm

/-- **XIII 1.16, for sheaves of sets**: let `f` be universally locally `0`-acyclic, and `F` a locally constant sheaf of sets on `X`, such that
`(F, f)` is cohomologically proper in dimension `≤ 0`. If `f_* F` is constructible, it is locally constant (with finite values). SGA assumes
that `f` is locally `0`-acyclic. Here `f_* F` is constructible locally for the étale topology on `S`, which is weaker than in SGA. -/
theorem isLocallyConstantFiniteSheaf_pushforward (hF : IsLocallyConstantSheaf F) (hfF : IsCohomologicallyProperLEZero (𝟙 S) f F)
    (hf : f.IsUniversallyLocallyZeroAcyclic) (hc : IsEtaleLocallyConstructible ((etalePushforward f).obj F)) :
    IsLocallyConstantFiniteSheaf ((etalePushforward f).obj F) :=
  isLocallyConstantFiniteSheaf_of_isConstantAlongSpecializations hc (isConstantAlongSpecializations_pushforward hF hfF hf)

end SGA.SGA1.ExposeXIII
