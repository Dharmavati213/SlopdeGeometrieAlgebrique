/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.UniversalCoherence
import SGA.SGA2.ExposeI.RightDerivedPrecomposition
import SGA.SGA2.ExposeI.DerivedSupportedSections

/-!
# SGA 2, Exposé XII, §5: change of base in two steps

Let `f : X → S` be a morphism, `U ⊆ X` open and `F` a module on `U`. The open set `U' ⊆ X' = X ×_S S'` and the module `F'`
on `U'` are in `UniversalCoherence`. Here we compare them with any other fibre product of `U` and `S'`.

* `openBaseChangeIso`: if `P` is a fibre product of `U` and `S'` over `S`, then `P` is isomorphic to `U'`.
* `rightDerivedPushforwardBaseChangeIso`: the sheaves `Rⁱb_*(a^*F)` on `T`, for `a : P → U` and `b : P → T`, are
  those of `U'` and `F'`.
* `isCoherent_rightDerived_pushforward_of_isPullback`: XII.5.8 (i) for any fibre product.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA2.ExposeXII

section SchemeIso

variable {P Q T : Scheme.{u}}

/-- Direct image along an isomorphism of schemes is an equivalence. -/
instance isEquivalence_pushforward_of_isIso (e : P ⟶ Q) [IsIso e] :
    (Scheme.Modules.pushforward e).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward e) (Scheme.Modules.pushforward (inv e))
    ((Scheme.Modules.pushforwardId P).symm ≪≫ Scheme.Modules.pushforwardCongr (IsIso.hom_inv_id e).symm ≪≫
      (Scheme.Modules.pushforwardComp e (inv e)).symm)
    (Scheme.Modules.pushforwardComp (inv e) e ≪≫ Scheme.Modules.pushforwardCongr (IsIso.inv_hom_id e) ≪≫
      Scheme.Modules.pushforwardId Q)).isEquivalence_functor

/-- For an isomorphism `e : P ≅ Q` and a module `N` on `Q`, the module `e_* e^* N` is `N`. -/
def pushforwardPullbackIsoOfIsIso (e : P ⟶ Q) [IsIso e] (N : Q.Modules) :
    (Scheme.Modules.pushforward e).obj ((Scheme.Modules.pullback e).obj N) ≅ N :=
  have := (Scheme.Modules.pullbackPushforwardAdjunction e).isEquivalence_left_of_isEquivalence_right
  (asIso ((Scheme.Modules.pullbackPushforwardAdjunction e).unit.app N)).symm

/-- Higher direct images do not change if the source is replaced by an isomorphic scheme. -/
def rightDerivedPushforwardIsoOfIsIso (e : P ⟶ Q) [IsIso e] (h : Q ⟶ T) (N : Q.Modules) (n : ℕ) :
    ((Scheme.Modules.pushforward (e ≫ h)).rightDerived n).obj ((Scheme.Modules.pullback e).obj N) ≅
      ((Scheme.Modules.pushforward h).rightDerived n).obj N :=
  have : (Scheme.Modules.pushforward e).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have := (Scheme.Modules.pullbackPushforwardAdjunction e).isEquivalence_left_of_isEquivalence_right
  have : (Scheme.Modules.pushforward e).PreservesInjectiveObjects :=
    ⟨fun {_} _ ↦ Injective.injective_of_adjoint (Scheme.Modules.pullbackPushforwardAdjunction e) _⟩
  (ExposeI.rightDerivedFunctorIso (Scheme.Modules.pushforwardComp e h).symm n).app _ ≪≫
    (ExposeI.rightDerivedPrecomposeIso (Scheme.Modules.pushforward e) (Scheme.Modules.pushforward h) n).app _ ≪≫
      ((Scheme.Modules.pushforward h).rightDerived n).mapIso (pushforwardPullbackIsoOfIsIso e N)

end SchemeIso

section BaseChange

variable {X S T P : Scheme.{u}} (f : X ⟶ S) (t : T ⟶ S) (U : X.Opens)

/-- `U'` is the fibre product of `U` and `T`. -/
theorem isPullback_openBaseChange :
    IsPullback (pullback.fst f t ∣_ U) ((openBaseChange f t U).ι ≫ pullback.snd f t) (U.ι ≫ f) t :=
  (isPullback_morphismRestrict (pullback.fst f t) U).paste_vert (IsPullback.of_hasPullback f t)

variable {a : P ⟶ U.toScheme} {b : P ⟶ T}

/-- A fibre product of `U` and `T` is isomorphic to the open subscheme `U'` of `X ×_S T`. -/
def openBaseChangeIso (sq : IsPullback a b (U.ι ≫ f) t) : P ≅ (openBaseChange f t U).toScheme :=
  sq.isoIsPullback _ _ (isPullback_openBaseChange f t U)

theorem openBaseChangeIso_fst (sq : IsPullback a b (U.ι ≫ f) t) :
    (openBaseChangeIso f t U sq).hom ≫ pullback.fst f t ∣_ U = a :=
  sq.isoIsPullback_hom_fst _ _ (isPullback_openBaseChange f t U)

theorem openBaseChangeIso_snd (sq : IsPullback a b (U.ι ≫ f) t) :
    (openBaseChangeIso f t U sq).hom ≫ (openBaseChange f t U).ι ≫ pullback.snd f t = b :=
  sq.isoIsPullback_hom_snd _ _ (isPullback_openBaseChange f t U)

/-- The inverse image of `F'` on the fibre product `P` is that of `F`. -/
def pullbackModuleBaseChangeIso (sq : IsPullback a b (U.ι ≫ f) t) (F : U.toScheme.Modules) :
    (Scheme.Modules.pullback (openBaseChangeIso f t U sq).hom).obj (moduleBaseChange f t U F) ≅
      (Scheme.Modules.pullback a).obj F :=
  (Scheme.Modules.pullbackComp (openBaseChangeIso f t U sq).hom (pullback.fst f t ∣_ U)).app F ≪≫
    (Scheme.Modules.pullbackCongr (openBaseChangeIso_fst f t U sq)).app F

/-- Higher direct images along `P → U' → Y`, for any `h : U' → Y`. -/
def rightDerivedPushforwardBaseChangeIso (sq : IsPullback a b (U.ι ≫ f) t) (F : U.toScheme.Modules) {Y : Scheme.{u}}
    (h : (openBaseChange f t U).toScheme ⟶ Y) (c : P ⟶ Y) (hc : (openBaseChangeIso f t U sq).hom ≫ h = c) (n : ℕ) :
    ((Scheme.Modules.pushforward c).rightDerived n).obj ((Scheme.Modules.pullback a).obj F) ≅
      ((Scheme.Modules.pushforward h).rightDerived n).obj (moduleBaseChange f t U F) :=
  (ExposeI.rightDerivedFunctorIso (Scheme.Modules.pushforwardCongr hc.symm) n).app _ ≪≫
    ((Scheme.Modules.pushforward ((openBaseChangeIso f t U sq).hom ≫ h)).rightDerived n).mapIso
      (pullbackModuleBaseChangeIso f t U sq F).symm ≪≫
    rightDerivedPushforwardIsoOfIsIso _ h _ n

/-- **XII.5.8 (i)** for any fibre product. Let `f : X → S` be proper, `U ⊆ X` open with inclusion `g`, and `F` a module on
`U`. Suppose that, after every change of base `S' → S` with `S'` locally noetherian, `Rⁱg'_*F'` is coherent for `i ≤ n`.
Let `P` be the fibre product of `U` and a locally noetherian scheme `T` over `S`, with projections `a` and `b`. Then
`Rⁱb_*(a^*F)` is coherent for `i ≤ n`. -/
theorem isCoherent_rightDerived_pushforward_of_isPullback [IsProper f] (F : U.toScheme.Modules) (n : ℕ)
    (hF : ∀ (S' : Scheme.{u}) [IsLocallyNoetherian S'] (s : S' ⟶ S), ∀ i ≤ n, SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward (openBaseChange f s U).ι).rightDerived i).obj (moduleBaseChange f s U F)))
    [IsLocallyNoetherian T] (sq : IsPullback a b (U.ι ≫ f) t) (i : ℕ) (hi : i ≤ n) :
    SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward b).rightDerived i).obj ((Scheme.Modules.pullback a).obj F)) := by
  have h := isCoherent_rightDerived_pushforward_baseChange f U F n hF T t i hi
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := T.ringCatSheaf)
    (rightDerivedPushforwardBaseChangeIso f t U sq F _ b (openBaseChangeIso_snd f t U sq) i)

end BaseChange

end SGA.SGA2.ExposeXII
