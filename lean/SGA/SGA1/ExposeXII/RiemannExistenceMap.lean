/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.CoveringGalois
import SGA.SGA1.ExposeXII.LocalTopologyLPC
import SGA.SGA1.ExposeXII.LocalTopologySLSC
import SGA.SGA1.ExposeXII.RiemannHigherNormal

/-!
# SGA 1, XII.5.2, with a named map

XII.5.2: for `X` connected and locally of finite type over `ℂ`, `π₁(X, x)` is the profinite completion
of `π₁(X(ℂ), x)`. The older statements only say that the two groups are isomorphic. Here the
isomorphism is made explicit: a loop `γ` of `X(ℂ)` at `x` goes to the element of `π₁(X, x)` which acts on
the fibre `E(ℂ)_x` of an étale covering `E` of `X` by lifting `γ` to the covering `E(ℂ)` of `X(ℂ)`
(`exists_completion_equiv_etaleFundamentalGroup`). This property determines the isomorphism.
-/

open CategoryTheory AlgebraicGeometry ProfiniteGrp.ProfiniteCompletion

noncomputable section

namespace SGA.SGA1.ExposeXII

/-- The isomorphism of automorphism groups given by an equivalence, on a point of a fibre. -/
lemma autContinuousMulEquiv_hom_app {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    [G.IsEquivalence] {F : D ⥤ FintypeCat.{0}} {F' : C ⥤ FintypeCat.{0}} (i : G ⋙ F ≅ F')
    (σ : Aut F) (Y : C) (e : F.obj (G.obj Y)) :
    (autContinuousMulEquiv G i σ).hom.app Y (i.hom.app Y e) =
      i.hom.app Y (σ.hom.app (G.obj Y) e) := by
  have h : (autContinuousMulEquiv G i σ).hom.app Y =
      i.inv.app Y ≫ σ.hom.app (G.obj Y) ≫ i.hom.app Y := rfl
  rw [h, FintypeCat.comp_apply, FintypeCat.comp_apply]
  congr 2
  exact ConcreteCategory.congr_hom (i.hom_inv_id_app Y) e

section General

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [(schemePointsFunctor ℂ X).IsEquivalence] [ConnectedSpace (SchemePoints ℂ X)]
  [LocallyPathConnectedSpace (SchemePoints ℂ X)]
  [SemilocallySimplyConnectedSpace (SchemePoints ℂ X)] (x : SchemePoints ℂ X)

/-- The isomorphism of XII.5.2 from the profinite completion of `π₁(X(ℂ), x)` to `π₁(X, x)`. -/
def completionEquivEtaleFundamentalGroup :
    ProfiniteGrp.ProfiniteCompletion.completion
        (GrpCat.of (FundamentalGroup (TopCat.of (SchemePoints ℂ X)) x)) ≃ₜ*
      ExposeV.etaleFundamentalGroup ℂ x.1 :=
  haveI : PathConnectedSpace (TopCat.of (SchemePoints ℂ X)) :=
    PathConnectedSpace.of_locallyPathConnectedSpace (X := SchemePoints ℂ X)
  haveI : LocallyPathConnectedSpace (TopCat.of (SchemePoints ℂ X)) :=
    ‹LocallyPathConnectedSpace (SchemePoints ℂ X)›
  haveI : SemilocallySimplyConnectedSpace (TopCat.of (SchemePoints ℂ X)) :=
    ‹SemilocallySimplyConnectedSpace (SchemePoints ℂ X)›
  (TopCat.FiniteCovering.autFiberEquiv (X := TopCat.of (SchemePoints ℂ X)) x).symm.trans
    (etaleFundamentalGroupEquivAutFiber ℂ x).symm

omit [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] in
/-- The image of a loop acts on the fibre of an étale covering by lifting the loop. -/
theorem completionEquivEtaleFundamentalGroup_etaFn
    (γ : FundamentalGroup (TopCat.of (SchemePoints ℂ X)) x) (E : ExposeV.FEt X)
    (e : (TopCat.FiniteCovering.fiber (X := TopCat.of (SchemePoints ℂ X)) x).obj
      ((schemePointsFunctor ℂ X).obj E)) :
    (completionEquivEtaleFundamentalGroup x (etaFn (GrpCat.of _) γ)).hom.app E
        ((schemePointsFunctorCompFiberIso ℂ x).hom.app E e) =
      (schemePointsFunctorCompFiberIso ℂ x).hom.app E
        (((schemePointsFunctor ℂ X).obj E).isCoveringMap.monodromy γ e) := by
  have : PathConnectedSpace (TopCat.of (SchemePoints ℂ X)) :=
    PathConnectedSpace.of_locallyPathConnectedSpace (X := SchemePoints ℂ X)
  have : LocallyPathConnectedSpace (TopCat.of (SchemePoints ℂ X)) :=
    ‹LocallyPathConnectedSpace (SchemePoints ℂ X)›
  have : SemilocallySimplyConnectedSpace (TopCat.of (SchemePoints ℂ X)) :=
    ‹SemilocallySimplyConnectedSpace (SchemePoints ℂ X)›
  refine (autContinuousMulEquiv_hom_app (schemePointsFunctor ℂ X)
    (schemePointsFunctorCompFiberIso ℂ x) _ E e).trans (congrArg _ ?_)
  refine (TopCat.FiniteCovering.autFiberEquiv_symm_apply_hom_app (X := TopCat.of (SchemePoints ℂ X))
    x _ _ e).trans ?_
  exact etaFn_smul _ γ _

end General

/-- XII.5.2, with a named map: let `X` be connected and locally of finite type over `ℂ`, and `x` a point of
`X(ℂ)`. There is exactly one isomorphism of topological groups from the profinite completion of
`π₁(X(ℂ), x)` to `π₁(X, x)` such that a loop `γ` acts on the fibre at `x` of each étale covering `E` of `X`
by lifting `γ` to `E(ℂ)`. Universe `0`. -/
theorem exists_completion_equiv_etaleFundamentalGroup (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] (hX : ConnectedSpace X) (x : SchemePoints ℂ X) :
    ∃! Φ : ProfiniteGrp.ProfiniteCompletion.completion
        (GrpCat.of (FundamentalGroup (TopCat.of (SchemePoints ℂ X)) x)) ≃ₜ*
          ExposeV.etaleFundamentalGroup ℂ x.1,
      ∀ (γ : FundamentalGroup (TopCat.of (SchemePoints ℂ X)) x) (E : ExposeV.FEt X)
        (e : (TopCat.FiniteCovering.fiber (X := TopCat.of (SchemePoints ℂ X)) x).obj
          ((schemePointsFunctor ℂ X).obj E)),
        (Φ (etaFn (GrpCat.of _) γ)).hom.app E
            ((schemePointsFunctorCompFiberIso ℂ x).hom.app E e) =
          (schemePointsFunctorCompFiberIso ℂ x).hom.app E
            (((schemePointsFunctor ℂ X).obj E).isCoveringMap.monodromy γ e) := by
  have := schemeRiemannExistenceStatement X
  have := SchemePoints.connectedComparison X hX
  have := locallyPathConnectedStatement X
  have := semilocallySimplyConnectedStatement X
  refine ⟨completionEquivEtaleFundamentalGroup x, completionEquivEtaleFundamentalGroup_etaFn x,
    fun Φ hΦ ↦ ?_⟩
  -- the images of the loops are dense
  have h (γ : FundamentalGroup (TopCat.of (SchemePoints ℂ X)) x) :
      Φ (etaFn (GrpCat.of _) γ) =
        completionEquivEtaleFundamentalGroup x (etaFn (GrpCat.of _) γ) := by
    apply Iso.ext
    apply NatTrans.ext
    funext E
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨e, rfl⟩ : ∃ e, (schemePointsFunctorCompFiberIso ℂ x).hom.app E e = y :=
      ⟨(schemePointsFunctorCompFiberIso ℂ x).inv.app E y,
        ConcreteCategory.congr_hom ((schemePointsFunctorCompFiberIso ℂ x).inv_hom_id_app E) y⟩
    exact (hΦ γ E e).trans (completionEquivEtaleFundamentalGroup_etaFn x γ E e).symm
  apply ContinuousMulEquiv.ext
  intro σ
  exact congrFun ((denseRange (G := GrpCat.of _)).equalizer Φ.continuous
    (completionEquivEtaleFundamentalGroup x).continuous (funext h)) σ

end SGA.SGA1.ExposeXII
