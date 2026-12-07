/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.ArtinSchreierScheme
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.ConstantAction
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.ConstantFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeProper

/-!
# SGA 1, XI.5 `(*)` for a constant finite group

Let `S` be a connected scheme, `s̄` a geometric point and `G` a finite commutative group. The
constant group scheme `G_S` represents the sheaf of locally constant maps to `G`
(`AlgebraicGeometry.locallyConstantMapsOver G S`). Its torsors are classified by homomorphisms from
the fundamental group: `H¹(S, G_S) ≅ Hom_cont(π₁(S, s̄), G)`
(`h1LocallyConstantEquivContinuousMonoidHom`).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonObj MonoidalCategory
  CartesianMonoidalCategory

namespace SGA.SGA1.ExposeXI

variable (G : Type) [Group G] (S : Scheme.{u})

/-- The constant group scheme `G_S`, as an `S`-scheme. -/
noncomputable abbrev constGrp : Over S := (constantGroupScheme.{u} G S).X

/-- The sheaf of points of the constant group scheme `G_S` is the sheaf of locally constant maps to
`G`. -/
noncomputable def yonedaConstGrpIso :
    yonedaGrpObj (constGrp G S) ≅ locallyConstantMapsOver G S :=
  (Functor.isoWhiskerLeft (yonedaGrpObj (constGrp G S))
    (NatIso.ofComponents (fun _ ↦ (MulEquiv.ulift.symm).toGrpIso) fun _ ↦ rfl :
      𝟭 GrpCat.{u} ≅ GrpCat.uliftFunctor.{0})) ≪≫
    constantGroupSchemePointsIsoLocallyConstantMaps.{u} G S

/-- The constant group scheme of a finite group is finite étale. -/
instance isFiniteEtale_constGrp [Finite G] : IsFiniteEtale (constGrp G S) := by
  have h₁ : IsFinite (terminal.from (constantSchemeOverIntegers.{u} G)) :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp
      (isFiniteLocallyFree_terminal_from_constantSchemeOverIntegers.{u} G) |>.1
  have h₂ : Etale (terminal.from (constantSchemeOverIntegers.{u} G)) := by
    have : terminal.from (constantSchemeOverIntegers.{u} G) =
        Sigma.desc fun _ : G ↦ 𝟙 (⊤_ Scheme.{u}) := terminalIsTerminal.hom_ext _ _
    rw [this]
    exact IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance
  have h₃ : IsFinite (pullback.snd (terminal.from (constantSchemeOverIntegers.{u} G))
      (terminal.from S)) := inferInstance
  have h₄ : Etale (pullback.snd (terminal.from (constantSchemeOverIntegers.{u} G))
      (terminal.from S)) := inferInstance
  exact ⟨⟨h₃, h₄⟩⟩

variable {G S}

/-- The point of `G_S` given by an element of `G`. -/
noncomputable def constSection (g : G) : Over.mk (𝟙 S) ⟶ constGrp G S :=
  ((yonedaConstGrpIso G S).app (op (Over.mk (𝟙 S)))).groupIsoToMulEquiv.symm
    (LocallyConstant.const S g)

lemma yonedaConstGrpIso_constSection (g : G) (T : Over S) (t : T ⟶ Over.mk (𝟙 S)) :
    ((yonedaConstGrpIso G S).hom.app (op T)).hom (t ≫ constSection g) =
      LocallyConstant.const T.left g := by
  have h := congrArg (fun φ ↦ φ.hom (constSection g : Over.mk (𝟙 S) ⟶ constGrp G S))
    ((yonedaConstGrpIso G S).hom.naturality t.op)
  refine (show _ = _ from h).trans ?_
  have h' : ((yonedaConstGrpIso G S).hom.app (op (Over.mk (𝟙 S)))).hom (constSection g) =
      LocallyConstant.const S g :=
    ((yonedaConstGrpIso G S).app (op (Over.mk (𝟙 S)))).groupIsoToMulEquiv.apply_symm_apply _
  exact congrArg ((locallyConstantMapsOver G S).map t.op).hom h'

variable {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)

/-- The group of locally constant maps on the spectrum of a field. -/
noncomputable def locallyConstantSpecEquiv :
    LocallyConstant (Over.mk s).left G ≃* G where
  toFun f := f (IsLocalRing.closedPoint Ω)
  invFun g := LocallyConstant.const _ g
  left_inv f := by
    have : Subsingleton (Over.mk s).left := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
    ext x
    exact congrArg f (Subsingleton.elim _ _)
  right_inv g := rfl
  map_mul' f g := rfl

/-- The group of points of `G_S` at a geometric point is `G`. -/
noncomputable def ptsConstGrpEquiv : Pts s (constGrp G S) ≃* G :=
  ((yonedaConstGrpIso G S).app (op (Over.mk s))).groupIsoToMulEquiv.trans
    (locallyConstantSpecEquiv s)

lemma ptsConstGrpEquiv_constSection (g : G) :
    ptsConstGrpEquiv s (toOverId s ≫ constSection g) = g := by
  change locallyConstantSpecEquiv s
    (((yonedaConstGrpIso G S).hom.app (op (Over.mk s))).hom (toOverId s ≫ constSection g)) = g
  rw [yonedaConstGrpIso_constSection]
  rfl

/-- The fundamental group acts trivially on the points of `G_S`. -/
theorem smul_ptsConstGrp [Finite G] (σ : Aut (ExposeV.FEt.fiber Ω s)) (x : Pts s (constGrp G S)) :
    σ • x = x := by
  have hx : x = toOverId s ≫ constSection (ptsConstGrpEquiv s x) :=
    (ptsConstGrpEquiv s).injective (ptsConstGrpEquiv_constSection s _).symm
  rw [hx, smul_comp]
  congr 1
  exact Over.mkIdTerminal.hom_ext _ _

section Cohomology

attribute [local instance] instTopologicalSpacePts instDiscreteTopologyPts

variable (G S) [Finite G] [ConnectedSpace S] [IsSepClosed Ω]

/-- XI.5 `(*)` for a constant group: let `S` be a connected scheme, `s̄` a geometric point and `F` a
sheaf of groups on `S` isomorphic to the sheaf of locally constant maps to a finite commutative
group `G`. Then `H¹(S, F)` is the set of continuous homomorphisms `π₁(S, s̄) → G`. -/
noncomputable def h1EquivContinuousMonoidHomOfConstant (hc : ∀ a b : G, a * b = b * a)
    {F : (Over S)ᵒᵖ ⥤ GrpCat.{u}} (θ : locallyConstantMapsOver G S ≅ F)
    (hF : Presieve.IsSheaf (fpqc S) (F ⋙ CategoryTheory.forget GrpCat))
    {D : Type*} [Group D] [TopologicalSpace D] [DiscreteTopology D] (eD : G ≃* D) :
    CategoryTheory.H1 (fpqc S) F ≃ ContinuousMonoidHom (Aut (ExposeV.FEt.fiber Ω s)) D :=
  let e := yonedaConstGrpIso G S ≪≫ θ
  let E₁ : CategoryTheory.H1 (fpqc S) F ≃
      CategoryTheory.H1 (fpqc S) (yonedaGrpObj (constGrp G S)) :=
    { toFun := CategoryTheory.H1.map e.inv (isSheaf_yonedaGrpObj (constGrp G S))
      invFun := CategoryTheory.H1.map e.hom hF
      left_inv c := by
        rw [CategoryTheory.H1.map_map, e.inv_hom_id, CategoryTheory.H1.map_id]
      right_inv c := by
        rw [CategoryTheory.H1.map_map, e.hom_inv_id, CategoryTheory.H1.map_id] }
  let ε : Pts s (constGrp G S) ≃* G := ptsConstGrpEquiv s
  haveI : IsFinite (constGrp G S).hom := (isFiniteEtale_constGrp G S).out.1
  haveI : IsAffineHom (constGrp G S).hom := inferInstance
  E₁.trans ((h1EquivContH1 (s := s) (constGrp G S)).trans
    ((contH1EquivOfTrivial (fun a b ↦ ε.injective (by rw [map_mul, map_mul, hc]))
      (smul_ptsConstGrp s)).trans (continuousMonoidHomCongrDiscrete (ε.trans eD))))

end Cohomology

end SGA.SGA1.ExposeXI
