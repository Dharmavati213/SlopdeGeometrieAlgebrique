/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.QuotientHasQuotients
import SGA.SGA1.ExposeV.FundamentalGroupFunctoriality
import SGA.SGA1.ExposeV.FundamentalGroupBasePoint
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleEquivalence
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleGaloisCategory
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.MorphismMap

/-!
# SGA 1, Exposé V, §7: comparison with the fundamental group of the Stacks Project in Lean

Two formalizations of the fundamental group `π₁(X, x̄)` of a connected scheme are in use:

* `SGA.SGA1.ExposeV.etaleFundamentalGroup Ω s`, of V.7: the automorphism group of the fibre functor
  `FEt.fiber Ω s : FEt X ⥤ FintypeCat` at `s : Spec Ω ⟶ X`, with the topology of mathlib's Galois
  categories;
* `AlgebraicGeometry.EtaleFundamentalGroup X x` of the Stacks Project in Lean ([Stacks, Tag 0BNC]):
  the automorphism group of the `Type`-valued functor `finiteEtaleFiberFunctor x` of lifts of a
  geometric point `x : GeometricPoint X` (a point with values in an algebraically closed field),
  with the topology of [Stacks, Tag 0BMR].

The categories of étale coverings are the same (`FEt X` and `FiniteEtaleOver X` are both
`MorphismProperty.Over (@IsFinite ⊓ @Etale) ⊤ X`), and so are the inverse image functors. This file
gives the dictionary between the groups, for an algebraically closed field `Ω` and
`s : Spec Ω ⟶ X`, the corresponding point of the Stacks Project being `⟨Ω, s⟩` (every
`x : GeometricPoint X` is `⟨x.residueField, x.hom⟩`):

* `FEt.fiberIsoStacks Ω s`: the two fibre functors are isomorphic (`FEt.fiberStacks Ω s` is the
  one of the Stacks Project, as a functor on `FEt X`);
* `etaleFundamentalGroupEquivStacks Ω s`: the isomorphism of topological groups
  `π₁(X, s) ≃ₜ* EtaleFundamentalGroup X ⟨Ω, s⟩`, compatible with the actions on the fibres
  (`etaleFundamentalGroupEquivStacks_app_apply`);
* `etaleFundamentalGroupEquivStacks_map`: it is natural, i.e. it carries
  `etaleFundamentalGroup.map` (V.7) to `AlgebraicGeometry.etaleFundamentalGroupMap`
  ([Stacks, Tag 0BND]); hence the injectivity, surjectivity and bijectivity of the two maps are
  equivalent (`surjective_etaleFundamentalGroupMap_iff` and its companions).

Nothing of SGA 1 is proved here; the file is the tool for transferring statements between the two
libraries.

## Implementation notes

The fibre functor `FEt.fiber Ω s` of V.7 is defined through base change to `Spec Ω`, and its
identification `FEt.fiberEquiv` with the lifts of `s` contains an `eqToIso`. The kernel cannot
evaluate it, so no proof below may rest on a definitional unfolding of `FEt.fiberEquiv` applied to
a point: the map from the fibre of V.7 to the lifts is a definition of its own (`FEt.fiberLift`),
its inverse is not constructed (`Equiv.ofBijective`), and the lemmas are deduced from the
statements of `SGA.SGA1.ExposeV.FundamentalGroupFunctoriality` by explicit rewriting.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeV

variable {X Y : Scheme.{u}}

section Fiber

variable (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X)

/-- A morphism over `X` from the geometric point `s` to an étale covering `V`, as a lift of the
geometric point `⟨Ω, s⟩` of the Stacks Project in Lean. -/
private noncomputable def liftOfOverHom (V : FEt X)
    (b : Over.mk s ⟶ (MorphismProperty.Over.forget _ ⊤ X).obj V) :
    finiteEtaleFiber (⟨Ω, s⟩ : GeometricPoint X) V :=
  ⟨b.left, Over.w b⟩

private lemma liftOfOverHom_coe (V : FEt X)
    (b : Over.mk s ⟶ (MorphismProperty.Over.forget _ ⊤ X).obj V) :
    (liftOfOverHom Ω s V b).1 = b.left :=
  rfl

/-- The lift of the geometric point `⟨Ω, s⟩` to an étale covering `V` attached to a point of the
fibre `F_s(V)` of V.7. -/
noncomputable def FEt.fiberLift (V : FEt X) (a : (FEt.fiber Ω s).obj V) :
    finiteEtaleFiber (⟨Ω, s⟩ : GeometricPoint X) V :=
  liftOfOverHom Ω s V (FEt.fiberEquiv Ω s V a)

lemma FEt.fiberLift_coe (V : FEt X) (a : (FEt.fiber Ω s).obj V) :
    (FEt.fiberLift Ω s V a).1 = (FEt.fiberEquiv Ω s V a).left :=
  liftOfOverHom_coe Ω s V _

lemma FEt.fiberLift_injective (V : FEt X) : Function.Injective (FEt.fiberLift Ω s V) :=
  fun a a' h ↦ FEt.fiber_ext Ω (((FEt.fiberLift_coe Ω s V a).symm.trans
    (congrArg Subtype.val h)).trans (FEt.fiberLift_coe Ω s V a'))

private lemma overHomMk_left (V : FEt X) (q : finiteEtaleFiber (⟨Ω, s⟩ : GeometricPoint X) V) :
    (Over.homMk q.1 q.2 : Over.mk s ⟶ (MorphismProperty.Over.forget _ ⊤ X).obj V).left = q.1 :=
  rfl

lemma FEt.fiberLift_surjective (V : FEt X) : Function.Surjective (FEt.fiberLift Ω s V) :=
  fun q ↦ ⟨(FEt.fiberEquiv Ω s V).symm (Over.homMk q.1 q.2),
    Subtype.ext ((FEt.fiberLift_coe Ω s V _).trans
      ((congrArg (fun m ↦ Over.Hom.left m)
        ((FEt.fiberEquiv Ω s V).apply_symm_apply (Over.homMk q.1 q.2))).trans
        (overHomMk_left Ω s V q)))⟩

/-- The fibre `F_s(V)` of V.7 at a geometric point `s` is the set of lifts of `s` to `V`, which is
the fibre of the Stacks Project in Lean. -/
noncomputable def FEt.fiberEquivStacks (V : FEt X) :
    (FEt.fiber Ω s).obj V ≃ finiteEtaleFiber (⟨Ω, s⟩ : GeometricPoint X) V :=
  Equiv.ofBijective (FEt.fiberLift Ω s V)
    ⟨FEt.fiberLift_injective Ω s V, FEt.fiberLift_surjective Ω s V⟩

lemma FEt.fiberEquivStacks_apply (V : FEt X) (a : (FEt.fiber Ω s).obj V) :
    FEt.fiberEquivStacks Ω s V a = FEt.fiberLift Ω s V a :=
  rfl

/-- The fibre functor of the Stacks Project in Lean composes lifts with morphisms of coverings. -/
private lemma finiteEtaleFiberFunctor_map_coe (x : GeometricPoint X) {V W : FEt X} (φ : V ⟶ W)
    (q : finiteEtaleFiber x V) : ((finiteEtaleFiberFunctor x).map φ q).1 = q.1 ≫ φ.left :=
  rfl

/-- The identification of the two fibres is natural in the covering. -/
lemma FEt.fiberLift_map {V W : FEt X} (φ : V ⟶ W) (a : (FEt.fiber Ω s).obj V) :
    FEt.fiberLift Ω s W ((FEt.fiber Ω s).map φ a) =
      (finiteEtaleFiberFunctor (⟨Ω, s⟩ : GeometricPoint X)).map φ (FEt.fiberLift Ω s V a) :=
  Subtype.ext ((FEt.fiberLift_coe Ω s W _).trans ((FEt.fiberEquiv_map_left Ω φ a).trans
    ((congrArg (fun g ↦ g ≫ φ.left) (FEt.fiberLift_coe Ω s V a).symm).trans
      (finiteEtaleFiberFunctor_map_coe _ φ _).symm)))

end Fiber

private lemma conjAut_hom_app_apply {C : Type*} [Category C] {F F' : C ⥤ FintypeCat.{u}}
    (φ : F ≅ F') (σ : Aut F) (V : C) (b : F'.obj V) :
    (φ.conjAut σ).hom.app V b = φ.hom.app V (σ.hom.app V (φ.inv.app V b)) :=
  rfl

/-- The action of the fundamental group of the Stacks Project in Lean on the fibre of an étale
covering. -/
private noncomputable def stacksAct [ConnectedSpace X] {x : GeometricPoint X}
    (τ : EtaleFundamentalGroup X x) (V : FEt X) (q : finiteEtaleFiber x V) :
    finiteEtaleFiber x V :=
  (τ.app V).hom q

private lemma stacksAct_eq [ConnectedSpace X] {x : GeometricPoint X}
    (τ : EtaleFundamentalGroup X x) (V : FEt X) (q : finiteEtaleFiber x V) :
    stacksAct τ V q = (τ.app V).hom q :=
  rfl

private lemma autMap_hom_app_apply {C D : Type*} [Category C] [Category D] (H : C ⥤ D)
    {F : D ⥤ FintypeCat.{u}} {F' : C ⥤ FintypeCat.{u}} (e : H ⋙ F ≅ F') (σ : Aut F) (V : C)
    (b : F'.obj V) :
    (autMap H e σ).hom.app V b = e.hom.app V (σ.hom.app (H.obj V) (e.inv.app V b)) :=
  rfl

section Group

variable [ConnectedSpace X] (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X)

/-- The `FintypeCat`-valued fibre functor of the Stacks Project in Lean at the geometric point
`⟨Ω, s⟩`, as a functor on the category `FEt X` of V.7. (`FEt X` and `FiniteEtaleOver X` are the
same category, but their definitions unfold to it in two steps, which instance search does not
do.) -/
noncomputable def FEt.fiberStacks : FEt X ⥤ FintypeCat.{u} :=
  finiteEtaleFiberFintypeFunctor X ⟨Ω, s⟩

lemma FEt.fiberStacks_eq :
    FEt.fiberStacks Ω s = finiteEtaleFiberFintypeFunctor X ⟨Ω, s⟩ :=
  rfl

/-- The component at an étale covering `V` of the isomorphism between the two fibre functors. -/
private noncomputable def fiberIsoStacksApp (V : FEt X) :
    (FEt.fiber Ω s).obj V ≅ (FEt.fiberStacks Ω s).obj V :=
  FintypeCat.equivEquivIso (FEt.fiberEquivStacks Ω s V)

private lemma fiberIsoStacksApp_hom_apply (V : FEt X) (a : (FEt.fiber Ω s).obj V) :
    (fiberIsoStacksApp Ω s V).hom a = FEt.fiberEquivStacks Ω s V a :=
  rfl

private lemma fiberIsoStacksApp_inv_apply (V : FEt X)
    (q : finiteEtaleFiber (⟨Ω, s⟩ : GeometricPoint X) V) :
    (fiberIsoStacksApp Ω s V).inv q = (FEt.fiberEquivStacks Ω s V).symm q :=
  rfl

/-- The fibre functor of V.7 at a geometric point `s` of a connected scheme is isomorphic to the
`FintypeCat`-valued fibre functor of the Stacks Project in Lean. -/
noncomputable def FEt.fiberIsoStacks : FEt.fiber Ω s ≅ FEt.fiberStacks Ω s :=
  NatIso.ofComponents (fiberIsoStacksApp Ω s)
    (fun {V W} φ ↦ FintypeCat.hom_ext _ _ fun a ↦
      (FintypeCat.comp_apply _ _ a).trans (((fiberIsoStacksApp_hom_apply Ω s W _).trans
        ((FEt.fiberEquivStacks_apply Ω s W _).trans ((FEt.fiberLift_map Ω s φ a).trans
          (congrArg ((FEt.fiberStacks Ω s).map φ)
            ((FEt.fiberEquivStacks_apply Ω s V a).symm.trans
              (fiberIsoStacksApp_hom_apply Ω s V a).symm))))).trans
        (FintypeCat.comp_apply _ _ a).symm))

private lemma fiberIsoStacks_hom_app (V : FEt X) :
    (FEt.fiberIsoStacks Ω s).hom.app V = (fiberIsoStacksApp Ω s V).hom :=
  rfl

private lemma fiberIsoStacks_inv_app (V : FEt X) :
    (FEt.fiberIsoStacks Ω s).inv.app V = (fiberIsoStacksApp Ω s V).inv :=
  rfl

lemma FEt.fiberIsoStacks_hom_app_apply (V : FEt X) (a : (FEt.fiber Ω s).obj V) :
    (FEt.fiberIsoStacks Ω s).hom.app V a = FEt.fiberEquivStacks Ω s V a :=
  (congrArg (fun m ↦ m a) (fiberIsoStacks_hom_app Ω s V)).trans
    (fiberIsoStacksApp_hom_apply Ω s V a)

lemma FEt.fiberIsoStacks_inv_app_apply (V : FEt X)
    (q : finiteEtaleFiber (⟨Ω, s⟩ : GeometricPoint X) V) :
    (FEt.fiberIsoStacks Ω s).inv.app V q = (FEt.fiberEquivStacks Ω s V).symm q :=
  (congrArg (fun m ↦ m q) (fiberIsoStacks_inv_app Ω s V)).trans
    (fiberIsoStacksApp_inv_apply Ω s V q)

/-- The fibre functor of the Stacks Project in Lean is a fibre functor of the Galois category
`FEt X` of V.7. -/
noncomputable instance FEt.fiberFunctor_fiberStacks : FiberFunctor (FEt.fiberStacks Ω s) :=
  fiberFunctor_of_iso (FEt.fiberIsoStacks Ω s)

/-- [Stacks, Tag 0BMR]: the automorphism group of the `FintypeCat`-valued fibre functor is the
fundamental group of the Stacks Project in Lean
(`AlgebraicGeometry.autContinuousMulEquivEtaleFundamentalGroup`). -/
private noncomputable def autFiberStacksEquiv :
    Aut (FEt.fiberStacks Ω s) ≃ₜ* EtaleFundamentalGroup X ⟨Ω, s⟩ :=
  autContinuousMulEquivEtaleFundamentalGroup X ⟨Ω, s⟩

/-- V.7 and [Stacks, Tag 0BNC]: for a connected scheme `X` and a geometric point `s : Spec Ω ⟶ X`
with values in an algebraically closed field, the fundamental group `π₁(X, s)` of V.7 is the
fundamental group of the Stacks Project in Lean, as topological groups. -/
noncomputable def etaleFundamentalGroupEquivStacks :
    etaleFundamentalGroup Ω s ≃ₜ* EtaleFundamentalGroup X ⟨Ω, s⟩ :=
  (conjAutContinuousMulEquiv (FEt.fiberIsoStacks Ω s)).trans (autFiberStacksEquiv Ω s)

lemma etaleFundamentalGroupEquivStacks_apply (σ : etaleFundamentalGroup Ω s) :
    etaleFundamentalGroupEquivStacks Ω s σ =
      autFiberStacksEquiv Ω s ((FEt.fiberIsoStacks Ω s).conjAut σ) :=
  rfl

private lemma stacksAct_autFiberStacksEquiv (τ : Aut (FEt.fiberStacks Ω s)) (V : FEt X)
    (q : finiteEtaleFiber (⟨Ω, s⟩ : GeometricPoint X) V) :
    stacksAct (autFiberStacksEquiv Ω s τ) V q = τ.hom.app V q :=
  rfl

private lemma stacksAct_etaleFundamentalGroupEquivStacks (σ : etaleFundamentalGroup Ω s)
    (V : FEt X) (q : finiteEtaleFiber (⟨Ω, s⟩ : GeometricPoint X) V) :
    stacksAct (etaleFundamentalGroupEquivStacks Ω s σ) V q =
      FEt.fiberEquivStacks Ω s V (σ.hom.app V ((FEt.fiberEquivStacks Ω s V).symm q)) :=
  (congrArg (fun τ ↦ stacksAct τ V q) (etaleFundamentalGroupEquivStacks_apply Ω s σ)).trans
    ((stacksAct_autFiberStacksEquiv Ω s _ V q).trans
      ((conjAut_hom_app_apply (FEt.fiberIsoStacks Ω s) σ V q).trans
        ((FEt.fiberIsoStacks_hom_app_apply Ω s V _).trans
          (congrArg (fun b ↦ FEt.fiberEquivStacks Ω s V (σ.hom.app V b))
            (FEt.fiberIsoStacks_inv_app_apply Ω s V q)))))

/-- The dictionary `etaleFundamentalGroupEquivStacks` is compatible with the actions of the two
fundamental groups on the fibre of an étale covering `V`. -/
lemma etaleFundamentalGroupEquivStacks_app_apply (σ : etaleFundamentalGroup Ω s) (V : FEt X)
    (q : finiteEtaleFiber (⟨Ω, s⟩ : GeometricPoint X) V) :
    ((etaleFundamentalGroupEquivStacks Ω s σ).app V).hom q =
      FEt.fiberEquivStacks Ω s V (σ.hom.app V ((FEt.fiberEquivStacks Ω s V).symm q)) :=
  (stacksAct_eq _ V q).symm.trans (stacksAct_etaleFundamentalGroupEquivStacks Ω s σ V q)

end Group

/-- Two elements of the fundamental group of the Stacks Project in Lean which act in the same way
on all fibres are equal. -/
private lemma etaleFundamentalGroup_ext [ConnectedSpace X] {x : GeometricPoint X}
    {τ τ' : EtaleFundamentalGroup X x}
    (h : ∀ (V : FEt X) (q : finiteEtaleFiber x V), stacksAct τ V q = stacksAct τ' V q) :
    τ = τ' := by
  refine Iso.ext (NatTrans.ext (funext fun V ↦ ?_))
  ext q
  exact h V q

section Naturality

variable (f : X ⟶ Y) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X)

private lemma finiteEtaleFiberProjection_coe (x : GeometricPoint X) (V : FEt Y)
    (q : finiteEtaleFiber x ((FEt.pullback f).obj V)) :
    (finiteEtaleFiberProjection f x V q).1 = q.1 ≫ pullback.fst V.hom f :=
  rfl

/-- The isomorphism `F_s ∘ f^• ≅ F_{f ∘ s}` of V.7 is, on lifts of geometric points, the
projection `f^• V ⟶ V`. -/
lemma FEt.fiberLift_pullbackFiberIso_hom (V : FEt Y)
    (a : (FEt.fiber Ω s).obj ((FEt.pullback f).obj V)) :
    FEt.fiberLift Ω (s ≫ f) V ((FEt.pullbackFiberIso Ω f s).hom.app V a) =
      finiteEtaleFiberProjection f ⟨Ω, s⟩ V (FEt.fiberLift Ω s ((FEt.pullback f).obj V) a) :=
  Subtype.ext ((FEt.fiberLift_coe Ω (s ≫ f) V _).trans
    ((FEt.fiberEquiv_pullbackFiberIso_hom_left Ω f s V a).trans
      ((congrArg (fun g ↦ g ≫ pullback.fst V.hom f) (FEt.fiberLift_coe Ω s _ a).symm).trans
        (finiteEtaleFiberProjection_coe f _ V _).symm)))

/-- The inverse of the projection of fibres of the Stacks Project in Lean, with values in the
fibre of the covering `f^• V` of V.7. -/
private noncomputable def projectionSymm (V : FEt Y)
    (q : finiteEtaleFiber (⟨Ω, s ≫ f⟩ : GeometricPoint Y) V) :
    finiteEtaleFiber (⟨Ω, s⟩ : GeometricPoint X) ((FEt.pullback f).obj V) :=
  (finiteEtaleFiberProjectionEquiv f ⟨Ω, s⟩ V).symm q

private lemma projectionSymm_eq_iff (V : FEt Y)
    (q : finiteEtaleFiber (⟨Ω, s ≫ f⟩ : GeometricPoint Y) V)
    (z : finiteEtaleFiber (⟨Ω, s⟩ : GeometricPoint X) ((FEt.pullback f).obj V))
    (h : finiteEtaleFiberProjection f ⟨Ω, s⟩ V z = q) : z = projectionSymm f Ω s V q :=
  (Equiv.eq_symm_apply (finiteEtaleFiberProjectionEquiv f ⟨Ω, s⟩ V)).mpr h

omit [IsAlgClosed Ω] in
private lemma pullbackFiberIso_hom_inv_apply (V : FEt Y) (b : (FEt.fiber Ω (s ≫ f)).obj V) :
    (FEt.pullbackFiberIso Ω f s).hom.app V ((FEt.pullbackFiberIso Ω f s).inv.app V b) = b :=
  (FintypeCat.comp_apply _ _ b).symm.trans
    ((congrArg (fun m ↦ m b) ((FEt.pullbackFiberIso Ω f s).inv_hom_id_app V)).trans
      (FintypeCat.id_apply _ b))

/-- The inverse of the isomorphism `F_s ∘ f^• ≅ F_{f ∘ s}` of V.7, on lifts of geometric
points. -/
private lemma pullbackFiberIso_inv_fiberEquivStacks_symm (V : FEt Y)
    (q : finiteEtaleFiber (⟨Ω, s ≫ f⟩ : GeometricPoint Y) V) :
    (FEt.pullbackFiberIso Ω f s).inv.app V ((FEt.fiberEquivStacks Ω (s ≫ f) V).symm q) =
      (FEt.fiberEquivStacks Ω s ((FEt.pullback f).obj V)).symm (projectionSymm f Ω s V q) :=
  (Equiv.eq_symm_apply (FEt.fiberEquivStacks Ω s ((FEt.pullback f).obj V))).mpr
    ((FEt.fiberEquivStacks_apply Ω s _ _).trans
      (projectionSymm_eq_iff f Ω s V q _
        ((FEt.fiberLift_pullbackFiberIso_hom f Ω s V _).symm.trans
          ((congrArg (FEt.fiberLift Ω (s ≫ f) V)
            (pullbackFiberIso_hom_inv_apply f Ω s V _)).trans
            (((FEt.fiberEquivStacks_apply Ω (s ≫ f) V _).symm).trans
              ((FEt.fiberEquivStacks Ω (s ≫ f) V).apply_symm_apply q))))))

variable [ConnectedSpace X] [ConnectedSpace Y]

private lemma stacksAct_etaleFundamentalGroupMap (τ : EtaleFundamentalGroup X ⟨Ω, s⟩)
    (V : FEt Y) (q : finiteEtaleFiber (⟨Ω, s ≫ f⟩ : GeometricPoint Y) V) :
    stacksAct (x := ⟨Ω, s ≫ f⟩) (etaleFundamentalGroupMap f ⟨Ω, s⟩ τ) V q =
      finiteEtaleFiberProjection f ⟨Ω, s⟩ V
        (stacksAct τ ((FEt.pullback f).obj V) (projectionSymm f Ω s V q)) :=
  rfl

/-- The dictionary between the two fundamental groups is natural: for a morphism `f : X ⟶ Y` of
connected schemes and a geometric point `s` of `X`, it carries the homomorphism
`π₁(f; s) : π₁(X, s) → π₁(Y, f ∘ s)` of V.7 to the homomorphism of [Stacks, Tag 0BND] in the
Stacks Project in Lean. -/
theorem etaleFundamentalGroupEquivStacks_map (σ : etaleFundamentalGroup Ω s) :
    etaleFundamentalGroupEquivStacks Ω (s ≫ f) (etaleFundamentalGroup.map Ω f s σ) =
      etaleFundamentalGroupMap f ⟨Ω, s⟩ (etaleFundamentalGroupEquivStacks Ω s σ) :=
  etaleFundamentalGroup_ext fun V q ↦
    (stacksAct_etaleFundamentalGroupEquivStacks Ω (s ≫ f) _ V q).trans
      ((congrArg (FEt.fiberEquivStacks Ω (s ≫ f) V)
        (autMap_hom_app_apply (FEt.pullback f) (FEt.pullbackFiberIso Ω f s) σ V _)).trans
        ((FEt.fiberEquivStacks_apply Ω (s ≫ f) V _).trans
          ((FEt.fiberLift_pullbackFiberIso_hom f Ω s V _).trans
            ((congrArg (fun b ↦ finiteEtaleFiberProjection f ⟨Ω, s⟩ V
                (FEt.fiberLift Ω s ((FEt.pullback f).obj V)
                  (σ.hom.app ((FEt.pullback f).obj V) b)))
              (pullbackFiberIso_inv_fiberEquivStacks_symm f Ω s V q)).trans
              ((congrArg (finiteEtaleFiberProjection f ⟨Ω, s⟩ V)
                ((FEt.fiberEquivStacks_apply Ω s _ _).symm.trans
                  (stacksAct_etaleFundamentalGroupEquivStacks Ω s σ _ _).symm)).trans
                (stacksAct_etaleFundamentalGroupMap f Ω s _ V q).symm)))))

/-- The homomorphism `π₁(X, s) → π₁(Y, f ∘ s)` of the Stacks Project in Lean is the homomorphism
of V.7 conjugated by the dictionary. -/
theorem etaleFundamentalGroupMap_eq :
    (etaleFundamentalGroupMap f ⟨Ω, s⟩ :
        EtaleFundamentalGroup X ⟨Ω, s⟩ → EtaleFundamentalGroup Y ⟨Ω, s ≫ f⟩) =
      (etaleFundamentalGroupEquivStacks Ω (s ≫ f)).toEquiv ∘ etaleFundamentalGroup.map Ω f s ∘
        (etaleFundamentalGroupEquivStacks Ω s).toEquiv.symm :=
  funext fun τ ↦
    (congrArg (etaleFundamentalGroupMap f ⟨Ω, s⟩)
      ((etaleFundamentalGroupEquivStacks Ω s).toEquiv.apply_symm_apply τ).symm).trans
      (etaleFundamentalGroupEquivStacks_map f Ω s _).symm

/-- The homomorphism `π₁(X, s) → π₁(Y, f ∘ s)` is surjective for the fundamental groups of the
Stacks Project in Lean if and only if it is for those of V.7. -/
theorem surjective_etaleFundamentalGroupMap_iff :
    Function.Surjective (etaleFundamentalGroupMap f ⟨Ω, s⟩) ↔
      Function.Surjective (etaleFundamentalGroup.map Ω f s) := by
  rw [etaleFundamentalGroupMap_eq, Equiv.comp_surjective, Equiv.surjective_comp]

/-- The homomorphism `π₁(X, s) → π₁(Y, f ∘ s)` is injective for the fundamental groups of the
Stacks Project in Lean if and only if it is for those of V.7. -/
theorem injective_etaleFundamentalGroupMap_iff :
    Function.Injective (etaleFundamentalGroupMap f ⟨Ω, s⟩) ↔
      Function.Injective (etaleFundamentalGroup.map Ω f s) := by
  rw [etaleFundamentalGroupMap_eq, Equiv.comp_injective, Equiv.injective_comp]

/-- The homomorphism `π₁(X, s) → π₁(Y, f ∘ s)` is bijective for the fundamental groups of the
Stacks Project in Lean if and only if it is for those of V.7. -/
theorem bijective_etaleFundamentalGroupMap_iff :
    Function.Bijective (etaleFundamentalGroupMap f ⟨Ω, s⟩) ↔
      Function.Bijective (etaleFundamentalGroup.map Ω f s) := by
  rw [etaleFundamentalGroupMap_eq, Equiv.comp_bijective, Equiv.bijective_comp]

/-- `surjective_etaleFundamentalGroupMap_iff` at a geometric point `x` of the Stacks Project in
Lean (which is `⟨x.residueField, x.hom⟩`). -/
theorem surjective_etaleFundamentalGroupMap_geometricPoint_iff (x : GeometricPoint X) :
    Function.Surjective (etaleFundamentalGroupMap f x) ↔
      Function.Surjective (etaleFundamentalGroup.map x.residueField f x.hom) :=
  surjective_etaleFundamentalGroupMap_iff f x.residueField x.hom

/-- `injective_etaleFundamentalGroupMap_iff` at a geometric point `x` of the Stacks Project in
Lean. -/
theorem injective_etaleFundamentalGroupMap_geometricPoint_iff (x : GeometricPoint X) :
    Function.Injective (etaleFundamentalGroupMap f x) ↔
      Function.Injective (etaleFundamentalGroup.map x.residueField f x.hom) :=
  injective_etaleFundamentalGroupMap_iff f x.residueField x.hom

/-- `bijective_etaleFundamentalGroupMap_iff` at a geometric point `x` of the Stacks Project in
Lean. -/
theorem bijective_etaleFundamentalGroupMap_geometricPoint_iff (x : GeometricPoint X) :
    Function.Bijective (etaleFundamentalGroupMap f x) ↔
      Function.Bijective (etaleFundamentalGroup.map x.residueField f x.hom) :=
  bijective_etaleFundamentalGroupMap_iff f x.residueField x.hom

end Naturality

end SGA.SGA1.ExposeV
