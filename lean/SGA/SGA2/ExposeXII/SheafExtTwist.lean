/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SheafTensorHom
import SGA.SGA2.ExposeVI.SchemeExtSequence
import SGA.SGA2.ExposeVI.AffineExtAcyclic
import SGA.SGA2.ExposeI.RightDerivedPrecomposition
import SGA.SGA2.ExposeI.RightDerivedPostcomposition
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist

/-!
# SGA 2, Exposé XII, proof of 1.2: the sheaves `ℰxt` and twists

Let `M` and `N` be modules on a scheme with `M ⊗ N ≅ 𝒪` (so they are invertible). Then

* `sheafExtTensorLeftIso`: `ℰxtⁿ(M ⊗ F, G) ≅ ℰxtⁿ(F, G) ⊗ N`;
* `sheafExtTensorRightIso`: `ℰxtⁿ(F, G ⊗ N) ≅ ℰxtⁿ(F, G) ⊗ N`.

Both follow from the case `n = 0`, where they say that two functors have isomorphic left adjoints.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false

section Site

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (S : Sheaf J CommRingCat.{u})

/-- The correspondence between maps `M ⊗ F ⟶ G` and maps `M ⟶ ℋom(F, G)` is natural in `M`. -/
theorem moduleSheafTensorHomEquiv_map_left
    {M N : SheafOfModules.{u} (commRingSheafToRing J S)} (a : M ⟶ N)
    (F G : SheafOfModules.{u} (commRingSheafToRing J S)) (φ : moduleSheafTensor J S N F ⟶ G) :
    moduleSheafTensorHomEquiv J S M F G (moduleSheafTensorMap J S a (𝟙 F) ≫ φ) =
      a ≫ moduleSheafTensorHomEquiv J S N F G φ := by
  apply SheafOfModules.hom_ext
  change presheafTensorCurry (R := S.obj) (M := M.val) (F := F.val) (G := G.val)
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (commRingSheafToRing J S).obj)).homEquiv
        _ G ((PresheafOfModules.sheafification (𝟙 (commRingSheafToRing J S).obj)).map
          (PresheafOfModules.Monoidal.tensorHom (R := S.obj) a.val (𝟙 F.val)) ≫ φ)) = _
  rw [Adjunction.homEquiv_naturality_left]
  ext U m
  apply moduleLocalHom_ext
  intro V x
  exact congrArg (fun z ↦ ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (commRingSheafToRing J S).obj)).homEquiv _ G φ).app (op V.left)
      (z ⊗ₜ[S.obj.obj (op V.left)] x)) (PresheafOfModules.naturality_apply a.val V.hom.op m)

/-- `- ⊗ F` is left adjoint to `ℋom(F, -)`. -/
def sheafTensorRightHomAdj (F : SheafOfModules.{u} (commRingSheafToRing J S)) :
    (Stacks.SheafOfModules.Tensor.sheafTensor S).flip.obj F ⊣ moduleSheafHomFunctor J F :=
  Adjunction.mkOfHomEquiv
    { homEquiv M G := (moduleSheafTensorHomEquiv J S M F G).toEquiv
      homEquiv_naturality_left_symm := by
        intro M N G a φ
        apply (moduleSheafTensorHomEquiv J S M F G).injective
        refine (AddEquiv.apply_symm_apply _ _).trans ?_
        refine Eq.trans ?_ (moduleSheafTensorHomEquiv_map_left J S a F G _).symm
        exact congrArg (a ≫ ·)
          (AddEquiv.apply_symm_apply (moduleSheafTensorHomEquiv J S N F G) φ).symm
      homEquiv_naturality_right := by
        intro M G H a φ
        exact moduleSheafTensorHomEquiv_naturality J S M F φ a }

end Site

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
  AlgebraicGeometry.schemeModulesSymmetric

open MonoidalCategory

variable {X : Scheme.{u}}

/-- `- ⊗ F` is left adjoint to `ℋom(F, -)`, on the modules of a scheme. -/
def tensorRightSchemeHomAdjunction (F : X.Modules) : tensorRight F ⊣ schemeHomFunctor F :=
  sheafTensorRightHomAdj (Opens.grothendieckTopology X) X.sheaf F

/-- For `M ⊗ N ≅ 𝒪`, tensoring with `M` is an equivalence with inverse the tensor product with
`N`. -/
def tensorRightEquivalence {M N : X.Modules} (e : M ⊗ N ≅ 𝟙_ X.Modules) : X.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (tensorRight M) (tensorRight N)
    ((rightUnitorNatIso X.Modules).symm ≪≫ (tensoringRight X.Modules).mapIso e.symm ≪≫
      tensorRightTensor M N)
    ((tensorRightTensor N M).symm ≪≫ (tensoringRight X.Modules).mapIso (β_ N M ≪≫ e) ≪≫
      rightUnitorNatIso X.Modules)

/-- `ℋom(M ⊗ F, -) ≅ ℋom(F, -) ⊗ N`, if `M ⊗ N ≅ 𝒪`. -/
def schemeHomTensorLeftIso {M N : X.Modules} (e : M ⊗ N ≅ 𝟙_ X.Modules) (F : X.Modules) :
    schemeHomFunctor (M ⊗ F) ≅ schemeHomFunctor F ⋙ tensorRight N :=
  (conjugateIsoEquiv
    ((tensorRightEquivalence e).toAdjunction.comp (tensorRightSchemeHomAdjunction F))
    (tensorRightSchemeHomAdjunction (M ⊗ F)) (tensorRightTensor M F)).symm

/-- `ℋom(F, - ⊗ N) ≅ ℋom(F, -) ⊗ N`, if `M ⊗ N ≅ 𝒪`. -/
def schemeHomTensorRightIso {M N : X.Modules} (e : M ⊗ N ≅ 𝟙_ X.Modules) (F : X.Modules) :
    tensorRight N ⋙ schemeHomFunctor F ≅ schemeHomFunctor F ⋙ tensorRight N :=
  (conjugateIsoEquiv
    ((tensorRightEquivalence e).toAdjunction.comp (tensorRightSchemeHomAdjunction F))
    ((tensorRightSchemeHomAdjunction F).comp (tensorRightEquivalence e).toAdjunction)
    ((tensorRightTensor F M).symm ≪≫ (tensoringRight X.Modules).mapIso (β_ F M) ≪≫
      tensorRightTensor M F)).symm

section Derived

variable {M N : X.Modules} (e : M ⊗ N ≅ 𝟙_ X.Modules)
include e

theorem isEquivalence_tensorRight_of_iso : (tensorRight N).IsEquivalence :=
  (tensorRightEquivalence e).isEquivalence_inverse

theorem additive_tensorRight_of_iso : (tensorRight N).Additive :=
  have := isEquivalence_tensorRight_of_iso e
  Functor.additive_of_preserves_binary_products _

theorem preservesHomology_tensorRight_of_iso :
    haveI := additive_tensorRight_of_iso e
    (tensorRight N).PreservesHomology :=
  have := isEquivalence_tensorRight_of_iso e
  have := additive_tensorRight_of_iso e
  Functor.preservesHomologyOfExact _

theorem preservesInjectiveObjects_tensorRight_of_iso :
    (tensorRight N).PreservesInjectiveObjects :=
  have := isEquivalence_tensorRight_of_iso e
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (tensorRightEquivalence e).toAdjunction

/-- `ℰxtⁿ(M ⊗ F, G) ≅ ℰxtⁿ(F, G) ⊗ N`, if `M ⊗ N ≅ 𝒪`. -/
def sheafExtTensorLeftIso (F G : X.Modules) (n : ℕ) :
    (schemeExt (M ⊗ F) n).obj G ≅ (schemeExt F n).obj G ⊗ N :=
  have := additive_tensorRight_of_iso e
  have := preservesHomology_tensorRight_of_iso e
  (ExposeI.rightDerivedFunctorIso (schemeHomTensorLeftIso e F) n ≪≫
    ExposeI.rightDerivedPostcomposeIso (schemeHomFunctor F) (tensorRight N) n).app G

/-- `ℰxtⁿ(F, G ⊗ N) ≅ ℰxtⁿ(F, G) ⊗ N`, if `M ⊗ N ≅ 𝒪`. -/
def sheafExtTensorRightIso (F G : X.Modules) (n : ℕ) :
    (schemeExt F n).obj (G ⊗ N) ≅ (schemeExt F n).obj G ⊗ N :=
  have := additive_tensorRight_of_iso e
  have := preservesHomology_tensorRight_of_iso e
  have := preservesInjectiveObjects_tensorRight_of_iso e
  ((ExposeI.rightDerivedPrecomposeIso (tensorRight N) (schemeHomFunctor F) n).symm ≪≫
    ExposeI.rightDerivedFunctorIso (schemeHomTensorRightIso e F) n ≪≫
    ExposeI.rightDerivedPostcomposeIso (schemeHomFunctor F) (tensorRight N) n).app G

end Derived

end SGA.SGA2.ExposeXII
