/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.LeftExactHomologyEdge
import SGA.SGA2.ExposeXII.SheafExtTwist
import SGA.SGA2.ExposeI.ExtRightDerived
import SGA.SGA2.ExposeVI.ModuleGlobalHom
import SGA.SGA2.ExposeVI.ModuleHomInjectiveFlasque
import StacksFrontier.AlgebraicGeometry.Cohomology.ExtFromStructureSheafLinear
import StacksFrontier.AlgebraicGeometry.DerivedGlobalSectionsLinear
import StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.FlasqueComplexDerivedSections

/-!
# SGA 2, Exposé XII, proof of 1.2: from `Ext` groups to sections of the sheaves `ℰxt`

Let `X` be a scheme over a field `k`, and let `F` and `G` be modules on `X`. This file defines the
edge map `Extⁿ(X; F, G) → H⁰(X, ℰxtⁿ(F, G))` of the spectral sequence
`Hᵖ(X, ℰxt^q(F, G)) ⇒ Ext(X; F, G)`, as a `k`-linear map (`extToSheafExtSections`). It is bijective if the
sheaves `ℰxt^q(F, G)`, `q < n`, have no higher cohomology
(`bijective_extToSheafExtSections`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Modules without higher cohomology. -/
def IsAcyclicModule (M : X.Modules) : Prop :=
  ∀ i : ℕ, 0 < i → IsZero (cohomologyOverField k f M i)

/-- `Hⁱ(X, -)` is the derived functor of the `k`-vector space of sections. -/
def cohomologyOverFieldIsoDerived (n : ℕ) :
    cohomologyOverFieldFunctor k f n ≅ (globalSectionsOver f).rightDerived n :=
  Stacks.Duality.rightDerivedCompRestrictScalarsIso
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom
    (_root_.SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens)))
    (globalSectionsOver f) (Stacks.Duality.evaluationCompRestrictScalarsIsoGlobalSectionsOver k f)
    n (hE := AlgebraicGeometry.evaluationAdditive X)
    (hH := AlgebraicGeometry.globalSectionsOver_additive f)

instance preservesFiniteLimits_globalSectionsOver :
    PreservesFiniteLimits (globalSectionsOver f) := by
  dsimp only [globalSectionsOver]
  infer_instance

/-- Modules without higher cohomology behave as acyclic objects for the sections. -/
theorem isAcyclicClassFor_isAcyclicModule :
    IsAcyclicClassFor (IsAcyclicModule f) (globalSectionsOver f) where
  zero M hM i _ := by
    have : ((globalSectionsOver f).rightDerived i).Additive :=
      Functor.additive_rightDerived (globalSectionsOver f) i
    exact (((globalSectionsOver f).rightDerived i).map_isZero hM).of_iso
      ((cohomologyOverFieldIsoDerived f i).app M)
  extension S hS h₁ h₃ i hi := by
    obtain ⟨d, -, hex, -, -⟩ := exists_cohomologyOverField_longExactSequence k f hS
    have := ModuleCat.subsingleton_of_isZero (h₁ i hi)
    have := ModuleCat.subsingleton_of_isZero (h₃ i hi)
    rw [ModuleCat.isZero_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨w, rfl⟩ := (hex i z).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim w 0, map_zero]
  quotient S hS h₁ h₂ i hi := by
    obtain ⟨d, -, -, hex, -⟩ := exists_cohomologyOverField_longExactSequence k f hS
    have := ModuleCat.subsingleton_of_isZero (h₂ i hi)
    have := ModuleCat.subsingleton_of_isZero (h₁ (i + 1) (Nat.succ_pos i))
    rw [ModuleCat.isZero_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨w, rfl⟩ := (hex i z).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim w 0, map_zero]
  epi S hS h₁ := by
    obtain ⟨d, -, -, hex, -⟩ := exists_cohomologyOverField_longExactSequence k f hS
    have := ModuleCat.subsingleton_of_isZero (h₁ 1 one_pos)
    have hs : Function.Surjective (cohomologyOverFieldMap k f S.g 0) := fun z ↦
      (hex 0 z).mp (Subsingleton.elim (α := cohomologyOverField k f S.X₁ (0 + 1)) _ _)
    have he (z) : ∃ w, (cohomologyOverFieldFunctor k f 0).map S.g w = z := by
      have h : cohomologyOverFieldMap k f S.g 0 = (cohomologyOverFieldFunctor k f 0).map S.g := by
        unfold cohomologyOverFieldMap
        rfl
      rw [← h]
      exact hs z
    let e : cohomologyOverFieldFunctor k f 0 ≅ globalSectionsOver f :=
      cohomologyOverFieldIsoDerived f 0 ≪≫ (globalSectionsOver f).rightDerivedZeroIsoSelf
    refine (ModuleCat.epi_iff_surjective _).mpr fun z ↦ ?_
    obtain ⟨w, hw⟩ := he (e.inv.app S.X₃ z)
    refine ⟨e.hom.app S.X₂ w, ?_⟩
    have hn := ConcreteCategory.congr_hom (e.hom.naturality S.g) w
    refine hn.symm.trans ?_
    refine (congrArg (e.hom.app S.X₃) hw).trans ?_
    exact ConcreteCategory.congr_hom (e.inv_hom_id_app S.X₃) z

/-- Modules whose sheaf of groups is flasque have no higher cohomology. -/
theorem isAcyclicModule_of_isFlasque (M : X.Modules)
    (hM : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)) :
    IsAcyclicModule f M := fun i hi ↦
  Functor.map_isZero _ (Stacks.Cech.Flasque.isZero_rightDerived_evaluation_of_isFlasque
    _ X.ringCatSheaf (⊤ : X.Opens) M hM i hi)

/-- The sheaf `ℋom(F, I)` has no higher cohomology if `I` is injective. -/
theorem isAcyclicModule_schemeHomFunctor (F I : X.Modules) (hI : Injective I) :
    IsAcyclicModule f ((schemeHomFunctor F).obj I) :=
  have := hI
  isAcyclicModule_of_isFlasque f _ (moduleSheafHomAb_isFlasque_of_injective X.ringCatSheaf F I)

section Linear

/-- `G ↦ ℋom(F, G)` is `k`-linear. -/
theorem linear_schemeHomFunctor (F : X.Modules) :
    letI := Scheme.linearOver f
    Functor.Linear k (schemeHomFunctor F) := by
  let := Scheme.linearOver f
  refine ⟨fun {G H} g a ↦ ?_⟩
  ext U ψ
  apply moduleLocalHom_ext
  intro V x
  let φ := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
  have h₁ := Stacks.SheafOfModules.smul_val_app X.ringCatSheaf k (⊤ : X.Opens) isTerminalTop
    φ a g (op V.left) (ψ.val.app (op V) x)
  have h₂ := congrArg (fun z : moduleLocalHom F.val H.val U ↦ z.val.app (op V) x)
    (Stacks.SheafOfModules.smul_val_app X.ringCatSheaf k (⊤ : X.Opens) isTerminalTop
      φ a ((schemeHomFunctor F).map g) (op U) ψ)
  refine Eq.trans h₁ (Eq.trans ?_ h₂.symm)
  have h₃ : X.ringCatSheaf.obj.map (isTerminalTop.from V.left).op (φ a) =
      X.ringCatSheaf.obj.map V.hom.op (X.ringCatSheaf.obj.map (isTerminalTop.from U).op (φ a)) :=
    ConcreteCategory.congr_hom (X.ringCatSheaf.obj.map_comp (isTerminalTop.from U).op V.hom.op) (φ a)
  exact congrArg (· • g.val.app (op V.left) (ψ.val.app (op V) x)) h₃

/-- Sections of `ℋom(F, G)` over a scheme over `k`, as a functor of `G`. -/
abbrev homSectionsOver (F : X.Modules) : X.Modules ⥤ ModuleCat.{u} k :=
  schemeHomFunctor F ⋙ globalSectionsOver f

theorem linear_homSectionsOver (F : X.Modules) :
    letI := Scheme.linearOver f
    Functor.Linear k (homSectionsOver f F) := by
  let := Scheme.linearOver f
  have := linear_schemeHomFunctor f F
  have := globalSectionsOver_linearOver f
  infer_instance

/-- The sections of `ℋom(F, G)` are the morphisms `F ⟶ G`. -/
def homSectionsOverForgetIso (F : X.Modules) :
    homSectionsOver f F ⋙ forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u} ≅
      preadditiveCoyoneda.obj (op F) :=
  NatIso.ofComponents
    (fun G ↦ (moduleSheafHomAbGlobalEquiv X.ringCatSheaf F G).toAddCommGrpIso)
    (fun a ↦ by ext φ; exact moduleSheafHomAbGlobalEquiv_naturality X.ringCatSheaf F a φ)

/-- `Rⁿ(Γ ∘ ℋom(F, -)) ≅ Extⁿ(F, -)`, as groups. -/
def homSectionsOverDerivedIso (F : X.Modules) (n : ℕ) :
    (homSectionsOver f F).rightDerived n ⋙ forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u} ≅
      Abelian.extFunctorObj F n :=
  (ExposeI.rightDerivedPostcomposeIso (homSectionsOver f F)
      (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}) n).symm ≪≫
    ExposeI.rightDerivedFunctorIso (homSectionsOverForgetIso f F) n ≪≫
    ExposeI.rightDerivedCoyonedaNatIsoExt F n

/-- `Rⁿ(Γ ∘ ℋom(F, -))(G) ≅ Extⁿ(F, G)`, `k`-linearly. -/
def homSectionsOverDerivedEquiv (F G : X.Modules) (n : ℕ) :
    letI := Scheme.linearOver f
    ((homSectionsOver f F).rightDerived n).obj G ≃ₗ[k] Abelian.Ext.{u} F G n :=
  letI := Scheme.linearOver f
  { __ := ((homSectionsOverDerivedIso f F n).app G).addCommGroupIsoToAddEquiv
    map_smul' a x := by
      let := Scheme.linearOver f
      have := linear_homSectionsOver f F
      have hlin := (Functor.linear_iff k ((homSectionsOver f F).rightDerived n)).1
        (Stacks.DerivedLinear.rightDerived_linear (homSectionsOver f F) n) G a
      have h := ConcreteCategory.congr_hom
        ((homSectionsOverDerivedIso f F n).hom.naturality (a • 𝟙 G)) x
      have hx : ((homSectionsOver f F).rightDerived n).map (a • 𝟙 G) x = a • x :=
        (congrArg (fun φ ↦ φ x) (congrArg (fun φ ↦ (ModuleCat.Hom.hom φ).toFun) hlin))
      refine (congrArg ((homSectionsOverDerivedIso f F n).hom.app G) hx).symm.trans (h.trans ?_)
      exact (Abelian.Ext.smul_eq_comp_mk₀ _ a).symm }

/-- The edge map `Extⁿ(X; F, G) → H⁰(X, ℰxtⁿ(F, G))` of the spectral sequence of local and global
`Ext`, for a scheme `X` over a field `k`. -/
def extToSheafExtSections (F G : X.Modules) (n : ℕ) :
    letI := Scheme.linearOver f
    Abelian.Ext.{u} F G n →ₗ[k] (globalSectionsOver f).obj ((schemeExt F n).obj G) :=
  letI := Scheme.linearOver f
  ((schemeHomFunctor F).rightDerivedEdge (globalSectionsOver f) n |>.app G).hom ∘ₗ
    (homSectionsOverDerivedEquiv f F G n).symm.toLinearMap

/-- The edge map `Extⁿ(X; F, G) → H⁰(X, ℰxtⁿ(F, G))` is bijective if the sheaves `ℰxt^q(F, G)`,
`q < n`, have no higher cohomology. -/
theorem bijective_extToSheafExtSections (F G : X.Modules) (n : ℕ)
    (h : ∀ q < n, IsAcyclicModule f ((schemeExt F q).obj G)) :
    Function.Bijective (extToSheafExtSections f F G n) := by
  let := Scheme.linearOver f
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := X.Modules) (IsAcyclicModule f) :=
    ⟨fun e hM i hi ↦ (hM i hi).of_iso (cohomologyOverFieldIso k f e.symm i)⟩
  have h₁ := (schemeHomFunctor F).isIso_rightDerivedEdge_app (globalSectionsOver f)
    (isAcyclicClassFor_isAcyclicModule f) (isAcyclicModule_schemeHomFunctor f F) G n h
  exact ((ConcreteCategory.isIso_iff_bijective _).mp h₁).comp
    (homSectionsOverDerivedEquiv f F G n).symm.bijective

end Linear

end SGA.SGA2.ExposeXII
