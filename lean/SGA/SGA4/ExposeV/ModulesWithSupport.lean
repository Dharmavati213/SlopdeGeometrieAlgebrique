/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeV.LocalExtSupport

/-!
# SGA 4 IV 14.6 and V 6.3–6.5 for modules: sections with support in a closed part

The setting is that of `LocalExtSupport`: a small ringed site with a sheaf of commutative rings `A`,
an open `U` and its closed complement `Z`. We use `M_U = A_U ⊗ M`, `M_Z = A_Z ⊗ M` and
`ℋ⁰_Z(N) = ℋom(A_Z, N)`. By IV 14.10 these are SGA's `j_! j^* M`, `i_* i^* M` and `i_* i^! N`. That
they agree with functors on the open and closed subtopoi is not proved here.

* `shortExact_openClosed`: `0 → M_U → M → M_Z → 0` (IV 14.6.1).
* `exact_supportModule`: `0 → ℋ⁰_Z(N) → N → ℋom(A_U, N)` (IV 14.6.2).
* `shortExact_supportModule`: for `N` injective the last map is an epimorphism (V 4.11.1).
* `exists_supportModuleSpectralSequence`: `H^p(K, ℋ^q_Z(N)) ⇒ H^{p+q}_Z(K, N)` (V 6.4.3).
* `supportModuleSheafIso`: `ℋ^q_Z(N)` is an associated sheaf (V 6.4 (2)).
* `exists_supportModule_longExact`: the long exact sequence of the `ℋ^q_Z` (V 6.5.1).
-/

universe w

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology

namespace SGA.SGA4.ExposeV

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X : AlgebraicGeometry.RingedSite.{w, w, w}} (U : X.Cᵒᵖ ⥤ Type w)

section

open MonoidalCategory

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor

/-- `A ⊗ M = M`, naturally in `M`. -/
noncomputable def unitTensorNatIso (X : AlgebraicGeometry.RingedSite.{w, w, w}) :
    (Stacks.SheafOfModules.Tensor.sheafTensor X.O).obj
      (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ≅ 𝟭 (SiteModules X) :=
  leftUnitorNatIso (SiteModules X)

end

/-- `ℋom(A[*], N) = N`, naturally in `N`. -/
noncomputable def sheafHomPointIso :
    sheafHomFrom (freeModule (X := X) ((Functor.const X.Cᵒᵖ).obj PUnit.{w + 1})) ≅
      𝟭 (SiteModules X) :=
  -- `- ⊗ A[*]` is the identity
  (tensorHomAdjunction _).rightAdjointUniq (Adjunction.id.ofNatIsoLeft
    ((unitTensorNatIso X).symm ≪≫
      (Stacks.SheafOfModules.Tensor.sheafTensor X.O).mapIso freeModulePointIso.symm ≪≫
      tensorLeftIso _))

variable [∀ V, Subsingleton (U.obj V)]

/-- IV.14.6.1: the sequence `0 → M_U → M → M_Z → 0` is exact. The terms are `A_U ⊗ M`, `A ⊗ M`
(which is `M`, see `tensorPointIso`) and `A_Z ⊗ M`. -/
theorem shortExact_openClosed (M : SiteModules X) :
    ((closedSequence U).map (tensorWith M)).ShortExact :=
  shortExact_closedSequence_tensor U M

omit [∀ V, Subsingleton (U.obj V)] in
/-- IV.14.6.2: the sequence `0 → ℋ⁰_Z(N) → N → ℋom(A_U, N)` is exact. It is written in the opposite
category, and `N` is written `ℋom(A[*], N)` (`sheafHomPointIso`). -/
theorem exact_supportModule (N : SiteModules X) :
    ∃ _ : (sheafHomTo N).PreservesZeroMorphisms,
      ((closedSequence U).map (sheafHomTo N)).Exact ∧
        Epi ((sheafHomTo N).map (closedSequence U).g) := by
  have hcolim : PreservesFiniteColimits (sheafHomTo N) := ⟨fun _ _ _ ↦ inferInstance⟩
  have hz : (sheafHomTo N).PreservesZeroMorphisms := inferInstance
  have hg : Epi (closedSequence U).g :=
    inferInstanceAs (Epi ((moduleSheafify X).map (closedPresheafSequence U).g))
  have hex : (closedSequence U).Exact :=
    (ShortComplex.exact_cokernel _).map (moduleSheafify X)
  exact ⟨hz, hex.map_of_epi_of_preservesCokernel (sheafHomTo N) hg inferInstance, inferInstance⟩

/-- V.4.11.1: for `N` injective, the sequence `0 → ℋ⁰_Z(N) → N → ℋom(A_U, N) → 0` is exact. It is
written in the opposite category, and `N` is written `ℋom(A[*], N)` (`sheafHomPointIso`). -/
theorem shortExact_supportModule (N : SiteModules X) [Injective N] :
    ∃ _ : (sheafHomTo N).PreservesZeroMorphisms,
      ((closedSequence U).map (sheafHomTo N)).ShortExact :=
  shortExact_sheafHom N _ (shortExact_closedSequence U)

omit [∀ V, Subsingleton (U.obj V)] in
/-- V.6.4.3 for modules, existence: `H^p(K, ℋ^q_Z(N)) ⇒ H^{p+q}_Z(K, N)`. Here `H^n_Z(K, -)` is the
`n`-th derived functor of `Hom(A[K] ⊗ A_Z, -)`. -/
theorem exists_supportModuleSpectralSequence (K : X.Cᵒᵖ ⥤ Type w) (N : SiteModules X) :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{w} 0,
      (∀ p q : ℤ, Nonempty ((E.page 2 zero_le_two).X (p, q) ≅
        ((preadditiveCoyoneda.obj (op (freeModule K))).rightDerivedPlus p).obj
          (((supportModule U).rightDerivedPlus q).obj N))) ∧
      SpectralSequence.AbutsTo E (fun n ↦
        ((preadditiveCoyoneda.obj (op (freeTensor K (closedModule U)))).rightDerivedPlus n).obj
          N) :=
  exists_localExtSpectralSequence K (closedModule U) N

omit [∀ V, Subsingleton (U.obj V)] in
/-- V.6.4 (2) for modules: the abelian sheaf of `ℋ^q_Z(N)` is associated with a presheaf whose value
at `V` is `Ext^q(A[V] ⊗ A_Z, N) = H^q_Z(V, N)` (`nonempty_extPresheaf_iso`). -/
noncomputable def supportModuleSheafIso (q : ℕ) :
    (supportModule U).rightDerived q ⋙ abelianSheaf X ≅
      extPresheaf (closedModule U) q ⋙ presheafToSheaf X.J AddCommGrpCat.{w} :=
  localExtSheafIso (closedModule U) q

/-- V.6.5.1 for modules: the long exact sequence of `ℋ^q_Z(N) → ℰxt^q(A, N) → ℰxt^q(A_U, N)`. The
sheaves `ℰxt^q(A, N)` are zero for `q ≥ 1`, by `sheafHomPointIso`. -/
theorem exists_supportModule_longExact :
    ∃ δ : ∀ q : ℕ, localExt (closedSequence U).X₁ q ⟶ localExt (closedSequence U).X₃ (q + 1),
      (∀ N : SiteModules X, Mono ((localExtRestrict (closedSequence U).g 0).app N)) ∧
      ∀ (q : ℕ) (N : SiteModules X), (ComposableArrows.mk₅
        ((localExtRestrict (closedSequence U).g q).app N)
        ((localExtRestrict (closedSequence U).f q).app N) ((δ q).app N)
        ((localExtRestrict (closedSequence U).g (q + 1)).app N)
        ((localExtRestrict (closedSequence U).f (q + 1)).app N)).Exact :=
  exists_localExt_longExact_mk (closedSequence U).f (closedSequence U).g _
    (shortExact_closedSequence U)

end SGA.SGA4.ExposeV
