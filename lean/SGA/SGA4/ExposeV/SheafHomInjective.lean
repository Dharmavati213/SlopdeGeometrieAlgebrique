/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.FlatFreeYoneda
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatSheafification
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomMapLeftConjugate
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafFlatCover
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorHomAdjunction
import SGA.Foundations.Cohomology.ExtOrthogonal
import SGA.SGA4.ExposeV.FlasqueModules

/-!
# SGA 4 V 1.3.1, 4.10: `ℋom` into an injective module

`X` is a small ringed site with a sheaf of commutative rings `A`.

* `isFlat_freeModule`: the free module on a presheaf of sets is flat (1.3.1).
* `subsingleton_ext_sheafHom`: if `G` is injective and `P` is flat, then `Ext^q(P, ℋom(F, G)) = 0`
  for `q ≥ 1`.
* `isModuleAcyclicOn_sheafHom`: if `G` is injective, then `ℋom(F, G)` is flasque (4.10 (2)).
* `shortExact_sheafHom`: if `G` is injective, then `F ↦ ℋom(F, G)` is exact (4.10 (1)).

For the second point: an extension of `P` by `ℋom(F, G)` stays injective after the tensor product
with `F`, since `P` is flat. So the map `ℋom(F, G) ⊗ F → G` extends, and the extension splits.
-/

universe w

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology

namespace SGA.SGA4.ExposeV

variable {X : AlgebraicGeometry.RingedSite.{w, w, w}}

/-- The functor `- ⊗ F` on sheaves of modules. -/
noncomputable abbrev tensorWith (F : SiteModules X) : SiteModules X ⥤ SiteModules X :=
  (Stacks.SheafOfModules.Tensor.sheafTensor X.O).flip.obj F

/-- The functor `ℋom(F, -)` on sheaves of modules. -/
noncomputable abbrev sheafHomFrom (F : SiteModules X) : SiteModules X ⥤ SiteModules X :=
  Stacks.SheafOfModules.InternalHom.internalHomSecondFunctor.{w, w, w, w} X.J X.O F

/-- `Hom(M ⊗ F, G) = Hom(M, ℋom(F, G))`. -/
noncomputable def tensorHomAdjunction (F : SiteModules X) : tensorWith F ⊣ sheafHomFrom F :=
  Stacks.SheafOfModules.InternalHom.sheafTensorRightHomAdjunction X.O F

/-- Flat sheaves of modules. -/
abbrev IsFlatModule (P : SiteModules X) : Prop := Stacks.SheafOfModules.IsFlat (O := X.O) P

/-- V.1.3.1: the free module on a presheaf of sets is flat. -/
theorem isFlat_freeModule (K : X.Cᵒᵖ ⥤ Type w) :
    IsFlatModule (PresheafCoefficients.freeModuleSheafOnPresheaf X K) :=
  Stacks.SheafOfModules.FlatSheafification.isFlat_sheafification X.J
    (O := X.O.obj) (Osharp := X.O) (Stacks.ringSheafCompare X.O) _
    (Stacks.PresheafOfModules.FlatFreeYoneda.isFlat_freeObj X.O.obj K)

/-- `M ⊗ -` and `- ⊗ M` are the same functor. Both are left adjoint to `ℋom(M, -)`. -/
noncomputable def tensorLeftIso (M : SiteModules X) :
    (Stacks.SheafOfModules.Tensor.sheafTensor X.O).obj M ≅ tensorWith M :=
  (Stacks.SheafOfModules.InternalHom.sheafTensorHomAdjunction X.O M).leftAdjointUniq
    (tensorHomAdjunction M)

/-- If the third term of a short exact sequence is flat, the sequence stays exact after `- ⊗ F`. -/
theorem mono_tensorWith_map (F : SiteModules X) (S : ShortComplex (SiteModules X))
    (hS : S.ShortExact) (hP : IsFlatModule S.X₃) : Mono ((tensorWith F).map S.f) := by
  obtain ⟨h, hh⟩ := Stacks.sheafTensorRight_shortExact_of_flat.{w, w, w, w} X.O S F hS hP
  exact hh.mono_f

/-- The kernel of an epimorphism between flat modules is flat. -/
theorem isFlat_kernel (S : ShortComplex (SiteModules X)) (hS : S.ShortExact)
    (h₂ : IsFlatModule S.X₂) (h₃ : IsFlatModule S.X₃) : IsFlatModule S.X₁ := by
  let T : SiteModules X ⥤ SiteModules X ⥤ SiteModules X :=
    Stacks.SheafOfModules.Tensor.sheafTensor X.O
  have : (tensorWith S.X₁).IsLeftAdjoint := (tensorHomAdjunction S.X₁).isLeftAdjoint
  have hcolim : PreservesFiniteColimits (tensorWith S.X₁) :=
    ⟨fun _ _ _ ↦ (tensorHomAdjunction S.X₁).leftAdjoint_preservesColimits.preservesColimitsOfShape⟩
  have hlim₂ : PreservesFiniteLimits (tensorWith S.X₂) := ((exactFunctor_iff _).1 h₂).1
  have : (tensorWith S.X₁).PreservesMonomorphisms := ⟨fun {M N} φ hφ ↦ by
    -- `A ⊗ S₁ → A ⊗ S₂` is a monomorphism
    have hA : Mono ((T.obj M).map S.f) := by
      have := mono_tensorWith_map M S hS h₃
      have e := (tensorLeftIso M).hom.naturality S.f
      have : Mono ((T.obj M).map S.f ≫ (tensorLeftIso M).hom.app S.X₂) := by
        refine e ▸ ?_
        exact mono_comp _ _
      exact mono_of_mono _ ((tensorLeftIso M).hom.app S.X₂)
    have : Mono ((tensorWith S.X₂).map φ) := inferInstance
    have e : (tensorWith S.X₁).map φ ≫ (T.obj N).map S.f =
        (T.obj M).map S.f ≫ (tensorWith S.X₂).map φ := ((T.map φ).naturality S.f).symm
    have : Mono ((tensorWith S.X₁).map φ ≫ (T.obj N).map S.f) := by
      rw [e]
      exact mono_comp _ _
    exact mono_of_mono _ ((T.obj N).map S.f)⟩
  have : (tensorWith S.X₁).PreservesZeroMorphisms := inferInstance
  have : (tensorWith S.X₁).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  have (M N : SiteModules X) (f : M ⟶ N) : PreservesLimit (parallelPair f 0) (tensorWith S.X₁) :=
    Functor.PreservesHomology.preservesKernels (F := tensorWith S.X₁) f
  exact (exactFunctor_iff _).2
    ⟨(tensorWith S.X₁).preservesFiniteLimits_of_preservesKernels, hcolim⟩

/-- Every module is a quotient of a flat one. -/
theorem exists_epi_flat (M : SiteModules X) :
    ∃ (P : SiteModules X) (p : P ⟶ M), IsFlatModule P ∧ Epi p :=
  ⟨Stacks.flatCover X.O M, Stacks.fromFlatCover X.O M, Stacks.isFlat_flatCover X.O M, inferInstance⟩

/-! ### 4.10 (1) -/

section Exact

open MonoidalCategory

attribute [local instance] SheafOfModules.monoidalCategory SheafOfModules.monoidalClosed

/-- The functor `F ↦ ℋom(F, G)`, with values in the opposite category. -/
noncomputable abbrev sheafHomTo (G : SiteModules X) : SiteModules X ⥤ (SiteModules X)ᵒᵖ :=
  Stacks.SheafOfModules.InternalHom.siteInternalHomFirstFunctor X.J X.O G

/-- If `P` is flat, `- ⊗ P` sends monomorphisms to monomorphisms. Here `⊗` is the tensor product of
the monoidal structure on modules. -/
theorem mono_whiskerRight {F' F : SiteModules X} (k : F' ⟶ F) [Mono k] (P : SiteModules X)
    (hP : IsFlatModule P) : Mono (((curriedTensor (SiteModules X)).map k).app P) := by
  have hlim : PreservesFiniteLimits (tensorWith P) := ((exactFunctor_iff _).1 hP).1
  have : Mono ((tensorWith P).map k) := inferInstance
  let e := SheafOfModules.sheafTensorNatIso X.O
  have h : ((curriedTensor (SiteModules X)).map k).app P ≫ (e.hom.app F).app P =
      (e.hom.app F').app P ≫ (tensorWith P).map k :=
    congr_app (e.hom.naturality k) P
  have : IsIso ((e.hom.app F').app P) := inferInstance
  have : Mono (((curriedTensor (SiteModules X)).map k).app P ≫ (e.hom.app F).app P) := by
    rw [h]
    exact mono_comp _ _
  exact mono_of_mono _ ((e.hom.app F).app P)

/-- Restriction of maps along a monomorphism `k : F' → F` is an epimorphism
`ℋom(F, G) → ℋom(F', G)`, if `G` is injective. -/
theorem mono_sheafHomTo_map (G : SiteModules X) [Injective G] {F' F : SiteModules X} (k : F' ⟶ F)
    [Mono k] : Mono ((sheafHomTo G).map k) := by
  have h : Epi (Stacks.SheafOfModules.InternalHom.sheafInternalHomMapLeft X.J X.O (G := G) k) := by
    obtain ⟨P, t, hP, ht⟩ := exists_epi_flat ((sheafHomFrom F').obj G)
    let adj (M : SiteModules X) := Stacks.SheafOfModules.InternalHom.tensorLeftAdjunction X.O M
    have := mono_whiskerRight k P hP
    -- the map `F' ⊗ P → G` extends to `F ⊗ P`
    let f : F ⊗ P ⟶ G := Injective.factorThru (((adj F').homEquiv P G).symm t)
      (((curriedTensor (SiteModules X)).map k).app P)
    have hf : ((curriedTensor (SiteModules X)).map k).app P ≫ f = ((adj F').homEquiv P G).symm t :=
      Injective.comp_factorThru _ _
    have e := Stacks.SheafOfModules.InternalHom.homEquiv_comp_sheafInternalHomMapLeft X.O k P G f
    have e' : (adj F').homEquiv P G (((curriedTensor (SiteModules X)).map k).app P ≫ f) = t := by
      rw [hf, Equiv.apply_symm_apply]
    have e'' : (adj F).homEquiv P G f ≫
        Stacks.SheafOfModules.InternalHom.sheafInternalHomMapLeft X.J X.O k = t := e.trans e'
    have : Epi ((adj F).homEquiv P G f ≫
        Stacks.SheafOfModules.InternalHom.sheafInternalHomMapLeft X.J X.O (G := G) k) := by
      rw [e'']
      exact ht
    exact epi_of_epi ((adj F).homEquiv P G f) _
  exact inferInstanceAs (Mono (Stacks.SheafOfModules.InternalHom.sheafInternalHomMapLeft X.J X.O
    (G := G) k).op)

/-- V.4.10 (1): if `G` is an injective module, the functor `F ↦ ℋom(F, G)` is exact: it sends short
exact sequences to short exact sequences (in the opposite category). The sheaf of rings is
commutative, on a small site. -/
theorem shortExact_sheafHom (G : SiteModules X) [Injective G] (S : ShortComplex (SiteModules X))
    (hS : S.ShortExact) :
    ∃ _ : (sheafHomTo G).PreservesZeroMorphisms, (S.map (sheafHomTo G)).ShortExact := by
  have hcolim : PreservesFiniteColimits (sheafHomTo G) := ⟨fun _ _ _ ↦ inferInstance⟩
  have : (sheafHomTo G).PreservesMonomorphisms := ⟨fun f _ ↦ mono_sheafHomTo_map G f⟩
  have hz : (sheafHomTo G).PreservesZeroMorphisms := inferInstance
  have : (sheafHomTo G).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  have := hS.mono_f
  have := hS.epi_g
  exact ⟨hz, hS.map (sheafHomTo G)⟩

end Exact

variable [HasExt.{w} (SiteModules X)]

/-- If `G` is injective and `P` is flat, then `Ext^q(P, ℋom(F, G)) = 0` for `q ≥ 1`. -/
theorem subsingleton_ext_sheafHom (F G : SiteModules X) [Injective G] (P : SiteModules X)
    (hP : IsFlatModule P) (q : ℕ) :
    Subsingleton (Ext.{w} P ((sheafHomFrom F).obj G) (q + 1)) :=
  Ext.subsingleton_of_class IsFlatModule exists_epi_flat isFlat_kernel
    (fun P hP ↦ Ext.subsingleton_one_of_adjunction (tensorHomAdjunction F) G P
      fun S hS h ↦ mono_tensorWith_map F S hS (h ▸ hP)) q P hP

/-- V.4.10 (2): if `G` is an injective module, then `ℋom(F, G)` is flasque. The sheaf of rings is
commutative, on a small site. -/
theorem isModuleAcyclicOn_sheafHom (F G : SiteModules X) [Injective G] :
    IsModuleAcyclicOn ⊤ ((sheafHomFrom F).obj G) := by
  intro K _ q hq
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact subsingleton_ext_sheafHom F G _ (isFlat_freeModule K.obj) q

end SGA.SGA4.ExposeV
