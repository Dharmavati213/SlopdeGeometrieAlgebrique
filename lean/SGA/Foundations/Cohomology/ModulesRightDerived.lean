/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.Modules
import SGA.Foundations.Cohomology.Statements
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.SheafComparison
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.Basic

/-!
# Cohomology of `𝒪_X`-modules as derived functors of global sections

The cohomology `Hⁿ(X, M)` of an `𝒪_X`-module used in `SGA.Foundations.Cohomology`
(`AlgebraicGeometry.Scheme.Modules.H`) is the cohomology of the underlying abelian sheaf of `M`,
i.e. `Extⁿ(ℤ, M)` in abelian sheaves on `X`, made a `Γ(X, 𝒪_X)`-module through the action of
global functions on `M`. The Stacks Project in Lean, and Mathlib's `Functor.rightDerived`, use
instead the right derived functors `RⁿΓ(X, -)` of global sections on the category of
`𝒪_X`-modules, valued in `Γ(X, 𝒪_X)`-modules. This file proves that the two agree as
`Γ(X, 𝒪_X)`-modules ([Stacks, Tag 03FD]; Hartshorne III.2.6), so that the Stacks Project's
finiteness and vanishing theorems apply to the repository's cohomology.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.H.linearEquivRightDerived`:
  `Hⁿ(X, M) ≃ₗ[Γ(X, 𝒪_X)] (RⁿΓ(X, -))(M)` in every degree. In degree `0` both sides are
  `Γ(X, M)`; in positive degree the additive isomorphism is the Stacks Project's
  `AlgebraicGeometry.hgroupIsoSheafCohomology` (Stacks 03FD) composed with the exactness of the
  forgetful functor from modules to abelian groups, and it is linear because both actions are
  induced by the endomorphisms `M.smulEnd r`
  (`AlgebraicGeometry.Scheme.Modules.rightDerived_map_smulEnd`).
* `AlgebraicGeometry.Scheme.Modules.finite_H_of_isCoherent_rightDerived`: for `f : X ⟶ Spec A`
  quasi-compact and quasi-separated and `M` quasi-coherent, if `Rⁿ f_* M` is coherent then
  `Hⁿ(X, M)` is a finite `A`-module ([Stacks, Tags 01XK, 01XZ]).
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Global sections of `𝒪_X`-modules, as `Γ(X, 𝒪_X)`-modules (the Stacks Project's
`moduleGlobalSections`). -/
local notation "ΓX" => Stacks.Cohomology.AffineBase.moduleGlobalSections X

/-! ### Multiplication by global functions -/

/-- Multiplication by a global function commutes with morphisms of `𝒪_X`-modules. -/
@[reassoc]
lemma smulEnd_comm {M N : X.Modules} (φ : M ⟶ N) (r : Γ(X, ⊤)) :
    φ ≫ N.smulEnd r = M.smulEnd r ≫ φ :=
  (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
    (((Functor.map_comp _ _ _).trans (Hom.toAbSheaf_smulHom φ r)).trans
      (Functor.map_comp _ _ _).symm)

/-- Global sections send multiplication by `r` to multiplication by `r`. -/
lemma moduleGlobalSections_map_smulEnd (M : X.Modules) (r : Γ(X, ⊤)) :
    (ΓX).map (M.smulEnd r) = r • 𝟙 ((ΓX).obj M) := by
  ext x
  change X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op r • x = r • x
  simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

/-- Multiplication by `r`, degreewise on a cochain complex of `𝒪_X`-modules. -/
noncomputable def smulEndComplex (K : CochainComplex X.Modules ℕ) (r : Γ(X, ⊤)) : K ⟶ K where
  f p := (K.X p).smulEnd r
  comm' p q _ := (smulEnd_comm (K.d p q) r).symm

private lemma homologyFunctor_map_smul_id {R : Type*} [Ring R] {C : Type*} [Category C]
    [Preadditive C] [Linear R C] [CategoryWithHomology C] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (r : R) (i : ι) :
    (HomologicalComplex.homologyFunctor C c i).map (r • 𝟙 K) = r • 𝟙 _ := by
  have h : (HomologicalComplex.shortComplexFunctor C c i).map (r • 𝟙 K) =
      r • 𝟙 ((HomologicalComplex.shortComplexFunctor C c i).obj K) := by
    apply ShortComplex.Hom.ext <;> rfl
  change ShortComplex.homologyMap _ = _
  rw [h, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  rfl

/-- **The derived functors of global sections send multiplication by a global function to
multiplication by that function**: computed on an injective resolution `I` of `M`, the map is
induced by `r` acting on each `Γ(X, Iᵖ)`. -/
lemma rightDerived_map_smulEnd (n : ℕ) (M : X.Modules) (r : Γ(X, ⊤)) :
    ((ΓX).rightDerived n).map (M.smulEnd r) = r • 𝟙 (((ΓX).rightDerived n).obj M) := by
  let P : InjectiveResolution M := injectiveResolution M
  have hι : P.ι ≫ smulEndComplex P.cocomplex r =
      (CochainComplex.single₀ X.Modules).map (M.smulEnd r) ≫ P.ι := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f,
      CochainComplex.single₀_map_f_zero]
    exact smulEnd_comm (P.ι.f 0) r
  have hmap : ((ΓX).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (smulEndComplex P.cocomplex r) = r • 𝟙 _ :=
    HomologicalComplex.hom_ext _ _ fun p => moduleGlobalSections_map_smulEnd _ r
  rw [Functor.rightDerived_map_eq (ΓX) n (M.smulEnd r) (P := P) (Q := P)
    (smulEndComplex P.cocomplex r) hι]
  dsimp only [Functor.comp_map]
  rw [hmap, homologyFunctor_map_smul_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.hom_inv_id]

/-! ### The comparison -/

section Comparison

variable (M : X.Modules)

/-- Positive-degree comparison, as an isomorphism of abelian groups:
`Hⁿ⁺¹(X, M) ≅ (Rⁿ⁺¹Γ(X, -))(M)`. -/
noncomputable def H.isoRightDerivedSucc (n : ℕ) :
    Sheaf.H' M.toAbSheaf (n + 1) ⊤ ≅
      (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}).obj (((ΓX).rightDerived (n + 1)).obj M) :=
  (hgroupIsoSheafCohomology M ⊤ n).symm ≪≫
    (Functor.rightDerivedCompIso (ΓX) (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u})
      (n + 1)).app M

/-- Naturality of `hgroupIsoSheafCohomology`: both factors are components of natural
isomorphisms. -/
private lemma hgroupIsoSheafCohomology_hom_naturality' {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (n : ℕ) :
    (Hfunctor X.ringCatSheaf U (n + 1)).map φ ≫ (hgroupIsoSheafCohomology N U n).hom =
      (hgroupIsoSheafCohomology M U n).hom ≫
        ((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) (n + 1)).map
          ((SheafOfModules.toSheaf X.ringCatSheaf).map φ)).app (op U) := by
  have key : ∀ {A B C : X.Modules ⥤ AddCommGrpCat.{u}} (α : A ≅ B) (β : B ≅ C),
      A.map φ ≫ (α.app N ≪≫ β.app N).hom = (α.app M ≪≫ β.app M).hom ≫ C.map φ := by
    intro A B C α β
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, NatTrans.naturality,
      NatTrans.naturality_assoc]
  exact key _ _

lemma H.isoRightDerivedSucc_naturality {N : X.Modules} (φ : M ⟶ N) (n : ℕ)
    (x : Sheaf.H' M.toAbSheaf (n + 1) ⊤) :
    (H.isoRightDerivedSucc N n).hom (Sheaf.H'.map (Hom.toAbSheaf φ) (n + 1) ⊤ x) =
      (((ΓX).rightDerived (n + 1)).map φ).hom ((H.isoRightDerivedSucc M n).hom x) := by
  let c := Functor.rightDerivedCompIso (ΓX) (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u})
    (n + 1)
  let G := ((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) (n + 1)).map
    ((SheafOfModules.toSheaf X.ringCatSheaf).map φ)).app (op ⊤)
  have h₁ : ((ΓX ⋙ forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}).rightDerived (n + 1)).map φ ≫
      (hgroupIsoSheafCohomology N ⊤ n).hom = (hgroupIsoSheafCohomology M ⊤ n).hom ≫ G :=
    hgroupIsoSheafCohomology_hom_naturality' φ ⊤ n
  let hM := hgroupIsoSheafCohomology M ⊤ n
  let hN := hgroupIsoSheafCohomology N ⊤ n
  let F₁ := (ΓX ⋙ forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}).rightDerived (n + 1)
  let F₂ := (ΓX).rightDerived (n + 1) ⋙ forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}
  have e1 : hN.hom (F₁.map φ (hM.inv x)) = G (hM.hom (hM.inv x)) :=
    ConcreteCategory.congr_hom h₁ (hM.inv x)
  have e3 : G x = hN.hom (F₁.map φ (hM.inv x)) :=
    (congrArg G (Iso.inv_hom_id_apply hM x).symm).trans e1.symm
  have e2 : c.hom.app N (F₁.map φ (hM.inv x)) = F₂.map φ (c.hom.app M (hM.inv x)) :=
    ConcreteCategory.congr_hom (c.hom.naturality φ) (hM.inv x)
  exact (congrArg (fun w => c.hom.app N (hN.inv w)) e3).trans
    ((congrArg (c.hom.app N) (Iso.hom_inv_id_apply hN _)).trans e2)

/-- **The cohomology of an `𝒪_X`-module is the derived functor cohomology of global sections**
([Stacks, Tag 03FD]; Hartshorne III.2.6): `Hⁿ(X, M) ≃ (RⁿΓ(X, -))(M)` as
`Γ(X, 𝒪_X)`-modules, where the left side is the cohomology of the underlying abelian sheaf
(`Scheme.Modules.H`) and the right side the `n`-th right derived functor of
`Γ(X, -) : Mod(𝒪_X) ⥤ Mod(Γ(X, 𝒪_X))`. -/
noncomputable def H.linearEquivRightDerived :
    ∀ n : ℕ, M.H n ≃ₗ[Γ(X, ⊤)] ((ΓX).rightDerived n).obj M
  | 0 => (H.equiv₀ M).trans (((ΓX).rightDerivedZeroIsoSelf.app M).toLinearEquiv.symm)
  | n + 1 =>
    { toAddEquiv := (H.isoRightDerivedSucc M n).addCommGroupIsoToAddEquiv
      map_smul' := fun r x =>
        (H.isoRightDerivedSucc_naturality M (M.smulEnd r) n x).trans
          (by rw [rightDerived_map_smulEnd]; rfl) }

end Comparison

/-! ### Finiteness over an affine base -/

/-- **Finiteness of cohomology from coherence of the higher direct image** ([Stacks, Tags 01XK,
01XZ]): let `f : X ⟶ Spec A` be quasi-compact and quasi-separated and `M` a
quasi-coherent `𝒪_X`-module. If `Rⁿ f_* M` is coherent, then `Hⁿ(X, M)` is a finite `A`-module.
-/
theorem finite_H_of_isCoherent_rightDerived {A : CommRingCat.{u}} (f : X ⟶ Spec A)
    [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (h : SheafOfModules.IsCoherent (((Scheme.Modules.pushforward f).rightDerived n).obj M)) :
    letI := M.moduleOver f n ⊤
    Module.Finite A (M.H n) := by
  have hfin := Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_cohomology_of_isCoherent
    f M n h
  let N := ((ΓX).rightDerived n).obj M
  let _ : Module A N := Module.compHom N f.specStructureRingHom
  have hN : Module.Finite A N :=
    Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_compHom_of_surjective
      (Scheme.ΓSpecIso A).inv.hom (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.symm.surjective
      ((ModuleCat.restrictScalars f.appTop.hom).obj N)
  let _ := M.moduleOver f n ⊤
  let e := H.linearEquivRightDerived M n
  let e' : M.H n ≃ₗ[A] N :=
    { toAddEquiv := e.toAddEquiv
      map_smul' := fun a x => e.map_smul (f.specStructureRingHom a) x }
  exact Module.Finite.equiv e'.symm

end AlgebraicGeometry.Scheme.Modules
