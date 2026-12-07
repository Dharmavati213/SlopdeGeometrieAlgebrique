/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.PoincareDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineEtaleHomologySheafification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.SmallEtaleAffineSectionsColimit
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ShrinkCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SepClosedPointUnitDetection
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LowerShriekAffineLine.RelativeCurveConstructibility

/-!
# Constructible sheaves detect isomorphisms in `D(X, ℤ/ℓ)`

Let `f : Y → Z` be a map in the derived category of sheaves of `ℤ/ℓ`-modules on a quasi-compact and
quasi-separated scheme `X`. If `f` induces a bijection on `Hom(F[i], -)` for every constructible sheaf
`F` and every integer `i`, then `f` is an isomorphism (`isIso_of_constructible`). For the proof it is
enough to take `F = j_! ℤ/ℓ`, with `j : U → X` étale and `U` affine, because
`Hom(j_! ℤ/ℓ, Z[n]) = H^n(U, Z)`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor AlgebraicGeometry.Scheme

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

section General

/-- Two objects with the same maps to every object, naturally, are isomorphic. -/
def isoOfHomEquiv {C : Type*} [Category* C] {P Q : C} (e : ∀ F : C, (P ⟶ F) ≃ (Q ⟶ F))
    (he : ∀ (F F' : C) (f : P ⟶ F) (g : F ⟶ F'), e F' (f ≫ g) = e F f ≫ g) : P ≅ Q where
  hom := (e Q).symm (𝟙 Q)
  inv := e P (𝟙 P)
  hom_inv_id := by
    apply (e P).injective
    rw [he, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := by
    rw [← he, Category.id_comp, Equiv.apply_symm_apply]

/-- A map in a triangulated category is an isomorphism if it is bijective on `Hom(P[i], -)`, for all
`i` and all `P` in a class that detects zero objects. -/
theorem isIso_of_bijective_on_class {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] (S : ObjectProperty T)
    (hS : ∀ Z : T, (∀ P, S P → ∀ (i : ℤ) (φ : P⟦i⟧ ⟶ Z), φ = 0) → IsZero Z) {Y Z : T} (f : Y ⟶ Z)
    (hf : ∀ P, S P → ∀ i : ℤ, Function.Bijective (fun y : P⟦i⟧ ⟶ Y => y ≫ f)) : IsIso f := by
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle f
  have hC : IsZero C := by
    refine hS C (fun P hP i φ => ?_)
    have h1 : φ ≫ h = 0 := by
      -- shift by `-1` and use injectivity
      have hinj : ∀ ψ : P⟦i⟧ ⟶ Y⟦(1 : ℤ)⟧, ψ ≫ f⟦(1 : ℤ)⟧' = 0 → ψ = 0 := by
        intro ψ hψ
        let e : P⟦i - 1⟧⟦(1 : ℤ)⟧ ≅ P⟦i⟧ := (shiftFunctorAdd' T (i - 1) 1 i (by omega)).symm.app P
        obtain ⟨ψ', hψ'⟩ := (shiftFunctor T (1 : ℤ)).map_surjective (e.hom ≫ ψ)
        have h2 : ψ' ≫ f = 0 := by
          apply (shiftFunctor T (1 : ℤ)).map_injective
          rw [Functor.map_comp, hψ', Category.assoc, hψ, comp_zero, Functor.map_zero]
        have h3 : ψ' = 0 := (hf P hP (i - 1)).1 (by simpa using h2)
        rw [h3, Functor.map_zero] at hψ'
        rw [← cancel_epi e.hom, ← hψ', comp_zero]
      refine hinj _ ?_
      have h4 : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      rw [Category.assoc, h4, comp_zero]
    obtain ⟨ψ, hψ⟩ := Triangle.coyoneda_exact₃ _ hT φ h1
    obtain ⟨ψ', rfl⟩ := (hf P hP i).2 ψ
    have h5 : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [hψ]
    exact (Category.assoc _ _ _).trans ((congrArg (ψ' ≫ ·) h5).trans comp_zero)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hC

end General

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

/-- `j_! ℤ/ℓ` represents sections over `U`, for `j : U → X` étale. -/
noncomputable def freeYonedaIsoExtensionByZero (U : X.Etale) :
    (etaleModuleFreeYoneda.{u, 0} (ZMod ℓ) X).obj
        ((Etale.smallEtaleCompose U.hom).obj (etaleSiteTerminal U.left)) ≅
      (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) U.hom).obj (unitSheaf (X := U.left) ℓ) :=
  isoOfHomEquiv (fun F => (etaleModuleFreeYonedaHomEquiv (ZMod ℓ) X _ F).trans
      ((homUnitSheafEquiv ℓ ((etaleModuleRestriction.{u, 0} (ZMod ℓ) U.hom).obj F)).symm.trans
        ((etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) U.hom).homEquiv _ F).symm))
    (by
      intro F F' f g
      let a := etaleModuleFreeYonedaHomEquiv (ZMod ℓ) X
        ((Etale.smallEtaleCompose U.hom).obj (etaleSiteTerminal U.left))
      let b := fun G : EtaleModules.{u, 0} (ZMod ℓ) X =>
        homUnitSheafEquiv ℓ ((etaleModuleRestriction.{u, 0} (ZMod ℓ) U.hom).obj G)
      let adj := etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) U.hom
      have h1 : a F' (f ≫ g) = g.hom.app _ (a F f) := etaleModuleFreeYonedaHomEquiv_comp f g
      have h2 : (b F').symm (g.hom.app _ (a F f)) =
          (b F).symm (a F f) ≫ (etaleModuleRestriction.{u, 0} (ZMod ℓ) U.hom).map g := by
        refine (Equiv.symm_apply_eq _).2 ?_
        refine Eq.trans ?_ (homUnitSheafEquiv_comp ((b F).symm (a F f))
          ((etaleModuleRestriction.{u, 0} (ZMod ℓ) U.hom).map g)).symm
        have h3 : b F ((b F).symm (a F f)) = a F f := Equiv.apply_symm_apply _ _
        exact congrArg (fun z => g.hom.app _ z) h3.symm
      have h4 := adj.homEquiv_naturality_right_symm ((b F).symm (a F f)) g
      exact ((congrArg (fun z => (adj.homEquiv _ F').symm ((b F').symm z)) h1).trans
        (congrArg (fun z => (adj.homEquiv _ F').symm z) h2)).trans h4)

/-- Sheafification on the small affine étale site (Stacks' instance, with the universe fixed). -/
theorem hasSheafify_affineEtale (X : Scheme.{u}) :
    HasSheafify (AffineEtale.topology X) AddCommGrpCat.{u + 2} :=
  affineEtaleAbelian_hasSheafify.{u, 0} X

attribute [local instance high] hasSheafify_affineEtale

/-- A complex `Z` is zero if every map `(j_! ℤ/ℓ)[i] → Z` is zero, for `j : U → X` étale, `U` affine. -/
theorem isZero_of_affineEtale (Z : DerivedCategory (EtaleModules.{u, 0} (ZMod ℓ) X))
    (hZ : ∀ U : X.AffineEtale, ∀ (i : ℤ) (φ : ((DerivedCategory.singleFunctor _ 0).obj
      ((etaleModuleFreeYoneda.{u, 0} (ZMod ℓ) X).obj ((AffineEtale.Spec X).obj U)))⟦i⟧ ⟶ Z), φ = 0) :
    IsZero Z := by
  -- maps into `Z[n]` are zero too
  have hZ' : ∀ (U : X.AffineEtale) (n : ℤ)
      (φ : (affineEtaleConstantUnbounded.{u, 0} (ZMod ℓ) X).obj U ⟶ Z⟦n⟧), φ = 0 := by
    intro U n φ
    let P := (affineEtaleConstantUnbounded.{u, 0} (ZMod ℓ) X).obj U
    let e : Z⟦n⟧⟦-n⟧ ≅ Z := (shiftEquiv (DerivedCategory (EtaleModules.{u, 0} (ZMod ℓ) X)) n).unitIso.symm.app Z
    have h1 : φ⟦-n⟧' ≫ e.hom = 0 := hZ U (-n) _
    have h2 : φ⟦-n⟧' = 0 := by rw [← cancel_mono e.hom, h1, zero_comp]
    exact (shiftFunctor _ (-n)).map_injective (by rw [h2, Functor.map_zero])
  have hH : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor _ n).obj Z) := by
    intro n
    let H := (DerivedCategory.homologyFunctor (EtaleModules.{u, 0} (ZMod ℓ) X) n).obj Z
    have hP : IsZero (affineEtaleHomPresheafUnbounded.{u, 0} (ZMod ℓ) X Z n) := by
      refine (Functor.isZero_iff _).2 (fun U => ?_)
      have : Subsingleton ((affineEtaleHomPresheafUnbounded.{u, 0} (ZMod ℓ) X Z n).obj U) :=
        ⟨fun a b => ULift.ext _ _ ((hZ' U.unop n a.down).trans (hZ' U.unop n b.down).symm)⟩
      exact AddCommGrpCat.isZero_of_subsingleton _
    have hR : IsZero ((affineEtaleAbelianRestriction.{u, 0} (ZMod ℓ) X).obj H) :=
      IsZero.of_iso (Functor.map_isZero _ hP)
        (affineEtaleHomPresheafSheafificationIso.{u, 0} Z n).symm
    let F := (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u + 1} (ZMod ℓ)) AddCommGrpCat.{u + 1})).obj H
    have hF : 𝟙 F = 0 := by
      refine sheafHom_ext_of_affineEtale (fun U => ?_)
      have hU : 𝟙 (((affineEtaleAbelianRestriction.{u, 0} (ZMod ℓ) X).obj H).obj.obj (op U)) = 0 :=
        congrArg (fun f => f.hom.app (op U)) ((IsZero.iff_id_eq_zero _).1 hR)
      ext x
      have hx := congrArg (fun f => (f.hom (ULift.up x)).down) hU
      exact hx
    rw [IsZero.iff_id_eq_zero]
    apply (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u + 1} (ZMod ℓ)) AddCommGrpCat.{u + 1})).map_injective
    rw [Functor.map_zero, CategoryTheory.Functor.map_id]
    exact hF
  have h1 : Z.IsLE (-1) := (DerivedCategory.isLE_iff _ _).2 (fun i _ => hH i)
  have h2 : Z.IsGE 0 := (DerivedCategory.isGE_iff _ _).2 (fun i _ => hH i)
  exact DerivedCategory.TStructure.t.isZero Z (-1) 0 (by omega)

/-- For `j : U → X` étale with `U` affine, `j_!` of a constructible sheaf of `ℤ/ℓ`-modules is
constructible. -/
theorem isConstructibleEtaleModule_extensionByZero_etale [CompactSpace X] [QuasiSeparatedSpace X]
    {U : Scheme.{u}} (j : U ⟶ X) [Etale j] [IsAffine U] (F : EtaleModules.{u, 0} (ZMod ℓ) U)
    (hF : IsConstructibleEtaleModule (ZMod ℓ) F) :
    IsConstructibleEtaleModule (ZMod ℓ) ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) j).obj F) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  rw [← isConstructibleEtaleModule_shrink_iff]
  exact (IsConstructibleEtaleModule (Shrink.{u + 1} (ZMod ℓ))).prop_of_iso
    ((etaleModuleExtensionByZeroShrinkIso (ZMod ℓ) j).app F).symm
    (isConstructibleEtaleModule_etaleModuleExtensionByZero_of_etale _ j _
      ((isConstructibleEtaleModule_shrink_iff (ZMod ℓ) U F).2 hF))

/-- A map `f : Y → Z` in `D(X, ℤ/ℓ)`, `X` quasi-compact and quasi-separated, is an isomorphism if it is
bijective on `Hom(F[i], -)` for every constructible sheaf `F` and every integer `i`. -/
theorem isIso_of_constructible [CompactSpace X] [QuasiSeparatedSpace X]
    {Y Z : DerivedCategory (EtaleModules.{u, 0} (ZMod ℓ) X)} (f : Y ⟶ Z)
    (hf : ∀ F : EtaleModules.{u, 0} (ZMod ℓ) X, IsConstructibleEtaleModule (ZMod ℓ) F → ∀ i : ℤ,
      Function.Bijective (fun y : ((DerivedCategory.singleFunctor _ 0).obj F)⟦i⟧ ⟶ Y => y ≫ f)) :
    IsIso f := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  refine isIso_of_bijective_on_class (fun P => ∃ F : EtaleModules.{u, 0} (ZMod ℓ) X,
    IsConstructibleEtaleModule (ZMod ℓ) F ∧ P = (DerivedCategory.singleFunctor _ 0).obj F) ?_ f ?_
  · intro Z hZ
    refine isZero_of_affineEtale ℓ Z (fun U i φ => ?_)
    let V : X.Etale := (AffineEtale.Spec X).obj U
    have hV : IsAffine V.left := inferInstanceAs (IsAffine (Spec _))
    let j : V.left ⟶ X := V.hom
    have hj : Etale j := V.prop
    let W : X.Etale := (Etale.smallEtaleCompose V.hom).obj (etaleSiteTerminal V.left)
    let e : W ≅ V := MorphismProperty.Over.isoMk (Iso.refl _)
      ((Category.id_comp _).trans (Category.id_comp _).symm)
    let F := (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) V.hom).obj (unitSheaf (X := V.left) ℓ)
    have hF : IsConstructibleEtaleModule (ZMod ℓ) F :=
      isConstructibleEtaleModule_extensionByZero_etale ℓ j _
        (isConstructibleEtaleModule_constantSheaf (ZMod ℓ) V.left _)
    let c : F ≅ (etaleModuleFreeYoneda.{u, 0} (ZMod ℓ) X).obj V :=
      (freeYonedaIsoExtensionByZero ℓ V).symm ≪≫ (etaleModuleFreeYoneda.{u, 0} (ZMod ℓ) X).mapIso e
    let c' := (shiftFunctor _ i).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso c)
    have h := hZ _ ⟨F, hF, rfl⟩ i (c'.hom ≫ φ)
    rw [← cancel_epi c'.hom, h, comp_zero]
  · rintro _ ⟨F, hF, rfl⟩ i
    exact hf F hF i

end SGA.SGA4.ExposeXVIII
