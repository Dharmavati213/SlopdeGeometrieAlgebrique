/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.ExtRightDerived
import SGA.SGA2.ExposeI.RightDerivedPostcomposition
import SGA.SGA2.ExposeVI.LocalCohomologyForget
import StacksFrontier.Algebra.Module.InjectiveHull.ExtFlatBaseChangeVanishing
import StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.LerayDegreewise
import StacksFrontier.Homology.DerivedLinear

/-!
# Flat base change for `Ext`

Let `R` be a noetherian ring, `S` a flat `R`-algebra, `M` a finite `R`-module and `N` an `R`-module.
Then `S ⊗ Extⁿ_R(M, N) ≅ Extⁿ_S(S ⊗ M, S ⊗ N)` (`ModuleCat.extBaseChangeEquiv`).

If `S` is faithfully flat, then `Extⁿ_S(S ⊗ M, S ⊗ N) = 0` if and only if `Extⁿ_R(M, N) = 0`
(`ModuleCat.subsingleton_ext_tensor_iff`).
-/

noncomputable section

universe v u

open CategoryTheory Limits Opposite TensorProduct

attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{v} C]
  {R : Type v} [CommRing R] [Linear R C]

/-- `Extⁿ(X, -)` is the derived functor of `Hom(X, -)`, as a module over the ring of scalars. -/
def linearCoyonedaRightDerivedEquiv (X Y : C) (n : ℕ) :
    (((linearCoyoneda R C).obj (op X)).rightDerived n).obj Y ≃ₗ[R] Ext.{v} X Y n :=
  let F := (linearCoyoneda R C).obj (op X)
  let e₀ : F ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ≅ preadditiveCoyoneda.obj (op X) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let e : F.rightDerived n ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ≅ extFunctorObj X n :=
    (SGA.SGA2.ExposeI.rightDerivedPostcomposeIso F
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) n).symm ≪≫
      SGA.SGA2.ExposeI.rightDerivedFunctorIso e₀ n ≪≫
      SGA.SGA2.ExposeI.rightDerivedCoyonedaNatIsoExt X n
  { __ := (e.app Y).addCommGroupIsoToAddEquiv
    map_smul' a x := by
      have hF : Functor.Linear R F := ⟨fun f r ↦ by
        ext x
        exact Linear.comp_smul _ _ _ x r f⟩
      have hlin := (Functor.linear_iff R (F.rightDerived n)).1
        (Stacks.DerivedLinear.rightDerived_linear F n) Y a
      have h := ConcreteCategory.congr_hom (e.hom.naturality (a • 𝟙 Y)) x
      have hx : (F.rightDerived n).map (a • 𝟙 Y) x = a • x :=
        congrArg (fun φ ↦ φ x) (congrArg (fun φ ↦ (ModuleCat.Hom.hom φ).toFun) hlin)
      exact (congrArg (e.hom.app Y) hx).symm.trans (h.trans (Ext.smul_eq_comp_mk₀ _ a).symm) }

end CategoryTheory.Abelian.Ext

namespace ModuleCat

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- `N ↦ S ⊗ N`. -/
def tensorLeftFunctor : ModuleCat.{u} R ⥤ ModuleCat.{u} S where
  obj N := ModuleCat.of S (S ⊗[R] N)
  map f := ModuleCat.ofHom (f.hom.baseChange S)
  map_id N := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

instance : (tensorLeftFunctor R S).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.baseChange_add f.hom g.hom)

instance [Module.Flat R S] : (tensorLeftFunctor R S).PreservesHomology := by
  refine ((tensorLeftFunctor R S).exact_tfae.out 2 3).mp fun T hT ↦ ?_
  have h : Function.Exact T.f T.g := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (T.map (tensorLeftFunctor R S))).mpr (Module.Flat.lTensor_exact S h)

instance [Module.Flat R S] : PreservesFiniteLimits (tensorLeftFunctor R S) := by
  have h : (tensorLeftFunctor R S).PreservesHomology ↔ PreservesFiniteLimits (tensorLeftFunctor R S) ∧
    PreservesFiniteColimits (tensorLeftFunctor R S) := (tensorLeftFunctor R S).exact_tfae.out 3 4
  exact (h.mp inferInstance).1

/-- `Hom(M, -)` is left exact. -/
theorem preservesFiniteLimits_linearCoyoneda (M : ModuleCat.{u} R) :
    PreservesFiniteLimits ((linearCoyoneda R (ModuleCat.{u} R)).obj (op M)) := by
  have : PreservesFiniteLimits ((linearCoyoneda R (ModuleCat.{u} R)).obj (op M) ⋙
      forget (ModuleCat.{u} R)) := inferInstanceAs (PreservesFiniteLimits (coyoneda.obj (op M)))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget (ModuleCat.{u} R))

variable {R} [IsNoetherianRing R] [Module.Flat R S] (M : ModuleCat.{u} R) [Module.Finite R M]

/-- `S ⊗ Hom_R(M, N) ≅ Hom_S(S ⊗ M, S ⊗ N)`, for `S` flat and `M` of finite presentation, as
functors of `N`. -/
def tensorLeftHomIso :
    (linearCoyoneda R (ModuleCat.{u} R)).obj (op M) ⋙ tensorLeftFunctor R S ≅
      tensorLeftFunctor R S ⋙
        (linearCoyoneda S (ModuleCat.{u} S)).obj (op ((tensorLeftFunctor R S).obj M)) :=
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  NatIso.ofComponents
    (fun N ↦ LinearEquiv.toModuleIso
      ((LinearEquiv.baseChange R S _ _ (ModuleCat.homLinearEquiv (S := R) (M := M) (N := N))).trans
        ((Module.FinitePresentation.isBaseChange_map R M N S).equiv.trans
          (ModuleCat.homLinearEquiv (S := S) (M := ModuleCat.of S (S ⊗[R] M))
            (N := ModuleCat.of S (S ⊗[R] N))).symm)))
    (fun {N N'} φ ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      refine TensorProduct.induction_on x ?_ (fun s g ↦ ?_) fun x y hx hy ↦ ?_
      · exact (LinearMap.map_zero _).trans (LinearMap.map_zero _).symm
      · refine ModuleCat.hom_ext ?_
        refine Eq.trans ((Module.FinitePresentation.isBaseChange_map R M N' S).equiv_tmul s
          (g ≫ φ).hom) (Eq.symm ?_)
        refine Eq.trans (congrArg (fun z : S ⊗[R] M →ₗ[S] S ⊗[R] N ↦ (φ.hom.baseChange S).comp z)
          ((Module.FinitePresentation.isBaseChange_map R M N S).equiv_tmul s g.hom)) ?_
        rw [LinearMap.comp_smul]
        exact congrArg (s • ·) (LinearMap.baseChange_comp g.hom φ.hom).symm
      · exact (LinearMap.map_add _ x y).trans
          ((congrArg₂ (· + ·) hx hy).trans (LinearMap.map_add _ x y).symm))

/-- `S ⊗ Extⁿ_R(M, N) ≅ Extⁿ_S(S ⊗ M, S ⊗ N)`, for `R` noetherian, `S` flat over `R` and `M`
finite. -/
def extBaseChangeEquiv (N : ModuleCat.{u} R) (n : ℕ) :
    S ⊗[R] Abelian.Ext.{u} M N n ≃ₗ[S]
      Abelian.Ext.{u} (ModuleCat.of S (S ⊗[R] M)) (ModuleCat.of S (S ⊗[R] N)) n :=
  let H := (linearCoyoneda R (ModuleCat.{u} R)).obj (op M)
  let H' := (linearCoyoneda S (ModuleCat.{u} S)).obj (op ((tensorLeftFunctor R S).obj M))
  have : PreservesFiniteLimits H' := preservesFiniteLimits_linearCoyoneda S _
  (LinearEquiv.baseChange R S _ _
      (Abelian.Ext.linearCoyonedaRightDerivedEquiv (R := R) M N n).symm).trans
    ((((SGA.SGA2.ExposeI.rightDerivedPostcomposeIso H (tensorLeftFunctor R S) n).symm ≪≫
        SGA.SGA2.ExposeI.rightDerivedFunctorIso (tensorLeftHomIso S M) n).app N ≪≫
      Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (tensorLeftFunctor R S) H'
        (fun E hE ↦ by
          have := hE
          have : Module.Injective R E := Module.injective_module_of_injective_object R E
          rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
          intro p hp
          obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
          have := Module.subsingleton_ext_baseChange_of_injective (R := R) (S := S) E M m
          refine ModuleCat.isZero_iff_subsingleton.mpr ?_
          have h : Subsingleton (Abelian.Ext.{u} ((tensorLeftFunctor R S).obj M)
            ((tensorLeftFunctor R S).obj E) (m + 1)) := this
          exact (Abelian.Ext.linearCoyonedaRightDerivedEquiv (R := S)
            ((tensorLeftFunctor R S).obj M) ((tensorLeftFunctor R S).obj E)
              (m + 1)).injective.subsingleton) N
        ((Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived _ N).mpr
          fun p hp ↦ by
            obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
            exact SGA.SGA2.ExposeVI.isZero_rightDerived_succ_of_preservesHomology
              (tensorLeftFunctor R S) m N) n).toLinearEquiv.trans
      (Abelian.Ext.linearCoyonedaRightDerivedEquiv (R := S) ((tensorLeftFunctor R S).obj M)
        ((tensorLeftFunctor R S).obj N) n))

omit [Module.Flat R S] in
/-- If `Extⁿ_R(M, N) = 0`, then `Extⁿ_S(S ⊗ M, S ⊗ N) = 0` for `S` flat; the converse holds for `S`
faithfully flat. -/
theorem subsingleton_ext_tensor_iff [Module.FaithfullyFlat R S] (N : ModuleCat.{u} R) (n : ℕ) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of S (S ⊗[R] M)) (ModuleCat.of S (S ⊗[R] N)) n) ↔
      Subsingleton (Abelian.Ext.{u} M N n) := by
  rw [← (extBaseChangeEquiv S M N n).toEquiv.subsingleton_congr]
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R S

end ModuleCat
