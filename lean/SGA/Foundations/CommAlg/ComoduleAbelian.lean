/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Preadditive.EilenbergMoore
import Mathlib.RingTheory.Flat.Basic
import SGA.Foundations.CommAlg.Comodule

/-!
# Comodules over a flat coalgebra form an abelian category

* `Abelian.ofExactFunctor`: a category with finite limits and colimits, and with an exact functor
  to an abelian category which reflects isomorphisms, is abelian.
* For a coalgebra `A` which is flat over `R`: the category `ComodCat R A` is abelian, the forgetful
  functor to `R`-modules is exact, and there are enough injective comodules.

## References

* SGA 3, Exposé I, 4.7.2.1, 5.3.1.1 (ii), 5.3.1.2.
-/

universe v v' u u'

open CategoryTheory Limits TensorProduct

namespace CategoryTheory

/-- A preadditive category with finite limits and colimits, which has an exact functor to an abelian
category reflecting isomorphisms, is abelian. -/
@[implicit_reducible]
noncomputable def Abelian.ofExactFunctor {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteLimits C] [HasFiniteColimits C] {D : Type u'} [Category.{v'} D] [Abelian D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.ReflectsIsomorphisms] : Abelian C :=
  have (X Y : C) (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := by
    have h : IsIso (F.map (Abelian.coimageImageComparison f)) := by
      rw [Arrow.isIso_iff_isIso_of_isIso (Abelian.PreservesCoimageImageComparison.iso F f).hom]
      infer_instance
    exact isIso_of_reflects_iso _ F
  Abelian.ofCoimageImageComparisonIsIso

end CategoryTheory

namespace ComodCat

variable (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module R A] [Coalgebra R A]

instance : (comoduleComonad R A).toFunctor.Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.rTensor_add A f.hom g.hom)

variable [Module.Flat R A]

instance : PreservesFiniteLimits (comoduleComonad R A).toFunctor := by
  have h : (∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
      (S.map (comoduleComonad R A).toFunctor).Exact ∧
        Mono ((comoduleComonad R A).toFunctor.map S.f)) ↔
      PreservesFiniteLimits (comoduleComonad R A).toFunctor :=
    (Functor.preservesFiniteLimits_tfae _).out 1 4
  refine h.mp fun S hS ↦ ⟨?_, ?_⟩
  · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr ?_
    exact rTensor_exact A
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
      ((ModuleCat.epi_iff_surjective _).mp hS.epi_g)
  · exact (ModuleCat.mono_iff_injective _).mpr
      (Module.Flat.rTensor_preserves_injective_linearMap S.f.hom
        ((ModuleCat.mono_iff_injective _).mp hS.mono_f))

instance : HasFiniteLimits (ComodCat R A) := ⟨fun _ _ _ ↦
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget R A)⟩

instance : HasFiniteColimits (ComodCat R A) := ⟨fun _ _ _ ↦
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget R A)⟩

instance : PreservesFiniteLimits (forget R A) := ⟨fun _ _ _ ↦ inferInstance⟩

instance : PreservesFiniteColimits (forget R A) := ⟨fun _ _ _ ↦ inferInstance⟩

/-- The category of comodules over a flat coalgebra is abelian (SGA 3 I 4.7.2.1). -/
noncomputable instance : Abelian (ComodCat R A) := Abelian.ofExactFunctor (forget R A)

/-- There are enough injective comodules over a flat coalgebra (SGA 3 I 5.3.1.2). -/
instance : EnoughInjectives (ComodCat R A) := EnoughInjectives.of_adjunction (adj R A)

/-- The cofree comodule of an injective module is injective (SGA 3 I 5.3.1.1 (ii)). -/
instance (N : ModuleCat.{u} R) [Injective N] : Injective ((cofree R A).obj N) :=
  Injective.injective_of_adjoint (adj R A) N

variable {R A}

instance (M : ComodCat R A) : Mono (unit M) := by
  refine (forget R A).mono_of_mono_map ?_
  change Mono (unit M).f
  rw [unit_f]
  exact (ModuleCat.mono_iff_injective _).mpr M.comodule.coact_injective

end ComodCat
