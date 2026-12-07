/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.TorDimensionResidueFields
import StacksFrontier.Homology.KFlat.Bifunctor
import StacksFrontier.Algebra.Module.TwoTermComplex.Noetherian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# SGA 4, Exposé XVII, 5.5.24: isomorphisms seen at residue fields

Let `A` be a noetherian ring and `u : K → L` a map of complexes of flat `A`-modules. If `k(x) ⊗ u` is a
quasi-isomorphism for every point `x` of `Spec A`, then so is `u`.

The proof: the mapping cone of `u` is a complex of flat modules, so 5.5.23 applies to it.
-/

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace SGA.SGA4.ExposeXVII

variable {A : Type u} [CommRing A]

/-- The functor `N ⊗ -` on complexes. -/
noncomputable abbrev tensorComplexFunctor (N : ModuleCat.{u} A) :
    CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  (MonoidalCategory.tensorLeft N).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The differentials of a complex, as linear maps. -/
def differential (C : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) : C.X i →ₗ[A] C.X (i + 1) :=
  (C.d i (i + 1)).hom

/-- Two differentials in a row give zero. -/
theorem differential_comp (C : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) :
    differential C (i + 1) ∘ₗ differential C i = 0 := by
  have h := C.d_comp_d i (i + 1) (i + 1 + 1)
  exact congrArg ModuleCat.Hom.hom h

/-- `N ⊗ C` is exact at each place, if it is acyclic. -/
theorem tensorExactAt_of_acyclic (C : CochainComplex (ModuleCat.{u} A) ℤ) (N : ModuleCat.{u} A)
    (h : ((tensorComplexFunctor N).obj C).Acyclic) (i : ℤ) :
    TensorExactAt (differential C) N i := by
  intro z hz
  have h1 := h (i + 1)
  rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h1
  exact h1 z hz

/-- A complex of flat modules is acyclic, if it is acyclic after tensoring with each residue field. -/
theorem acyclic_of_residueField [IsNoetherianRing A] (C : CochainComplex (ModuleCat.{u} A) ℤ)
    [∀ i, Module.Flat A (C.X i)]
    (h : ∀ p : PrimeSpectrum A,
      ((tensorComplexFunctor (ModuleCat.of A p.asIdeal.ResidueField)).obj C).Acyclic) :
    C.Acyclic := by
  have key := exact_of_residueField (differential C) (differential_comp C)
    fun p i => tensorExactAt_of_acyclic C (ModuleCat.of A p.asIdeal.ResidueField) (h p) i
  intro j
  obtain ⟨i, rfl⟩ : ∃ i, i + 1 = j := ⟨j - 1, by omega⟩
  rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro z hz
  exact (key i z).1 hz

/-- The terms of the mapping cone of a map of flat complexes are flat. -/
theorem flat_mappingCone_X {K L : CochainComplex (ModuleCat.{u} A) ℤ} (φ : K ⟶ L)
    [∀ i, Module.Flat A (K.X i)] [∀ i, Module.Flat A (L.X i)] (i : ℤ) :
    Module.Flat A ((CochainComplex.mappingCone φ).X i) := by
  let e : (CochainComplex.mappingCone φ).X i ≅ K.X (i + 1) ⊞ L.X i :=
    HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) rfl
  have hprod : Module.Flat A (K.X (i + 1) × L.X i) :=
    Stacks.TwoTermComplex.flat_prod
  exact @Module.Flat.of_linearEquiv A _ _ _ _ _ _ _ hprod
    (e ≪≫ ModuleCat.biprodIsoProd (K.X (i + 1)) (L.X i)).toLinearEquiv

/-- XVII.5.5.24: let `A` be a noetherian ring and `φ : K → L` a map of complexes of flat
`A`-modules. If `k(x) ⊗ φ` is a quasi-isomorphism for every point `x` of `Spec A`, then `φ` is a
quasi-isomorphism.

SGA has an arrow of `D⁻(A)` and the derived tensor product. Such an arrow is given by a map between
bounded above complexes of flat modules, and for these the derived tensor product is the ordinary
one. This link is not proved here. -/
theorem quasiIso_of_residueField [IsNoetherianRing A] {K L : CochainComplex (ModuleCat.{u} A) ℤ}
    (φ : K ⟶ L) [∀ i, Module.Flat A (K.X i)] [∀ i, Module.Flat A (L.X i)]
    (h : ∀ p : PrimeSpectrum A,
      QuasiIso ((tensorComplexFunctor (ModuleCat.of A p.asIdeal.ResidueField)).map φ)) :
    QuasiIso φ := by
  rw [CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone]
  have := fun i => flat_mappingCone_X φ i
  refine acyclic_of_residueField _ fun p => ?_
  have h1 := (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).1 (h p)
  intro i
  exact (h1 i).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso φ
    (MonoidalCategory.tensorLeft (ModuleCat.of A p.asIdeal.ResidueField))).symm

end SGA.SGA4.ExposeXVII
