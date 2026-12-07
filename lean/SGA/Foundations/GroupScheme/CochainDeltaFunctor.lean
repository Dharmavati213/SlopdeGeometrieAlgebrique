/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import StacksCore.CategoryTheory.Abelian.DeltaFunctor.Effaceable
import StacksFrontier.Homology.DerivedIndexing.Basic

/-!
# The cohomological functor of an exact functor to cochain complexes

Let `K` be an additive functor from an abelian category `A` to the category of cochain complexes
(in degrees `≥ 0`) of an abelian category `B`, which maps short exact sequences to short exact
sequences. Then `X ↦ Hⁿ(K X)` is a cohomological δ-functor
(`DeltaFunctor.ofCochainFunctor`). If it is effaceable, it is universal
(`isUniversal_ofCochainFunctor`), and if `A` has enough injectives it is the right derived functor
of its degree zero part (`isoRightDerivedOfCochainFunctor`).

## References

* A. Grothendieck, *Sur quelques points d'algèbre homologique*, 2.2–2.3; Stacks Project, Tag 010P.
-/

universe v v' u u'

open CategoryTheory Limits

namespace CategoryTheory

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

/-- A map of cochain complexes in degrees `≥ 0` which is a monomorphism in degree `0` is a
monomorphism on `H⁰`. -/
lemma CochainComplex.mono_homologyMap_zero {K L : CochainComplex B ℕ} (f : K ⟶ L) [Mono (f.f 0)] :
    Mono (HomologicalComplex.homologyMap f 0) := by
  have hK : IsIso (K.homologyπ 0) :=
    (K.isoHomologyπ 0 0 (by simp) (K.shape 0 0 (by simp))).isIso_hom
  have h₁ : Mono (HomologicalComplex.cyclesMap f 0) := by
    have : Mono (HomologicalComplex.cyclesMap f 0 ≫ L.iCycles 0) := by
      rw [HomologicalComplex.cyclesMap_i]
      infer_instance
    exact mono_of_mono _ (L.iCycles 0)
  have hL : IsIso (L.homologyπ 0) :=
    (L.isoHomologyπ 0 0 (by simp) (L.shape 0 0 (by simp))).isIso_hom
  have h₂ : HomologicalComplex.homologyMap f 0 =
      inv (K.homologyπ 0) ≫ HomologicalComplex.cyclesMap f 0 ≫ L.homologyπ 0 := by
    rw [IsIso.eq_inv_comp, HomologicalComplex.homologyπ_naturality]
  rw [h₂]
  infer_instance

/-- The cohomological δ-functor `X ↦ Hⁿ(K X)` of an exact functor `K` to cochain complexes. -/
noncomputable def DeltaFunctor.ofCochainFunctor (K : A ⥤ CochainComplex B ℕ) [K.Additive]
    (hK : ∀ S : ShortComplex A, S.ShortExact → (S.map K).ShortExact) : DeltaFunctor A B where
  functor n := K ⋙ HomologicalComplex.homologyFunctor _ _ n
  δ hS n := (hK _ hS).δ n (n + 1) rfl
  map_g_δ hS n := (hK _ hS).comp_δ n (n + 1) rfl
  δ_map_f hS n := (hK _ hS).δ_comp n (n + 1) rfl
  mono_map_f {S} hS := by
    have : Mono (S.map K).f := (hK S hS).mono_f
    exact CochainComplex.mono_homologyMap_zero (S.map K).f
  exact_map hS n := (hK _ hS).homology_exact₂ n
  exact_δ₁ hS n := (hK _ hS).homology_exact₃ n (n + 1) rfl
  exact_δ₂ hS n := (hK _ hS).homology_exact₁ n (n + 1) rfl
  δ_naturality {S T} hS hT φ n :=
    (HomologicalComplex.HomologySequence.δ_naturality (K.mapShortComplex.map φ) (hK _ hS)
      (hK _ hT) n (n + 1) rfl).symm

variable (K : A ⥤ CochainComplex B ℕ) [K.Additive]
  (hK : ∀ S : ShortComplex A, S.ShortExact → (S.map K).ShortExact)

/-- If every object embeds in an object whose complex is exact in positive degrees, the δ-functor
of `K` is universal. -/
lemma DeltaFunctor.isUniversal_ofCochainFunctor
    (h : ∀ X : A, ∃ (I : A) (i : X ⟶ I), Mono i ∧ ∀ n, (K.obj I).ExactAt (n + 1)) :
    (DeltaFunctor.ofCochainFunctor K hK).IsUniversal :=
  DeltaFunctor.isUniversal_of_forall_exists_mono _ fun n X ↦ by
    obtain ⟨I, i, hi, hI⟩ := h X
    exact ⟨I, i, hi, (hI n).isZero_homology.eq_of_tgt _ _⟩

include hK in
/-- The functor `H⁰` is left exact. -/
lemma preservesFiniteLimits_cohomologyZero :
    PreservesFiniteLimits (K ⋙ HomologicalComplex.homologyFunctor _ _ 0) := by
  have h : (∀ S : ShortComplex A, S.ShortExact →
      (S.map (K ⋙ HomologicalComplex.homologyFunctor _ _ 0)).Exact ∧
        Mono ((K ⋙ HomologicalComplex.homologyFunctor _ _ 0).map S.f)) ↔
      PreservesFiniteLimits (K ⋙ HomologicalComplex.homologyFunctor _ _ 0) :=
    (Functor.preservesFiniteLimits_tfae _).out 1 4
  exact h.mp fun S hS ↦ ⟨(DeltaFunctor.ofCochainFunctor K hK).exact_map hS 0,
    (DeltaFunctor.ofCochainFunctor K hK).mono_map_f hS⟩

attribute [local instance] HasDerivedCategory.standard in
/-- If `A` has enough injectives and every object embeds in an object whose complex is exact in
positive degrees, the δ-functor of `K` is isomorphic to the δ-functor of the right derived functors
of `H⁰`. -/
noncomputable def DeltaFunctor.isoRightDerivedOfCochainFunctor [EnoughInjectives A]
    (h : ∀ X : A, ∃ (I : A) (i : X ⟶ I), Mono i ∧ ∀ n, (K.obj I).ExactAt (n + 1)) :
    DeltaFunctor.ofCochainFunctor K hK ≅
      Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
        (K ⋙ HomologicalComplex.homologyFunctor _ _ 0) :=
  haveI := preservesFiniteLimits_cohomologyZero K hK
  haveI := DeltaFunctor.isUniversal_ofCochainFunctor K hK h
  haveI : (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
      (K ⋙ HomologicalComplex.homologyFunctor _ _ 0)).IsUniversal :=
    DeltaFunctor.isUniversal_of_isZero_injective _ fun n I _ ↦
      Functor.isZero_rightDerived_obj_injective_succ
        (K ⋙ HomologicalComplex.homologyFunctor _ _ 0) n I
  DeltaFunctor.IsUniversal.isoOfIso
    (K ⋙ HomologicalComplex.homologyFunctor _ _ 0).rightDerivedZeroIsoSelf.symm

include hK in
/-- If `A` has enough injectives and every object embeds in an object whose complex is exact in
positive degrees, the cohomology functors of `K` are the right derived functors of `H⁰`. -/
noncomputable def cochainFunctorIsoRightDerived [EnoughInjectives A]
    (h : ∀ X : A, ∃ (I : A) (i : X ⟶ I), Mono i ∧ ∀ n, (K.obj I).ExactAt (n + 1)) (n : ℕ) :
    K ⋙ HomologicalComplex.homologyFunctor _ _ n ≅
      (K ⋙ HomologicalComplex.homologyFunctor _ _ 0).rightDerived n where
  hom := (DeltaFunctor.isoRightDerivedOfCochainFunctor K hK h).hom.app n
  inv := (DeltaFunctor.isoRightDerivedOfCochainFunctor K hK h).inv.app n
  hom_inv_id := congr(($((DeltaFunctor.isoRightDerivedOfCochainFunctor K hK h).hom_inv_id)).app n)
  inv_hom_id := congr(($((DeltaFunctor.isoRightDerivedOfCochainFunctor K hK h).inv_hom_id)).app n)

end CategoryTheory
