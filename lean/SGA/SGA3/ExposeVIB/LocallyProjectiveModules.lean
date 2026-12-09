/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/Descent/Modules/FpqcLocallyProjective.lean
-- They were changed for this repository.
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.LinearAlgebra.TensorProduct.Pi
import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Projective
import StacksFrontier.RingTheory.Flat.ProjectiveOfIntegralFibresProd


/-!
# SGA 3, Exposé VI_B, 11.9.1 over an affine scheme: projectivity is local

Let `M` be a module over a ring `A`.

* `projective_of_faithfullyFlat_away`: **11.9.1**, (iii) ⇒ (i). If `f i` generate the unit ideal
  and `A' i ⊗ M` is projective over a faithfully flat `A_{f i}`-algebra `A' i` for every `i`,
  then `M` is projective. The product `∏ A' i` is faithfully flat over `A`, the base change of `M`
  to it is projective, and projectivity descends along faithfully flat maps (11.8.2,
  `Module.Projective.of_projective_tensorProduct`, Raynaud–Gruson, from the Stacks library).
* `projective_iff_exists_away`: **11.9.1**, (i) ⇔ (ii): `M` is projective iff it is projective
  over the open sets `D(f i)` of a finite covering of `Spec A`.

The three lemmas on finite products (`faithfullyFlat_pi_of_prime_lifts`,
`projective_pi_of_components`, `projective_tensorProduct_pi`) are private in the Stacks library,
where they serve the same purpose for schemes (Tag 05JZ); they are copied here.

Difference with SGA: SGA states 11.9.1 for quasi-coherent modules on any scheme; here the scheme
is affine. On a scheme, (i) is Stacks' `IsLocallyProjective` (Tag 05JP).
-/

open TensorProduct

namespace SGA.SGA3.ExposeVIB

/-- A finite product of flat algebras over `R` in which every prime of `R` is in the image of
some factor is faithfully flat over `R`. -/
theorem faithfullyFlat_pi_of_prime_lifts {R : Type*} [CommRing R] {ι : Type*}
    [Finite ι] (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (hflat : ∀ i, Module.Flat R (S i))
    (hlift : ∀ p : PrimeSpectrum R,
      ∃ i, ∃ q : PrimeSpectrum (S i),
        PrimeSpectrum.comap (algebraMap R (S i)) q = p) :
    (algebraMap R (∀ i, S i)).FaithfullyFlat := by
  have _ := Fintype.ofFinite ι
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  constructor
  · exact RingHom.flat_algebraMap_iff.mpr <|
      Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι S).symm
  · intro p
    obtain ⟨i, q, hq⟩ := hlift p
    refine ⟨PrimeSpectrum.comap (Pi.evalRingHom S i) q, ?_⟩
    change PrimeSpectrum.comap ((Pi.evalRingHom S i).comp (algebraMap R (∀ i, S i))) q = p
    rw [show (Pi.evalRingHom S i).comp (algebraMap R (∀ i, S i)) = algebraMap R (S i) from
      RingHom.ext fun _ => rfl]
    exact hq

/-- A finite product of modules, each projective over its own factor, is projective over the
product ring. -/
theorem projective_pi_of_components {ι : Type*} [Finite ι]
    (S : ι → Type*) [∀ i, CommRing (S i)] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module (S i) (M i)]
    (hprojective : ∀ i, Module.Projective (S i) (M i)) :
    Module.Projective (∀ i, S i) (∀ i, M i) := by
  classical
  have _ := Fintype.ofFinite ι
  let R := ∀ i, S i
  let : ∀ i, Algebra R (S i) := fun i => (Pi.evalRingHom S i).toAlgebra
  let : ∀ i, Module R (M i) := fun i => Module.compHom (M i) (algebraMap R (S i))
  have hcomponent (i : ι) : Module.Projective R (M i) := by
    have : IsScalarTower R (S i) (M i) := .of_algebraMap_smul fun _ _ => rfl
    have : Module.Projective R (S i) := by
      let inc : (S i) →ₗ[R] R :=
        { toFun := Pi.single i
          map_add' := Pi.single_add i
          map_smul' := Pi.single_smul i }
      let ev : R →ₗ[R] S i :=
        { toFun := fun x => x i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact Module.Projective.of_split inc ev (LinearMap.ext fun x => Pi.single_eq_same i x)
    have : Module.Projective (S i) (M i) := hprojective i
    exact Module.Projective.trans R (S i) (M i)
  exact Module.Projective.of_equiv' (DirectSum.linearEquivFunOnFintype R ι M)

/-- Base change to a finite product of algebras is projective as soon as each factorwise base
change is. -/
theorem projective_tensorProduct_pi {R : Type*} [CommRing R] {ι : Type*}
    [Finite ι] (S : ι → Type*) [∀ i, CommRing (S i)]
    [∀ i, Algebra R (S i)] (M : Type*) [AddCommGroup M] [Module R M]
    (h : ∀ i, Module.Projective (S i) (S i ⊗[R] M)) :
    Module.Projective (∀ i, S i) ((∀ i, S i) ⊗[R] M) := by
  classical
  have _ := Fintype.ofFinite ι
  let T := ∀ i, S i
  let : Algebra R T := Pi.algebra (ι := ι) (R := R) S
  let : ∀ i, Algebra T (S i) := fun i => (Pi.evalRingHom S i).toAlgebra
  let : ∀ i, Module T (S i ⊗[R] M) := fun i => Module.compHom _ (algebraMap T (S i))
  let e : (T ⊗[R] M) ≃ₗ[R] (∀ i, S i ⊗[R] M) :=
    (TensorProduct.comm R T M).trans ((TensorProduct.piRight R R M S).trans
      (LinearEquiv.piCongrRight fun i => TensorProduct.comm R M (S i)))
  have hsmul (a : T) (x : T ⊗[R] M) : e (a • x) = a • e x := by
    induction x using TensorProduct.induction_on with
    | zero => simp [e]
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul s m =>
      ext i
      change TensorProduct.comm R M (S i)
          (TensorProduct.piRight R R M S (m ⊗ₜ[R] (a * s)) i) =
        algebraMap T (S i) a • TensorProduct.comm R M (S i)
          (TensorProduct.piRight R R M S (m ⊗ₜ[R] s) i)
      simp only [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
        TensorProduct.comm_tmul]
      change (a i * s i) ⊗ₜ[R] m = (algebraMap T (S i) a * s i) ⊗ₜ[R] m
      rw [show algebraMap T (S i) a = a i from rfl]
  let eT : (T ⊗[R] M) ≃ₗ[T] (∀ i, S i ⊗[R] M) := { e with map_smul' := hsmul }
  have : Module.Projective T (∀ i, S i ⊗[R] M) :=
    projective_pi_of_components S (fun i => S i ⊗[R] M) h
  exact Module.Projective.of_equiv' eT.symm

/-- **VI_B 11.9.1**, (iii) ⇒ (i), over an affine scheme `Spec A`: let `f i` generate the unit ideal
and let `A' i` be faithfully flat over `A_{f i}`. If every `A' i ⊗ M` is projective over `A' i`,
then `M` is projective over `A`. -/
theorem projective_of_faithfullyFlat_away {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {ι : Type*} [Finite ι] (f : ι → A) (hf : Ideal.span (Set.range f) = ⊤)
    (A' : ι → Type*) [∀ i, CommRing (A' i)] [∀ i, Algebra A (A' i)]
    [∀ i, Algebra (Localization.Away (f i)) (A' i)]
    [∀ i, IsScalarTower A (Localization.Away (f i)) (A' i)]
    [∀ i, Module.FaithfullyFlat (Localization.Away (f i)) (A' i)]
    (h : ∀ i, Module.Projective (A' i) (A' i ⊗[A] M)) : Module.Projective A M := by
  have hflat (i : ι) : Module.Flat A (A' i) := Module.Flat.trans A (Localization.Away (f i)) (A' i)
  have hlift (p : PrimeSpectrum A) :
      ∃ i, ∃ q : PrimeSpectrum (A' i), PrimeSpectrum.comap (algebraMap A (A' i)) q = p := by
    obtain ⟨i, hi⟩ : ∃ i, f i ∉ p.asIdeal := by
      by_contra! H
      refine p.isPrime.ne_top (top_le_iff.1 ?_)
      rw [← hf, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact H i
    have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away (f i)))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ (f i)]
      exact hi
    obtain ⟨q₀, hq₀⟩ := hp
    obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (A := Localization.Away (f i)) (B := A' i) q₀
    refine ⟨i, q, ?_⟩
    rw [IsScalarTower.algebraMap_eq A (Localization.Away (f i)) (A' i), PrimeSpectrum.comap_comp,
      Function.comp_apply, hq, hq₀]
  have hff := faithfullyFlat_pi_of_prime_lifts A' hflat hlift
  rw [RingHom.faithfullyFlat_algebraMap_iff] at hff
  have := projective_tensorProduct_pi A' M h
  exact Module.Projective.of_projective_tensorProduct (∀ i, A' i)

/-- **VI_B 11.9.1**, (i) ⇔ (ii), over an affine scheme `Spec A`: `M` is projective if and only if
it is projective over the basic open sets `D(f i)` of a finite covering. -/
theorem projective_iff_exists_away {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] :
    Module.Projective A M ↔ ∃ (n : ℕ) (f : Fin n → A), Ideal.span (Set.range f) = ⊤ ∧
      ∀ i, Module.Projective (Localization.Away (f i)) (Localization.Away (f i) ⊗[A] M) := by
  refine ⟨fun _ ↦ ⟨1, fun _ ↦ 1, ?_, fun _ ↦ inferInstance⟩, fun ⟨n, f, hf, h⟩ ↦
    projective_of_faithfullyFlat_away f hf (fun i ↦ Localization.Away (f i)) h⟩
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, rfl⟩

end SGA.SGA3.ExposeVIB
