/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Additive functors on finite projective modules

`ModuleCat.isZero_obj_of_projective`: an additive functor on `R`-modules which kills `R` kills every
finitely generated projective `R`-module. (The identity of such a module `P` is a finite sum of
composites `P ⟶ R ⟶ P`.)
-/

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

/-- The identity of a finitely generated projective module is a finite sum of composites
`P ⟶ R ⟶ P`. -/
lemma exists_sum_comp_eq_id {R : Type u} [CommRing R] (P : ModuleCat.{u} R) [Module.Finite R P]
    [Module.Projective R P] :
    ∃ (n : ℕ) (a : Fin n → (P ⟶ ModuleCat.of R R)) (b : Fin n → (ModuleCat.of R R ⟶ P)),
      ∑ i, a i ≫ b i = 𝟙 P := by
  classical
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  refine ⟨n, fun i ↦ ModuleCat.ofHom ((LinearMap.proj i).comp g),
    fun i ↦ ModuleCat.ofHom (f.comp (LinearMap.single R (fun _ ↦ R) i)), ?_⟩
  ext x
  have h : ∑ i, f (Pi.single i (g x i)) = x := by
    rw [← map_sum, Finset.univ_sum_single]
    exact LinearMap.congr_fun hfg x
  simpa [ModuleCat.hom_sum] using h

/-- An additive functor which kills `R` kills every finitely generated projective `R`-module. -/
theorem isZero_obj_of_projective {R : Type u} [CommRing R] {D : Type v} [Category.{w} D]
    [Preadditive D] (Φ : ModuleCat.{u} R ⥤ D) [Φ.Additive]
    (h : IsZero (Φ.obj (ModuleCat.of R R))) (P : ModuleCat.{u} R) [Module.Finite R P]
    [Module.Projective R P] : IsZero (Φ.obj P) := by
  obtain ⟨n, a, b, hab⟩ := exists_sum_comp_eq_id P
  rw [IsZero.iff_id_eq_zero, ← Φ.map_id, ← hab, Functor.map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Functor.map_comp, h.eq_zero_of_tgt (Φ.map (a i)), zero_comp]

end ModuleCat
