/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIII.LieCoefficients
import Mathlib.RingTheory.Smooth.Basic

/-!
# SGA 3, Exposé III, 0.17: automorphisms of a smooth affine scheme lift over a nilpotent ideal

Let `J` be a nilpotent ideal of `R`, `S = Spec R`, `E = Spec A` smooth (formally smooth suffices)
and affine over `S`, and `Y = Spec B` affine over `S`. Then every automorphism of
`E_J ×_{S_J} Y_J` over `Y_J` lifts to an automorphism of `E ×_S Y` over `Y`
(`exists_algEquiv_lift_baseChange_of_nilpotent`): the map `Aut_Y(E ×_S Y) → Aut_{Y_J}(E_J ×_{S_J} Y_J)` is
surjective. On rings: with `C = B ⊗_R A`, every `B`-algebra automorphism of `C / JC` is the reduction
of a `B`-algebra automorphism of `C`.

The proof is SGA's: lift `σ` and `σ⁻¹` by formal smoothness (0.16); the two composites are the
identity modulo `J`, so they are bijective (0.7 a), `bijective_of_red_comp_eq`). No flatness is
needed (compare SGA 1 III 4.1, `SGA1.ExposeIII.exists_algEquiv_lift`, which assumes it). The functor
`X = Aut_S(E)` and `X⁺` are not formalized; the statement is the one on `Y`-points.
-/

open TensorProduct

namespace SGA.SGA3.ExposeIII

open GroupPoints

universe u

variable {B : Type u} [CommRing B] {I : Ideal B} {C : Type u} [CommRing C] [Algebra B C]

/-- If `I` is nilpotent, so is `I C`. -/
lemma isNilpotent_extIdeal (hI : IsNilpotent I) : IsNilpotent (extIdeal I C) := by
  obtain ⟨n, hn⟩ := hI
  exact ⟨n, by rw [extIdeal, ← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]; rfl⟩

/-- Over a nilpotent ideal `I` of `B`, every `B`-algebra automorphism of `C / I C` is the reduction
of a `B`-algebra automorphism of `C`, if `C` is formally smooth over `B`. -/
theorem exists_algEquiv_lift_of_nilpotent [Algebra.FormallySmooth B C] (hI : IsNilpotent I)
    (σ : (C ⧸ extIdeal I C) ≃ₐ[B] (C ⧸ extIdeal I C)) :
    ∃ φ : C ≃ₐ[B] C, (red I C).comp φ.toAlgHom = σ.toAlgHom.comp (red I C) := by
  have hI' := isNilpotent_extIdeal (C := C) hI
  let φ₀ : C →ₐ[B] C := Algebra.FormallySmooth.lift (extIdeal I C) hI' (σ.toAlgHom.comp (red I C))
  let ψ₀ : C →ₐ[B] C :=
    Algebra.FormallySmooth.lift (extIdeal I C) hI' (σ.symm.toAlgHom.comp (red I C))
  have hφ : (red I C).comp φ₀ = σ.toAlgHom.comp (red I C) := Algebra.FormallySmooth.comp_lift _ _ _
  have hψ : (red I C).comp ψ₀ = σ.symm.toAlgHom.comp (red I C) :=
    Algebra.FormallySmooth.comp_lift _ _ _
  have h1 : (red I C).comp (φ₀.comp ψ₀) = red I C := by
    rw [← AlgHom.comp_assoc, hφ, AlgHom.comp_assoc, hψ, ← AlgHom.comp_assoc]
    ext x
    simp
  have h2 : (red I C).comp (ψ₀.comp φ₀) = red I C := by
    rw [← AlgHom.comp_assoc, hψ, AlgHom.comp_assoc, hφ, ← AlgHom.comp_assoc]
    ext x
    simp
  have hb1 := bijective_of_red_comp_eq hI (φ₀.comp ψ₀) h1
  have hb2 := bijective_of_red_comp_eq hI (ψ₀.comp φ₀) h2
  have hinj : Function.Injective φ₀ := Function.Injective.of_comp (f := ⇑ψ₀) (by exact hb2.1)
  have hsurj : Function.Surjective φ₀ := Function.Surjective.of_comp (g := ⇑ψ₀) (by exact hb1.2)
  refine ⟨AlgEquiv.ofBijective φ₀ ⟨hinj, hsurj⟩, ?_⟩
  exact hφ

/-- **III.0.17**: let `J` be a nilpotent ideal of `R`, `A` a formally smooth `R`-algebra (`E = Spec A`
smooth and affine over `S = Spec R`) and `B` an `R`-algebra (`Y = Spec B` affine). Every automorphism
of `E_J ×_{S_J} Y_J` over `Y_J` (a `B`-algebra automorphism of `(B ⊗_R A) / J`) lifts to an
automorphism of `E ×_S Y` over `Y`. -/
theorem exists_algEquiv_lift_baseChange_of_nilpotent {R : Type u} [CommRing R] {J : Ideal R} (hJ : IsNilpotent J)
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FormallySmooth R A] [Algebra R B]
    (σ : (B ⊗[R] A ⧸ extIdeal (J.map (algebraMap R B)) (B ⊗[R] A)) ≃ₐ[B]
      (B ⊗[R] A ⧸ extIdeal (J.map (algebraMap R B)) (B ⊗[R] A))) :
    ∃ φ : (B ⊗[R] A) ≃ₐ[B] (B ⊗[R] A),
      (red _ (B ⊗[R] A)).comp φ.toAlgHom = σ.toAlgHom.comp (red _ (B ⊗[R] A)) :=
  exists_algEquiv_lift_of_nilpotent (by
    obtain ⟨n, hn⟩ := hJ
    exact ⟨n, by rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]; rfl⟩) σ

end SGA.SGA3.ExposeIII
