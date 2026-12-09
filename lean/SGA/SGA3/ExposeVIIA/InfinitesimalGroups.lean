/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Spectrum.Prime.RingHom


/-!
# SGA 3, Exposé VII_A, 7.0: infinitesimal groups

A finite locally free group `H = Spec A` over `S = Spec R` is infinitesimal if its unit section is a
homeomorphism.

* `isHomeomorph_comap_counit_iff`: **7.0**, the unit section `Spec R → Spec A` is a homeomorphism
  iff the augmentation ideal is locally nilpotent. Neither finiteness nor flatness is needed: the
  counit is surjective, so its `Spec` is a closed embedding onto `V(ker ε)`
  (`isHomeomorph_comap_iff_of_surjective`).
-/

namespace SGA.SGA3.ExposeVIIA

/-- For a surjective ring map `f : A → B`, `Spec B → Spec A` is a homeomorphism iff every element of
`ker f` is nilpotent. -/
theorem isHomeomorph_comap_iff_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    IsHomeomorph (PrimeSpectrum.comap f) ↔ ∀ a ∈ RingHom.ker f, IsNilpotent a := by
  rw [isHomeomorph_iff_isEmbedding_surjective, and_iff_right
    (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ f hf).isEmbedding,
    ← Set.range_eq_univ, range_comap_of_surjective _ f hf,
    PrimeSpectrum.zeroLocus_eq_univ_iff]
  exact ⟨fun h a ha ↦ (mem_nilradical).mp (h ha), fun h a ha ↦ (mem_nilradical).mpr (h a ha)⟩

/-- **VII_A 7.0**: let `H = Spec A` be an affine group over `Spec R` (`A` a commutative bialgebra).
The unit section `Spec R → Spec A` (`Spec` of the counit) is a homeomorphism iff the augmentation
ideal `ker ε` is locally nilpotent (every element is nilpotent): `H` is infinitesimal. -/
theorem isHomeomorph_comap_counit_iff (R A : Type*) [CommRing R] [CommRing A] [Bialgebra R A] :
    IsHomeomorph (PrimeSpectrum.comap (Bialgebra.counitAlgHom R A : A →+* R)) ↔
      ∀ a ∈ RingHom.ker (Bialgebra.counitAlgHom R A : A →+* R), IsNilpotent a :=
  isHomeomorph_comap_iff_of_surjective _ fun r ↦ ⟨algebraMap R A r, by simp⟩

end SGA.SGA3.ExposeVIIA
