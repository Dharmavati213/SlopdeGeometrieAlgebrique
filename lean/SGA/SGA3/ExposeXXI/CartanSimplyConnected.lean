/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.CartanMatrices

/-!
# SGA 3, Exposé XXI, 7.3.2 for simply connected data

`CartanMatrices` proves the simply connected case of 7.3.2 as an isomorphism of the dual data
(`exists_equiv_of_cartan_eq_of_isSimplyConnected`). Transposing it gives the statement of SGA:
`exists_equiv_of_cartan_eq_of_isSimplyConnected'`.
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [AddCommGroup N₂] {Q : RootDatum ι₂ M₂ N₂}
  [Finite ι] [Finite ι₂] [P.IsReduced] [Q.IsReduced]

/-- **XXI.7.3.2**, simply connected case: two simply connected reduced root data with systems of
simple roots and the same Cartan matrix (through a bijection `u` of the simple roots) are isomorphic,
by an isomorphism which extends `u`. -/
theorem exists_equiv_of_cartan_eq_of_isSimplyConnected' [Module.Free ℤ M] [Module.Free ℤ M']
    [Module.Free ℤ M₂] [Module.Free ℤ N₂] (b : P.Base) (b' : Q.Base) (u : b.support ≃ b'.support)
    (hu : ∀ i j, cartan b' (u i) (u j) = cartan b i j) (hP : IsSimplyConnected P)
    (hQ : IsSimplyConnected Q) :
    ∃ φ : RootPairing.Equiv P Q, ∀ i : b.support, φ.indexEquiv i.1 = (u i).1 := by
  obtain ⟨φ, hφ⟩ := exists_equiv_of_cartan_eq_of_isSimplyConnected b b' u hu hP hQ
  -- the transpose of `φ : 𝓡^* ≅ 𝓡'^*` is an isomorphism `𝓡' ≅ 𝓡`
  let ψ : RootPairing.Equiv Q P := equivOfBijective (homFlip φ.toHom) φ.bijective_coweightMap
  exact ⟨RootPairing.Equiv.symm Q P ψ, hφ⟩

end SGA.SGA3.ExposeXXI
