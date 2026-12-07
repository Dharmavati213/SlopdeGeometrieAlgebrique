/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TopDegreeNonvanishing
import SGA.Foundations.Etale.TopDegreeConstructible

/-!
# SGA 2, XIV.3.2: the top degree of the cohomology of a field

Let `K` be a field, `ℓ` a prime with `cd_ℓ K = n`, and `F` a nonzero constructible `ℓ`-torsion sheaf on `Spec K`. Then
`Hⁿ(L, F|L) ≠ 0` for some finite separable extension `L` of `K`.

The proofs are in `SGA.Foundations.Etale.TopDegreeNonvanishing` and `SGA.Foundations.Etale.TopDegreeConstructible`
(namespace `SGA.Foundations.TopDegree`), so that SGA 4 X 2.2 can use them; SGA 4 may not import SGA 2. This file gives
them their SGA 2 names.

* `exists_nontrivial_sheafH_of_iso_constantSheaf`: XIV.3.2. "Constructible" is read as "isomorphic, on some finite
  separable `K'`, to the constant sheaf of a nonzero finite group". SGA's condition `ℓ ≠ char K` is not needed, and
  `n = 0` is included.
* `exists_nontrivial_sheafH_constantSheaf`: XIV.3.2 for a constant sheaf and `n ≥ 1`.
* `nontrivial_sheafH_of_epi`: in the top degree, cohomology is right exact.
-/

namespace SGA.SGA2.ExposeXIV

@[inherit_doc SGA.Foundations.TopDegree.nsmul_eq_zero_of_mono] alias nsmul_eq_zero_of_mono := SGA.Foundations.TopDegree.nsmul_eq_zero_of_mono
@[inherit_doc SGA.Foundations.TopDegree.nontrivial_sheafH_of_epi] alias nontrivial_sheafH_of_epi := SGA.Foundations.TopDegree.nontrivial_sheafH_of_epi
@[inherit_doc SGA.Foundations.TopDegree.exists_nontrivial_sheafH_of_etaleCohomologicalDimensionAt_eq] alias exists_nontrivial_sheafH_of_etaleCohomologicalDimensionAt_eq := SGA.Foundations.TopDegree.exists_nontrivial_sheafH_of_etaleCohomologicalDimensionAt_eq
@[inherit_doc SGA.Foundations.TopDegree.nontrivial_sheafH_fixedField_of_etaleCohomologicalDimensionAt_eq] alias nontrivial_sheafH_fixedField_of_etaleCohomologicalDimensionAt_eq := SGA.Foundations.TopDegree.nontrivial_sheafH_fixedField_of_etaleCohomologicalDimensionAt_eq
@[inherit_doc SGA.Foundations.TopDegree.exists_finiteDimensional_nontrivial_sheafH_of_isAlgebraic] alias exists_finiteDimensional_nontrivial_sheafH_of_isAlgebraic := SGA.Foundations.TopDegree.exists_finiteDimensional_nontrivial_sheafH_of_isAlgebraic
@[inherit_doc SGA.Foundations.TopDegree.nsmul_eq_zero_of_nsmul_id_eq_zero] alias nsmul_eq_zero_of_nsmul_id_eq_zero := SGA.Foundations.TopDegree.nsmul_eq_zero_of_nsmul_id_eq_zero
@[inherit_doc SGA.Foundations.TopDegree.exists_nontrivial_sheafH_of_epi] alias exists_nontrivial_sheafH_of_epi := SGA.Foundations.TopDegree.exists_nontrivial_sheafH_of_epi
@[inherit_doc SGA.Foundations.TopDegree.exists_surjective_zmod_of_module] alias exists_surjective_zmod_of_module := SGA.Foundations.TopDegree.exists_surjective_zmod_of_module
@[inherit_doc SGA.Foundations.TopDegree.exists_surjective_zmod] alias exists_surjective_zmod := SGA.Foundations.TopDegree.exists_surjective_zmod
@[inherit_doc SGA.Foundations.TopDegree.exists_nontrivial_sheafH_constantSheaf] alias exists_nontrivial_sheafH_constantSheaf := SGA.Foundations.TopDegree.exists_nontrivial_sheafH_constantSheaf
@[inherit_doc SGA.Foundations.TopDegree.exists_nontrivial_sheafH_of_iso_constantSheaf] alias exists_nontrivial_sheafH_of_iso_constantSheaf := SGA.Foundations.TopDegree.exists_nontrivial_sheafH_of_iso_constantSheaf

end SGA.SGA2.ExposeXIV
