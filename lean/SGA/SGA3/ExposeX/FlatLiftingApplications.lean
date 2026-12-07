/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.FlatLifting
import SGA.SGA3.ExposeX.QuasiIsotrivial

/-!
# SGA 3, Exposé X, 2.4 (i) and Exposé IX, 3.6 bis (b): applications of X 2.3

* `isMultiplicativeType_of_specBase`: let `J` be a nilpotent ideal of `R`, and `H` a flat group scheme over `Spec R`, locally of finite type.
  If `H` is of multiplicative type over `R / J`, then `H` is of multiplicative type. This contains IX 3.6 bis (b).
* X 2.4 (i): `isIsotrivial_of_residueField`, over a local ring with a nilpotent maximal ideal.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

variable {R : Type u} [CommRing R] {J : Ideal R} {H : Grp (Over (Spec (.of R)))}

/-- IX.3.6 bis (b): let `J` be a nilpotent ideal of `R`, and `H` a flat group scheme over `Spec R`, locally of finite type. If `H` is of
multiplicative type over `R / J`, then `H` is of multiplicative type, even quasi-isotrivial. (SGA: `H` is a subgroup of a smooth group `G`.
Only "locally of finite type" is used.) -/
theorem isQuasiIsotrivial_of_isMultiplicativeType_specBase (hJ : IsNilpotent J) [Flat H.X.hom] [LocallyOfFiniteType H.X.hom]
    (h : IsMultiplicativeType ((GroupScheme.baseChange (specBase R (R ⧸ J))).obj H)) : IsQuasiIsotrivial H := by
  have h1 : LocallyOfFiniteType ((GroupScheme.baseChange (specBase R (R ⧸ J))).obj H).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom (specBase R (R ⧸ J))))
  exact isQuasiIsotrivial_of_specBase hJ (isQuasiIsotrivial h)

theorem isMultiplicativeType_of_specBase (hJ : IsNilpotent J) [Flat H.X.hom] [LocallyOfFiniteType H.X.hom]
    (h : IsMultiplicativeType ((GroupScheme.baseChange (specBase R (R ⧸ J))).obj H)) : IsMultiplicativeType H :=
  (isQuasiIsotrivial_of_isMultiplicativeType_specBase hJ h).isMultiplicativeType

/-- X.2.4 (i): let `R` be a local ring whose maximal ideal is nilpotent (SGA: an artinian local ring), and `H` a flat group scheme over
`Spec R`, locally of finite type. If `H` is of multiplicative type over the residue field, then `H` is of multiplicative type and isotrivial.
(It is then affine over `Spec R`, so "locally of finite type" means "of finite type".) -/
theorem isIsotrivial_of_residueField [IsLocalRing R] (hR : IsNilpotent (IsLocalRing.maximalIdeal R)) [Flat H.X.hom]
    [LocallyOfFiniteType H.X.hom]
    (h : IsMultiplicativeType ((GroupScheme.baseChange (specBase R (R ⧸ IsLocalRing.maximalIdeal R))).obj H)) :
    IsMultiplicativeType H ∧ IsIsotrivial H := by
  have h1 := isMultiplicativeType_of_specBase hR h
  have hs := surjective_specBase hR
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  exact ⟨h1, isIsotrivial_of_point (specBase R (R ⧸ IsLocalRing.maximalIdeal R)) h1⟩

end SGA.SGA3.ExposeX
