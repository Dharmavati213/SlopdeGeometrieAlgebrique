/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.CharacterCriterion
import SGA.SGA3.ExposeIX.Integral
import SGA.SGA3.ExposeVIII.DiagonalizableGroups

/-!
# SGA 3 IX 8.0 for group schemes

`isDiagonalizable_specGrp_iff`: **IX 8.0**, an affine group scheme `H = Spec A` over a field `k`
is diagonalizable (VIII 1.1) iff its characters span `A`. `CharacterCriterion` proves this for
the Hopf algebra `A`; `Spec` is fully faithful on Hopf algebras (`hopfSpec.fullyFaithful`), and
`D_k(M)` is `Spec k[M]` (`diagonalizableGroupSpecIso`).
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Coalgebra

namespace SGA.SGA3.ExposeIX

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- `Spec` of an isomorphism of Hopf algebras, as an isomorphism of group schemes. -/
noncomputable def specGrpIsoOfBialgEquiv {B : Type u} [CommRing B] [HopfAlgebra k B]
    (e : A ≃ₐc[k] B) : specGrp k A ≅ specGrp k B :=
  ((hopfSpec (.of k)).mapIso (CommHopfAlgCat.isoMk e).op).symm

/-- **IX 8.0**, for group schemes: an affine group `H = Spec A` over a field `k` is diagonalizable
iff its characters (the group-like elements of `A`) span `k[H] = A`. -/
theorem isDiagonalizable_specGrp_iff :
    ExposeVIII.IsDiagonalizable (specGrp k A) ↔
      Submodule.span k {a : A | IsGroupLikeElem k a} = ⊤ := by
  constructor
  · rintro ⟨M, _, ⟨e⟩⟩
    let e' : specGrp k A ≅ specGrp k (MonoidAlgebra k M) := e ≪≫ diagonalizableGroupSpecIso k
    let f := (hopfSpec.fullyFaithful (R := .of k)).preimageIso
      (X := op (CommHopfAlgCat.of k A)) (Y := op (CommHopfAlgCat.of k (MonoidAlgebra k M))) e'
    exact span_isGroupLikeElem_of_bialgEquiv (CommHopfAlgCat.ofIso f.unop).symm
  · intro h
    exact ⟨GroupLike k A, inferInstance, ⟨specGrpIsoOfBialgEquiv (bialgEquivOfSpan h).symm ≪≫
      (diagonalizableGroupSpecIso k).symm⟩⟩

end SGA.SGA3.ExposeIX
