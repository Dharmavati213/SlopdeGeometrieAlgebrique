/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.HomSchemeCorollaries
import SGA.SGA3.ExposeXI.HomSchemeQuasiAffine
import SGA.SGA3.ExposeXI.CompleteLifting
import SGA.SGA3.ExposeXI.SubgroupScheme

/-!
# SGA 3, Exposé XI, 5.11: the quotient by a centralizer is quasi-affine

* `exists_centralizer_quotient_isQuasiAffine`: **5.11** for the centralizer, for a diagonalizable
  group `D(M)` of finite type over an affine base, and a smooth affine group `G` of finite type:
  `G/Centr_G(u)` is smooth and quasi-affine. The quotient is the open image `U` of `G` in the scheme
  of homomorphisms (5.3); it is quasi-compact, so quasi-affine by 3.11
  (`isQuasiAffine_of_isCompact`).

The normalizer `G/Norm_G(H)` (5.3 bis) would need 3.11 for the scheme of subgroups of
multiplicative type.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme GroupPoints

namespace SGA.SGA3.ExposeXI

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] {M : Type u}
  [CommGroup M] [Group.FG M] [Algebra.FiniteType R C] [Smooth (specGrp R C).X.hom]

/-- **XI 5.11** for a diagonalizable group `D(M)` of finite type over an affine base
`S = Spec R`, and a smooth affine group `G = Spec C`: the quotient `G/Centr_G(u)` of 5.3 is
smooth over `S` and quasi-affine. It is an open subscheme `U` of the scheme `Y` of homomorphisms
`D(M) ⟶ G`, image of `G`, so quasi-compact, and the quasi-compact open subschemes of `Y` are
quasi-affine (3.11). -/
theorem exists_centralizer_quotient_isQuasiAffine
    (u : specGrp R (MonoidAlgebra R M) ⟶ specGrp R C) :
    ∃ (Y : Over (Spec (.of R))) (y : DiagHom M C Y)
      (_ : ∀ (T : Over (Spec (.of R))) (φ : DiagHom M C T), ∃! f : T ⟶ Y, y.res f = φ)
      (U : Y.left.Opens) (π : (specGrp R C).X ⟶ Over.mk (U.ι ≫ Y.hom)),
      Smooth (U.ι ≫ Y.hom) ∧ Smooth π.left ∧ Surjective π.left ∧ U.toScheme.IsQuasiAffine ∧
      ∀ ⦃T : Over (Spec (.of R))⦄ (g g' : T ⟶ (specGrp R C).X),
        g ≫ π = g' ≫ π ↔ g⁻¹ * g' ∈ (centralizerFunctor u).obj (op T) := by
  have hH := isMultiplicativeType_specGrp R M
  have : LocallyOfFiniteType (specGrp R (MonoidAlgebra R M)).X.hom :=
    locallyOfFiniteType_of_isSplitBy (isSplitBy_specGrp (M := M))
  have : IsAffineHom (specGrp R C).X.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  obtain ⟨Y, y, hy, U, π, hs, hsep, -, h2, h3, h4⟩ :=
    exists_centralizer_quotient_of_isMultiplicativeType hH u
  have : CompactSpace (specGrp R C).X.left := inferInstanceAs (CompactSpace (Spec (.of C)))
  have hU : IsCompact (U : Set Y.left) := by
    have hc := isCompact_range (π.left ≫ U.ι).continuous
    have hr : Set.range (π.left ≫ U.ι) = (U : Set Y.left) := by
      rw [← Scheme.Opens.range_ι U]
      ext x
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨π.left g, (Scheme.Hom.comp_apply _ _ _).symm⟩
      · rintro ⟨p, rfl⟩
        obtain ⟨g, rfl⟩ := h3.surj p
        exact ⟨g, Scheme.Hom.comp_apply _ _ _⟩
    rwa [hr] at hc
  exact ⟨Y, y, hy, U, π, inferInstance, h2, h3, isQuasiAffine_of_isCompact y hy U hU, h4⟩

end SGA.SGA3.ExposeXI
