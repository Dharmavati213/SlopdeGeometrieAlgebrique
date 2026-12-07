/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.MvPolynomial.Eval
import SGA.Foundations.Limits.SpreadingOutNoetherian

/-!
# Polynomial rings as limits over finitely generated subrings

A polynomial ring `A[σ]` over an `R`-algebra `A` is the filtered colimit of the `B[σ]`, `B ⊆ A` a
finitely generated `R`-subalgebra (`Algebra.FGSubalgebra.isColimitPolynomialCocone`). On spectra:
`Spec A[σ]` is the limit of the `Spec B[σ]` (`isLimitPolynomialSpecCone`).
-/

universe u v

open CategoryTheory Limits AlgebraicGeometry

namespace Algebra.FGSubalgebra

variable (R : Type v) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (σ : Type)

/-- The diagram `B ↦ B[σ]` of the finitely generated `R`-subalgebras `B` of `A`. -/
@[simps]
noncomputable abbrev polynomialDiagram : FGSubalgebra R A ⥤ CommRingCat.{u} where
  obj B := CommRingCat.of (MvPolynomial σ B.1)
  map f := CommRingCat.ofHom
    (MvPolynomial.map (Subalgebra.inclusion (leOfHom f)).toRingHom)
  map_id B := by
    ext x
    · simp
    · simp
  map_comp f g := by
    ext x
    · simp
    · simp

/-- The cocone of the maps `B[σ] ⟶ A[σ]`. -/
@[simps]
noncomputable abbrev polynomialCocone : Cocone (polynomialDiagram R A σ) where
  pt := CommRingCat.of (MvPolynomial σ A)
  ι :=
    { app B := CommRingCat.ofHom (MvPolynomial.map B.1.val.toRingHom)
      naturality B C f := by
        ext x
        · simp
        · simp }

/-- `A[σ]` is the filtered colimit of the `B[σ]`, `B ⊆ A` a finitely generated subalgebra. -/
noncomputable def isColimitPolynomialCocone : IsColimit (polynomialCocone R A σ) := by
  have : ReflectsColimit (polynomialDiagram R A σ) (forget CommRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  refine isColimitOfReflects (forget CommRingCat.{u})
    (Types.FilteredColimit.isColimitOf _ _ (fun (x : MvPolynomial σ A) ↦ ?_)
    fun (i j : FGSubalgebra R A) xi xj hij ↦ ?_)
  · classical
    let B : FGSubalgebra R A := ⟨Algebra.adjoin R (x.coeffs : Set A), ⟨x.coeffs, rfl⟩⟩
    have hx : x ∈ Set.range (MvPolynomial.map (σ := σ) B.1.val.toRingHom) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro a ha
      exact ⟨⟨a, Algebra.subset_adjoin ha⟩, rfl⟩
    obtain ⟨y, hy⟩ := hx
    exact ⟨B, y, hy.symm⟩
  · obtain ⟨m, him, hjm⟩ := exists_ge_ge i j
    refine ⟨m, homOfLE him, homOfLE hjm, ?_⟩
    have hinj : Function.Injective (MvPolynomial.map (σ := σ) m.1.val.toRingHom) :=
      MvPolynomial.map_injective _ Subtype.val_injective
    apply hinj
    change MvPolynomial.map _ (MvPolynomial.map _ xi) = MvPolynomial.map _ (MvPolynomial.map _ xj)
    rw [MvPolynomial.map_map, MvPolynomial.map_map]
    exact hij

/-- The diagram `B ↦ Spec B[σ]`. -/
noncomputable abbrev polynomialSchemeDiagram : (FGSubalgebra R A)ᵒᵖ ⥤ Scheme.{u} :=
  (polynomialDiagram R A σ).op ⋙ Scheme.Spec

/-- The cone of the morphisms `Spec A[σ] ⟶ Spec B[σ]`. -/
noncomputable abbrev polynomialSpecCone : Cone (polynomialSchemeDiagram R A σ) :=
  Scheme.Spec.mapCone (polynomialCocone R A σ).op

/-- `Spec A[σ]` is the limit of the `Spec B[σ]`. -/
noncomputable def isLimitPolynomialSpecCone : IsLimit (polynomialSpecCone R A σ) :=
  isLimitOfPreserves Scheme.Spec (isColimitPolynomialCocone R A σ).op

instance (B : (FGSubalgebra R A)ᵒᵖ) : IsAffine ((polynomialSchemeDiagram R A σ).obj B) :=
  inferInstanceAs (IsAffine (Spec _))

instance {B C : (FGSubalgebra R A)ᵒᵖ} (f : B ⟶ C) :
    IsAffineHom ((polynomialSchemeDiagram R A σ).map f) :=
  isAffineHom_of_isAffine _

end Algebra.FGSubalgebra
