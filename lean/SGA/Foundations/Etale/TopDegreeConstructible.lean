/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TopDegreeNonvanishing
import SGA.Foundations.Etale.FiniteEtaleTraceSurjective
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.BaseChangeComposition

/-!
# SGA 2, XIV.3.2 for a sheaf that becomes constant on a finite separable extension

In Foundations so that SGA 4 X can use it; `SGA.SGA2.ExposeXIV` has an alias. It imports no SGA volume.

SGA's lemma: let `K` be a field, `ℓ` a prime, `F` a nonzero constructible `ℓ`-torsion sheaf on `Spec K`, and suppose
`cd_ℓ K = n`. Then `Hⁿ(L, F|L) ≠ 0` for some finite separable extension `L` of `K`.

SGA's proof: `F` becomes constant on a finite extension `K'`; then `cd_ℓ K' = cd_ℓ K` (SGA 4 X 2.1); then one finds `L`
over `K'` with `Hⁿ(L, ℤ/ℓ) ≠ 0`, and `Hⁿ(L, ·)` is right exact on `ℓ`-torsion sheaves.

Here "constructible" is read as "isomorphic, on some finite separable `K'`, to the constant sheaf of a finite group".
The equality `cd_ℓ K' = cd_ℓ K` is `AlgebraicGeometry.etaleCohomologicalDimensionAt_spec_eq_of_isSeparable` (the trace
is onto); the rest is `exists_nontrivial_sheafH_constantSheaf`. The case `n = 0` is
`AlgebraicGeometry.nontrivial_sheafH_zero_constantSheaf`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace SGA.Foundations.TopDegree

variable (K : Type u) [Field K]

/-- **XIV.3.2.** Let `K` be a field, `ℓ` a prime with `cd_ℓ K = n`, and `F` an abelian sheaf on `Spec K`. Suppose that
on some finite separable extension `K'` of `K`, `F` is isomorphic to the constant sheaf of a nonzero finite group `M`
killed by a power of `ℓ`. Then `Hⁿ(L, F|L) ≠ 0` for some finite separable extension `L` of `K`.

How this differs from SGA: SGA asks `F` constructible; on `Spec K` that means constant on some finite separable
extension, which is the hypothesis here (taken as data: `K'`, `M` and the isomorphism). SGA's condition `ℓ ≠ char K`
is not needed. The case `n = 0` is included. -/
theorem exists_nontrivial_sheafH_of_iso_constantSheaf {ℓ n k : ℕ} (hℓ : ℓ.Prime)
    (hcd : Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of K)) = n)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u + 1})
    (K' : Type u) [Field K'] [Algebra K K'] [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    (M : Type (u + 1)) [AddCommGroup M] [Finite M] [Nontrivial M] (hM : ∀ x : M, ℓ ^ k • x = 0)
    (e : (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, u + 1}
        (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj F ≅
      (constantSheaf (Spec (.of K')).smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of M)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ Algebra.IsSeparable K L ∧
      Nontrivial (Sheaf.H.{u + 1} ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, u + 1}
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj F) n) := by
  have hcd' := etaleCohomologicalDimensionAt_spec_eq_of_isSeparable K K' hcd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: take `L = K'`
    refine ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    exact ((Abelian.extFunctorObj _ 0).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.nontrivial_congr.2
      (nontrivial_sheafH_zero_constantSheaf M)
  -- `n ≥ 1`: a finite separable `L / K'` with `Hⁿ(L, M) ≠ 0`
  obtain ⟨L, _, _, hL, hsep, hne⟩ := exists_nontrivial_sheafH_constantSheaf K' hℓ hn hcd' M hM
  let : Algebra K L := ((algebraMap K' L).comp (algebraMap K K')).toAlgebra
  have : IsScalarTower K K' L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K L := Module.Finite.trans K' L
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.trans K K' L
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let g₁ := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  let g₂ := Spec.map (CommRingCat.ofHom (algebraMap K' L))
  have hg : Spec.map (CommRingCat.ofHom (algebraMap K L)) = g₂ ≫ g₁ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  let iso : (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, u + 1}
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj F ≅
      (constantSheaf (Spec (.of L)).smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of M) :=
    (Stacks.EtaleCohomology.etaleAbelianInverseImageCompIso'.{u, u + 1} g₂ g₁ _ hg).app F ≪≫
      (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, u + 1} g₂).mapIso e ≪≫
      (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, u + 1} g₂).app _
  exact ((Abelian.extFunctorObj _ n).mapIso iso).addCommGroupIsoToAddEquiv.toEquiv.nontrivial_congr.2 hne

end SGA.Foundations.TopDegree
