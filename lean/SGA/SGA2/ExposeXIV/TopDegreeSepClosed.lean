/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.RationalFunctionDimension
import SGA.Foundations.Etale.TopDegreeConstructible

/-!
# SGA 2 XIV 3.3 over a separably closed field

Let `k` be a separably closed field, `K/k` finitely generated of transcendence degree `n`, `ℓ` a
prime with `ℓ ≠ char k`, and `F` a nonzero constructible `ℓ`-torsion sheaf on `Spec K`. Then
`Hⁿ(L, F|L) ≠ 0` for some finite separable extension `L` of `K`
(`SGA.SGA2.ExposeXIV.exists_nontrivial_sheafH_of_isSepClosed`).

As in SGA, this is 3.2 (`SGA.Foundations.TopDegree.exists_nontrivial_sheafH_of_iso_constantSheaf`)
once `cd_ℓ K = n`, which is SGA 4 X 2.1 with `cd_ℓ k = 0`
(`SGA.SGA4.ExposeX.etaleCohomologicalDimensionAt_eq_add_trdeg`).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA2.ExposeXIV

/-- **XIV.3.3, `k` separably closed.** Let `k` be a separably closed field, `K/k` a finitely
generated extension of transcendence degree `n`, `ℓ` a prime with `ℓ ≠ char k`, and `F` an abelian
sheaf on `Spec K` which on some finite separable `K'/K` is the constant sheaf of a nonzero finite group
killed by a power of `ℓ`. Then `Hⁿ(L, F|L) ≠ 0` for some finite separable extension `L` of `K`.

How this differs from SGA: `k` is separably closed (SGA's general case passes to a separable closure
of `k`, with EGA IV 4.5.11). SGA's conclusion is `Rⁿu_*(F|L) ≠ 0` for `u : Spec L ⟶ Spec k`; over a
separably closed `k` that sheaf is determined by its global sections `Hⁿ(L, F|L)`. "Constructible" is
read as in `exists_nontrivial_sheafH_of_iso_constantSheaf`. -/
theorem exists_nontrivial_sheafH_of_isSepClosed (k K : Type u) [Field k] [IsSepClosed k] [Field K]
    [Algebra k K] (hfg : (⊤ : IntermediateField k K).FG) {ℓ n m : ℕ} (hℓ : ℓ.Prime)
    (hℓk : (ℓ : k) ≠ 0) (hn : Algebra.trdeg k K = n)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u + 1})
    (K' : Type u) [Field K'] [Algebra K K'] [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    (M : Type (u + 1)) [AddCommGroup M] [Finite M] [Nontrivial M] (hM : ∀ x : M, ℓ ^ m • x = 0)
    (e : (Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, u + 1}
        (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj F ≅
      (constantSheaf (Spec (.of K')).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of M)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧
      Algebra.IsSeparable K L ∧
      Nontrivial (Sheaf.H.{u + 1} ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, u + 1}
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj F) n) := by
  have hk := Scheme.etaleCohomologicalDimensionAt_spec_of_isSepClosed hℓ.pos k
  have hcd : Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of K)) = n := by
    rw [SGA.SGA4.ExposeX.etaleCohomologicalDimensionAt_eq_add_trdeg k K hfg hℓ hℓk
      (by rw [hk]; exact ENat.zero_ne_top), hk, hn, zero_add, Cardinal.toENat_nat]
  exact SGA.Foundations.TopDegree.exists_nontrivial_sheafH_of_iso_constantSheaf K hℓ hcd F K' M
    hM e

end SGA.SGA2.ExposeXIV
