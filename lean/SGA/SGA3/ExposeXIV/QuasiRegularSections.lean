/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import SGA.Foundations.LieAlgebra.RankEquiv
import SGA.SGA3.ExposeXIII.NilSubalgebrasBaseChange
import SGA.SGA3.ExposeXIV.StrictlyLocallyNilpotent


/-!
# SGA 3, Exposé XIV, 2.5 over an affine base: quasi-regular sections

Let `L` be a Lie algebra over a ring `A`, finite as an `A`-module (SGA: locally free of finite
type over `S`). A section `a` of `L` is quasi-regular if, for every point `p` of `Spec A`, its image
`1 ⊗ a` in the fibre `k(p) ⊗ L` is a regular element (`IsQuasiRegular`). SGA says that the notion
is stable under base change and local for the fpqc topology:

* `IsQuasiRegular.baseChange`: `1 ⊗ a` is quasi-regular in `A' ⊗ L`, for every `A`-algebra `A'`;
* `isQuasiRegular_baseChange_iff`: the converse, if `Spec A' → Spec A` is surjective, in particular
  for `A'` faithfully flat (`isQuasiRegular_baseChange_iff_of_faithfullyFlat`).

The fibre of `A' ⊗ L` at `q` is the base change of the fibre of `L` at the image of `q`
(`cancelBaseChangeLieEquiv`); the rank and the regular elements do not change under extensions of
the field (XIII, `isRegular_one_tmul_iff`) nor under isomorphisms of Lie algebras
(`LieAlgebra.isRegular_lieEquiv_iff`).

Not done: Cartan subalgebras over `Spec A` (2.4), and regular sections (quasi-regular sections in a
Cartan subalgebra).
-/

universe u

open TensorProduct

namespace SGA.SGA3.ExposeXIV

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L] [Module.Finite A L]

variable (A) in
/-- **XIV 2.5** over `Spec A`: a section `a` of `L` is quasi-regular if, for every point `p`, its
image `1 ⊗ a` in the fibre `k(p) ⊗ L` is a regular element of this Lie algebra over `k(p)`. -/
def IsQuasiRegular (a : L) : Prop :=
  ∀ p : PrimeSpectrum A,
    LieAlgebra.IsRegular p.asIdeal.ResidueField ((1 : p.asIdeal.ResidueField) ⊗ₜ[A] a)

omit [Module.Finite A L] in
/-- Over fields: `1 ⊗ a` is regular in `K' ⊗ L` if and only if `a` is regular in `L`. -/
lemma isRegular_one_tmul_iff {K K' L : Type*} [Field K] [Field K'] [Algebra K K'] [LieRing L]
    [LieAlgebra K L] [Module.Finite K L] (a : L) :
    LieAlgebra.IsRegular K' ((1 : K') ⊗ₜ[K] a) ↔ LieAlgebra.IsRegular K a := by
  rw [ExposeXIII.isRegular_iff_finrank_nil, ExposeXIII.isRegular_iff_finrank_nil,
    ExposeXIII.finrank_nil_baseChange, ExposeXIII.rank_baseChange]

/-- The fibre of `A' ⊗ L` at a point `q` of `Spec A'` is a base change of the fibre of `L` at the
image of `q`, and `1 ⊗ a` is regular in one if and only if it is regular in the other. -/
lemma isRegular_fibre_baseChange_iff (A' : Type u) [CommRing A'] [Algebra A A']
    (q : PrimeSpectrum A') (a : L) :
    LieAlgebra.IsRegular q.asIdeal.ResidueField
        ((1 : q.asIdeal.ResidueField) ⊗ₜ[A'] ((1 : A') ⊗ₜ[A] a)) ↔
      LieAlgebra.IsRegular (q.asIdeal.comap (algebraMap A A')).ResidueField
        ((1 : (q.asIdeal.comap (algebraMap A A')).ResidueField) ⊗ₜ[A] a) := by
  let p : Ideal A := q.asIdeal.comap (algebraMap A A')
  let K := p.ResidueField
  let K' := q.asIdeal.ResidueField
  let : Algebra K K' := (Ideal.ResidueField.map p q.asIdeal (algebraMap A A') rfl).toAlgebra
  have : IsScalarTower A K K' := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change _ = Ideal.ResidueField.map p q.asIdeal (algebraMap A A') rfl _
    rw [Ideal.ResidueField.map_algebraMap, IsScalarTower.algebraMap_apply A A' K']
  rw [← isRegular_one_tmul_iff (K := K) (K' := K') ((1 : K) ⊗ₜ[A] a),
    ← LieAlgebra.isRegular_lieEquiv_iff (cancelBaseChangeLieEquiv A K K' L),
    ← LieAlgebra.isRegular_lieEquiv_iff (cancelBaseChangeLieEquiv A A' K' L)]
  change LieAlgebra.IsRegular K' (AlgebraTensorModule.cancelBaseChange A A' K' K' L
      (1 ⊗ₜ (1 ⊗ₜ a))) ↔ LieAlgebra.IsRegular K' (AlgebraTensorModule.cancelBaseChange A K K' K' L
      (1 ⊗ₜ (1 ⊗ₜ a)))
  rw [AlgebraTensorModule.cancelBaseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul,
    one_smul, one_smul]

/-- **XIV 2.5**: quasi-regular sections are stable under base change: if `a` is quasi-regular,
so is `1 ⊗ a` in `A' ⊗ L`, for every `A`-algebra `A'`. -/
theorem IsQuasiRegular.baseChange (A' : Type u) [CommRing A'] [Algebra A A'] {a : L}
    (ha : IsQuasiRegular A a) : IsQuasiRegular A' ((1 : A') ⊗ₜ[A] a) := fun q ↦
  (isRegular_fibre_baseChange_iff A' q a).2 (ha ⟨q.asIdeal.comap (algebraMap A A'),
    Ideal.IsPrime.comap _⟩)

/-- **XIV 2.5**: quasi-regularity descends along a base change `A → A'` which is surjective on
the spectra (for instance a faithfully flat one): it is local for the fpqc topology. -/
theorem isQuasiRegular_baseChange_iff (A' : Type u) [CommRing A'] [Algebra A A']
    (h : ∀ p : PrimeSpectrum A, ∃ q : PrimeSpectrum A',
      q.asIdeal.comap (algebraMap A A') = p.asIdeal) (a : L) :
    IsQuasiRegular A' ((1 : A') ⊗ₜ[A] a) ↔ IsQuasiRegular A a := by
  refine ⟨fun ha p ↦ ?_, fun ha ↦ ha.baseChange A'⟩
  obtain ⟨q, hq⟩ := h p
  obtain ⟨P, hP⟩ := p
  subst hq
  exact (isRegular_fibre_baseChange_iff A' q a).1 (ha q)

/-- **XIV 2.5**: quasi-regularity descends along a faithfully flat base change. -/
theorem isQuasiRegular_baseChange_iff_of_faithfullyFlat (A' : Type u) [CommRing A']
    [Algebra A A'] [Module.FaithfullyFlat A A'] (a : L) :
    IsQuasiRegular A' ((1 : A') ⊗ₜ[A] a) ↔ IsQuasiRegular A a :=
  isQuasiRegular_baseChange_iff A' (fun p ↦ by
    obtain ⟨Q, hQ, hlies⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := A') p.asIdeal
    exact ⟨⟨Q, hQ⟩, hlies.over.symm⟩) a

end SGA.SGA3.ExposeXIV
