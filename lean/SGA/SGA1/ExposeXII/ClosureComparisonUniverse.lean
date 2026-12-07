/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.StatementCorollaries

/-!
# SGA 1, Exposé XII, 2.2, affine form, in every universe

`Points.closureComparisonStatement_zero` proves XII.2.2 for `X = Spec A` with `A : Type`. A
`ℂ`-algebra `A : Type u` of finite type is isomorphic to a quotient `A₀` of a polynomial ring
`ℂ[x₁, …, xₙ]`, which lives in `Type`; the isomorphism induces homeomorphisms
`X(ℂ) ≃ₜ X₀(ℂ)` and `Spec A ≃ₜ Spec A₀` compatible with `X(ℂ) → Spec A`
(`Points.toPrimeSpectrum_homeomorph`), and constructible sets and closures correspond. Hence
`Points.closureComparisonStatement : Points.ClosureComparisonStatement.{u}` for every `u`, and
with it the affine forms of XII.2.3 and XII.3.2 (ii) that were stated under this hypothesis.
-/

universe u v w

open Set Topology

namespace SGA.SGA1.ExposeXII

namespace Points

section Homeomorph

variable {K : Type u} [Field K] {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra K A]
  [Algebra K B]

/-- The map `X(K) → Spec A` is compatible with an isomorphism `A ≃ B`. -/
lemma toPrimeSpectrum_map (f : A →ₐ[K] B) (ψ : Points K B) :
    toPrimeSpectrum (map f ψ) = PrimeSpectrum.comap f.toRingHom (toPrimeSpectrum ψ) :=
  rfl

variable [TopologicalSpace K]

/-- The map `X(K) → Spec A` is compatible with the homeomorphisms induced by an isomorphism
`A ≃ B`. -/
lemma toPrimeSpectrum_homeomorph (e : A ≃ₐ[K] B) (ψ : Points K B) :
    toPrimeSpectrum (homeomorph e ψ) =
      (PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv).symm (toPrimeSpectrum ψ) :=
  rfl

/-- The closure comparison of XII.2.2 for a subset `T` of `Spec A` is invariant under an
isomorphism `e : A ≃ B` of `K`-algebras. -/
lemma closure_preimage_toPrimeSpectrum_eq_of_algEquiv (e : A ≃ₐ[K] B) (T : Set (PrimeSpectrum B))
    (h : closure (toPrimeSpectrum ⁻¹' ((PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv) ⁻¹' T) :
        Set (Points K A)) =
      toPrimeSpectrum ⁻¹' closure ((PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv) ⁻¹' T)) :
    closure (toPrimeSpectrum ⁻¹' T : Set (Points K B)) = toPrimeSpectrum ⁻¹' closure T := by
  set c := PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv
  have key (S : Set (PrimeSpectrum B)) : (toPrimeSpectrum ⁻¹' S : Set (Points K B)) =
      homeomorph e ⁻¹' (toPrimeSpectrum ⁻¹' (c ⁻¹' S)) := by
    ext ψ
    simp only [mem_preimage, toPrimeSpectrum_homeomorph, c, Homeomorph.apply_symm_apply]
  rw [key T, ← (homeomorph e).preimage_closure, h, ← c.preimage_closure, ← key]

end Homeomorph

/-- XII.2.2, affine case, in every universe: for a constructible subset `T` of `X = Spec A`, `A`
of finite type over `ℂ`, the closure of `T(ℂ)` in `X(ℂ)` is `(closure T)(ℂ)`. From the case
`A : Type` (`closureComparisonStatement_zero`) by transport along a presentation of `A`. -/
theorem closureComparisonStatement : ClosureComparisonStatement.{u} := by
  intro A _ _ _ T hT
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ A)
  let e : (MvPolynomial (Fin n) ℂ ⧸ RingHom.ker f.toRingHom) ≃ₐ[ℂ] A :=
    Ideal.quotientKerAlgEquivOfSurjective hf
  have : Algebra.FiniteType ℂ (MvPolynomial (Fin n) ℂ ⧸ RingHom.ker f.toRingHom) :=
    .of_surjective (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)
  exact closure_preimage_toPrimeSpectrum_eq_of_algEquiv e T
    (closureComparisonStatement_zero _ _
      (hT.preimage_of_isOpenEmbedding
        (PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv).isOpenEmbedding))

variable {A : Type u} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

/-- XII.2.2, affine case, pointwise form, in every universe. -/
theorem closure_preimage_toPrimeSpectrum_eq {T : Set (PrimeSpectrum A)} (hT : IsConstructible T) :
    closure (toPrimeSpectrum ⁻¹' T : Set (Points ℂ A)) = toPrimeSpectrum ⁻¹' closure T :=
  closureComparisonStatement A T hT

/-- XII.2.3, affine case: a constructible subset `T` of `X = Spec A` is closed if and only if
`T(ℂ)` is closed in `X(ℂ)`. -/
theorem isClosed_preimage_toPrimeSpectrum_iff {T : Set (PrimeSpectrum A)}
    (hT : IsConstructible T) :
    IsClosed T ↔ IsClosed (toPrimeSpectrum ⁻¹' T : Set (Points ℂ A)) :=
  isClosed_iff_of_closureComparison closureComparisonStatement hT

/-- XII.2.3, affine case: a constructible subset `T` of `X = Spec A` is open if and only if
`T(ℂ)` is open in `X(ℂ)`. -/
theorem isOpen_preimage_toPrimeSpectrum_iff {T : Set (PrimeSpectrum A)} (hT : IsConstructible T) :
    IsOpen T ↔ IsOpen (toPrimeSpectrum ⁻¹' T : Set (Points ℂ A)) :=
  isOpen_iff_of_closureComparison closureComparisonStatement hT

/-- XII.2.3, affine case: a constructible subset `T` of `X = Spec A` is dense if and only if
`T(ℂ)` is dense in `X(ℂ)`. -/
theorem dense_preimage_toPrimeSpectrum_iff {T : Set (PrimeSpectrum A)} (hT : IsConstructible T) :
    Dense T ↔ Dense (toPrimeSpectrum ⁻¹' T : Set (Points ℂ A)) :=
  dense_iff_of_closureComparison closureComparisonStatement hT

/-- XII.3.2 (ii), affine case: for `ℂ`-algebras `A → B` of finite type, `Spec B → Spec A` is
dominant if and only if `Y(ℂ) → X(ℂ)` has dense image. -/
theorem denseRange_proj_iff {B : Type u} [CommRing B] [Algebra ℂ B] [Algebra A B]
    [IsScalarTower ℂ A B] [Algebra.FiniteType ℂ B] :
    DenseRange (proj A B : Points ℂ B → Points ℂ A) ↔
      DenseRange (PrimeSpectrum.comap (algebraMap A B)) :=
  denseRange_proj_iff_of_closureComparison closureComparisonStatement

end Points

end SGA.SGA1.ExposeXII
