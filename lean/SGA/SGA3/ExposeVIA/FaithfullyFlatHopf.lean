/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfInvariants
import SGA.Foundations.CommAlg.SubHopf
import SGA.SGA3.ExposeVIA.AffineImages

/-!
# SGA 3, Exposé VI_A, 6.6 for Hopf algebras

* `faithfullyFlat_of_injective`: a commutative Hopf algebra over a field is faithfully flat over its Hopf subalgebras. (VI_A 6.2 and 6.6 for affine groups.)
* `mem_adjoin_of_invariant`: let `a` be a function with `Δ(a) = a ⊗ 1 + 1 ⊗ a` on an affine group (a homomorphism to the additive group). The functions which are
  invariant under the kernel are the polynomials in `a`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology TensorProduct
open SGA.SGA3.ExposeIX (specGrp)

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k]

/-- The spectrum of an injective ring homomorphism is dominant. -/
lemma isDominant_specMap_of_injective {B C : CommRingCat.{u}} (f : B ⟶ C) (hf : Function.Injective f) : IsDominant (Spec.map f) := by
  refine ⟨?_⟩
  have h : DenseRange (PrimeSpectrum.comap f.hom) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot f.hom).mp hf]
    exact bot_le
  exact h

/-- VI_A 6.2 and 6.6 for affine groups: a commutative Hopf algebra over a field is faithfully flat over its Hopf subalgebras. -/
theorem faithfullyFlat_of_injective {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] (f : B →ₐc[k] C)
    (hf : Function.Injective f) : (f : B →+* C).FaithfullyFlat := by
  let φ : op (CommHopfAlgCat.of k C) ⟶ op (CommHopfAlgCat.of k B) := (CommHopfAlgCat.ofHom f).op
  let v : specGrp k C ⟶ specGrp k B := (hopfSpec (.of k)).map φ
  have hdom : IsDominant v.hom.hom.left := isDominant_specMap_of_injective (CommRingCat.ofHom (f : B →+* C)) hf
  have hqc : QuasiCompact v.hom.hom.left := inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (f : B →+* C))))
  have hsurj : Surjective v.hom.hom.left := surjective_of_isDominant (G := specGrp k C) (H := specGrp k B) v.hom.hom
  have hsurj' : Function.Surjective (PrimeSpectrum.comap (f : B →+* C)) := hsurj.surj
  exact RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨HopfFlat.flat_of_injective f hf, hsurj'⟩

/-- Let `C` be the functions on an affine group over a field, and `a` a function with `Δ(a) = a ⊗ 1 + 1 ⊗ a` (a homomorphism to the additive group). A function `c`
which is invariant under the kernel of `a` is a polynomial in `a`. -/
theorem mem_adjoin_of_invariant {C : Type u} [CommRing C] [HopfAlgebra k C] {a : C} (ha : Coalgebra.comul (R := k) a = a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a) (c : C)
    (hc : Coalgebra.comul (R := k) c - c ⊗ₜ[k] 1 ∈ Ideal.span {(1 : C) ⊗ₜ[k] a}) : c ∈ Algebra.adjoin k {a} := by
  obtain ⟨B, _, _, f, hf, hr⟩ := HopfFlat.exists_hopfAlgebra_of_primitive ha
  have ha' : a ∈ Set.range f := by
    rw [hr]
    exact Algebra.subset_adjoin rfl
  obtain ⟨b, hb⟩ := ha'
  have hbε : Coalgebra.counit (R := k) b = 0 := by
    rw [← CoalgHomClass.counit_comp_apply f, hb, (HopfFlat.counit_antipode_of_primitive ha).1]
  obtain ⟨b', hb'⟩ := HopfFlat.mem_range_of_invariant f (faithfullyFlat_of_injective f hf) c
    ((Ideal.span_le.mpr (by
      rintro _ rfl
      exact Ideal.subset_span ⟨⟨b, hbε⟩, congrArg _ hb⟩)) hc)
  have h1 : c ∈ Set.range f := ⟨b', hb'⟩
  rwa [hr] at h1

end SGA.SGA3.ExposeVIA
