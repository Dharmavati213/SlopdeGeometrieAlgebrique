/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.HomCharts

/-!
# SGA 3, Exposé XII: the weights of a diagonalizable subgroup on the functions of the group

Let `C` be a commutative Hopf algebra over a ring `R`, and `ψ : C → R[M]` a homomorphism `D(M) ⟶ Spec C`. The group `D(M)` acts on `Spec C` by conjugation.

* `torusPt ψ χ`: the point of `Spec C` defined by a character `χ : M → D`. It is multiplicative in `χ`.
* `conjAlg ψ`: the map `C → C[M]` of the action by conjugation. `conjPart ψ m` is its part of weight `m`.
* `specPt_evalChar_conjAlg`: the conjugate of a point `b` by the point of `χ` is given by `∑ m, χ m · b ∘ conjPart m`.
* `conjPart_conjPart`: the parts are projections which are orthogonal to each other.
* `conj_eq_of_forall`: if `χ m = 1` for all weights `m`, the point of `χ` is central.

This is used for the reductive centre (4.4, 4.7). It is not numbered in SGA 3.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme GroupPoints

namespace SGA.SGA3.ExposeXII

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] {M : Type u} [CommGroup M] (ψ : C →ₐ[R] MonoidAlgebra R M)
  {D D' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']

/-- The point of `Spec C` defined by a character of `M`. -/
noncomputable def torusPt (χ : M →* D) : ExposeXI.specOver R D ⟶ (specGrp R C).X := specPt (((evalChar (Algebra.ofId R D) χ)).comp ψ)

lemma specHom_comp_torusPt (f : D →ₐ[R] D') (χ : M →* D) : specHom f ≫ torusPt ψ χ = torusPt ψ ((f : D →* D').comp χ) := by
  refine (specHom_comp_specPt f _).trans (congrArg specPt ?_)
  rw [← AlgHom.comp_assoc]
  congr 1
  refine algHom_ext_single fun m r ↦ ?_
  rw [AlgHom.comp_apply, evalChar_single, evalChar_single, map_mul]
  congr 1
  exact f.commutes r

variable {ψ} (hψ : IsGroupAlgHom ψ)

include hψ in
lemma torusPt_mul (χ χ' : M →* D) : torusPt ψ (χ * χ') = torusPt ψ χ * torusPt ψ χ' := by
  refine Eq.symm ((specPt_mul_eq _ _).trans (congrArg specPt ?_))
  obtain ⟨k₁, k₂, k₃⟩ := evalChar_coprod (Algebra.ofId R D) χ χ'
  rw [← k₁, ← k₂, ← k₃, AlgHom.comp_assoc (evalChar (Algebra.ofId R D) (χ.coprod χ')) (mapChar R (diagChar M)) ψ, hψ, ← AlgHom.comp_assoc]
  congr 1
  rw [AlgHom.comp_assoc (evalChar (Algebra.ofId R D) (χ.coprod χ')) (mapChar R (MonoidHom.inl M M)) ψ,
    AlgHom.comp_assoc (evalChar (Algebra.ofId R D) (χ.coprod χ')) (mapChar R (MonoidHom.inr M M)) ψ]
  exact (comp_pairMap _ _ _).symm

include hψ in
lemma torusPt_one : torusPt ψ (1 : M →* D) = 1 := by
  have h1 := torusPt_mul hψ (1 : M →* D) 1
  rw [_root_.mul_one] at h1
  exact left_eq_mul.mp h1

variable (ψ) in
/-- The conjugate of a point by the point of a character. -/
noncomputable def conjPt (χ : M →* D) (b : ExposeXI.specOver R D ⟶ (specGrp R C).X) : ExposeXI.specOver R D ⟶ (specGrp R C).X := torusPt ψ χ * b * (torusPt ψ χ)⁻¹

lemma specHom_comp_conjPt (f : D →ₐ[R] D') (χ : M →* D) (b : ExposeXI.specOver R D ⟶ (specGrp R C).X) :
    specHom f ≫ conjPt ψ χ b = conjPt ψ ((f : D →* D').comp χ) (specHom f ≫ b) := by
  rw [conjPt, conjPt, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, specHom_comp_torusPt]

include hψ in
lemma conjPt_mul (χ χ' : M →* D) (b : ExposeXI.specOver R D ⟶ (specGrp R C).X) : conjPt ψ (χ * χ') b = conjPt ψ χ (conjPt ψ χ' b) := by
  simp only [conjPt, torusPt_mul hψ]
  group

include hψ in
lemma conjPt_one (b : ExposeXI.specOver R D ⟶ (specGrp R C).X) : conjPt ψ 1 b = b := by
  rw [conjPt, torusPt_one hψ, _root_.one_mul, inv_one, _root_.mul_one]

/-- The universal character of `M`. -/
noncomputable def univChar (C : Type u) [CommRing C] (M : Type u) [CommGroup M] : M →* MonoidAlgebra C M := MonoidAlgebra.of C M

variable (ψ) in
lemma exists_conjAlg : ∃ δ : C →ₐ[R] MonoidAlgebra C M, (specPt δ : ExposeXI.specOver R (MonoidAlgebra C M) ⟶ (specGrp R C).X) =
    conjPt ψ (univChar C M) (specPt (constAlg R M C)) := exists_specPt_eq _

variable (ψ) in
/-- The map of algebras of the action of `D(M)` on `Spec C` by conjugation. -/
noncomputable def conjAlg : C →ₐ[R] MonoidAlgebra C M := (exists_conjAlg ψ).choose

lemma specPt_conjAlg : (specPt (conjAlg ψ) : ExposeXI.specOver R (MonoidAlgebra C M) ⟶ (specGrp R C).X) = conjPt ψ (univChar C M) (specPt (constAlg R M C)) :=
  (exists_conjAlg ψ).choose_spec

/-- The conjugate of a point by the point of a character, in terms of `conjAlg`. -/
theorem specPt_evalChar_conjAlg (b : C →ₐ[R] D) (χ : M →* D) :
    (specPt ((evalChar b χ).comp (conjAlg ψ)) : ExposeXI.specOver R D ⟶ (specGrp R C).X) = conjPt ψ χ (specPt b) := by
  rw [← specHom_comp_specPt, specPt_conjAlg, specHom_comp_conjPt]
  have h1 : ((evalChar b χ : MonoidAlgebra C M →ₐ[R] D) : MonoidAlgebra C M →* D).comp (univChar C M) = χ := MonoidHom.ext fun m ↦ by
    change evalChar b χ (MonoidAlgebra.single m 1) = χ m
    rw [evalChar_single, map_one, _root_.one_mul]
  rw [h1, specHom_comp_specPt, evalChar_comp_constAlg]

variable (ψ) in
/-- The part of weight `m` of the action by conjugation. -/
noncomputable def conjPart (m : M) (c : C) : C := (conjAlg ψ c).coeff m

/-- The value of `evalChar b χ` on `conjAlg ψ c`, as a sum over the weights. -/
lemma evalChar_conjAlg (b : C →ₐ[R] D) (χ : M →* D) (c : C) :
    evalChar b χ (conjAlg ψ c) = ∑ m ∈ (conjAlg ψ c).coeff.support, b (conjPart ψ m c) * χ m := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (conjAlg ψ c)]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ evalChar_single _ _ _ _

include hψ in
/-- If a character is `1` on all weights, its point commutes with all points of `Spec C`. -/
theorem conj_eq_of_forall (b : C →ₐ[R] D) (χ : M →* D) (h : ∀ m c, conjPart ψ m c ≠ 0 → χ m = 1) : conjPt ψ χ (specPt b) = specPt b := by
  rw [← specPt_evalChar_conjAlg]
  have h1 : (evalChar b χ).comp (conjAlg ψ) = (evalChar b 1).comp (conjAlg ψ) := AlgHom.ext fun c ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, evalChar_conjAlg, evalChar_conjAlg]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [h m c (Finsupp.mem_support_iff.mp hm), MonoidHom.one_apply]
  rw [h1, specPt_evalChar_conjAlg, conjPt_one hψ]

include hψ in
/-- The parts of different weights are projections which are orthogonal to each other. -/
theorem conjPart_conjPart [DecidableEq M] (m m' : M) (c : C) : conjPart ψ m (conjPart ψ m' c) = if m = m' then conjPart ψ m c else 0 := by
  let b : C →ₐ[R] MonoidAlgebra C (M × M) := constAlg R (M × M) C
  let χ : M →* MonoidAlgebra C (M × M) := (MonoidAlgebra.of C (M × M)).comp (MonoidHom.inl M M)
  let χ' : M →* MonoidAlgebra C (M × M) := (MonoidAlgebra.of C (M × M)).comp (MonoidHom.inr M M)
  have h1 := conjPt_mul hψ χ χ' (specPt b)
  rw [← specPt_evalChar_conjAlg, ← specPt_evalChar_conjAlg b χ', ← specPt_evalChar_conjAlg] at h1
  have h2 := congrArg (fun z : C →ₐ[R] MonoidAlgebra C (M × M) ↦ (z c).coeff (m', m)) (specPt_injective (A := C) h1)
  -- a sum of the parts, at one pair of weights
  have hcoef (d : C) (f : M → M × M) (q : M × M) : (∑ l ∈ (conjAlg ψ d).coeff.support, MonoidAlgebra.single (f l) (conjPart ψ l d)).coeff q =
      ∑ l ∈ (conjAlg ψ d).coeff.support, if f l = q then conjPart ψ l d else 0 := by
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hsupp (d : C) (l₀ : M) : (∑ l ∈ (conjAlg ψ d).coeff.support, if l = l₀ then conjPart ψ l d else 0) = conjPart ψ l₀ d := by
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h).symm
  have hl : (((evalChar b (χ * χ')).comp (conjAlg ψ)) c).coeff (m', m) = if m = m' then conjPart ψ m c else 0 := by
    rw [AlgHom.comp_apply, evalChar_conjAlg]
    have h4 (l : M) : b (conjPart ψ l c) * (χ * χ') l = MonoidAlgebra.single (l, l) (conjPart ψ l c) := by
      rw [MonoidHom.mul_apply]
      change MonoidAlgebra.single (1 : M × M) (conjPart ψ l c) * (MonoidAlgebra.single (l, 1) 1 * MonoidAlgebra.single (1, l) 1) = _
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
      simp
    simp only [h4]
    rw [hcoef c (fun l ↦ (l, l)) (m', m)]
    by_cases hmm : m = m'
    · subst hmm
      rw [ite_eq_left rfl, ← hsupp c m]
      exact Finset.sum_congr rfl fun l _ ↦ if_congr (by simp) rfl rfl
    · rw [ite_eq_right hmm]
      refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right fun h ↦ hmm ?_
      rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2]
  have hr : (((evalChar ((evalChar b χ').comp (conjAlg ψ)) χ).comp (conjAlg ψ)) c).coeff (m', m) = conjPart ψ m (conjPart ψ m' c) := by
    rw [AlgHom.comp_apply, evalChar_conjAlg]
    have h4 (l : M) : ((evalChar b χ').comp (conjAlg ψ)) (conjPart ψ l c) * χ l =
        ∑ l' ∈ (conjAlg ψ (conjPart ψ l c)).coeff.support, MonoidAlgebra.single (l, l') (conjPart ψ l' (conjPart ψ l c)) := by
      rw [AlgHom.comp_apply, evalChar_conjAlg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      change MonoidAlgebra.single (1 : M × M) _ * MonoidAlgebra.single (1, l') 1 * MonoidAlgebra.single (l, 1) 1 = _
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
      simp
    simp only [h4]
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have h5 (l : M) : (∑ l' ∈ (conjAlg ψ (conjPart ψ l c)).coeff.support, MonoidAlgebra.single (l, l') (conjPart ψ l' (conjPart ψ l c))).coeff (m', m) =
        if l = m' then conjPart ψ m (conjPart ψ m' c) else 0 := by
      rw [hcoef (conjPart ψ l c) (fun l' ↦ (l, l')) (m', m)]
      by_cases hl' : l = m'
      · subst hl'
        rw [ite_eq_left rfl, ← hsupp (conjPart ψ l c) m]
        exact Finset.sum_congr rfl fun l' _ ↦ if_congr (by simp) rfl rfl
      · rw [ite_eq_right hl']
        exact Finset.sum_eq_zero fun l' _ ↦ ite_eq_right fun h ↦ hl' (Prod.mk.inj h).1
    simp only [h5]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have h6 : conjPart ψ m' c = 0 := Finsupp.notMem_support_iff.mp h
      rw [h6, conjPart, map_zero]
      rfl
  rw [← hr, ← hl]
  exact h2.symm

end SGA.SGA3.ExposeXII
