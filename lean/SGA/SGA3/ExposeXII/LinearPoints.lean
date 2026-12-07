/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.HopfMatrix
import SGA.Foundations.LinearGroup.TorusFixedLines
import SGA.SGA3.ExposeXI.GroupAlgebraHoms
import SGA.SGA3.ExposeXII.Subtori

/-!
# SGA 3, Exposé XII: the points of an affine algebraic group, as a closed group of matrices

Let `C` be a commutative Hopf algebra of finite type over a field `k`.

* `exists_matrixRep`: the group of `k`-points of `Spec C` is isomorphic to a closed subgroup of `GL N k`.
* `torusChar t`: the character of `ℤ ^ r` defined by a point `t` of `(kˣ) ^ r`.
* `exists_torusHom`: a homomorphism from `D(ℤ ^ r)` to `Spec C` gives a torus of matrices (`IsTorusHom`): it is diagonal in some basis.

These are prerequisites for Borel's theorem (`BorelConjugacy`). They are not numbered in SGA 3.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme GroupPoints

namespace SGA.SGA3.ExposeXII

variable {k : Type u} [Field k] {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- The points of `Spec C` with values in the field. -/
abbrev FieldPoints (k : Type u) [Field k] (C : Type u) [CommRing C] [HopfAlgebra k C] : Type u := ExposeXI.specOver k k ⟶ (specGrp k C).X

/-- The point defined by a map of algebras. -/
noncomputable def algPoint (x : C →ₐ[k] k) : FieldPoints k C := specPt x

lemma exists_algPoint_eq (p : FieldPoints k C) : ∃ x : C →ₐ[k] k, algPoint x = p := exists_specPt_eq p

lemma algPoint_injective : Function.Injective (algPoint (k := k) (C := C)) := fun _ _ h ↦ specPt_injective h

lemma algPoint_mul (x y : C →ₐ[k] k) : algPoint x * algPoint y = algPoint ((pairMap x y).comp (Bialgebra.comulAlgHom k C)) := specPt_mul x y

section Rep

variable {N : ℕ} {a : Matrix (Fin N) (Fin N) C} (ha : ∀ i j, Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j)

include ha in
lemma pairMap_comul_apply (x y : C →ₐ[k] k) (i j : Fin N) : ((pairMap x y).comp (Bialgebra.comulAlgHom k C)) (a i j) = ∑ l, x (a i l) * y (a l j) := by
  rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ha, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

include ha in
/-- The matrix of a point. The matrix `a` generates `C` and satisfies `Δ(a i j) = ∑ l, a i l ⊗ a l j`. -/
theorem exists_matrixHom (hc : ∀ i j, Coalgebra.counit (R := k) (a i j) = if i = j then 1 else 0)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin N × Fin N ↦ a p.1 p.2) = ⊤) :
    ∃ ρ : FieldPoints k C →* GL (Fin N) k, (∀ (x : C →ₐ[k] k) (i j : Fin N), (ρ (algPoint x) : Matrix (Fin N) (Fin N) k) i j = x (a i j)) ∧
      Function.Injective ρ ∧ ρ.range.IsZariskiClosed := by
  have hext {x y : C →ₐ[k] k} (h : ∀ i j, x (a i j) = y (a i j)) : x = y := by
    refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro _ ⟨p, rfl⟩
    exact h p.1 p.2
  -- the unit
  have hone : algPoint (Bialgebra.counitAlgHom k C) = 1 := by
    have h1 : algPoint (Bialgebra.counitAlgHom k C) * algPoint (Bialgebra.counitAlgHom k C) = algPoint (Bialgebra.counitAlgHom k C) := by
      rw [algPoint_mul]
      congr 1
      refine hext fun i j ↦ ?_
      rw [pairMap_comul_apply ha]
      simp [hc]
    exact mul_eq_left.mp h1
  let r (p : FieldPoints k C) : Matrix (Fin N) (Fin N) k := fun i j ↦ (exists_algPoint_eq p).choose (a i j)
  have hr (x : C →ₐ[k] k) (i j : Fin N) : r (algPoint x) i j = x (a i j) := by
    have h1 := algPoint_injective (exists_algPoint_eq (algPoint x)).choose_spec
    change (exists_algPoint_eq (algPoint x)).choose (a i j) = _
    rw [h1]
  let r' : FieldPoints k C →* Matrix (Fin N) (Fin N) k :=
    { toFun := r
      map_one' := by
        rw [← hone]
        ext i j
        rw [hr, Bialgebra.counitAlgHom_apply, hc, Matrix.one_apply]
      map_mul' := fun p q ↦ by
        obtain ⟨x, rfl⟩ := exists_algPoint_eq p
        obtain ⟨y, rfl⟩ := exists_algPoint_eq q
        ext i j
        rw [algPoint_mul, hr, pairMap_comul_apply ha, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hr, hr] }
  have hρ (x : C →ₐ[k] k) (i j : Fin N) : (r'.toHomUnits (algPoint x) : Matrix (Fin N) (Fin N) k) i j = x (a i j) := hr x i j
  refine ⟨r'.toHomUnits, hρ, fun p q hpq ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := exists_algPoint_eq p
    obtain ⟨y, rfl⟩ := exists_algPoint_eq q
    congr 1
    refine hext fun i j ↦ ?_
    rw [← hρ, ← hρ, hpq]
  · -- the image is the set of zeros of the relations between the entries of `a`
    let A : MvPolynomial (Fin N × Fin N) k →ₐ[k] C := MvPolynomial.aeval fun p ↦ a p.1 p.2
    have hA : Function.Surjective A := by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hgen]
    have hclosed := MvPolynomial.isZariskiClosed_setOf_forall fun f : RingHom.ker A ↦ (f : MvPolynomial (Fin N × Fin N) k)
    refine Eq.subst (motive := MvPolynomial.IsZariskiClosed) (Set.ext fun z ↦ Iff.symm ?_) hclosed
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, hgz⟩ f
      obtain ⟨x, rfl⟩ := exists_algPoint_eq p
      have h1 : z = fun p ↦ x (a p.1 p.2) := funext fun p ↦ (hgz p.1 p.2).symm.trans (hρ x p.1 p.2)
      have h2 : MvPolynomial.aeval (R := k) z = x.comp A := MvPolynomial.algHom_ext fun p ↦ by
        rw [MvPolynomial.aeval_X, AlgHom.comp_apply, MvPolynomial.aeval_X, h1]
      have h3 : MvPolynomial.aeval (R := k) z (f : MvPolynomial (Fin N × Fin N) k) = 0 := by
        rw [h2, AlgHom.comp_apply, show A f = 0 from f.2, map_zero]
      rwa [MvPolynomial.aeval_eq_eval] at h3
    · intro hz
      have hz' (f : MvPolynomial (Fin N × Fin N) k) (hf : f ∈ RingHom.ker A) : MvPolynomial.aeval (R := k) z f = 0 := by
        rw [MvPolynomial.aeval_eq_eval]
        exact hz ⟨f, hf⟩
      let x : C →ₐ[k] k := (Ideal.Quotient.liftₐ (RingHom.ker A) (MvPolynomial.aeval (R := k) z) hz').comp
        (Ideal.quotientKerAlgEquivOfSurjective hA).symm.toAlgHom
      have hx (p : Fin N × Fin N) : x (a p.1 p.2) = z p := by
        have h1 : A (MvPolynomial.X p) = a p.1 p.2 := MvPolynomial.aeval_X _ _
        have h2 : (Ideal.quotientKerAlgEquivOfSurjective hA).symm (A (MvPolynomial.X p)) = Ideal.Quotient.mk _ (MvPolynomial.X p) := by
          rw [AlgEquiv.symm_apply_eq]
          rfl
        rw [← h1]
        change (Ideal.Quotient.liftₐ (RingHom.ker A) (MvPolynomial.aeval (R := k) z) hz') ((Ideal.quotientKerAlgEquivOfSurjective hA).symm _) = _
        rw [h2]
        exact MvPolynomial.aeval_X _ _
      exact ⟨_, ⟨algPoint x, rfl⟩, fun i j ↦ (hρ x i j).trans (hx (i, j))⟩

end Rep

section Torus

variable {r : ℕ}

/-- The character of `ℤ ^ r` defined by a point of the torus `(kˣ) ^ r`. -/
def torusChar (t : Fin r → kˣ) : TorusChar.{u} r →* kˣ where
  toFun m := torusWeight t fun c ↦ m.toAdd ⟨c⟩
  map_one' := by simp [torusWeight]
  map_mul' m m' := by simp [torusWeight, _root_.zpow_add, Finset.prod_mul_distrib]

lemma torusChar_mul (t t' : Fin r → kˣ) (m : TorusChar.{u} r) : torusChar (t * t') m = torusChar t m * torusChar t' m := torusWeight_mul t t' _

/-- The point of the group algebra defined by a point of the torus. -/
noncomputable def torusEval (t : Fin r → kˣ) : MonoidAlgebra k (TorusChar.{u} r) →ₐ[k] k :=
  evalChar (AlgHom.id k k) ((Units.coeHom k).comp (torusChar t))

lemma torusEval_single (t : Fin r → kˣ) (m : TorusChar.{u} r) (c : k) : torusEval t (MonoidAlgebra.single m c) = c * (torusChar t m : k) :=
  evalChar_single _ _ _ _

lemma torusEval_eq_sum (t : Fin r → kˣ) (x : MonoidAlgebra k (TorusChar.{u} r)) (F : Finset (TorusChar.{u} r)) (hF : x.coeff.support ⊆ F) :
    torusEval t x = ∑ m ∈ F, x.coeff m * (torusChar t m : k) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum_of_support_subset _ hF _ fun m _ ↦ MonoidAlgebra.single_zero m, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ torusEval_single t m _

/-- A homomorphism from a torus `D(ℤ ^ r)` to `Spec C` is diagonal in some basis. Let `ρ` be the homomorphism of `exists_matrixHom`, and `ψ : C → k[ℤ ^ r]`
the map of algebras of the homomorphism. -/
theorem exists_torusHom {N : ℕ} {a : Matrix (Fin N) (Fin N) C} (ha : ∀ i j, Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j) (ρ : FieldPoints k C →* GL (Fin N) k)
    (hρ : ∀ (x : C →ₐ[k] k) (i j : Fin N), (ρ (algPoint x) : Matrix (Fin N) (Fin N) k) i j = x (a i j))
    (ψ : C →ₐ[k] MonoidAlgebra k (TorusChar.{u} r)) (hψ : IsGroupAlgHom ψ) :
    ∃ τ : (Fin r → kˣ) →* GL (Fin N) k, IsTorusHom τ ∧ ∀ t, τ t = ρ (algPoint ((torusEval t).comp ψ)) := by
  classical
  -- the projections to the spaces of weights
  let P (m : TorusChar.{u} r) : Matrix (Fin N) (Fin N) k := fun i j ↦ (ψ (a i j)).coeff m
  have hP (m m' : TorusChar.{u} r) : P m * P m' = if m = m' then P m else 0 := by
    ext i j
    have h1 := congrArg (fun z : C →ₐ[k] MonoidAlgebra k (TorusChar.{u} r × TorusChar.{u} r) ↦ (z (a i j)).coeff (m, m')) hψ
    have h2 : ((mapChar (R := k) k (diagChar (TorusChar.{u} r))) (ψ (a i j))).coeff (m, m') = if m = m' then (ψ (a i j)).coeff m else 0 :=
      MonoidAlgebra.coeff_mapDomain_diag (ψ (a i j)) m m'
    have h3 := h2.symm.trans h1
    rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ha, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h3
    have h4 : (P m * P m') i j = if m = m' then (ψ (a i j)).coeff m else 0 := by
      rw [h3, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine Eq.symm ((congrArg (fun z : MonoidAlgebra k (TorusChar.{u} r × TorusChar.{u} r) ↦ z.coeff (m, m'))
        (Algebra.TensorProduct.lift_tmul _ _ _ _ _)).trans ?_)
      exact MonoidAlgebra.coeff_mapDomain_inl_mul_mapDomain_inr (ψ (a i l)) (ψ (a l j)) m m'
    rw [h4]
    split_ifs <;> rfl
  let F : Finset (TorusChar.{u} r) := Finset.univ.biUnion fun p : Fin N × Fin N ↦ (ψ (a p.1 p.2)).coeff.support
  have hF (i j : Fin N) : (ψ (a i j)).coeff.support ⊆ F := Finset.subset_biUnion_of_mem (fun p : Fin N × Fin N ↦ (ψ (a p.1 p.2)).coeff.support)
    (Finset.mem_univ (i, j))
  have hmat (t : Fin r → kˣ) : (ρ (algPoint ((torusEval t).comp ψ)) : Matrix (Fin N) (Fin N) k) = ∑ m ∈ F, (torusChar t m : k) • P m := by
    ext i j
    rw [hρ, AlgHom.comp_apply, torusEval_eq_sum t _ F (hF i j), Matrix.sum_apply]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hPF (m : TorusChar.{u} r) (hm : m ∉ F) : P m = 0 := by
    ext i j
    by_contra hne
    exact hm (hF i j (Finsupp.mem_support_iff.mpr hne))
  let τ : (Fin r → kˣ) →* GL (Fin N) k := MonoidHom.mk' (fun t ↦ ρ (algPoint ((torusEval t).comp ψ))) fun t t' ↦ Units.ext (by
    rw [Units.val_mul, hmat, hmat, hmat, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem m hm fun m' _ hm' ↦ by
      rw [smul_mul_smul_comm, hP, ite_eq_right hm'.symm, smul_zero], smul_mul_smul_comm, hP, ite_eq_left rfl, torusChar_mul, Units.val_mul])
  have hτ (t : Fin r → kˣ) : (τ t : Matrix (Fin N) (Fin N) k) = ∑ m ∈ F, (torusChar t m : k) • P m := hmat t
  have hsum : ∑ m ∈ F, P m = 1 := by
    have h1 := hτ 1
    rw [map_one, Units.val_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h2 : torusChar (1 : Fin r → kˣ) m = 1 := by
      change torusWeight _ _ = _
      simp [torusWeight]
    rw [h2, Units.val_one, one_smul]
  -- a basis of weight vectors
  let A : Set (Fin N → k) := {v | ∃ m, P m *ᵥ v = v}
  have hA : ⊤ ≤ Submodule.span k A := fun v _ ↦ by
    have h1 : v = ∑ m ∈ F, P m *ᵥ v := by
      conv_lhs => rw [← one_mulVec v, ← hsum, sum_mulVec]
    rw [h1]
    refine sum_mem fun m _ ↦ Submodule.subset_span ⟨m, ?_⟩
    rw [mulVec_mulVec, hP, ite_eq_left rfl]
  let b₀ := Module.Basis.ofSpan hA
  let b := b₀.reindex (b₀.indexEquiv (Pi.basisFun k (Fin N)))
  have hb (i : Fin N) : b i ∈ A := by
    have h1 : b i = b₀ ((b₀.indexEquiv (Pi.basisFun k (Fin N))).symm i) := Module.Basis.reindex_apply _ _ _
    rw [h1]
    exact Module.Basis.ofSpan_subset hA ⟨_, rfl⟩
  choose χ hχ using hb
  refine ⟨τ, ⟨b, fun i c ↦ (χ i).toAdd ⟨c⟩, fun t i ↦ ?_⟩, fun t ↦ rfl⟩
  change _ = (torusChar t (χ i) : k) • b i
  have h1 (m : TorusChar.{u} r) : P m *ᵥ b i = if m = χ i then b i else 0 := by
    conv_lhs => rw [← hχ i]
    rw [mulVec_mulVec, hP]
    split_ifs with h
    · rw [h, hχ]
    · rw [zero_mulVec]
  rw [hτ, sum_mulVec]
  by_cases hm : χ i ∈ F
  · rw [Finset.sum_eq_single_of_mem (χ i) hm fun m _ hne ↦ by rw [smul_mulVec, h1, ite_eq_right hne, smul_zero], smul_mulVec, h1, ite_eq_left rfl]
  · have h2 : b i = 0 := by rw [← hχ i, hPF _ hm, zero_mulVec]
    exact (b.ne_zero i h2).elim

end Torus

end SGA.SGA3.ExposeXII
