/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.BigCell
import SGA.Foundations.LinearGroup.CentralTorusNilpotent

/-!
# The centralizer of a torus in a connected linear group is connected

Let `k` be an algebraically closed field, and `Γ` a closed irreducible (connected) subgroup of `GL n k`.

* `Subgroup.isIrreducibleGroup_centralizer_oneParameter`: the centralizer in `Γ` of a one-parameter subgroup of `Γ` is closed and irreducible.
* `Subgroup.isIrreducibleGroup_centralizer_torus`: the centralizer in `Γ` of a torus of `Γ` is closed and irreducible.
* `Subgroup.isNilpotent_centralizer_torus`: the centralizer of a maximal torus is nilpotent.

The proof uses the big cell: the map `cellLevi` sends the open set of the elements of `Γ` with nonzero minors onto the centralizer.
-/

open MvPolynomial Matrix

namespace Subgroup

section Conjugation

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {Γ : Subgroup (GL n k)}

/-- A conjugate of a closed group is closed. -/
lemma IsZariskiClosed.map_conj (hΓ : Γ.IsZariskiClosed) (P : GL n k) : (Γ.map (MulAut.conj P).toMonoidHom).IsZariskiClosed := by
  let Q : n × n → MvPolynomial (n × n) k := fun p ↦ ∑ i, ∑ j, C (((P⁻¹ : GL n k) : Matrix n n k) p.1 i * (P : Matrix n n k) j p.2) * X (i, j)
  have hQ (x : Matrix n n k) : evalMap Q x.coords = (((P⁻¹ : GL n k) : Matrix n n k) * x * (P : Matrix n n k)).coords := funext fun p ↦ by
    change eval _ (∑ i, ∑ j, _) = (((P⁻¹ : GL n k) : Matrix n n k) * x * (P : Matrix n n k)) p.1 p.2
    rw [map_sum, Matrix.mul_apply]
    simp only [map_sum, map_mul, eval_C, eval_X, Matrix.mul_apply, Finset.sum_mul, Matrix.coords]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine Eq.subst (motive := MvPolynomial.IsZariskiClosed) (Set.ext fun z ↦ ?_) (MvPolynomial.IsZariskiClosed.preimage hΓ Q)
  have hz : z = (Matrix.of fun i j ↦ z (i, j) : Matrix n n k).coords := rfl
  rw [Set.mem_preimage, hz, hQ]
  constructor
  · rintro ⟨g, hg, hgz⟩
    refine ⟨P * g * P⁻¹, ⟨g, hg, rfl⟩, fun i j ↦ ?_⟩
    have h1 : (g : Matrix n n k) = ((P⁻¹ : GL n k) : Matrix n n k) * (Matrix.of fun i j ↦ z (i, j)) * (P : Matrix n n k) := Matrix.ext hgz
    rw [Units.val_mul, Units.val_mul, h1]
    have h2 : (P : Matrix n n k) * (((P⁻¹ : GL n k) : Matrix n n k) * (Matrix.of fun i j ↦ z (i, j)) * (P : Matrix n n k)) *
        ((P⁻¹ : GL n k) : Matrix n n k) = Matrix.of fun i j ↦ z (i, j) := by
      calc _ = ((P : Matrix n n k) * ((P⁻¹ : GL n k) : Matrix n n k)) * (Matrix.of fun i j ↦ z (i, j)) *
          ((P : Matrix n n k) * ((P⁻¹ : GL n k) : Matrix n n k)) := by noncomm_ring
        _ = _ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one]
    rw [h2]
    rfl
  · rintro ⟨_, ⟨g, hg, rfl⟩, hgz⟩
    refine ⟨g, hg, fun i j ↦ ?_⟩
    have h1 : ((P * g * P⁻¹ : GL n k) : Matrix n n k) = Matrix.of fun i j ↦ z (i, j) := Matrix.ext hgz
    change (g : Matrix n n k) i j = (((P⁻¹ : GL n k) : Matrix n n k) * (Matrix.of fun i j ↦ z (i, j)) * (P : Matrix n n k)) i j
    rw [← h1, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group

/-- A conjugate of an irreducible group is irreducible. -/
lemma IsIrreducibleGroup.map_conj [IsAlgClosed k] (hΓ : Γ.IsIrreducibleGroup) (P : GL n k) :
    (Γ.map (MulAut.conj P).toMonoidHom).IsIrreducibleGroup := by
  let φ : Γ →* Γ.map (MulAut.conj P).toMonoidHom := (MulAut.conj P).toMonoidHom.subgroupMap Γ
  have hφ : Function.Surjective φ := (MulAut.conj P).toMonoidHom.subgroupMap_surjective Γ
  -- functions on the conjugate are functions on the group
  have hle {f : Γ → k} (hf : f ∈ regularFunctions ((Γ.map (MulAut.conj P).toMonoidHom).subtype.comp φ)) : f ∈ regularFunctions Γ.subtype := by
    have hent (Q R : Matrix n n k) (p : n × n) (ψ : Γ → Matrix n n k) (hψ : ∀ i j, (fun g ↦ ψ g i j) ∈ regularFunctions Γ.subtype) :
        (fun g ↦ (Q * ψ g * R) p.1 p.2) ∈ regularFunctions Γ.subtype := by
      have h1 : (fun g ↦ (Q * ψ g * R) p.1 p.2) = ∑ j, ∑ i, (Q p.1 i * R j p.2) • fun g ↦ ψ g i j := by
        funext g
        rw [Matrix.mul_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1]
      exact sum_mem fun j _ ↦ sum_mem fun i _ ↦ Subalgebra.smul_mem _ (hψ i j) _
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact hent (P : Matrix n n k) ((P⁻¹ : GL n k) : Matrix n n k) p (fun g ↦ ((g : GL n k) : Matrix n n k))
          fun i j ↦ entry_mem_regularFunctions (ρ := Γ.subtype) i j
      · exact hent (P : Matrix n n k) ((P⁻¹ : GL n k) : Matrix n n k) p (fun g ↦ (((g⁻¹ : Γ) : GL n k) : Matrix n n k))
          fun i j ↦ entry_inv_mem_regularFunctions (ρ := Γ.subtype) i j
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add f h _ _ hf hh => exact add_mem hf hh
    | mul f h _ _ hf hh => exact mul_mem hf hh
  intro f hf h hh x _ y _ hfx hhy
  obtain ⟨x, rfl⟩ := hφ x
  obtain ⟨y, rfl⟩ := hφ y
  obtain ⟨z, -, hz, hz'⟩ := hΓ _ (hle (comp_mem_regularFunctions hf φ)) _ (hle (comp_mem_regularFunctions hh φ)) x trivial y trivial hfx hhy
  exact ⟨φ z, trivial, hz, hz'⟩

end Conjugation

section Cell

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {χ : n → ℤ}

/-- The minors as polynomials in the entries. -/
noncomputable def cellBlockPoly (χ : n → ℤ) (k : Type*) [Field k] (a : ℤ) : Matrix n n (MvPolynomial (n × n) k) :=
  fun i j ↦ if a ≤ χ i then (if a ≤ χ j then X (i, j) else 0) else (1 : Matrix n n (MvPolynomial (n × n) k)) i j

lemma map_cellBlockPoly (a : ℤ) (g : Matrix n n k) : (eval g.coords).mapMatrix (cellBlockPoly χ k a) = cellBlock χ a g := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, cellBlockPoly, cellBlock]
  split_ifs
  · exact eval_X _
  · exact map_zero _
  · rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · exact map_one _
    · exact map_zero _

/-- A polynomial in the entries of `cellLevi χ g` is a polynomial in the entries of `g`, divided by a power of the product of the minors. -/
lemma exists_polynomial_cellLevi (P : MvPolynomial (n × n) k) : ∃ (N : ℕ) (F : MvPolynomial (n × n) k), ∀ g : Matrix n n k, cellMinor χ g ≠ 0 →
    eval g.coords F = cellMinor χ g ^ N * eval (cellLevi χ g).coords P := by
  classical
  let Δ : MvPolynomial (n × n) k := ∏ j, (cellBlockPoly χ k (χ j)).det
  have hdet (a : ℤ) (g : Matrix n n k) : eval g.coords (cellBlockPoly χ k a).det = (cellBlock χ a g).det := by
    rw [RingHom.map_det, map_cellBlockPoly]
  have hΔ (g : Matrix n n k) : eval g.coords Δ = cellMinor χ g := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ hdet _ g
  -- the entries
  have hY (p : n × n) : ∃ Y : MvPolynomial (n × n) k, ∀ g : Matrix n n k, cellMinor χ g ≠ 0 → eval g.coords Y = cellMinor χ g * cellLevi χ g p.1 p.2 := by
    by_cases hp : χ p.1 = χ p.2
    · refine ⟨(cellBlockPoly χ k (χ p.2)).adjugate p.1 p.2 * ∏ j ∈ Finset.univ.erase p.2, (cellBlockPoly χ k (χ j)).det, fun g hg ↦ ?_⟩
      have h1 : eval g.coords ((cellBlockPoly χ k (χ p.2)).adjugate p.1 p.2) = (cellBlock χ (χ p.2) g).adjugate p.1 p.2 := by
        have h2 := RingHom.map_adjugate (eval g.coords) (cellBlockPoly χ k (χ p.2))
        rw [map_cellBlockPoly] at h2
        rw [← h2]
        rfl
      have h2 : cellLevi χ g p.1 p.2 = (cellBlock χ (χ p.2) g).det⁻¹ * (cellBlock χ (χ p.2) g).adjugate p.1 p.2 := by
        rw [cellLevi, sameWeight, ite_eq_left hp, cellUpper, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
      have h3 : (cellBlock χ (χ p.2) g).det ≠ 0 := (isUnit_det_cellBlock hg p.2).ne_zero
      have h4 : cellMinor χ g = (cellBlock χ (χ p.2) g).det * ∏ j ∈ Finset.univ.erase p.2, (cellBlock χ (χ j) g).det :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ p.2)).symm
      rw [map_mul, h1, map_prod, h2, h4]
      simp only [hdet]
      field_simp
    · refine ⟨0, fun g _ ↦ ?_⟩
      rw [cellLevi, sameWeight, ite_eq_right hp, map_zero, mul_zero]
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun g _ ↦ by rw [eval_C, eval_C, pow_zero, one_mul]⟩
  | add P Q hP hQ =>
    obtain ⟨N, F, hF⟩ := hP
    obtain ⟨N', F', hF'⟩ := hQ
    refine ⟨N + N', F * Δ ^ N' + F' * Δ ^ N, fun g hg ↦ ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hΔ, hF g hg, hF' g hg, map_add]
    ring
  | mul_X P p hP =>
    obtain ⟨N, F, hF⟩ := hP
    obtain ⟨Y, hY⟩ := hY p
    refine ⟨N + 1, F * Y, fun g hg ↦ ?_⟩
    rw [map_mul, hF g hg, hY g hg, map_mul, eval_X]
    change _ = cellMinor χ g ^ (N + 1) * (_ * cellLevi χ g p.1 p.2)
    ring

/-- For matrices with entries only between equal weights, `cellLevi` is the inverse. -/
lemma cellLevi_eq_of_mul_eq_one {c c' : Matrix n n k} (hc : ∀ i j, χ i ≠ χ j → c i j = 0) (hc' : ∀ i j, χ i ≠ χ j → c' i j = 0) (h : c * c' = 1) :
    cellMinor χ c ≠ 0 ∧ cellLevi χ c = c' := by
  have h1 (a : ℤ) : cellBlock χ a c * cellBlock χ a c' = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : a ≤ χ i
    · rw [← h, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : χ i = χ l
      · rw [cellBlock, cellBlock, ite_eq_left hi, ite_eq_left (hl ▸ hi), ite_eq_left (hl ▸ hi)]
        split_ifs with hj
        · rfl
        · rw [hc' l j fun hlj ↦ hj (hlj ▸ hl ▸ hi)]
      · have h2 : cellBlock χ a c i l = 0 := by
          rw [cellBlock, ite_eq_left hi]
          split_ifs
          · exact hc i l hl
          · rfl
        rw [h2, hc i l hl, zero_mul, zero_mul]
    · have h2 (l : n) : cellBlock χ a c i l = (1 : Matrix n n k) i l := ite_eq_right hi
      simp only [h2, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [cellBlock, ite_eq_right hi, Matrix.one_apply]
  refine ⟨Finset.prod_ne_zero_iff.mpr fun j _ ↦ (isUnit_det_of_right_inverse (h1 _)).ne_zero, ?_⟩
  ext i j
  rw [cellLevi, sameWeight, cellUpper, inv_eq_right_inv (h1 _)]
  split_ifs with hij
  · rw [cellBlock, ite_eq_left hij.ge, ite_eq_left le_rfl]
  · exact (hc' i j hij).symm

end Cell

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {Γ : Subgroup (GL n k)}

/-- Let `Γ` be closed and irreducible, and contain the diagonal matrices with the entries `s ^ χ i`. The subgroup of the elements of `Γ` with entries only
between equal weights is closed and irreducible. -/
lemma isIrreducibleGroup_of_sameWeight (hΓ : Γ.IsZariskiClosed) (hirr : Γ.IsIrreducibleGroup) {χ : n → ℤ}
    (hχ : ∀ s : kˣ, ∃ d ∈ Γ, (d : Matrix n n k) = diagonal fun i ↦ ((s ^ χ i : kˣ) : k)) {Λ : Subgroup (GL n k)}
    (hΛ : ∀ g, g ∈ Λ ↔ g ∈ Γ ∧ ∀ i j, χ i ≠ χ j → (g : Matrix n n k) i j = 0) : Λ.IsZariskiClosed ∧ Λ.IsIrreducibleGroup := by
  have := IsAlgClosed.instInfinite (K := k)
  have hcl : Λ.IsZariskiClosed := hΓ.of_forall (fun p : {p : n × n // χ p.1 ≠ χ p.2} ↦ (X p.1 : MvPolynomial (n × n) k)) fun g ↦ by
    rw [hΛ]
    refine and_congr_right fun _ ↦ ⟨fun h p ↦ ?_, fun h i j hij ↦ ?_⟩
    · rw [eval_X]
      exact h _ _ p.2
    · have h1 := h ⟨(i, j), hij⟩
      rwa [eval_X] at h1
  refine ⟨hcl, fun f hf h hh x _ y _ hfx hhy ↦ ?_⟩
  obtain ⟨P, hP⟩ := exists_polynomial_of_mem_regularFunctions hcl hf
  obtain ⟨Q, hQ⟩ := exists_polynomial_of_mem_regularFunctions hcl hh
  obtain ⟨N, F, hF⟩ := exists_polynomial_cellLevi (χ := χ) P
  obtain ⟨N', F', hF'⟩ := exists_polynomial_cellLevi (χ := χ) Q
  -- polynomials are regular functions
  have hpoly (R : MvPolynomial (n × n) k) : (fun g : Γ ↦ eval ((g : GL n k) : Matrix n n k).coords R) ∈ regularFunctions Γ.subtype := by
    induction R using MvPolynomial.induction_on with
    | C a =>
      simp only [eval_C]
      exact Subalgebra.algebraMap_mem (regularFunctions Γ.subtype) a
    | add R R' h h' =>
      simp only [map_add]
      exact add_mem h h'
    | mul_X R p h =>
      simp only [map_mul, eval_X]
      exact mul_mem h (entry_mem_regularFunctions p.1 p.2)
  have hminor : (fun g : Γ ↦ cellMinor χ ((g : GL n k) : Matrix n n k)) ∈ regularFunctions Γ.subtype := by
    have h1 : (fun g : Γ ↦ cellMinor χ ((g : GL n k) : Matrix n n k)) =
        fun g : Γ ↦ eval ((g : GL n k) : Matrix n n k).coords (∏ j, (cellBlockPoly χ k (χ j)).det) := funext fun g ↦ by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [RingHom.map_det, map_cellBlockPoly]
    rw [h1]
    exact hpoly _
  have key (c : Λ) : cellMinor χ (((c⁻¹ : Λ) : GL n k) : Matrix n n k) ≠ 0 ∧ cellLevi χ (((c⁻¹ : Λ) : GL n k) : Matrix n n k) = ((c : GL n k) : Matrix n n k) := by
    refine cellLevi_eq_of_mul_eq_one ((hΛ _).mp (c⁻¹).2).2 ((hΛ _).mp c.2).2 ?_
    rw [← Units.val_mul, ← coe_mul, inv_mul_cancel]
    rfl
  let ι (c : Λ) : Γ := ⟨(c : GL n k), ((hΛ _).mp c.2).1⟩
  obtain ⟨z, -, hz, hz'⟩ := hirr _ (mul_mem (hpoly F) hminor) _ (hpoly F') (ι x⁻¹) trivial (ι y⁻¹) trivial (by
      change eval _ F * cellMinor χ _ ≠ 0
      refine mul_ne_zero ?_ (key x).1
      rw [hF _ (key x).1, (key x).2, ← hP]
      exact mul_ne_zero (pow_ne_zero _ (key x).1) hfx) (by
      change eval _ F' ≠ 0
      rw [hF' _ (key y).1, (key y).2, ← hQ]
      exact mul_ne_zero (pow_ne_zero _ (key y).1) hhy)
  have hzm : cellMinor χ ((z : GL n k) : Matrix n n k) ≠ 0 := right_ne_zero_of_mul hz
  obtain ⟨c, hcΓ, hc⟩ := cellLevi_mem hΓ hχ z.2 hzm
  have hcΛ : c ∈ Λ := (hΛ c).mpr ⟨hcΓ, fun i j hij ↦ by
    rw [hc, cellLevi, sameWeight, ite_eq_right hij]⟩
  have hz1 : eval ((z : GL n k) : Matrix n n k).coords F ≠ 0 := left_ne_zero_of_mul hz
  refine ⟨⟨c, hcΛ⟩, trivial, ?_, ?_⟩
  · rw [hP]
    change eval (c : Matrix n n k).coords P ≠ 0
    rw [hc]
    rw [hF _ hzm] at hz1
    exact right_ne_zero_of_mul hz1
  · rw [hQ]
    change eval (c : Matrix n n k).coords Q ≠ 0
    rw [hc]
    change eval ((z : GL n k) : Matrix n n k).coords F' ≠ 0 at hz'
    rw [hF' _ hzm] at hz'
    exact right_ne_zero_of_mul hz'

/-- The centralizer of a one-parameter subgroup (given by a basis of eigenvectors) in a closed irreducible group is closed and irreducible. -/
theorem isIrreducibleGroup_centralizer_oneParameter (hΓ : Γ.IsZariskiClosed) (hirr : Γ.IsIrreducibleGroup) (b : Module.Basis n k (n → k)) (χ : n → ℤ)
    (σ : kˣ → GL n k) (hσ : ∀ s i, (σ s : Matrix n n k) *ᵥ b i = ((s ^ χ i : kˣ) : k) • b i) (hσΓ : ∀ s, σ s ∈ Γ) :
    (Γ ⊓ centralizer (Set.range σ)).IsZariskiClosed ∧ (Γ ⊓ centralizer (Set.range σ)).IsIrreducibleGroup := by
  have := IsAlgClosed.instInfinite (K := k)
  -- the matrix of the basis
  let e : (n → k) ≃ₗ[k] (n → k) := b.equivFun.symm
  let P : GL n k :=
    { val := LinearMap.toMatrix' (e : (n → k) →ₗ[k] (n → k))
      inv := LinearMap.toMatrix' (e.symm : (n → k) →ₗ[k] (n → k))
      val_inv := by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
      inv_val := by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id] }
  have hP (i : n) : (P : Matrix n n k) *ᵥ Pi.single i 1 = b i := by
    change LinearMap.toMatrix' (e : (n → k) →ₗ[k] (n → k)) *ᵥ _ = _
    rw [LinearMap.toMatrix'_mulVec]
    change b.equivFun.symm _ = _
    rw [LinearEquiv.symm_apply_eq]
    funext j
    rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have hPinv (i : n) : ((P⁻¹ : GL n k) : Matrix n n k) *ᵥ b i = Pi.single i 1 := by
    rw [← hP i, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have hdiag (s : kˣ) : ((P⁻¹ * σ s * P : GL n k) : Matrix n n k) = diagonal fun i ↦ ((s ^ χ i : kˣ) : k) := by
    refine Matrix.ext_of_mulVec_single fun i ↦ ?_
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hP, hσ, mulVec_smul, hPinv, diagonal_mulVec_single, mul_one]
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  let c := (MulAut.conj P⁻¹).toMonoidHom
  let Γ' := Γ.map c
  let Λ := Γ ⊓ centralizer (Set.range σ)
  have hcapp (g : GL n k) : c g = P⁻¹ * g * P := by
    change P⁻¹ * g * P⁻¹⁻¹ = _
    rw [inv_inv]
  have hΛ' (g : GL n k) : g ∈ Λ.map c ↔ g ∈ Γ' ∧ ∀ i j, χ i ≠ χ j → (g : Matrix n n k) i j = 0 := by
    have hcomm (h : GL n k) : h ∈ centralizer (Set.range σ) ↔ ∀ i j, χ i ≠ χ j → ((c h : GL n k) : Matrix n n k) i j = 0 := by
      have h1 : h ∈ centralizer (Set.range σ) ↔ ∀ s, c (σ s) * c h = c h * c (σ s) := by
        rw [mem_centralizer_iff]
        constructor
        · intro H s
          rw [← map_mul, ← map_mul, H _ ⟨s, rfl⟩]
        · rintro H _ ⟨s, rfl⟩
          have h2 := H s
          rw [← map_mul, ← map_mul] at h2
          exact (MulAut.conj P⁻¹).injective h2
      rw [h1]
      have h2 (s : kˣ) : c (σ s) * c h = c h * c (σ s) ↔ ∀ i j, ((s ^ χ i : kˣ) : k) * ((c h : GL n k) : Matrix n n k) i j =
          ((c h : GL n k) : Matrix n n k) i j * ((s ^ χ j : kˣ) : k) := by
        have h3 : ((c (σ s) : GL n k) : Matrix n n k) = diagonal fun i ↦ ((s ^ χ i : kˣ) : k) := by rw [hcapp, hdiag]
        constructor
        · intro H i j
          have h4 := congrArg Units.val H
          rw [Units.val_mul, Units.val_mul, h3] at h4
          have h5 := congrFun (congrFun h4 i) j
          rwa [diagonal_mul, mul_diagonal] at h5
        · intro H
          refine Units.ext ?_
          rw [Units.val_mul, Units.val_mul, h3]
          ext i j
          rw [diagonal_mul, mul_diagonal]
          exact H i j
      simp only [h2]
      constructor
      · intro H i j hij
        by_contra hne
        -- an element `s` with `s ^ χ i ≠ s ^ χ j`
        have hne' : (χ i - χ j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hij)
        have h3 (s : kˣ) : s ^ (χ i - χ j).natAbs = 1 := by
          have h4 : s ^ χ i = s ^ χ j := Units.ext (mul_right_cancel₀ hne ((H s i j).trans (mul_comm _ _)))
          have h5 : s ^ (χ i - χ j) = 1 := by rw [zpow_sub, h4, mul_inv_cancel]
          rcases Int.natAbs_eq (χ i - χ j) with h6 | h6
          · rwa [h6, zpow_natCast] at h5
          · rwa [h6, zpow_neg, zpow_natCast, inv_eq_one] at h5
        have h4 : (Polynomial.X ^ (χ i - χ j).natAbs - 1 : Polynomial k) = 0 :=
          Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun s hs ↦ by
            have h5 := congrArg Units.val (h3 (Units.mk0 s hs))
            rw [Units.val_pow_eq_pow_val, Units.val_one] at h5
            change s ^ _ = 1 at h5
            change Polynomial.eval s _ = 0
            rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, h5, sub_self])
        exact (Polynomial.monic_X_pow_sub_C (1 : k) hne').ne_zero (by rw [Polynomial.C_1]; exact h4)
      · intro H s i j
        by_cases hij : χ i = χ j
        · rw [hij, mul_comm]
        · rw [H i j hij, mul_zero, zero_mul]
    constructor
    · rintro ⟨h, ⟨hhΓ, hhc⟩, rfl⟩
      exact ⟨⟨h, hhΓ, rfl⟩, (hcomm h).mp hhc⟩
    · rintro ⟨⟨h, hhΓ, rfl⟩, hh⟩
      exact ⟨h, ⟨hhΓ, (hcomm h).mpr hh⟩, rfl⟩
  obtain ⟨h1, h2⟩ := isIrreducibleGroup_of_sameWeight (hΓ.map_conj P⁻¹) (hirr.map_conj P⁻¹) (χ := χ)
    (fun s ↦ ⟨c (σ s), ⟨σ s, hσΓ s, rfl⟩, by rw [hcapp, hdiag]⟩) hΛ'
  have hback : (Λ.map c).map (MulAut.conj P).toMonoidHom = Λ := by
    rw [map_map]
    have h3 : (MulAut.conj P).toMonoidHom.comp c = MonoidHom.id _ := MonoidHom.ext fun g ↦ by
      change P * (P⁻¹ * g * P⁻¹⁻¹) * P⁻¹ = g
      group
    rw [h3, map_id]
  have h3 := h1.map_conj P
  have h4 := h2.map_conj P
  rw [hback] at h3 h4
  exact ⟨h3, h4⟩

/-- **Centralizers of tori are connected**: the centralizer of a torus in a closed irreducible group of matrices over an algebraically closed field is closed
and irreducible. -/
theorem isIrreducibleGroup_centralizer_torus (hΓ : Γ.IsZariskiClosed) (hirr : Γ.IsIrreducibleGroup) {r : ℕ} {τ : (Fin r → kˣ) →* GL n k}
    (hτ : IsTorusHom τ) (hτΓ : ∀ t, τ t ∈ Γ) :
    (Γ ⊓ centralizer (Set.range τ)).IsZariskiClosed ∧ (Γ ⊓ centralizer (Set.range τ)).IsIrreducibleGroup := by
  classical
  obtain ⟨b, χ, hb⟩ := hτ
  let A (s : Finset (Fin r)) : Set (GL n k) := τ '' {t | ∀ c ∉ s, t c = 1}
  have hcommτ (t t' : Fin r → kˣ) : τ t * τ t' = τ t' * τ t := by rw [← map_mul, mul_comm, map_mul]
  have key (s : Finset (Fin r)) : (Γ ⊓ centralizer (A s)).IsZariskiClosed ∧ (Γ ⊓ centralizer (A s)).IsIrreducibleGroup := by
    induction s using Finset.induction_on with
    | empty =>
      have h1 : Γ ⊓ centralizer (A ∅) = Γ := by
        refine inf_eq_left.mpr fun g _ ↦ mem_centralizer_iff.mpr ?_
        rintro _ ⟨t, ht, rfl⟩
        have h2 : t = 1 := funext fun c ↦ ht c (Finset.notMem_empty c)
        rw [h2, map_one, one_mul, mul_one]
      rw [h1]
      exact ⟨hΓ, hirr⟩
    | insert a s ha ih =>
      let σ (z : kˣ) : GL n k := τ (Function.update 1 a z)
      have h1 := isIrreducibleGroup_centralizer_oneParameter ih.1 ih.2 b (fun i ↦ χ i a) σ (fun z i ↦ by rw [hb, torusWeight_update])
        fun z ↦ ⟨hτΓ _, mem_centralizer_iff.mpr (by
          rintro _ ⟨t, -, rfl⟩
          exact hcommτ _ _)⟩
      have h2 : Γ ⊓ centralizer (A s) ⊓ centralizer (Set.range σ) = Γ ⊓ centralizer (A (insert a s)) := by
        rw [inf_assoc]
        congr 1
        refine le_antisymm (fun g hg ↦ mem_centralizer_iff.mpr ?_) (le_inf (centralizer_le ?_) (centralizer_le ?_))
        · rintro _ ⟨t, ht, rfl⟩
          have h3 : t = (Function.update 1 a (t a) : Fin r → kˣ) * Function.update t a 1 := funext fun c ↦ by
            by_cases hc : c = a
            · subst hc
              rw [Pi.mul_apply, Function.update_self, Function.update_self, mul_one]
            · rw [Pi.mul_apply, Function.update_of_ne hc, Function.update_of_ne hc, Pi.one_apply, one_mul]
          have h4 := mem_centralizer_iff.mp hg.2 _ ⟨t a, rfl⟩
          have h5 := mem_centralizer_iff.mp hg.1 (τ (Function.update t a 1)) ⟨_, fun c hc ↦ ?_, rfl⟩
          · rw [h3, map_mul, mul_assoc, h5, ← mul_assoc, h4, mul_assoc]
          · by_cases hca : c = a
            · rw [hca, Function.update_self]
            · rw [Function.update_of_ne hca]
              exact ht c fun h ↦ (Finset.mem_insert.mp h).elim hca hc
        · rintro _ ⟨t, ht, rfl⟩
          exact ⟨t, fun c hc ↦ ht c fun h ↦ hc (Finset.mem_insert_of_mem h), rfl⟩
        · rintro _ ⟨z, rfl⟩
          refine ⟨_, fun c hc ↦ ?_, rfl⟩
          have hca : c ≠ a := fun h ↦ hc (by rw [h]; exact Finset.mem_insert_self a s)
          rw [Function.update_of_ne hca, Pi.one_apply]
      rwa [h2] at h1
  have h1 := key Finset.univ
  have h2 : A Finset.univ = Set.range τ := by
    ext g
    exact ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, fun c hc ↦ (hc (Finset.mem_univ c)).elim, ht⟩⟩
  rwa [h2] at h1

/-- The centralizer of a maximal torus in a closed irreducible group of matrices over an algebraically closed field is nilpotent. "Maximal": every torus of the
group that commutes with the torus is contained in it. -/
theorem isNilpotent_centralizer_torus (hΓ : Γ.IsZariskiClosed) (hirr : Γ.IsIrreducibleGroup) {r : ℕ} {τ : (Fin r → kˣ) →* GL n k}
    (hτ : IsTorusHom τ) (hτΓ : ∀ t, τ t ∈ Γ) (hmax : ∀ {r' : ℕ} (τ' : (Fin r' → kˣ) →* GL n k), IsTorusHom τ' → (∀ t, τ' t ∈ Γ) →
      (∀ t t', Commute (τ t) (τ' t')) → ∀ t', τ' t' ∈ Set.range τ) : Group.IsNilpotent ↥(Γ ⊓ centralizer (Set.range τ)) := by
  obtain ⟨h1, h2⟩ := isIrreducibleGroup_centralizer_torus hΓ hirr hτ hτΓ
  refine isNilpotent_of_central_tori h1 h2 fun τ' hτ' hτ'Γ t' g hg ↦ ?_
  obtain ⟨t, ht⟩ := hmax τ' hτ' (fun t ↦ (hτ'Γ t).1) (fun t t' ↦ mem_centralizer_iff.mp (hτ'Γ t').2 _ ⟨t, rfl⟩) t'
  rw [← ht]
  exact mem_centralizer_iff.mp hg.2 _ ⟨t, rfl⟩

end Subgroup
