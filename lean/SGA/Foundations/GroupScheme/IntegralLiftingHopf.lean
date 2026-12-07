/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.IntegralLifting
import SGA.Foundations.GroupScheme.InvariantIntegralCohomology

/-!
# Infinitesimal lifting of homomorphisms from a group with an invariant integral

Let `A` be a commutative Hopf algebra over `R` with an invariant integral, let `H = Spec A`, and let `F` be a functor from
`R`-algebras to groups which sends fibre products of rings to fibre products (`GroupPoints.IsGluing`). A point `u ∈ F(A)` is a
homomorphism `H ⟶ F` if `Δ(u) = i₁(u) i₂(u)` in `F(A ⊗ A)` (`GroupPoints.IsHomPoint`). Let `J` be a nilpotent ideal of `R`.

* `exists_conj_of_sq_eq_zero`: if `J ^ 2 = 0`, two homomorphisms which are equal modulo `J` are conjugate by a point of `F(R)`
  which is trivial modulo `J` (SGA 3 IX 3.2).
* `exists_conj_of_pow_eq_zero`: if `F` is smooth, two homomorphisms which are conjugate modulo `J` are conjugate, by a lifting of
  the given point of `F(R / J)` (SGA 3 IX 3.3).
* `eq_of_central`: two homomorphisms which are equal modulo `J` are equal if one of them is central (SGA 3 IX 3.4).
* `exists_hom_of_pow_eq_zero`: if `F` is smooth, every homomorphism modulo `J` lifts to a homomorphism (SGA 3 IX 3.6).

## References

* SGA 3, Exposé IX, 3.2–3.6.
-/

universe u

open CategoryTheory TensorProduct

namespace GroupPoints

variable {R : Type u} [CommRing R] (F : CommAlgCat.{u} R ⥤ GrpCat.{u})

section Reduction

variable {C D : Type u} [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] (𝔞 𝔟 𝔠 : Ideal R)

/-- A map `C → D` modulo an ideal. -/
def redLin (f : D →ₗ[R] C) : (D ⧸ extIdeal 𝔞 D) →ₗ[R] C ⧸ extIdeal 𝔞 C :=
  ((extIdeal 𝔞 D).restrictScalars R).mapQ ((extIdeal 𝔞 C).restrictScalars R) f fun d hd ↦ IsAverage.apply_mem d hd

lemma redLin_mk (f : D →ₗ[R] C) (d : D) : redLin 𝔞 f (red 𝔞 D d) = red 𝔞 C (f d) := rfl

lemma redMap_red (φ : C →ₐ[R] D) (c : C) : redMap 𝔞 φ (red 𝔞 C c) = red 𝔞 D (φ c) := rfl

lemma redMap_comp_redMap {E : Type u} [CommRing E] [Algebra R E] (φ : C →ₐ[R] D) (ψ : D →ₐ[R] E) :
    (redMap 𝔞 ψ).comp (redMap 𝔞 φ) = redMap 𝔞 (ψ.comp φ) := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

lemma IsAverage.reduction {γ : C →ₐ[R] D} {I : D →ₗ[R] C} (h : IsAverage γ I) :
    IsAverage (redMap 𝔞 γ) (redLin 𝔞 I) where
  apply_one := congrArg (red 𝔞 C) h.apply_one
  apply_mul c d := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact congrArg (red 𝔞 C) (h.apply_mul c d)

variable {𝔞 𝔟 𝔠}

variable (D) in
/-- The map `D / 𝔟 D → D / 𝔠 D`, for `𝔟 ≤ 𝔠`. -/
def trans (h : 𝔟 ≤ 𝔠) : (D ⧸ extIdeal 𝔟 D) →ₐ[R] D ⧸ extIdeal 𝔠 D :=
  Ideal.Quotient.factorₐ R (Ideal.map_mono h)

lemma trans_comp_red (h : 𝔟 ≤ 𝔠) : (trans D h).comp (red 𝔟 D) = red 𝔠 D := rfl

lemma trans_surjective (h : 𝔟 ≤ 𝔠) : Function.Surjective (trans D h) := fun x ↦ by
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨red 𝔟 D d, rfl⟩

lemma trans_comp_redMap (h : 𝔟 ≤ 𝔠) (φ : C →ₐ[R] D) :
    (trans D h).comp (redMap 𝔟 φ) = (redMap 𝔠 φ).comp (trans C h) := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

variable (D 𝔟 𝔠) in
/-- The map `D / 𝔠 D → (D / 𝔟 D) / 𝔠 (D / 𝔟 D)`. -/
def up : (D ⧸ extIdeal 𝔠 D) →ₐ[R] (D ⧸ extIdeal 𝔟 D) ⧸ extIdeal 𝔠 (D ⧸ extIdeal 𝔟 D) :=
  redMap 𝔠 (red 𝔟 D)

lemma up_comp_trans (h : 𝔟 ≤ 𝔠) : (up D 𝔟 𝔠).comp (trans D h) = red 𝔠 (D ⧸ extIdeal 𝔟 D) := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

variable (D) in
/-- The map `(D / 𝔟 D) / 𝔞 (D / 𝔟 D) → D / 𝔠 D`, for `𝔟 ≤ 𝔠` and `𝔞 ≤ 𝔠`. -/
def down (h : 𝔟 ≤ 𝔠) (h' : 𝔞 ≤ 𝔠) : ((D ⧸ extIdeal 𝔟 D) ⧸ extIdeal 𝔞 (D ⧸ extIdeal 𝔟 D)) →ₐ[R] D ⧸ extIdeal 𝔠 D :=
  Ideal.Quotient.liftₐ _ (trans D h) fun x hx ↦ by
    have hle : extIdeal 𝔞 (D ⧸ extIdeal 𝔟 D) ≤ RingHom.ker (trans D h) := by
      refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
      change trans D h (algebraMap R _ a) = 0
      rw [AlgHom.commutes]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (h' ha))
    exact hle hx

lemma down_comp_red (h : 𝔟 ≤ 𝔠) (h' : 𝔞 ≤ 𝔠) : (down D h h').comp (red 𝔞 (D ⧸ extIdeal 𝔟 D)) = trans D h := rfl

/-- The kernel of `D / 𝔟 D → D / 𝔞 D` has square zero if `𝔞 ^ 2 ⊆ 𝔟`. -/
lemma ker_trans_sq (h : 𝔟 ≤ 𝔞) (h2 : 𝔞 * 𝔞 ≤ 𝔟) : RingHom.ker (trans D h) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx' : x ∈ extIdeal 𝔞 D := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hy' : y ∈ extIdeal 𝔞 D := Ideal.Quotient.eq_zero_iff_mem.mp hy
  rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have h3 : x * y ∈ extIdeal 𝔞 D * extIdeal 𝔞 D := Ideal.mul_mem_mul hx' hy'
  rw [← Ideal.map_mul] at h3
  exact Ideal.map_mono h2 h3

lemma trans_comp_trans (h : 𝔟 ≤ 𝔞) (h' : 𝔞 ≤ 𝔠) : (trans D h').comp (trans D h) = trans D (h.trans h') := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

lemma trans_self (h : 𝔟 ≤ 𝔟) : trans D h = AlgHom.id R _ := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- An ideal between a power of `J` and `J`. -/
lemma sup_pow_mul_le {J : Ideal R} {k : ℕ} (h : J ^ (k + 2) ≤ 𝔟) :
    (𝔟 ⊔ J ^ (k + 1)) * (𝔟 ⊔ J ^ (k + 1)) ≤ 𝔟 := by
  rw [Ideal.sup_mul, sup_le_iff]
  refine ⟨Ideal.mul_le_left, ?_⟩
  rw [Ideal.mul_sup, sup_le_iff]
  refine ⟨Ideal.mul_le_right, ?_⟩
  rw [← pow_add]
  exact (Ideal.pow_le_pow_right (by omega)).trans h

end Reduction

/-- The functor `F` is smooth: points lift along surjections of rings with a kernel of square zero. -/
def IsSmoothPoints : Prop :=
  ∀ ⦃C D : Type u⦄ [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] (φ : C →ₐ[R] D), Function.Surjective φ →
    RingHom.ker φ ^ 2 = ⊥ → Function.Surjective (pt F φ)

section Hopf

open Algebra.TensorProduct

variable {A : Type u} [CommRing A] [HopfAlgebra R A]

/-- A point `u ∈ F(A)` is a homomorphism from `Spec A` modulo the ideal `𝔟`, if `Δ(u) = i₁(u) i₂(u)`. -/
def IsHomPoint (𝔟 : Ideal R) (u : Pt F (A ⧸ extIdeal 𝔟 A)) : Prop :=
  pt F (redMap 𝔟 (Bialgebra.comulAlgHom R A)) u =
    pt F (redMap 𝔟 (includeLeft : A →ₐ[R] A ⊗[R] A)) u * pt F (redMap 𝔟 (includeRight : A →ₐ[R] A ⊗[R] A)) u

/-- The average over the second factor of `Spec B × Spec A`. -/
noncomputable def avgSnd (I : A →ₗ[R] R) (B : Type u) [CommRing B] [Algebra R B] : B ⊗[R] A →ₗ[R] B :=
  (TensorProduct.rid R B).toLinearMap ∘ₗ I.lTensor B

@[simp]
lemma avgSnd_tmul (I : A →ₗ[R] R) {B : Type u} [CommRing B] [Algebra R B] (b : B) (a : A) :
    avgSnd I B (b ⊗ₜ a) = I a • b := rfl

variable {I : A →ₗ[R] R} (hI : IsInvariantIntegral I)
include hI

lemma isAverage_ofId : IsAverage (Algebra.ofId R A) I where
  apply_one := hI.apply_one
  apply_mul r a := by
    rw [Algebra.ofId_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]

lemma isAverage_avgSnd (B : Type u) [CommRing B] [Algebra R B] :
    IsAverage (includeLeft : B →ₐ[R] B ⊗[R] A) (avgSnd I B) where
  apply_one := by rw [Algebra.TensorProduct.one_def, avgSnd_tmul, hI.apply_one, one_smul]
  apply_mul b z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul x y => simp

lemma avgSnd_comul (a : A) : avgSnd I A (Coalgebra.comul (R := R) a) = algebraMap R A (I a) := by
  have e (z : A ⊗[R] A) : avgSnd I A z = TensorProduct.lid R A (I.rTensor A (TensorProduct.comm R A A z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  rw [e, hI.left, TensorProduct.lid_tmul, Algebra.algebraMap_eq_smul_one]

/-- The multiplication of `Spec A` on the first two factors, `(x, y, z) ↦ (x y, z)`. -/
noncomputable def mulFst : A ⊗[R] A →ₐ[R] (A ⊗[R] A) ⊗[R] A :=
  Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R A)

/-- The multiplication of `Spec A` on the last two factors, `(x, y, z) ↦ (x, y z)`. -/
noncomputable def mulSnd : A ⊗[R] A →ₐ[R] (A ⊗[R] A) ⊗[R] A :=
  (Algebra.TensorProduct.assoc R R R A A A).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R A) (Bialgebra.comulAlgHom R A))

/-- The projection `(x, y, z) ↦ (y, z)`. -/
noncomputable def projSnd : A ⊗[R] A →ₐ[R] (A ⊗[R] A) ⊗[R] A :=
  (Algebra.TensorProduct.assoc R R R A A A).symm.toAlgHom.comp includeRight

omit hI in
lemma mulFst_tmul (a b : A) : mulFst (R := R) (a ⊗ₜ b) = Coalgebra.comul (R := R) a ⊗ₜ b := rfl

omit hI in
lemma mulSnd_tmul (a b : A) : mulSnd (R := R) (a ⊗ₜ b) =
    (TensorProduct.assoc R A A A).symm (a ⊗ₜ Coalgebra.comul (R := R) b) := rfl

omit hI in
lemma projSnd_tmul (a b : A) : projSnd (R := R) (a ⊗ₜ b) = (1 ⊗ₜ a) ⊗ₜ b := rfl

variable {F} (hF : IsGluing F) {J : Ideal R}
include hF

/-- One step of the proof of SGA 3 IX 3.2–3.4. Let `𝔞 ^ 2 ⊆ 𝔟`. Two homomorphisms modulo `𝔟` which are equal modulo `𝔞` are
conjugate by a point which is trivial modulo `𝔞`. -/
theorem exists_conj_step {𝔞 𝔟 : Ideal R} (h : 𝔟 ≤ 𝔞) (h2 : 𝔞 * 𝔞 ≤ 𝔟) {u v : Pt F (A ⧸ extIdeal 𝔟 A)}
    (hu : IsHomPoint F 𝔟 u) (hv : IsHomPoint F 𝔟 v) (huv : pt F (trans A h) u = pt F (trans A h) v) :
    ∃ g : Pt F (R ⧸ extIdeal 𝔟 R), pt F (trans R h) g = 1 ∧
      v = pt F (redMap 𝔟 (Algebra.ofId R A)) g * u * (pt F (redMap 𝔟 (Algebra.ofId R A)) g)⁻¹ := by
  have key := exists_conj_of_avg (𝔞 := 𝔞) (γ := redMap 𝔟 (Algebra.ofId R A))
    (i₁ := redMap 𝔟 (includeLeft : A →ₐ[R] A ⊗[R] A)) (i₂ := redMap 𝔟 (includeRight : A →ₐ[R] A ⊗[R] A))
    (δ := redMap 𝔟 (Bialgebra.comulAlgHom R A)) (I := redLin 𝔟 I) (I₂ := redLin 𝔟 (avgSnd I A)) hF
    ((isAverage_ofId hI).reduction 𝔟) ((isAverage_avgSnd hI A).reduction 𝔟)
    (by rw [redMap_comp_redMap, redMap_comp_redMap]; congr 1; exact Subsingleton.elim _ _)
    (by rw [redMap_comp_redMap, redMap_comp_redMap]; congr 1; exact Subsingleton.elim _ _)
    (fun d ↦ by
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
      exact congrArg (red 𝔟 A) (avgSnd_comul hI d))
    (fun d ↦ by
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
      exact congrArg (red 𝔟 A) ((avgSnd_tmul I 1 d).trans (Algebra.algebraMap_eq_smul_one _).symm))
    (fun a ha b hb ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (h2 (Ideal.mul_mem_mul ha hb))))
    hu hv (by rw [← up_comp_trans h, ← pt_pt, ← pt_pt, huv])
  obtain ⟨g, hg, hgv⟩ := key
  refine ⟨g, ?_, hgv⟩
  rw [← down_comp_red h le_rfl, ← pt_pt, mem_infKer.mp hg, map_one]

/-- One step of the proof of SGA 3 IX 3.6. Let `𝔞 ^ 2 ⊆ 𝔟`. A point modulo `𝔟` which is a homomorphism modulo `𝔞` is congruent
modulo `𝔞` to a homomorphism modulo `𝔟`. -/
theorem exists_hom_step {𝔞 𝔟 : Ideal R} (h : 𝔟 ≤ 𝔞) (h2 : 𝔞 * 𝔞 ≤ 𝔟) {w : Pt F (A ⧸ extIdeal 𝔟 A)}
    (hw : IsHomPoint F 𝔞 (pt F (trans A h) w)) :
    ∃ u : Pt F (A ⧸ extIdeal 𝔟 A), pt F (trans A h) u = pt F (trans A h) w ∧ IsHomPoint F 𝔟 u := by
  have hw' : pt F (trans (A ⊗[R] A) h) (pt F (redMap 𝔟 (Bialgebra.comulAlgHom R A)) w) =
      pt F (trans (A ⊗[R] A) h) (pt F (redMap 𝔟 (includeLeft : A →ₐ[R] A ⊗[R] A)) w *
        pt F (redMap 𝔟 (includeRight : A →ₐ[R] A ⊗[R] A)) w) := by
    rw [map_mul, pt_pt, pt_pt, pt_pt, trans_comp_redMap, trans_comp_redMap, trans_comp_redMap, ← pt_pt, ← pt_pt, ← pt_pt]
    exact hw
  have key := exists_hom_of_avg (𝔞 := 𝔞) (w := w)
    (i₁ := redMap 𝔟 (includeLeft : A →ₐ[R] A ⊗[R] A)) (i₂ := redMap 𝔟 (includeRight : A →ₐ[R] A ⊗[R] A))
    (δ := redMap 𝔟 (Bialgebra.comulAlgHom R A)) (I₂ := redLin 𝔟 (avgSnd I A))
    (p₁₂ := redMap 𝔟 (includeLeft : A ⊗[R] A →ₐ[R] (A ⊗[R] A) ⊗[R] A)) (q₁₂ := redMap 𝔟 mulFst)
    (p₂₃ := redMap 𝔟 projSnd) (q₂₃ := redMap 𝔟 mulSnd) (I₃ := redLin 𝔟 (avgSnd I (A ⊗[R] A))) hF
    ((isAverage_avgSnd hI A).reduction 𝔟) ((isAverage_avgSnd hI (A ⊗[R] A)).reduction 𝔟)
    (by
      rw [redMap_comp_redMap, redMap_comp_redMap]
      congr 1)
    (by
      rw [redMap_comp_redMap, redMap_comp_redMap]
      congr 1
      refine AlgHom.ext fun a ↦ ?_
      change mulFst (R := R) ((1 : A) ⊗ₜ a) = projSnd (R := R) ((1 : A) ⊗ₜ a)
      rw [mulFst_tmul, projSnd_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def])
    (by
      rw [redMap_comp_redMap, redMap_comp_redMap]
      congr 1
      refine AlgHom.ext fun a ↦ ?_
      change mulSnd (R := R) (a ⊗ₜ (1 : A)) = (a ⊗ₜ (1 : A)) ⊗ₜ (1 : A)
      rw [mulSnd_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.assoc_symm_tmul])
    (by
      rw [redMap_comp_redMap, redMap_comp_redMap]
      congr 1)
    (by
      rw [redMap_comp_redMap, redMap_comp_redMap]
      congr 1)
    (by
      rw [redMap_comp_redMap, redMap_comp_redMap]
      congr 1
      refine AlgHom.ext fun a ↦ ?_
      have hm (z : A ⊗[R] A) : mulFst (R := R) z = (Coalgebra.comul (R := R) (A := A)).rTensor A z := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y => rfl
      have hm' (z : A ⊗[R] A) : mulSnd (R := R) z =
          (TensorProduct.assoc R A A A).symm ((Coalgebra.comul (R := R) (A := A)).lTensor A z) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x y => rfl
      change mulFst (R := R) (Coalgebra.comul (R := R) a) = mulSnd (R := R) (Coalgebra.comul (R := R) a)
      rw [hm, hm', LinearEquiv.eq_symm_apply, Coalgebra.coassoc_apply])
    (fun z ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine congrArg (red 𝔟 (A ⊗[R] A)) (?_ : avgSnd I (A ⊗[R] A) (mulFst (R := R) z) =
        Bialgebra.comulAlgHom R A (avgSnd I A z))
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        rw [mulFst_tmul, avgSnd_tmul, avgSnd_tmul, map_smul]
        rfl)
    (fun z ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine congrArg (red 𝔟 (A ⊗[R] A)) (?_ : avgSnd I (A ⊗[R] A) (projSnd (R := R) z) =
        (includeRight : A →ₐ[R] A ⊗[R] A) (avgSnd I A z))
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        rw [projSnd_tmul, avgSnd_tmul, avgSnd_tmul, map_smul]
        rfl)
    (fun z ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine congrArg (red 𝔟 (A ⊗[R] A)) (?_ : avgSnd I (A ⊗[R] A) (mulSnd (R := R) z) =
        (includeLeft : A →ₐ[R] A ⊗[R] A) (avgSnd I A z))
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        have e (t : A ⊗[R] A) : avgSnd I (A ⊗[R] A) ((TensorProduct.assoc R A A A).symm (x ⊗ₜ t)) =
            x ⊗ₜ avgSnd I A t := by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
          | tmul u v => rw [TensorProduct.assoc_symm_tmul, avgSnd_tmul, avgSnd_tmul, tmul_smul]
        rw [mulSnd_tmul, e, avgSnd_comul hI, avgSnd_tmul, map_smul, Algebra.algebraMap_eq_smul_one, tmul_smul]
        rfl)
    (fun a ha b hb ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (h2 (Ideal.mul_mem_mul ha hb))))
    (by rw [← up_comp_trans h, ← pt_pt, ← pt_pt, hw'])
  obtain ⟨u, hu, hu'⟩ := key
  refine ⟨u, ?_, hu'⟩
  rw [← down_comp_red h le_rfl, ← pt_pt, hu, pt_pt]

omit hI hF in
lemma IsHomPoint.trans {𝔞 𝔟 : Ideal R} (h : 𝔟 ≤ 𝔞) {u : Pt F (A ⧸ extIdeal 𝔟 A)} (hu : IsHomPoint F 𝔟 u) :
    IsHomPoint F 𝔞 (pt F (GroupPoints.trans A h) u) := by
  have := congrArg (pt F (GroupPoints.trans (A ⊗[R] A) h)) hu
  rw [map_mul, pt_pt, pt_pt, pt_pt, trans_comp_redMap, trans_comp_redMap, trans_comp_redMap, ← pt_pt, ← pt_pt,
    ← pt_pt] at this
  exact this

omit hI hF in
/-- The conjugate of a homomorphism by a point with values in the base. -/
lemma IsHomPoint.conj {𝔟 : Ideal R} {u : Pt F (A ⧸ extIdeal 𝔟 A)} (hu : IsHomPoint F 𝔟 u) (g : Pt F (R ⧸ extIdeal 𝔟 R)) :
    IsHomPoint F 𝔟 (pt F (redMap 𝔟 (Algebra.ofId R A)) g * u * (pt F (redMap 𝔟 (Algebra.ofId R A)) g)⁻¹) := by
  have e (φ : A →ₐ[R] A ⊗[R] A) : (redMap 𝔟 φ).comp (redMap 𝔟 (Algebra.ofId R A)) =
      redMap 𝔟 (Algebra.ofId R (A ⊗[R] A)) := by
    rw [redMap_comp_redMap]
    congr 1
    exact Subsingleton.elim _ _
  have hu' : pt F (redMap 𝔟 (Bialgebra.comulAlgHom R A)) u =
    pt F (redMap 𝔟 (includeLeft : A →ₐ[R] A ⊗[R] A)) u * pt F (redMap 𝔟 (includeRight : A →ₐ[R] A ⊗[R] A)) u := hu
  rw [IsHomPoint]
  simp only [map_mul, map_inv, pt_pt, e, hu']
  group

/-- SGA 3 IX 3.3, in terms of points: let `F` be smooth. If `u` and `v` are conjugate modulo `J` by a point `g₀`, they are
conjugate modulo every ideal `𝔟 ⊆ J` which contains a power of `J`, by a lifting of `g₀`. -/
theorem exists_conj_of_pow_le (hs : IsSmoothPoints F) {u v : Pt F (A ⧸ extIdeal ⊥ A)} (hu : IsHomPoint F ⊥ u)
    (hv : IsHomPoint F ⊥ v) (g₀ : Pt F (R ⧸ extIdeal J R))
    (hg₀ : pt F (trans A bot_le) v = pt F (redMap J (Algebra.ofId R A)) g₀ * pt F (trans A bot_le) u *
      (pt F (redMap J (Algebra.ofId R A)) g₀)⁻¹) (k : ℕ) :
    ∀ 𝔟 : Ideal R, J ^ (k + 1) ≤ 𝔟 → ∀ h : 𝔟 ≤ J, ∃ g : Pt F (R ⧸ extIdeal 𝔟 R), pt F (trans R h) g = g₀ ∧
      pt F (trans A bot_le) v = pt F (redMap 𝔟 (Algebra.ofId R A)) g * pt F (trans A bot_le) u *
        (pt F (redMap 𝔟 (Algebra.ofId R A)) g)⁻¹ := by
  induction k with
  | zero =>
    intro 𝔟 hk h
    obtain rfl : 𝔟 = J := le_antisymm h (by simpa using hk)
    exact ⟨g₀, by rw [trans_self, pt_id], hg₀⟩
  | succ k ih =>
    intro 𝔟 hk h
    let 𝔞 := 𝔟 ⊔ J ^ (k + 1)
    have h𝔟𝔞 : 𝔟 ≤ 𝔞 := le_sup_left
    have h𝔞J : 𝔞 ≤ J := sup_le h (Ideal.pow_le_self k.succ_ne_zero)
    have h2 : 𝔞 * 𝔞 ≤ 𝔟 := sup_pow_mul_le hk
    obtain ⟨g₁, hg₁, hg₁'⟩ := ih 𝔞 le_sup_right h𝔞J
    obtain ⟨g₂, rfl⟩ := hs (trans R h𝔟𝔞) (trans_surjective h𝔟𝔞) (ker_trans_sq h𝔟𝔞 h2) g₁
    obtain ⟨g₃, hg₃, hg₃'⟩ := exists_conj_step hI hF h𝔟𝔞 h2
      ((hu.trans bot_le).conj g₂) (hv.trans (bot_le (a := 𝔟))) (by
        rw [map_mul, map_mul, map_inv, pt_pt, pt_pt, pt_pt, trans_comp_trans, trans_comp_redMap,
          ← pt_pt F (trans R h𝔟𝔞), hg₁'])
    refine ⟨g₃ * g₂, ?_, ?_⟩
    · rw [map_mul, ← trans_comp_trans h𝔟𝔞 h𝔞J, ← pt_pt, hg₃, map_one, one_mul, ← pt_pt, hg₁]
    · rw [hg₃', map_mul]
      group

/-- SGA 3 IX 3.4, in terms of points: if the homomorphism `u` commutes with all points of `F`, two homomorphisms `u` and `v`
which are equal modulo `J` are equal modulo every ideal `𝔟 ⊆ J` which contains a power of `J`. -/
theorem eq_of_central_of_pow_le {u v : Pt F (A ⧸ extIdeal ⊥ A)} (hu : IsHomPoint F ⊥ u) (hv : IsHomPoint F ⊥ v)
    (hc : ∀ (B : Type u) [CommRing B] [Algebra R B] (φ : (A ⧸ extIdeal ⊥ A) →ₐ[R] B) (g : Pt F B), Commute g (pt F φ u))
    (huv : pt F (trans A (bot_le (a := J))) u = pt F (trans A bot_le) v) (k : ℕ) :
    ∀ 𝔟 : Ideal R, J ^ (k + 1) ≤ 𝔟 → 𝔟 ≤ J → pt F (trans A (bot_le (a := 𝔟))) u = pt F (trans A bot_le) v := by
  induction k with
  | zero =>
    intro 𝔟 hk h
    obtain rfl : 𝔟 = J := le_antisymm h (by simpa using hk)
    exact huv
  | succ k ih =>
    intro 𝔟 hk h
    let 𝔞 := 𝔟 ⊔ J ^ (k + 1)
    have h𝔟𝔞 : 𝔟 ≤ 𝔞 := le_sup_left
    have h𝔞J : 𝔞 ≤ J := sup_le h (Ideal.pow_le_self k.succ_ne_zero)
    have h2 : 𝔞 * 𝔞 ≤ 𝔟 := sup_pow_mul_le hk
    obtain ⟨g, -, hg⟩ := exists_conj_step hI hF h𝔟𝔞 h2 (hu.trans (bot_le (a := 𝔟))) (hv.trans (bot_le (a := 𝔟))) (by
      rw [pt_pt, pt_pt, trans_comp_trans, ih 𝔞 le_sup_right h𝔞J])
    rw [hg, (hc _ (trans A (bot_le (a := 𝔟))) (pt F (redMap 𝔟 (Algebra.ofId R A)) g)).eq, mul_inv_cancel_right]

/-- SGA 3 IX 3.6, in terms of points: let `F` be smooth. A homomorphism modulo `J` lifts to a homomorphism modulo every ideal
`𝔟 ⊆ J` which contains a power of `J`. -/
theorem exists_hom_of_pow_le (hs : IsSmoothPoints F) {u₀ : Pt F (A ⧸ extIdeal J A)} (hu₀ : IsHomPoint F J u₀) (k : ℕ) :
    ∀ 𝔟 : Ideal R, J ^ (k + 1) ≤ 𝔟 → ∀ h : 𝔟 ≤ J, ∃ u : Pt F (A ⧸ extIdeal 𝔟 A), IsHomPoint F 𝔟 u ∧
      pt F (trans A h) u = u₀ := by
  induction k with
  | zero =>
    intro 𝔟 hk h
    obtain rfl : 𝔟 = J := le_antisymm h (by simpa using hk)
    exact ⟨u₀, hu₀, by rw [trans_self, pt_id]⟩
  | succ k ih =>
    intro 𝔟 hk h
    let 𝔞 := 𝔟 ⊔ J ^ (k + 1)
    have h𝔟𝔞 : 𝔟 ≤ 𝔞 := le_sup_left
    have h𝔞J : 𝔞 ≤ J := sup_le h (Ideal.pow_le_self k.succ_ne_zero)
    have h2 : 𝔞 * 𝔞 ≤ 𝔟 := sup_pow_mul_le hk
    obtain ⟨u₁, hu₁, hu₁'⟩ := ih 𝔞 le_sup_right h𝔞J
    obtain ⟨w, rfl⟩ := hs (trans A h𝔟𝔞) (trans_surjective h𝔟𝔞) (ker_trans_sq h𝔟𝔞 h2) u₁
    obtain ⟨u, hu, hu'⟩ := exists_hom_step hI hF h𝔟𝔞 h2 hu₁
    refine ⟨u, hu', ?_⟩
    rw [← trans_comp_trans h𝔟𝔞 h𝔞J, ← pt_pt, hu, hu₁']

end Hopf

end GroupPoints
