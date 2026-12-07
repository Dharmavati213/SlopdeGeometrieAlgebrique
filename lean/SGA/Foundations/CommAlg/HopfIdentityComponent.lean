/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import SGA.Foundations.CommAlg.HopfUnipotentRadical

/-!
# The reduced identity component of an affine group over an algebraically closed field

Let `W` be a commutative Hopf algebra of finite type over an algebraically closed field `k` (the functions on an affine group `H`, which need not be reduced or connected).

* `HopfRadical.exists_identityPrime`: there is one minimal prime ideal of `W` in the kernel of the counit, and it is a Hopf ideal. It defines the reduced identity component of `H`.
* `HopfRadical.isNormal_identityPrime`: if `H` is a normal closed subgroup of an integral affine group `G`, then its reduced identity component is normal in `G`.
-/

open TensorProduct Coalgebra HopfNormal HopfUnipotent

namespace HopfRadical

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {W : Type u} [CommRing W] [HopfAlgebra k W] [Algebra.FiniteType k W]

/-- The prime ideal of a component which contains the unit element. -/
def IsIdentityPrime (P : Ideal W) : Prop := P ∈ minimalPrimes W ∧ P ≤ RingHom.ker (Bialgebra.counitAlgHom k W)

/-- Let `P` and `P'` be primes of components which contain the unit element. Both are the ideal of the product of the two components. -/
lemma eq_ker_of_isIdentityPrime {P P' : Ideal W} (hP : IsIdentityPrime (k := k) P) (hP' : IsIdentityPrime (k := k) P') (c : W) :
    (c ∈ P ↔ Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ k P') (comul (R := k) c) = 0) ∧
      (c ∈ P' ↔ Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ k P') (comul (R := k) c) = 0) := by
  have hPp : P.IsPrime := hP.1.1.1
  have hPp' : P'.IsPrime := hP'.1.1.1
  have hd : IsDomain (W ⧸ P) := Ideal.Quotient.isDomain P
  have hd' : IsDomain (W ⧸ P') := Ideal.Quotient.isDomain P'
  have hf : Algebra.FiniteType k (W ⧸ P) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P) Ideal.Quotient.mk_surjective
  have hdom : IsDomain ((W ⧸ P) ⊗[k] (W ⧸ P')) := isDomain_tensor
  let m : W ⊗[k] W →ₐ[k] (W ⧸ P) ⊗[k] (W ⧸ P') := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ k P')
  let θ : W →ₐ[k] (W ⧸ P) ⊗[k] (W ⧸ P') := m.comp (Bialgebra.comulAlgHom k W)
  have hprime : (RingHom.ker (θ : W →+* (W ⧸ P) ⊗[k] (W ⧸ P'))).IsPrime := RingHom.ker_isPrime _
  let e : W ⧸ P →ₐ[k] k := Ideal.Quotient.liftₐ P (Bialgebra.counitAlgHom k W) fun x hx ↦ hP.2 hx
  let e' : W ⧸ P' →ₐ[k] k := Ideal.Quotient.liftₐ P' (Bialgebra.counitAlgHom k W) fun x hx ↦ hP'.2 hx
  have h1 : RingHom.ker (θ : W →+* (W ⧸ P) ⊗[k] (W ⧸ P')) ≤ P := fun c hc ↦ by
    have hc' : m (comul (R := k) c) = 0 := hc
    let φ : (W ⧸ P) ⊗[k] (W ⧸ P') →ₐ[k] W ⧸ P := Algebra.TensorProduct.lift (AlgHom.id k _) ((Algebra.ofId k (W ⧸ P)).comp e') fun _ _ ↦ Commute.all _ _
    have h2 (t : W ⊗[k] W) : φ (m t) = Ideal.Quotient.mkₐ k P (TensorProduct.rid k W ((counit (R := k) (A := W)).lTensor W t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b =>
        rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, map_smul, Algebra.smul_def, mul_comm]
        rfl
    have h3 := h2 (comul (R := k) c)
    rw [hc', map_zero, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm
  have h1' : RingHom.ker (θ : W →+* (W ⧸ P) ⊗[k] (W ⧸ P')) ≤ P' := fun c hc ↦ by
    have hc' : m (comul (R := k) c) = 0 := hc
    let φ : (W ⧸ P) ⊗[k] (W ⧸ P') →ₐ[k] W ⧸ P' := Algebra.TensorProduct.lift ((Algebra.ofId k (W ⧸ P')).comp e) (AlgHom.id k _) fun _ _ ↦ Commute.all _ _
    have h2 (t : W ⊗[k] W) : φ (m t) = Ideal.Quotient.mkₐ k P' (TensorProduct.lid k W ((counit (R := k) (A := W)).rTensor W t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b =>
        rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, map_smul, Algebra.smul_def]
        rfl
    have h3 := h2 (comul (R := k) c)
    rw [hc', map_zero, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm
  exact ⟨⟨fun hc ↦ hP.1.2 ⟨hprime, bot_le⟩ h1 hc, fun hc ↦ h1 hc⟩, ⟨fun hc ↦ hP'.1.2 ⟨hprime, bot_le⟩ h1' hc, fun hc ↦ h1' hc⟩⟩

/-- There is only one component which contains the unit element. -/
lemma IsIdentityPrime.eq {P P' : Ideal W} (hP : IsIdentityPrime (k := k) P) (hP' : IsIdentityPrime (k := k) P') : P = P' := by
  ext c
  have h := eq_ker_of_isIdentityPrime hP hP' c
  rw [h.1, h.2]

/-- An automorphism which fixes the unit element preserves the component of the unit element. -/
lemma IsIdentityPrime.comap_eq {P : Ideal W} (hP : IsIdentityPrime (k := k) P) (α β : W →ₐ[k] W) (hαβ : ∀ c, α (β c) = c) (hβα : ∀ c, β (α c) = c)
    (hε : ∀ c, counit (R := k) (α c) = counit (R := k) c) : P.comap α = P := by
  have hPp : P.IsPrime := hP.1.1.1
  have hprime : (P.comap α).IsPrime := Ideal.comap_isPrime α P
  refine IsIdentityPrime.eq (k := k) ⟨⟨⟨hprime, bot_le⟩, fun Q ⟨hQ, _⟩ hle c hc ↦ ?_⟩, fun c hc ↦ ?_⟩ hP
  · have hQ' : (Q.comap β).IsPrime := Ideal.comap_isPrime β Q
    have h1 : Q.comap β ≤ P := fun d hd ↦ by
      have h2 : α (β d) ∈ P := hle hd
      rwa [hαβ] at h2
    have h2 : α c ∈ Q.comap β := hP.1.2 ⟨hQ', bot_le⟩ h1 hc
    have h3 : β (α c) ∈ Q := h2
    rwa [hβα] at h3
  · have h1 : counit (R := k) (α c) = 0 := hP.2 hc
    rw [hε] at h1
    exact h1

variable (k W) in
/-- There is one minimal prime ideal in the kernel of the counit, and it is a Hopf ideal: it defines the reduced identity component. -/
theorem exists_identityPrime : ∃ P : Ideal W, IsIdentityPrime (k := k) P ∧ P.IsHopfIdeal k := by
  have hker : (RingHom.ker (Bialgebra.counitAlgHom k W)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := RingHom.ker (Bialgebra.counitAlgHom k W)) bot_le
  have hid : IsIdentityPrime (k := k) P := ⟨hP, hle⟩
  refine ⟨P, hid, { counit_eq_zero := fun c hc ↦ hle hc, map_mkQ_comul_eq_zero := fun c hc ↦ ?_, antipode_mem := fun c hc ↦ ?_ }⟩
  · exact (eq_ker_of_isIdentityPrime hid hid c).1.mp hc
  · let S : W →ₐ[k] W := HopfAlgebra.antipodeAlgHom k W
    have hSS (d : W) : S (S d) = d := by
      have h1 : ((gen k W)⁻¹)⁻¹ = gen k W := inv_inv _
      exact congr(($h1).ofConv d)
    have h1 := hid.comap_eq S S hSS hSS fun d ↦ congr($(AlgHom.counitAlgHom_comp_antipodeAlgHom (R := k) (A := W)) d)
    have h2 : c ∈ P.comap S := by
      rw [h1]
      exact hc
    exact h2

/-- Let `H` be a normal closed subgroup of an integral affine group `G`. The reduced identity component of `H` is normal in `G`. -/
theorem isNormal_identityPrime {C : Type u} [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C] [IsDomain C] {σ : C →ₐc[k] W} (hσ : Function.Surjective σ)
    (hσn : HopfNormal.IsNormal σ) {P : Ideal W} (hP : IsIdentityPrime (k := k) P) [P.IsHopfIdeal k] :
    HopfNormal.IsNormal ((Bialgebra.Quotient.mkBialgHom (R := k) P).comp σ) := by
  let τ : W →ₐc[k] W ⧸ P := Bialgebra.Quotient.mkBialgHom (R := k) P
  have hτ : Function.Surjective τ := Ideal.Quotient.mk_surjective
  refine isNormal_of_points (π := τ.comp σ) (hτ.comp hσ) fun p c hc ↦ ?_
  let a (A : Type u) [CommRing A] [Algebra k A] (p : Pt k C k) : Pt k C A := push (Algebra.ofId k A) p
  have ha {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (p : Pt k C k) : push φ (a A p) = a B p := pt_ext fun c ↦ φ.commutes (p c)
  have hinj (A : Type u) [CommRing A] [Algebra k A] : Function.Injective (res σ : Pt k W A →* Pt k C A) := res_injective hσ
  -- conjugation as an automorphism of the functions on `H`
  obtain ⟨x, hx⟩ := hσn W (a W p) (gen k W)
  obtain ⟨y, hy⟩ := hσn W (a W p)⁻¹ (gen k W)
  have hpx {A : Type u} [CommRing A] [Algebra k A] (φ : W →ₐ[k] A) : res σ (push φ x) = a A p * res σ (push φ (gen k W)) * (a A p)⁻¹ := by
    rw [← push_res, ← hx, map_mul, map_mul, map_inv, ha, push_res]
  have hpy {A : Type u} [CommRing A] [Algebra k A] (φ : W →ₐ[k] A) : res σ (push φ y) = (a A p)⁻¹ * res σ (push φ (gen k W)) * a A p := by
    rw [← push_res, ← hy, map_mul, map_mul, inv_inv, map_inv, ha, push_res]
  have hxy : push x.ofConv y = gen k W := hinj W (by
    have h1 : push x.ofConv (gen k W) = x := rfl
    rw [hpy, h1, ← hx]
    group)
  have hyx : push y.ofConv x = gen k W := hinj W (by
    have h1 : push y.ofConv (gen k W) = y := rfl
    rw [hpx, h1, ← hy]
    group)
  have hεx : push (Bialgebra.counitAlgHom k W) x = 1 := hinj k (by
    have h1 : push (Bialgebra.counitAlgHom k W) (gen k W) = 1 := rfl
    rw [hpx, h1, map_one, mul_one, mul_inv_cancel])
  have hcomap := hP.comap_eq x.ofConv y.ofConv (fun d ↦ congr(($hxy).ofConv d)) (fun d ↦ congr(($hyx).ofConv d)) fun d ↦ congr(($hεx).ofConv d)
  have h1 : σ c ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hc
  rw [← hcomap] at h1
  have h2 : x (σ c) ∈ P := h1
  have h3 : τ (x (σ c)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have h4 : (a (W ⧸ P) p * res (τ.comp σ) (gen k (W ⧸ P)) * (a (W ⧸ P) p)⁻¹) c = τ (x (σ c)) := congr(($(hpx (τ : W →ₐ[k] W ⧸ P))).ofConv c).symm
  exact h4.trans h3

end HopfRadical
