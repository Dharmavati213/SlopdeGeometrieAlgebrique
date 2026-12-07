/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.RingHom.FiniteType
import SGA.Foundations.CommAlg.HopfNormal
import SGA.Foundations.CommAlg.HopfUnipotentExtension

/-!
# The unipotent radical of an affine group over an algebraically closed field

Let `C` be a commutative Hopf algebra of finite type over an algebraically closed field `k`, and a domain (the functions on a smooth connected affine group `G`).

* `HopfRadical.IsUnipotentNormal J`: the ideal `J` defines an integral normal unipotent closed subgroup of `G`.
* `HopfRadical.exists_product`: for two such subgroups `U` and `V`, there is one which contains both: the closure of `U V`.
* `HopfRadical.exists_unipotentRadical`: there is a largest one (the smallest ideal).
* `HopfRadical.isNormal_of_points`: a closed subgroup which is stable under conjugation by the rational points of `G` is normal.
-/

open TensorProduct Coalgebra HopfNormal HopfUnipotent

namespace HopfRadical

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

section Points

/-- A nonzero element of a domain of finite type over an algebraically closed field is not zero at some rational point. -/
lemma exists_point {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsDomain A] {e : A} (he : e ≠ 0) : ∃ x : A →ₐ[k] k, x e ≠ 0 := by
  let L := Localization.Away e
  have hnt : Nontrivial L := (IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors he)).nontrivial
  have hft : Algebra.FiniteType k L := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal L
  let := Ideal.Quotient.field m
  have hfin : Module.Finite k (L ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (L ⧸ m)
  have hb : Function.Bijective (algebraMap k (L ⧸ m)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ε : k ≃ₐ[k] L ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (L ⧸ m)) hb
  let x : A →ₐ[k] k := (ε.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)).comp (IsScalarTower.toAlgHom k A L)
  refine ⟨x, fun h ↦ ?_⟩
  have h1 : IsUnit (x e) := (IsLocalization.map_units L (⟨e, Submonoid.mem_powers e⟩ : Submonoid.powers e)).map (ε.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m))
  rw [h] at h1
  exact not_isUnit_zero h1

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

omit [IsAlgClosed k] in
/-- The value of a function on a product at a point of the first factor. -/
noncomputable def evalFst (p : A →ₐ[k] k) : A ⊗[k] B →ₐ[k] B := Algebra.TensorProduct.lift ((Algebra.ofId k B).comp p) (AlgHom.id k B) fun _ _ ↦ Commute.all _ _

omit [IsAlgClosed k] in
lemma evalFst_tmul (p : A →ₐ[k] k) (a : A) (b : B) : evalFst p (a ⊗ₜ[k] b) = p a • b := by
  rw [evalFst, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
  rfl

/-- A nonzero function on a product is nonzero at some point of the first factor. -/
lemma exists_evalFst_ne_zero [Algebra.FiniteType k A] [IsDomain A] {F : A ⊗[k] B} (hF : F ≠ 0) : ∃ p : A →ₐ[k] k, evalFst p F ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k B
  obtain ⟨f, hf⟩ := TensorProduct.eq_repr_basis_right b F
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    refine hF ?_
    rw [← hf, Finsupp.sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h, TensorProduct.zero_tmul]
  obtain ⟨p, hp⟩ := exists_point (k := k) hi
  refine ⟨p, fun h ↦ hp ?_⟩
  rw [← hf, map_finsuppSum, Finsupp.sum] at h
  simp only [evalFst_tmul] at h
  exact linearIndependent_iff'.mp b.linearIndependent f.support (fun j ↦ p (f j)) h i (Finsupp.mem_support_iff.mpr hi)

omit [IsAlgClosed k] in
lemma finiteType_tensor [Algebra.FiniteType k A] [Algebra.FiniteType k B] : Algebra.FiniteType k (A ⊗[k] B) := by
  have h1 : Algebra.FiniteType A (A ⊗[k] B) := Algebra.FiniteType.baseChange A
  exact Algebra.FiniteType.trans (S := A) inferInstance h1

/-- A product of integral schemes of finite type over an algebraically closed field is integral. -/
lemma isDomain_tensor [Algebra.FiniteType k A] [IsDomain A] [IsDomain B] : IsDomain (A ⊗[k] B) := by
  classical
  have hnt : Nontrivial (A ⊗[k] B) := inferInstance
  have hnz : NoZeroDivisors (A ⊗[k] B) := by
    refine ⟨fun {F G} hFG ↦ ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨hF, hG⟩ := hne
    let b := Module.Basis.ofVectorSpace k B
    have hcoef (H : A ⊗[k] B) (hH : H ≠ 0) : ∃ a : A, a ≠ 0 ∧ ∀ p : A →ₐ[k] k, p a ≠ 0 → evalFst p H ≠ 0 := by
      obtain ⟨f, hf⟩ := TensorProduct.eq_repr_basis_right b H
      obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
        by_contra h
        push Not at h
        refine hH ?_
        rw [← hf, Finsupp.sum]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [h, TensorProduct.zero_tmul]
      refine ⟨f i, hi, fun p hp h ↦ hp ?_⟩
      rw [← hf, map_finsuppSum, Finsupp.sum] at h
      simp only [evalFst_tmul] at h
      exact linearIndependent_iff'.mp b.linearIndependent f.support (fun j ↦ p (f j)) h i (Finsupp.mem_support_iff.mpr hi)
    obtain ⟨a, ha, hFa⟩ := hcoef F hF
    obtain ⟨a', ha', hGa⟩ := hcoef G hG
    obtain ⟨p, hp⟩ := exists_point (k := k) (mul_ne_zero ha ha')
    rw [map_mul] at hp
    have h1 := congrArg (evalFst p) hFG
    rw [map_mul, map_zero] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact hFa p (left_ne_zero_of_mul hp) h
    · exact hGa p (right_ne_zero_of_mul hp) h
  exact NoZeroDivisors.to_isDomain _

end Points

variable {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- A closed subgroup of an integral affine group of finite type is normal, if it is stable under conjugation by the rational points. -/
lemma isNormal_of_points [Algebra.FiniteType k C] [IsDomain C] {D : Type u} [CommRing D] [HopfAlgebra k D] {π : C →ₐc[k] D} (hπ : Function.Surjective π)
    (h : ∀ (p : Pt k C k) (c : C), π c = 0 → (push (Algebra.ofId k D) p * res π (gen k D) * (push (Algebra.ofId k D) p)⁻¹) c = 0) : HopfNormal.IsNormal π := by
  let g₀ : Pt k C (C ⊗[k] D) := inl
  let n₀ : Pt k D (C ⊗[k] D) := inr C (gen k D)
  have huniv (c : C) (hc : π c = 0) : (g₀ * res π n₀ * g₀⁻¹) c = 0 := by
    by_contra hne
    obtain ⟨p, hp⟩ := exists_evalFst_ne_zero hne
    refine hp ?_
    have e1 : push (evalFst p) g₀ = push (Algebra.ofId k D) (WithConv.toConv p) := pt_ext fun c ↦ by
      change evalFst p (c ⊗ₜ[k] 1) = algebraMap k D (p c)
      rw [evalFst_tmul, Algebra.algebraMap_eq_smul_one]
    have e2 : push (evalFst p) n₀ = gen k D := pt_ext fun d ↦ by
      change evalFst p ((1 : C) ⊗ₜ[k] d) = d
      rw [evalFst_tmul, map_one, one_smul]
    rw [← push_apply (evalFst p), map_mul, map_mul, map_inv, push_res, e1, e2]
    exact h (WithConv.toConv p) c hc
  intro A _ _ g n
  let φ : C ⊗[k] D →ₐ[k] A := Algebra.TensorProduct.lift g.ofConv n.ofConv fun _ _ ↦ Commute.all _ _
  have e1 : push φ g₀ = g := pt_ext fun c ↦ by
    change φ (c ⊗ₜ[k] 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have e2 : push φ n₀ = n := pt_ext fun d ↦ by
    change φ (1 ⊗ₜ[k] d) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  let x : Pt k C A := g * res π n * g⁻¹
  have hx (c : C) (hc : c ∈ RingHom.ker (π : C →+* D)) : x c = 0 := by
    have h1 : x = push φ (g₀ * res π n₀ * g₀⁻¹) := by rw [map_mul, map_mul, map_inv, push_res, e1, e2]
    rw [h1, push_apply, huniv c hc, map_zero]
  refine ⟨WithConv.toConv (AlgHom.liftOfSurjective (π : C →ₐ[k] D) hπ x.ofConv hx), pt_ext fun c ↦ ?_⟩
  exact (AlgHom.liftOfSurjective_apply (π : C →ₐ[k] D) hπ x.ofConv hx c).symm

section Product

variable {D E : Type u} [CommRing D] [HopfAlgebra k D] [CommRing E] [HopfAlgebra k E] (π : C →ₐc[k] D) (ρ : C →ₐc[k] E)

/-- The product of the two generic points. -/
noncomputable def prodPt : Pt k C (D ⊗[k] E) := res π inl * res ρ (inr D (gen k E))

omit [IsAlgClosed k] in
/-- The value of the product at points of the two subgroups. -/
lemma push_prodPt {A : Type u} [CommRing A] [Algebra k A] (x : Pt k D A) (y : Pt k E A) :
    push (Algebra.TensorProduct.lift x.ofConv y.ofConv fun _ _ ↦ Commute.all _ _) (prodPt π ρ) = res π x * res ρ y := by
  let φ : D ⊗[k] E →ₐ[k] A := Algebra.TensorProduct.lift x.ofConv y.ofConv fun _ _ ↦ Commute.all _ _
  have e1 : push φ (inl : Pt k D (D ⊗[k] E)) = x := pt_ext fun c ↦ by
    change φ (c ⊗ₜ[k] 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have e2 : push φ (inr D (gen k E)) = y := pt_ext fun d ↦ by
    change φ (1 ⊗ₜ[k] d) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rw [prodPt, map_mul, push_res, push_res, e1, e2]

omit [IsAlgClosed k] in
/-- Every point of the product comes from points of the two subgroups. -/
lemma exists_push_prodPt {A : Type u} [CommRing A] [Algebra k A] (p : D ⊗[k] E →ₐ[k] A) : ∃ (x : Pt k D A) (y : Pt k E A), push p (prodPt π ρ) = res π x * res ρ y := by
  refine ⟨push p inl, push p (inr D (gen k E)), ?_⟩
  rw [prodPt, map_mul, push_res, push_res]

variable {π ρ}

omit [IsAlgClosed k] in
lemma mul_apply_eq_zero {c : C} (hc : prodPt π ρ c = 0) {A : Type u} [CommRing A] [Algebra k A] (x : Pt k D A) (y : Pt k E A) : (res π x * res ρ y) c = 0 := by
  rw [← push_prodPt, push_apply, hc, map_zero]

variable [Algebra.FiniteType k D] [IsDomain D] [Algebra.FiniteType k E] [IsDomain E]

/-- Functions on the product are determined by their values at rational points. -/
lemma prodPt_eq_zero {c : C} (h : ∀ (x : Pt k D k) (y : Pt k E k), (res π x * res ρ y) c = 0) : prodPt π ρ c = 0 := by
  by_contra hne
  have hdom : IsDomain (D ⊗[k] E) := isDomain_tensor
  have hft : Algebra.FiniteType k (D ⊗[k] E) := finiteType_tensor
  obtain ⟨p, hp⟩ := exists_point (k := k) hne
  obtain ⟨x, y, hxy⟩ := exists_push_prodPt π ρ p
  have h1 := h x y
  rw [← hxy] at h1
  exact hp h1

omit [Algebra.FiniteType k D] [IsDomain D] [Algebra.FiniteType k E] [IsDomain E] [IsAlgClosed k] in
/-- If the first subgroup is normal, products of elements of the two subgroups form a group. -/
lemma exists_mul_eq (hπ : HopfNormal.IsNormal π) {A : Type u} [CommRing A] [Algebra k A] (x x' : Pt k D A) (y y' : Pt k E A) :
    ∃ x'' : Pt k D A, (res π x * res ρ y) * (res π x' * res ρ y') = res π x'' * res ρ (y * y') := by
  obtain ⟨z, hz⟩ := hπ A (res ρ y) x'
  refine ⟨x * z, ?_⟩
  rw [map_mul, map_mul, ← hz]
  group

omit [Algebra.FiniteType k D] [IsDomain D] [Algebra.FiniteType k E] [IsDomain E] [IsAlgClosed k] in
lemma exists_inv_eq (hπ : HopfNormal.IsNormal π) {A : Type u} [CommRing A] [Algebra k A] (x : Pt k D A) (y : Pt k E A) :
    ∃ x' : Pt k D A, (res π x * res ρ y)⁻¹ = res π x' * res ρ y⁻¹ := by
  obtain ⟨z, hz⟩ := hπ A (res ρ y)⁻¹ x⁻¹
  refine ⟨z, ?_⟩
  rw [← hz, map_inv, map_inv]
  group

/-- The functions which are zero on the product of two subgroups form a Hopf ideal, if the first subgroup is normal. -/
lemma isHopfIdeal_prod (hπ : HopfNormal.IsNormal π) : (RingHom.ker ((prodPt π ρ).ofConv : C →+* D ⊗[k] E)).IsHopfIdeal k := by
  let θ : C →ₐ[k] D ⊗[k] E := (prodPt π ρ).ofConv
  let I : Ideal C := RingHom.ker (θ : C →+* D ⊗[k] E)
  have hdom : IsDomain (D ⊗[k] E) := isDomain_tensor
  have hft : Algebra.FiniteType k (D ⊗[k] E) := finiteType_tensor
  refine { counit_eq_zero := fun c hc ↦ ?_, map_mkQ_comul_eq_zero := fun c hc ↦ ?_, antipode_mem := fun c hc ↦ ?_ }
  · have h1 := mul_apply_eq_zero (A := k) (show prodPt π ρ c = 0 from hc) 1 1
    rw [map_one, map_one, one_mul, one_apply] at h1
    exact h1
  · let j : C ⧸ I →ₐ[k] D ⊗[k] E := Ideal.Quotient.liftₐ I θ fun x hx ↦ hx
    have hj : Function.Injective j := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hjj : Function.Injective (Algebra.TensorProduct.map j j) := TensorProduct.map_injective_of_flat_flat j.toLinearMap j.toLinearMap hj hj
    let m : C ⊗[k] C →ₐ[k] (C ⧸ I) ⊗[k] (C ⧸ I) := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ k I)
    change m (comul (R := k) c) = 0
    refine hjj ?_
    rw [map_zero]
    by_contra hne
    obtain ⟨p, hp⟩ := exists_evalFst_ne_zero hne
    obtain ⟨q, hq⟩ := exists_point (k := k) hp
    refine hq ?_
    have h1 : q (evalFst p ((Algebra.TensorProduct.map j j) (m (comul (R := k) c)))) = (push p (prodPt π ρ) * push q (prodPt π ρ)) c := by
      rw [AlgHom.convMul_apply]
      have h2 : (q.comp (evalFst p)).comp ((Algebra.TensorProduct.map j j).comp m) =
          Algebra.TensorProduct.lift (push p (prodPt π ρ)).ofConv (push q (prodPt π ρ)).ofConv (fun _ _ ↦ Commute.all _ _) := by
        refine Algebra.TensorProduct.ext' fun a b ↦ ?_
        rw [Algebra.TensorProduct.lift_tmul]
        change q (evalFst p (θ a ⊗ₜ[k] θ b)) = p (θ a) * q (θ b)
        rw [evalFst_tmul, map_smul, smul_eq_mul]
      exact congr($h2 (comul (R := k) c))
    rw [h1]
    obtain ⟨x, y, hxy⟩ := exists_push_prodPt π ρ p
    obtain ⟨x', y', hxy'⟩ := exists_push_prodPt π ρ q
    obtain ⟨x'', hx''⟩ := exists_mul_eq (ρ := ρ) hπ x x' y y'
    rw [hxy, hxy', hx'']
    exact mul_apply_eq_zero hc _ _
  · refine prodPt_eq_zero fun x y ↦ ?_
    obtain ⟨x', hx'⟩ := exists_inv_eq (ρ := ρ) hπ x y
    have h1 : (res π x * res ρ y) (HopfAlgebra.antipode k c) = (res π x * res ρ y)⁻¹ c := rfl
    rw [h1, hx']
    exact mul_apply_eq_zero hc _ _

end Product

section Factor

omit [IsAlgClosed k]

/-- A homomorphism of Hopf algebras factors through a surjective one with a smaller kernel. -/
lemma exists_bialgHom_factor {D W : Type u} [CommRing D] [HopfAlgebra k D] [CommRing W] [HopfAlgebra k W] (σ : C →ₐc[k] W) (hσ : Function.Surjective σ) (π : C →ₐc[k] D)
    (h : ∀ c, σ c = 0 → π c = 0) : ∃ π' : W →ₐc[k] D, π'.comp σ = π := by
  let f : W →ₐ[k] D := AlgHom.liftOfSurjective (σ : C →ₐ[k] W) hσ (π : C →ₐ[k] D) fun c hc ↦ h c hc
  have hf (c : C) : f (σ c) = π c := AlgHom.liftOfSurjective_apply (σ : C →ₐ[k] W) hσ (π : C →ₐ[k] D) (fun c hc ↦ h c hc) c
  refine ⟨BialgHom.ofAlgHom f ?_ ?_, BialgHom.ext fun c ↦ hf c⟩
  · refine AlgHom.ext fun w ↦ ?_
    obtain ⟨c, rfl⟩ := hσ w
    change counit (R := k) (f (σ c)) = counit (R := k) (σ c)
    rw [hf, CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]
  · refine AlgHom.ext fun w ↦ ?_
    obtain ⟨c, rfl⟩ := hσ w
    change Algebra.TensorProduct.map f f (comul (R := k) (σ c)) = comul (R := k) (f (σ c))
    rw [hf]
    have h1 : comul (R := k) (σ c) = Algebra.TensorProduct.map (σ : C →ₐ[k] W) (σ : C →ₐ[k] W) (comul (R := k) c) := (CoalgHomClass.map_comp_comul_apply σ c).symm
    have h2 : comul (R := k) (π c) = Algebra.TensorProduct.map (π : C →ₐ[k] D) (π : C →ₐ[k] D) (comul (R := k) c) := (CoalgHomClass.map_comp_comul_apply π c).symm
    rw [h1, h2]
    have h3 : (Algebra.TensorProduct.map f f).comp (Algebra.TensorProduct.map (σ : C →ₐ[k] W) (σ : C →ₐ[k] W)) =
        Algebra.TensorProduct.map (π : C →ₐ[k] D) (π : C →ₐ[k] D) := Algebra.TensorProduct.ext' fun a b ↦ by
      change f (σ a) ⊗ₜ[k] f (σ b) = _
      rw [hf, hf]
      rfl
    exact congr($h3 (comul (R := k) c))

lemma res_injective {D : Type u} [CommRing D] [HopfAlgebra k D] {π : C →ₐc[k] D} (hπ : Function.Surjective π) {A : Type u} [CommRing A] [Algebra k A] :
    Function.Injective (res π : Pt k D A →* Pt k C A) := fun x y hxy ↦ pt_ext fun d ↦ by
  obtain ⟨c, rfl⟩ := hπ d
  rw [← res_apply, ← res_apply, hxy]

/-- A normal subgroup of `G` is normal in every closed subgroup which contains it. -/
lemma isNormal_factor {D W : Type u} [CommRing D] [HopfAlgebra k D] [CommRing W] [HopfAlgebra k W] {σ : C →ₐc[k] W} (hσ : Function.Surjective σ) {π' : W →ₐc[k] D}
    (h : HopfNormal.IsNormal (π'.comp σ)) : HopfNormal.IsNormal π' := fun A _ _ g n ↦ by
  obtain ⟨n', hn'⟩ := h A (res σ g) n
  refine ⟨n', res_injective hσ ?_⟩
  rw [map_mul, map_mul, map_inv]
  exact hn'

/-- A function which is invariant under a subgroup, in terms of tensors. -/
lemma mem_invariants_of_lTensor {D : Type u} [CommRing D] [HopfAlgebra k D] {π : C →ₐc[k] D} {c : C}
    (h : (π : C →ₐ[k] D).toLinearMap.lTensor C (comul (R := k) c) = c ⊗ₜ[k] 1) : c ∈ invariants π := mem_invariants.mpr fun A _ _ g n ↦ by
  rw [AlgHom.convMul_apply]
  have h1 (t : C ⊗[k] C) : Algebra.TensorProduct.lift g.ofConv (res π n).ofConv (fun _ _ ↦ Commute.all _ _) t =
      Algebra.TensorProduct.lift g.ofConv n.ofConv (fun _ _ ↦ Commute.all _ _) ((π : C →ₐ[k] D).toLinearMap.lTensor C t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      rfl
  rw [h1, h, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

end Factor

/-- The ideal `J` defines an integral normal unipotent closed subgroup. -/
def IsUnipotentNormal (J : Ideal C) : Prop :=
  ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra k D) (π : C →ₐc[k] D), Function.Surjective π ∧ RingHom.ker (π : C →+* D) = J ∧ IsDomain D ∧ IsCounipotent k D ∧
    HopfNormal.IsNormal π

variable [Algebra.FiniteType k C] [IsDomain C]

/-- Two integral normal unipotent subgroups are contained in a third one. -/
theorem exists_product {J J' : Ideal C} (hJ : IsUnipotentNormal (k := k) J) (hJ' : IsUnipotentNormal (k := k) J') : ∃ I, IsUnipotentNormal (k := k) I ∧ I ≤ J ∧ I ≤ J' := by
  obtain ⟨D, _, _, π, hπ, rfl, hD, hDu, hDn⟩ := hJ
  obtain ⟨E, _, _, ρ, hρ, rfl, hE, hEu, hEn⟩ := hJ'
  have hftD : Algebra.FiniteType k D := Algebra.FiniteType.of_surjective (π : C →ₐ[k] D) hπ
  have hftE : Algebra.FiniteType k E := Algebra.FiniteType.of_surjective (ρ : C →ₐ[k] E) hρ
  have hdom : IsDomain (D ⊗[k] E) := isDomain_tensor
  let θ : C →ₐ[k] D ⊗[k] E := (prodPt π ρ).ofConv
  let I : Ideal C := RingHom.ker (θ : C →+* D ⊗[k] E)
  have hI : I.IsHopfIdeal k := isHopfIdeal_prod hDn
  let W := C ⧸ I
  let σ : C →ₐc[k] W := Bialgebra.Quotient.mkBialgHom I
  have hσ : Function.Surjective σ := Ideal.Quotient.mk_surjective
  have hσ0 (c : C) : σ c = 0 ↔ θ c = 0 := Ideal.Quotient.eq_zero_iff_mem
  have hIprime : I.IsPrime := RingHom.ker_isPrime (θ : C →+* D ⊗[k] E)
  have hWdom : IsDomain W := Ideal.Quotient.isDomain I
  have hftW : Algebra.FiniteType k W := Algebra.FiniteType.of_surjective (σ : C →ₐ[k] W) hσ
  let j : W →ₐ[k] D ⊗[k] E := Ideal.Quotient.liftₐ I θ fun x hx ↦ hx
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hIπ (c : C) (hc : σ c = 0) : π c = 0 := by
    have h1 := mul_apply_eq_zero (A := D) ((hσ0 c).mp hc) (gen k D) 1
    rw [map_one, mul_one] at h1
    exact h1
  have hIρ (c : C) (hc : σ c = 0) : ρ c = 0 := by
    have h1 := mul_apply_eq_zero (A := E) ((hσ0 c).mp hc) 1 (gen k E)
    rw [map_one, one_mul] at h1
    exact h1
  refine ⟨I, ⟨W, inferInstance, inferInstance, σ, hσ, Ideal.mk_ker, hWdom, ?_, ?_⟩, fun c hc ↦ hIπ c ((hσ0 c).mpr hc), fun c hc ↦ hIρ c ((hσ0 c).mpr hc)⟩
  · -- unipotent
    obtain ⟨π', hπ'⟩ := exists_bialgHom_factor σ hσ π hIπ
    obtain ⟨ρ', hρ'⟩ := exists_bialgHom_factor σ hσ ρ hIρ
    have hπn : HopfNormal.IsNormal π' := isNormal_factor hσ (by rw [hπ']; exact hDn)
    intro N hN0 hN
    obtain ⟨w, hw, hw0, hwinv⟩ := exists_invariant_mem π' hDu N hN0 hN
    have hwB : w ∈ invariants π' := mem_invariants_of_lTensor hwinv
    let N' : Submodule k W := N ⊓ Subalgebra.toSubmodule (invariants π')
    have hN' : ∀ x ∈ N', comul (R := k) x ∈ tensorSub N' W := fun x hx ↦ by
      refine mem_tensorSub_of_forall fun l ↦ ⟨rid_lTensor_mem (hN x hx.1) l, ?_⟩
      obtain ⟨u, hu⟩ := comul_mem_invariants hπn hx.2
      have h1 : comul (R := k) x ∈ tensorSub (Subalgebra.toSubmodule (invariants π')) W := by
        refine ⟨(invariants π').val.toLinearMap.lTensor (invariants π') u, ?_⟩
        rw [← hu, ← LinearMap.comp_apply]
        have h2 : (Subalgebra.toSubmodule (invariants π')).subtype.rTensor W ∘ₗ (invariants π').val.toLinearMap.lTensor (invariants π') =
            (HopfFlat.tensorInclusion (invariants π')).toLinearMap := TensorProduct.ext' fun _ _ ↦ rfl
        exact congr($h2 u)
      exact rid_lTensor_mem h1 l
    obtain ⟨f, hf, hf0, hfinv⟩ := exists_invariant_mem ρ' hEu N' (fun h ↦ hw0 (by
      have h1 : w ∈ N' := ⟨hw, hwB⟩
      rwa [h, Submodule.mem_bot] at h1)) hN'
    have hfE : f ∈ invariants ρ' := mem_invariants_of_lTensor hfinv
    -- `f` is constant
    let x : Pt k W (D ⊗[k] E) := res π' inl
    let y : Pt k W (D ⊗[k] E) := res ρ' (inr D (gen k E))
    have hxy : (x * y).ofConv = j := by
      refine AlgHom.ext fun w ↦ ?_
      obtain ⟨c, rfl⟩ := hσ w
      have h1 : res σ (x * y) = prodPt π ρ := by
        rw [map_mul, prodPt, ← hπ', ← hρ']
        rfl
      exact congr(($h1).ofConv c)
    have h1 : j f = algebraMap k (D ⊗[k] E) (counit (R := k) f) := by
      have h2 : (x * y) f = x f := mem_invariants.mp hfE _ x (inr D (gen k E))
      have h3 : (1 * x) f = (1 : Pt k W (D ⊗[k] E)) f := mem_invariants.mp hf.2 _ 1 inl
      rw [one_mul, one_apply] at h3
      rw [← hxy, ← h3]
      exact h2
    have h2 : f = algebraMap k W (counit (R := k) f) := hj (by rw [h1, AlgHom.commutes])
    have h3 : counit (R := k) f ≠ 0 := fun h ↦ hf0 (by rw [h2, h, map_zero])
    have h4 : (1 : W) = (counit (R := k) f)⁻¹ • f := by
      conv_rhs => rw [h2, Algebra.algebraMap_eq_smul_one, smul_smul, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, inv_mul_cancel₀ h3, one_smul]
    rw [h4]
    exact N.smul_mem _ hf.1
  · -- normal
    refine isNormal_of_points hσ fun p c hc ↦ ?_
    refine hj ?_
    rw [map_zero]
    let a : Pt k C (D ⊗[k] E) := push (Algebra.ofId k (D ⊗[k] E)) p
    have h1 : j ((push (Algebra.ofId k W) p * res σ (gen k W) * (push (Algebra.ofId k W) p)⁻¹) c) = (a * prodPt π ρ * a⁻¹) c := by
      rw [← push_apply j, map_mul, map_mul, map_inv]
      have e1 : push j (push (Algebra.ofId k W) p) = a := pt_ext fun c ↦ by
        change j (algebraMap k W (p c)) = algebraMap k (D ⊗[k] E) (p c)
        rw [AlgHom.commutes]
      have e2 : push j (res σ (gen k W)) = prodPt π ρ := rfl
      rw [e1, e2]
    rw [h1]
    obtain ⟨n, hn⟩ := hDn _ a (inl : Pt k D (D ⊗[k] E))
    obtain ⟨n', hn'⟩ := hEn _ a (inr D (gen k E) : Pt k E (D ⊗[k] E))
    have h2 : a * prodPt π ρ * a⁻¹ = res π n * res ρ n' := by
      rw [← hn, ← hn', prodPt]
      group
    rw [h2]
    exact mul_apply_eq_zero ((hσ0 c).mp hc) n n'

variable (k C) in
omit [IsAlgClosed k] [Algebra.FiniteType k C] [IsDomain C] in
/-- The trivial subgroup is an integral normal unipotent subgroup. -/
lemma isUnipotentNormal_counit : IsUnipotentNormal (k := k) (RingHom.ker (Bialgebra.counitAlgHom k C : C →+* k)) := by
  refine ⟨k, inferInstance, inferInstance, Bialgebra.counitBialgHom k C, fun r ↦ ⟨algebraMap k C r, Bialgebra.counit_algebraMap r⟩, rfl, inferInstance,
    isCounipotent_of_trivial fun c ↦ rfl, fun A _ _ g n ↦ ⟨1, ?_⟩⟩
  have h1 : n = 1 := pt_ext fun r ↦ (n.ofConv.commutes r).trans ((1 : Pt k k A).ofConv.commutes r).symm
  rw [h1, map_one, mul_one, mul_inv_cancel]

variable (k C) in
/-- XIX 1.2 for the algebras of functions: there is a largest integral normal unipotent closed subgroup, the unipotent radical. (The smallest ideal `J`.) -/
theorem exists_unipotentRadical : ∃ J : Ideal C, IsUnipotentNormal (k := k) J ∧ ∀ J', IsUnipotentNormal (k := k) J' → J ≤ J' := by
  classical
  have hnoeth : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have hprime (J : Ideal C) (hJ : IsUnipotentNormal (k := k) J) : J.IsPrime := by
    obtain ⟨D, _, _, π, -, rfl, hD, -⟩ := hJ
    exact RingHom.ker_isPrime (π : C →+* D)
  have hex : ∃ n : ℕ, ∃ J : Ideal C, IsUnipotentNormal (k := k) J ∧ J.height = n := by
    have h1 := isUnipotentNormal_counit k C
    have h2 := hprime _ h1
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := RingHom.ker (Bialgebra.counitAlgHom k C : C →+* k)))
    exact ⟨n, _, h1, hn.symm⟩
  obtain ⟨J, hJ, hJh⟩ := Nat.find_spec hex
  refine ⟨J, hJ, fun J' hJ' ↦ ?_⟩
  obtain ⟨I, hI, hIJ, hIJ'⟩ := exists_product hJ hJ'
  have hIp := hprime I hI
  have hJp := hprime J hJ
  rcases hIJ.eq_or_lt with rfl | hlt
  · exact hIJ'
  · have h1 := Ideal.height_strict_mono_of_isPrime hlt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := I))
    rw [hJh, ← hn] at h1
    exact absurd ⟨I, hI, hn.symm⟩ (Nat.find_min hex (by exact_mod_cast h1))

end HopfRadical
