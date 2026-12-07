/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfUnipotentRadical

/-!
# Groups of rational points and closed subgroups of an affine group

Let `C` be a commutative Hopf algebra over a field `k` (the functions on an affine group `G`), and `S` a group of rational points of `G`.

* `HopfRadical.vanishing S`: the ideal of the functions that are zero on `S`.
* `HopfRadical.exists_closure`: the closure of `S` is a closed subgroup of `G`, with algebra of functions `C / vanishing S`.
* `HopfRadical.isNormal_closure`: it is normal, if `S` is normal.
* `HopfRadical.isDomain_of_irreducible`: it is integral, if `S` is irreducible.
* `HopfRadical.exists_mul_of_closure`: let `U` and `V` be integral closed subgroups, such that the rational points of `U` are normalized by those of `V`. Every rational point
  of the closure of `U V` is the product of a point of `U` and a point of `V`.
-/

open TensorProduct Coalgebra HopfNormal

namespace HopfRadical

universe u

variable {k : Type u} [Field k] {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- The functions which are zero at all points of a group of rational points. -/
def vanishing (S : Subgroup (Pt k C k)) : Ideal C where
  carrier := {c | ∀ p ∈ S, p c = 0}
  add_mem' {a b} ha hb p hp := by
    have h1 : p (a + b) = p a + p b := map_add p.ofConv a b
    rw [h1, ha p hp, hb p hp, add_zero]
  zero_mem' p _ := map_zero p.ofConv
  smul_mem' a b hb p hp := by
    have h1 : p (a * b) = p a * p b := map_mul p.ofConv a b
    rw [smul_eq_mul, h1, hb p hp, mul_zero]

lemma mem_vanishing {S : Subgroup (Pt k C k)} {c : C} : c ∈ vanishing S ↔ ∀ p ∈ S, p c = 0 := Iff.rfl

lemma vanishing_anti {S S' : Subgroup (Pt k C k)} (h : S ≤ S') : vanishing S' ≤ vanishing S := fun _ hc p hp ↦ hc p (h hp)

/-- If a family of points separates the functions on the first factor, a nonzero function on a product is not zero at some point of the family. -/
lemma exists_evalFst_ne_zero_of_separating {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {P : Set (A →ₐ[k] k)}
    (hP : ∀ a : A, (∀ p ∈ P, p a = 0) → a = 0) {F : A ⊗[k] B} (hF : F ≠ 0) : ∃ p ∈ P, evalFst p F ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k B
  obtain ⟨f, hf⟩ := TensorProduct.eq_repr_basis_right b F
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    refine hF ?_
    rw [← hf, Finsupp.sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h, TensorProduct.zero_tmul]
  obtain ⟨p, hpP, hp⟩ : ∃ p ∈ P, p (f i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (hP _ h)
  refine ⟨p, hpP, fun h ↦ hp ?_⟩
  rw [← hf, map_finsuppSum, Finsupp.sum] at h
  simp only [evalFst_tmul] at h
  exact linearIndependent_iff'.mp b.linearIndependent f.support (fun j ↦ p (f j)) h i (Finsupp.mem_support_iff.mpr hi)

/-- The point of the quotient defined by a point of the group. -/
noncomputable def quotPt {S : Subgroup (Pt k C k)} (p : S) : C ⧸ vanishing S →ₐ[k] k := Ideal.Quotient.liftₐ (vanishing S) p.1.ofConv fun _ hc ↦ hc p.1 p.2

lemma quotPt_mk {S : Subgroup (Pt k C k)} (p : S) (c : C) : quotPt p (Ideal.Quotient.mk (vanishing S) c) = p.1 c := rfl

lemma eq_zero_of_quotPt {S : Subgroup (Pt k C k)} {x : C ⧸ vanishing S} (h : ∀ p : S, quotPt p x = 0) : x = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr fun p hp ↦ h ⟨p, hp⟩

/-- The closure of a group of rational points is a closed subgroup. -/
theorem isHopfIdeal_vanishing (S : Subgroup (Pt k C k)) : (vanishing S).IsHopfIdeal k := by
  let I := vanishing S
  refine { counit_eq_zero := fun c hc ↦ ?_, map_mkQ_comul_eq_zero := fun c hc ↦ ?_, antipode_mem := fun c hc p hp ↦ ?_ }
  · have h1 := hc 1 (one_mem S)
    rw [one_apply] at h1
    exact h1
  · let m : C ⊗[k] C →ₐ[k] (C ⧸ I) ⊗[k] (C ⧸ I) := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ k I)
    change m (comul (R := k) c) = 0
    by_contra hne
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_evalFst_ne_zero_of_separating (P := Set.range fun p : S ↦ quotPt p) (fun a ha ↦ eq_zero_of_quotPt fun p ↦ ha _ ⟨p, rfl⟩) hne
    refine hp (eq_zero_of_quotPt fun q ↦ ?_)
    have h1 : quotPt q (evalFst (quotPt p) (m (comul (R := k) c))) = (p.1 * q.1) c := by
      rw [AlgHom.convMul_apply]
      have h2 : ((quotPt q).comp (evalFst (quotPt p))).comp m = Algebra.TensorProduct.lift p.1.ofConv q.1.ofConv (fun _ _ ↦ Commute.all _ _) := by
        refine Algebra.TensorProduct.ext' fun a b ↦ ?_
        rw [Algebra.TensorProduct.lift_tmul]
        change quotPt q (evalFst (quotPt p) (Ideal.Quotient.mk I a ⊗ₜ[k] Ideal.Quotient.mk I b)) = _
        rw [evalFst_tmul, map_smul, smul_eq_mul]
        rfl
      exact congr($h2 (comul (R := k) c))
    rw [h1]
    exact hc _ (mul_mem p.2 q.2)
  · exact hc p⁻¹ (inv_mem hp)

/-- The closure of a group of rational points: a Hopf algebra `D` with a surjective homomorphism `π : C → D`, such that `π c = 0` iff `c` is zero at the points of the group. -/
theorem exists_closure (S : Subgroup (Pt k C k)) : ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra k D) (π : C →ₐc[k] D), Function.Surjective π ∧
    (∀ c, π c = 0 ↔ ∀ p ∈ S, p c = 0) ∧ (∀ p ∈ S, ∃ q : Pt k D k, res π q = p) ∧ ∀ d : D, (∀ q : Pt k D k, res π q ∈ S → q d = 0) → d = 0 := by
  have hI := isHopfIdeal_vanishing S
  refine ⟨C ⧸ vanishing S, inferInstance, inferInstance, Bialgebra.Quotient.mkBialgHom (vanishing S), Ideal.Quotient.mk_surjective,
    fun c ↦ Ideal.Quotient.eq_zero_iff_mem, fun p hp ↦ ⟨WithConv.toConv (quotPt ⟨p, hp⟩), rfl⟩, fun d hd ↦ eq_zero_of_quotPt fun p ↦ hd (WithConv.toConv (quotPt p)) p.2⟩

section Closure

variable {S : Subgroup (Pt k C k)} {D : Type u} [CommRing D] [HopfAlgebra k D] {π : C →ₐc[k] D}

/-- The closure of an irreducible group of rational points is integral. -/
lemma isDomain_of_irreducible (hπ : Function.Surjective π) (hker : ∀ c, π c = 0 ↔ ∀ p ∈ S, p c = 0)
    (hirr : ∀ c c' : C, (∃ p ∈ S, p c ≠ 0) → (∃ p ∈ S, p c' ≠ 0) → ∃ p ∈ S, p c ≠ 0 ∧ p c' ≠ 0) : IsDomain D := by
  have hnt : Nontrivial D := (Bialgebra.counitAlgHom k D).toRingHom.domain_nontrivial
  have hnz : NoZeroDivisors D := by
    refine ⟨fun {d d'} hdd ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hπ d
    obtain ⟨c', rfl⟩ := hπ d'
    by_contra hne
    rw [not_or, hker, hker] at hne
    push Not at hne
    obtain ⟨p, hp, hpc, hpc'⟩ := hirr c c' hne.1 hne.2
    rw [← map_mul, hker] at hdd
    have h1 : p (c * c') = p c * p c' := map_mul p.ofConv c c'
    exact (mul_ne_zero hpc hpc') (h1.symm.trans (hdd p hp))
  exact NoZeroDivisors.to_isDomain _

/-- The closure of a normal group of rational points of an integral group is a normal subgroup. -/
lemma isNormal_closure [IsAlgClosed k] [Algebra.FiniteType k C] [IsDomain C] (hπ : Function.Surjective π) (hker : ∀ c, π c = 0 ↔ ∀ p ∈ S, p c = 0)
    (hsep : ∀ d : D, (∀ q : Pt k D k, res π q ∈ S → q d = 0) → d = 0) (hS : ∀ g : Pt k C k, ∀ p ∈ S, g * p * g⁻¹ ∈ S) : HopfNormal.IsNormal π := by
  refine isNormal_of_points hπ fun g c hc ↦ hsep _ fun q hq ↦ ?_
  have h1 : q ((push (Algebra.ofId k D) g * res π (gen k D) * (push (Algebra.ofId k D) g)⁻¹) c) = (g * res π q * g⁻¹) c := by
    change q.ofConv _ = _
    rw [← push_apply q.ofConv, map_mul, map_mul, map_inv]
    have e1 : push q.ofConv (push (Algebra.ofId k D) g) = g := pt_ext fun c ↦ by
      change q.ofConv (algebraMap k D (g c)) = g c
      rw [AlgHom.commutes]
      rfl
    have e2 : push q.ofConv (res π (gen k D)) = res π q := rfl
    rw [e1, e2]
  rw [h1]
  exact (hker c).mp hc _ (hS g _ hq)

end Closure

section Product

variable [IsAlgClosed k] {D E W : Type u} [CommRing D] [HopfAlgebra k D] [CommRing E] [HopfAlgebra k E] [CommRing W] [HopfAlgebra k W]

omit [IsAlgClosed k] in
/-- The tensor product of two algebras over a domain is not zero, if the domain is a subring of both. -/
lemma nontrivial_tensor_of_injective {A B B' : Type u} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] [CommRing B'] [Algebra A B']
    (hf : Function.Injective (algebraMap A B)) (hf' : Function.Injective (algebraMap A B')) : Nontrivial (B ⊗[A] B') := by
  let K := FractionRing A
  have hK {M : Type u} [CommRing M] [Algebra A M] (h : Function.Injective (algebraMap A M)) : Nontrivial (K ⊗[A] M) := by
    have h1 : Function.Injective ((Algebra.linearMap A M).lTensor K) := Module.Flat.lTensor_preserves_injective_linearMap _ h
    have h2 : Nontrivial (K ⊗[A] A) := (TensorProduct.rid A K).symm.injective.nontrivial
    exact h1.nontrivial
  have h1 := hK hf
  have h2 := hK hf'
  have h3 : Nontrivial ((K ⊗[A] B) ⊗[K] (K ⊗[A] B')) := inferInstance
  let g : B ⊗[A] B' →ₐ[A] (K ⊗[A] B) ⊗[K] (K ⊗[A] B') := Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : K ⊗[A] B →ₐ[K] (K ⊗[A] B) ⊗[K] (K ⊗[A] B')).restrictScalars A).comp Algebra.TensorProduct.includeRight)
    (((Algebra.TensorProduct.includeRight : K ⊗[A] B' →ₐ[K] (K ⊗[A] B) ⊗[K] (K ⊗[A] B')).restrictScalars A).comp Algebra.TensorProduct.includeRight)
    fun _ _ ↦ Commute.all _ _
  exact g.toRingHom.domain_nontrivial

/-- Every proper ideal of an algebra of finite type over an algebraically closed field is zero at some rational point. -/
lemma exists_point_of_ideal {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {I : Ideal A} (hI : I ≠ ⊤) : ∃ x : A →ₐ[k] k, ∀ a ∈ I, x a = 0 := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hI
  let := Ideal.Quotient.field m
  have hfin : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have hb : Function.Bijective (algebraMap k (A ⧸ m)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ε : k ≃ₐ[k] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m)) hb
  refine ⟨ε.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), fun a ha ↦ ?_⟩
  change ε.symm (Ideal.Quotient.mk m a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha), map_zero]

/-- Two injective homomorphisms from a domain to algebras of finite type over an algebraically closed field have a common rational point. -/
lemma exists_common_point {A B B' : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [IsDomain A]
    [Algebra.FiniteType k B] [Algebra.FiniteType k B'] {f : A →ₐ[k] B} {f' : A →ₐ[k] B'} (hf : Function.Injective f) (hf' : Function.Injective f') :
    ∃ (x : B →ₐ[k] k) (x' : B' →ₐ[k] k), x.comp f = x'.comp f' := by
  let := (f : A →+* B).toAlgebra
  let := (f' : A →+* B').toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : IsScalarTower k A B' := IsScalarTower.of_algebraMap_eq fun r ↦ (f'.commutes r).symm
  have hnt : Nontrivial (B ⊗[A] B') := nontrivial_tensor_of_injective hf hf'
  let φ : B ⊗[k] B' →ₐ[k] B ⊗[A] B' := Algebra.TensorProduct.lift ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B').restrictScalars k)
    ((Algebra.TensorProduct.includeRight : B' →ₐ[A] B ⊗[A] B').restrictScalars k) fun _ _ ↦ Commute.all _ _
  have hft : Algebra.FiniteType k (B ⊗[k] B') := finiteType_tensor
  obtain ⟨x, hx⟩ := exists_point_of_ideal (k := k) (I := RingHom.ker φ) (RingHom.ker_ne_top φ)
  refine ⟨x.comp Algebra.TensorProduct.includeLeft, x.comp Algebra.TensorProduct.includeRight, AlgHom.ext fun a ↦ ?_⟩
  change x (f a ⊗ₜ[k] 1) = x (1 ⊗ₜ[k] f' a)
  have h1 : f a ⊗ₜ[k] (1 : B') - (1 : B) ⊗ₜ[k] f' a ∈ RingHom.ker φ := by
    change φ _ = 0
    rw [map_sub, sub_eq_zero, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one, mul_one, one_mul]
    change f a ⊗ₜ[A] (1 : B') = (1 : B) ⊗ₜ[A] f' a
    have h2 : f a = a • (1 : B) := (Algebra.algebraMap_eq_smul_one (A := B) a)
    have h3 : f' a = a • (1 : B') := (Algebra.algebraMap_eq_smul_one (A := B') a)
    rw [h2, h3, TensorProduct.smul_tmul]
  have h2 := hx _ h1
  rwa [map_sub, sub_eq_zero] at h2

/-- Every rational point of the closure of `U V` is a product of points of `U` and `V`, if `U` is normal. -/
theorem exists_mul_of_closure {π : C →ₐc[k] D} {ρ : C →ₐc[k] E} [Algebra.FiniteType k D] [Algebra.FiniteType k E] [IsDomain W] (hπ : HopfNormal.IsNormal π) {σ : C →ₐc[k] W}
    (hσ : Function.Surjective σ) (hker : ∀ c, σ c = 0 ↔ prodPt π ρ c = 0) (g : Pt k W k) : ∃ (x : Pt k D k) (y : Pt k E k), res σ g = res π x * res ρ y := by
  let P := D ⊗[k] E
  have hft : Algebra.FiniteType k P := finiteType_tensor
  let j : W →ₐ[k] P := AlgHom.liftOfSurjective (σ : C →ₐ[k] W) hσ (prodPt π ρ).ofConv fun c hc ↦ (hker c).mp hc
  have hjσ (c : C) : j (σ c) = prodPt π ρ c := AlgHom.liftOfSurjective_apply (σ : C →ₐ[k] W) hσ (prodPt π ρ).ofConv _ c
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨c, rfl⟩ := hσ w
    rw [hjσ] at hw
    exact (hker c).mpr hw
  -- the automorphism `x ↦ g x⁻¹`
  let g₁ : Pt k W W := push (Algebra.ofId k W) g
  have hg₁ (φ : W →ₐ[k] W) : push φ g₁ = g₁ := pt_ext fun c ↦ φ.commutes (g c)
  let α : Pt k W W := g₁ * (gen k W)⁻¹
  let β : Pt k W W := (gen k W)⁻¹ * g₁
  have hβα : push β.ofConv α = gen k W := by
    rw [map_mul, map_inv, hg₁, push_gen]
    change g₁ * ((gen k W)⁻¹ * g₁)⁻¹ = gen k W
    group
  have hα : Function.Injective α.ofConv := fun a b hab ↦ by
    have h1 (w : W) : β.ofConv (α.ofConv w) = w := congr(($hβα).ofConv w)
    rw [← h1 a, hab, h1]
  obtain ⟨x, x', hxx⟩ := exists_common_point (f := j) (f' := j.comp α.ofConv) hj (hj.comp hα)
  -- the two sides as points
  have hres : res σ (WithConv.toConv j : Pt k W P) = prodPt π ρ := pt_ext fun c ↦ hjσ c
  have h1 : push x (WithConv.toConv j : Pt k W P) = g * (push x' (WithConv.toConv j : Pt k W P))⁻¹ := by
    have h2 : push (x'.comp j) α = g * (push x' (WithConv.toConv j : Pt k W P))⁻¹ := by
      rw [map_mul, map_inv]
      have h3 : push (x'.comp j) g₁ = g := pt_ext fun c ↦ (x'.comp j).commutes (g c)
      rw [h3]
      rfl
    rw [← h2]
    exact pt_ext fun w ↦ congr($hxx w)
  have h2 : g = push x (WithConv.toConv j : Pt k W P) * push x' (WithConv.toConv j : Pt k W P) := by rw [h1, inv_mul_cancel_right]
  obtain ⟨a, b, hab⟩ := exists_push_prodPt π ρ x
  obtain ⟨a', b', hab'⟩ := exists_push_prodPt π ρ x'
  obtain ⟨a'', ha''⟩ := exists_mul_eq (ρ := ρ) hπ a a' b b'
  refine ⟨a'', b * b', ?_⟩
  rw [h2, map_mul, ← push_res, ← push_res, hres, hab, hab', ha'']

end Product

end HopfRadical
