/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfUnipotentRadical

/-!
# The commutator subgroup of an integral affine group over an algebraically closed field

Let `C` be a commutative Hopf algebra of finite type over an algebraically closed field `k`, and a domain (the functions on a smooth connected affine group `G`).

* `HopfRadical.exists_commutatorIdeal`: there is an integral normal closed subgroup of `G` which contains all commutators, and on which every character of `G` is trivial.

The proof. The products of `2 ^ n` commutators are the image of an integral scheme. The ideals of these images are prime and decreasing, so they are constant for large `n`.
-/

open TensorProduct Coalgebra HopfNormal HopfUnipotent

namespace HopfRadical

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- A homomorphism from a product of two algebras. -/
noncomputable abbrev pair {A A' B : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] [CommRing B] [Algebra k B] (p : A →ₐ[k] B) (q : A' →ₐ[k] B) :
    A ⊗[k] A' →ₐ[k] B := Algebra.TensorProduct.lift p q fun _ _ ↦ Commute.all _ _

omit [IsAlgClosed k] in
lemma push_pair_left {A A' B : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] [CommRing B] [Algebra k B] (p : A →ₐ[k] B) (q : A' →ₐ[k] B) (x : Pt k C A) :
    push (pair p q) (push (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A') x) = push p x := pt_ext fun c ↦ by
  change pair p q (x c ⊗ₜ[k] 1) = p (x c)
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]

omit [IsAlgClosed k] in
lemma push_pair_right {A A' B : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] [CommRing B] [Algebra k B] (p : A →ₐ[k] B) (q : A' →ₐ[k] B) (x : Pt k C A') :
    push (pair p q) (push (Algebra.TensorProduct.includeRight : A' →ₐ[k] A ⊗[k] A') x) = push q x := pt_ext fun c ↦ by
  change pair p q (1 ⊗ₜ[k] x c) = q (x c)
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

variable (k C) in
/-- A family of points of the group, with an integral parameter space of finite type, which contains the unit element. -/
structure PointFamily where
  /-- The functions on the parameter space. -/
  A : Type u
  [ring : CommRing A]
  [algebra : Algebra k A]
  finiteType : Algebra.FiniteType k A
  isDomain : IsDomain A
  /-- The family. -/
  z : Pt k C A
  /-- The parameter of the unit element. -/
  one : A →ₐ[k] k
  push_one : push one z = 1

attribute [instance] PointFamily.ring PointFamily.algebra PointFamily.finiteType PointFamily.isDomain

namespace PointFamily

/-- The ideal of the functions which are zero on the family. -/
def ideal (P : PointFamily k C) : Ideal C := RingHom.ker (P.z.ofConv : C →+* P.A)

omit [IsAlgClosed k] in
lemma mem_ideal (P : PointFamily k C) {c : C} : c ∈ P.ideal ↔ P.z c = 0 := Iff.rfl

omit [IsAlgClosed k] in
lemma isPrime_ideal (P : PointFamily k C) : P.ideal.IsPrime := RingHom.ker_isPrime _

/-- The products of two members of the family. -/
noncomputable def double (P : PointFamily k C) : PointFamily k C where
  A := P.A ⊗[k] P.A
  finiteType := finiteType_tensor
  isDomain := isDomain_tensor
  z := push Algebra.TensorProduct.includeLeft P.z * push Algebra.TensorProduct.includeRight P.z
  one := pair P.one P.one
  push_one := by rw [map_mul, push_pair_left, push_pair_right, P.push_one, one_mul]

lemma mem_ideal_double {P : PointFamily k C} {c : C} : c ∈ P.double.ideal ↔
    (push (Algebra.TensorProduct.includeLeft : P.A →ₐ[k] P.A ⊗[k] P.A) P.z * push (Algebra.TensorProduct.includeRight : P.A →ₐ[k] P.A ⊗[k] P.A) P.z) c = 0 := Iff.rfl

lemma push_lift_double (P : PointFamily k C) {B : Type u} [CommRing B] [Algebra k B] (p q : P.A →ₐ[k] B) :
    push (pair p q : P.double.A →ₐ[k] B) P.double.z = push p P.z * push q P.z := by
  have h1 : push (pair p q) (push (Algebra.TensorProduct.includeLeft : P.A →ₐ[k] P.A ⊗[k] P.A) P.z * push (Algebra.TensorProduct.includeRight : P.A →ₐ[k] P.A ⊗[k] P.A) P.z) =
      push p P.z * push q P.z := by rw [map_mul, push_pair_left, push_pair_right]
  exact h1

lemma exists_push_double (P : PointFamily k C) {B : Type u} [CommRing B] [Algebra k B] (p : P.double.A →ₐ[k] B) :
    ∃ p₁ p₂ : P.A →ₐ[k] B, push p P.double.z = push p₁ P.z * push p₂ P.z :=
  ⟨p.comp Algebra.TensorProduct.includeLeft, p.comp Algebra.TensorProduct.includeRight, (map_mul (push p) _ _).trans rfl⟩

lemma ideal_double_le (P : PointFamily k C) : P.double.ideal ≤ P.ideal := fun c hc ↦ by
  have h1 := push_lift_double P (AlgHom.id k P.A) ((Algebra.ofId k P.A).comp P.one)
  have h2 : push ((Algebra.ofId k P.A).comp P.one) P.z = 1 := by
    have h3 : push ((Algebra.ofId k P.A).comp P.one) P.z = push (Algebra.ofId k P.A) (push P.one P.z) := rfl
    rw [h3, P.push_one, map_one]
  rw [h2, mul_one] at h1
  have h3 := congr(($h1).ofConv c)
  have h4 : P.z c = 0 := by
    refine Eq.trans h3.symm ?_
    have h5 : P.double.z c = 0 := hc
    exact (congrArg (pair (AlgHom.id k P.A) ((Algebra.ofId k P.A).comp P.one)) h5).trans (map_zero _)
  exact h4

/-- The inverses of the members of the family are members of the family, for rational points. -/
def HasInverses (P : PointFamily k C) : Prop := ∀ p : P.A →ₐ[k] k, ∃ q : P.A →ₐ[k] k, push q P.z = (push p P.z)⁻¹

/-- The conjugates of the members of the family are members of the family, for rational points. -/
def HasConjugates (P : PointFamily k C) : Prop := ∀ (g : Pt k C k) (p : P.A →ₐ[k] k), ∃ q : P.A →ₐ[k] k, push q P.z = g * push p P.z * g⁻¹

lemma HasInverses.double {P : PointFamily k C} (h : P.HasInverses) : P.double.HasInverses := fun p ↦ by
  obtain ⟨p₁, p₂, hp⟩ := exists_push_double P p
  obtain ⟨q₁, hq₁⟩ := h p₁
  obtain ⟨q₂, hq₂⟩ := h p₂
  exact ⟨_, (push_lift_double P q₂ q₁).trans (by rw [hq₁, hq₂, hp, mul_inv_rev])⟩

lemma HasConjugates.double {P : PointFamily k C} (h : P.HasConjugates) : P.double.HasConjugates := fun g p ↦ by
  obtain ⟨p₁, p₂, hp⟩ := exists_push_double P p
  obtain ⟨q₁, hq₁⟩ := h g p₁
  obtain ⟨q₂, hq₂⟩ := h g p₂
  refine ⟨_, (push_lift_double P q₁ q₂).trans ?_⟩
  rw [hq₁, hq₂, hp]
  group

/-- The families of products of `2 ^ n` members of a family. -/
noncomputable def iter (P : PointFamily k C) : ℕ → PointFamily k C
  | 0 => P
  | n + 1 => (iter P n).double

variable [Algebra.FiniteType k C]

/-- The ideals of the families of products are constant at some place. -/
lemma exists_ideal_eq (P : PointFamily k C) : ∃ n, (P.iter (n + 1)).ideal = (P.iter n).ideal := by
  classical
  have hnoeth : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have hfin (n : ℕ) : ∃ h : ℕ, (P.iter n).ideal.height = h := by
    have := (P.iter n).isPrime_ideal
    obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := (P.iter n).ideal))
    exact ⟨h, hh.symm⟩
  choose h hh using hfin
  have hex : ∃ m, ∃ n, h n = m := ⟨_, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hex
  refine ⟨n, ?_⟩
  have h1 := (P.iter (n + 1)).isPrime_ideal
  have h2 := (P.iter n).isPrime_ideal
  rcases (show (P.iter (n + 1)).ideal ≤ (P.iter n).ideal from ideal_double_le _).eq_or_lt with h3 | h3
  · exact h3
  · have h4 := Ideal.height_strict_mono_of_isPrime h3
    rw [hh, hh] at h4
    exact absurd ⟨n + 1, rfl⟩ (Nat.find_min hex (hn ▸ (by exact_mod_cast h4)))

end PointFamily

omit [IsAlgClosed k] in
/-- A character is multiplicative on points. -/
lemma groupLike_mul {χ : C} (hχ : IsGroupLikeElem k χ) {B : Type u} [CommRing B] [Algebra k B] (x y : Pt k C B) : (x * y) χ = x χ * y χ := by
  have h1 := HopfNormal.mul_apply (ι := Unit) (x := fun _ ↦ χ) (y := fun _ ↦ χ) (by simpa using hχ.comul_eq_tmul_self) x y
  simpa using h1

omit [IsAlgClosed k] in
/-- A character is trivial on commutators. -/
lemma groupLike_commutator {χ : C} (hχ : IsGroupLikeElem k χ) {B : Type u} [CommRing B] [Algebra k B] (x y : Pt k C B) : (x * y * x⁻¹ * y⁻¹) χ = 1 := by
  have hinv (z : Pt k C B) : z χ * z⁻¹ χ = 1 := by rw [← groupLike_mul hχ, mul_inv_cancel, one_apply, hχ.counit_eq_one, map_one]
  rw [groupLike_mul hχ, groupLike_mul hχ, groupLike_mul hχ]
  have h1 := hinv x
  have h2 := hinv y
  linear_combination (y χ * y⁻¹ χ) * h1 + h2

/-- A character which is trivial on a family is trivial on products. -/
lemma PointFamily.double_groupLike {P : PointFamily k C} {χ : C} (hχ : IsGroupLikeElem k χ) (h : P.z χ = 1) : P.double.z χ = 1 := by
  refine (groupLike_mul hχ (push (Algebra.TensorProduct.includeLeft : P.A →ₐ[k] P.A ⊗[k] P.A) P.z)
    (push (Algebra.TensorProduct.includeRight : P.A →ₐ[k] P.A ⊗[k] P.A) P.z)).trans ?_
  rw [push_apply, push_apply, h, map_one, map_one, one_mul]
  rfl

variable [Algebra.FiniteType k C] [IsDomain C]

/-- A family which is closed under products, inverses and conjugation defines an integral normal closed subgroup. -/
theorem exists_subgroup_of_family (P : PointFamily k C) (hdouble : P.double.ideal = P.ideal) (hinv : P.HasInverses) (hconj : P.HasConjugates) :
    ∃ (W : Type u) (_ : CommRing W) (_ : HopfAlgebra k W) (σ : C →ₐc[k] W), Function.Surjective σ ∧ IsDomain W ∧ HopfNormal.IsNormal σ ∧
      (∀ c, σ c = 0 ↔ P.z c = 0) ∧ ∀ χ, P.z χ = 1 → σ χ = 1 := by
  let J : Ideal C := P.ideal
  let θ : C →ₐ[k] P.A := P.z.ofConv
  let j : C ⧸ J →ₐ[k] P.A := Ideal.Quotient.liftₐ J θ fun x hx ↦ hx
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hJ : J.IsHopfIdeal k := by
    refine { counit_eq_zero := fun c hc ↦ ?_, map_mkQ_comul_eq_zero := fun c hc ↦ ?_, antipode_mem := fun c hc ↦ ?_ }
    · have h1 : push P.one P.z c = counit (R := k) c := by
        rw [P.push_one, one_apply]
        rfl
      rw [← h1, push_apply, show P.z c = 0 from hc, map_zero]
    · have hjj : Function.Injective (Algebra.TensorProduct.map j j) := TensorProduct.map_injective_of_flat_flat j.toLinearMap j.toLinearMap hj hj
      let m : C ⊗[k] C →ₐ[k] (C ⧸ J) ⊗[k] (C ⧸ J) := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ k J)
      change m (comul (R := k) c) = 0
      refine hjj ?_
      rw [map_zero]
      have h1 : c ∈ P.double.ideal := by
        rw [hdouble]
        exact hc
      rw [PointFamily.mem_ideal_double, AlgHom.convMul_apply] at h1
      have h2 : (Algebra.TensorProduct.map j j).comp m = Algebra.TensorProduct.lift (push (Algebra.TensorProduct.includeLeft : P.A →ₐ[k] P.A ⊗[k] P.A) P.z).ofConv
          (push (Algebra.TensorProduct.includeRight : P.A →ₐ[k] P.A ⊗[k] P.A) P.z).ofConv (fun _ _ ↦ Commute.all _ _) := Algebra.TensorProduct.ext' fun a b ↦ by
        rw [Algebra.TensorProduct.lift_tmul]
        change θ a ⊗ₜ[k] θ b = (θ a ⊗ₜ[k] (1 : P.A)) * ((1 : P.A) ⊗ₜ[k] θ b)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact (congr($h2 (comul (R := k) c))).trans h1
    · by_contra hne
      obtain ⟨p, hp⟩ := exists_point (k := k) (show P.z (HopfAlgebra.antipode k c) ≠ 0 from hne)
      obtain ⟨q, hq⟩ := hinv p
      refine hp ?_
      have h1 : p (P.z (HopfAlgebra.antipode k c)) = (push p P.z)⁻¹ c := rfl
      rw [h1, ← hq, push_apply, show P.z c = 0 from hc, map_zero]
  let σ : C →ₐc[k] C ⧸ J := Bialgebra.Quotient.mkBialgHom J
  have hσ : Function.Surjective σ := Ideal.Quotient.mk_surjective
  have hσ0 (c : C) : σ c = 0 ↔ P.z c = 0 := Ideal.Quotient.eq_zero_iff_mem
  have hJp : J.IsPrime := P.isPrime_ideal
  refine ⟨C ⧸ J, inferInstance, inferInstance, σ, hσ, Ideal.Quotient.isDomain J, ?_, hσ0, fun χ hχ ↦ hj ((show j (σ χ) = P.z χ from rfl).trans (hχ.trans (map_one j).symm))⟩
  refine isNormal_of_points hσ fun g c hc ↦ ?_
  refine hj ?_
  rw [map_zero]
  by_contra hne
  obtain ⟨p, hp⟩ := exists_point (k := k) hne
  obtain ⟨q, hq⟩ := hconj g p
  refine hp ?_
  have h1 : p (j ((push (Algebra.ofId k (C ⧸ J)) g * res σ (gen k (C ⧸ J)) * (push (Algebra.ofId k (C ⧸ J)) g)⁻¹) c)) = (g * push p P.z * g⁻¹) c := by
    rw [← push_apply j, ← push_apply p, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
    have e1 : push p (push j (push (Algebra.ofId k (C ⧸ J)) g)) = g := pt_ext fun c ↦ by
      change p (j (algebraMap k (C ⧸ J) (g c))) = g c
      rw [AlgHom.commutes, AlgHom.commutes]
      rfl
    have e2 : push j (res σ (gen k (C ⧸ J))) = P.z := rfl
    rw [e1, e2]
  rw [h1, ← hq, push_apply, (hσ0 c).mp hc, map_zero]

variable (k C) in
/-- The commutators. -/
noncomputable def commutatorFamily : PointFamily k C where
  A := C ⊗[k] C
  finiteType := finiteType_tensor
  isDomain := isDomain_tensor
  z := inl * inr C (gen k C) * inl⁻¹ * (inr C (gen k C))⁻¹
  one := pair (Bialgebra.counitAlgHom k C) (Bialgebra.counitAlgHom k C)
  push_one := by
    have h1 : push (pair (Bialgebra.counitAlgHom k C) (Bialgebra.counitAlgHom k C)) (inl : Pt k C (C ⊗[k] C)) = 1 :=
      push_pair_left (Bialgebra.counitAlgHom k C) (Bialgebra.counitAlgHom k C) (gen k C)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h1, one_mul, inv_one, mul_one, mul_inv_cancel]

/-- All commutators are members of the family. -/
lemma push_commutatorFamily {B : Type u} [CommRing B] [Algebra k B] (x y : Pt k C B) :
    push (pair x.ofConv y.ofConv : (commutatorFamily k C).A →ₐ[k] B) (commutatorFamily k C).z = x * y * x⁻¹ * y⁻¹ := by
  have h1 : push (pair x.ofConv y.ofConv) (inl : Pt k C (C ⊗[k] C)) = x := push_pair_left x.ofConv y.ofConv (gen k C)
  have h2 : push (pair x.ofConv y.ofConv) (inr C (gen k C)) = y := push_pair_right x.ofConv y.ofConv (gen k C)
  have h3 : push (pair x.ofConv y.ofConv) (inl * inr C (gen k C) * inl⁻¹ * (inr C (gen k C))⁻¹ : Pt k C (C ⊗[k] C)) = x * y * x⁻¹ * y⁻¹ := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h1, h2]
  exact h3

lemma exists_push_commutatorFamily {B : Type u} [CommRing B] [Algebra k B] (p : (commutatorFamily k C).A →ₐ[k] B) :
    ∃ x y : Pt k C B, push p (commutatorFamily k C).z = x * y * x⁻¹ * y⁻¹ := by
  let p' : C ⊗[k] C →ₐ[k] B := p
  refine ⟨push p' inl, push p' (inr C (gen k C)), ?_⟩
  have h3 : push p' (inl * inr C (gen k C) * inl⁻¹ * (inr C (gen k C))⁻¹ : Pt k C (C ⊗[k] C)) =
      push p' inl * push p' (inr C (gen k C)) * (push p' inl)⁻¹ * (push p' (inr C (gen k C)))⁻¹ := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  exact h3

lemma hasInverses_commutatorFamily : (commutatorFamily k C).HasInverses := fun p ↦ by
  obtain ⟨x, y, hxy⟩ := exists_push_commutatorFamily p
  refine ⟨_, (push_commutatorFamily y x).trans ?_⟩
  rw [hxy]
  group

lemma hasConjugates_commutatorFamily : (commutatorFamily k C).HasConjugates := fun g p ↦ by
  obtain ⟨x, y, hxy⟩ := exists_push_commutatorFamily p
  refine ⟨_, (push_commutatorFamily (g * x * g⁻¹) (g * y * g⁻¹)).trans ?_⟩
  rw [hxy]
  group

variable (k C) in
/-- There is an integral normal closed subgroup which contains all commutators, and on which every character of the group is trivial. -/
theorem exists_commutatorIdeal : ∃ (W : Type u) (_ : CommRing W) (_ : HopfAlgebra k W) (σ : C →ₐc[k] W), Function.Surjective σ ∧ IsDomain W ∧ HopfNormal.IsNormal σ ∧
    (∀ (B : Type u) [CommRing B] [Algebra k B] (x y : Pt k C B) (c : C), σ c = 0 → (x * y * x⁻¹ * y⁻¹) c = 0) ∧
      ∀ χ : C, IsGroupLikeElem k χ → σ χ = 1 := by
  obtain ⟨n, hn⟩ := (commutatorFamily k C).exists_ideal_eq
  have hdouble : ((commutatorFamily k C).iter n).double.ideal = ((commutatorFamily k C).iter n).ideal := hn
  have hinv : ((commutatorFamily k C).iter n).HasInverses := by
    have h (m : ℕ) : ((commutatorFamily k C).iter m).HasInverses := by
      induction m with
      | zero => exact hasInverses_commutatorFamily
      | succ m ih => exact ih.double
    exact h n
  have hconj : ((commutatorFamily k C).iter n).HasConjugates := by
    have h (m : ℕ) : ((commutatorFamily k C).iter m).HasConjugates := by
      induction m with
      | zero => exact hasConjugates_commutatorFamily
      | succ m ih => exact ih.double
    exact h n
  have hle : ((commutatorFamily k C).iter n).ideal ≤ (commutatorFamily k C).ideal := by
    have h (m : ℕ) : ((commutatorFamily k C).iter m).ideal ≤ (commutatorFamily k C).ideal := by
      induction m with
      | zero => exact le_rfl
      | succ m ih => exact (PointFamily.ideal_double_le _).trans ih
    exact h n
  have hchar (χ : C) (hχ : IsGroupLikeElem k χ) : ((commutatorFamily k C).iter n).z χ = 1 := by
    have h (m : ℕ) : ((commutatorFamily k C).iter m).z χ = 1 := by
      induction m with
      | zero => exact groupLike_commutator hχ inl (inr C (gen k C))
      | succ m ih => exact PointFamily.double_groupLike hχ ih
    exact h n
  obtain ⟨W, _, _, σ, hσ, hW, hσn, hσ0, hσ1⟩ := exists_subgroup_of_family _ hdouble hinv hconj
  refine ⟨W, _, _, σ, hσ, hW, hσn, fun B _ _ x y c hc ↦ ?_, fun χ hχ ↦ hσ1 χ (hchar χ hχ)⟩
  have h1 : c ∈ (commutatorFamily k C).ideal := hle ((hσ0 c).mp hc)
  have h2 : (commutatorFamily k C).z c = 0 := h1
  have h3 := congr(($(push_commutatorFamily x y)).ofConv c)
  refine Eq.trans h3.symm ?_
  exact (congrArg (pair x.ofConv y.ofConv) h2).trans (map_zero _)

end HopfRadical
