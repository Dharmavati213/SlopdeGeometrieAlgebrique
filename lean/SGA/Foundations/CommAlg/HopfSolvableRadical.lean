/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.Solvable
import SGA.Foundations.CommAlg.HopfPoints

/-!
# The radical of an affine group over an algebraically closed field

Let `C` be a commutative Hopf algebra of finite type over an algebraically closed field `k`, and a domain (the functions on a smooth connected affine group `G`).

* `HopfRadical.IsSolvableNormal J`: the ideal `J` defines an integral normal closed subgroup of `G` whose group of rational points is solvable.
* `HopfRadical.exists_solvable_product`: for two such subgroups `U` and `V`, there is one which contains both: the closure of `U V`.
* `HopfRadical.exists_solvableRadical`: there is a largest one (the smallest ideal), the radical.
-/

open TensorProduct Coalgebra HopfNormal

namespace HopfRadical

universe u

variable {k : Type u} [Field k] {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- A group that is the product of a solvable normal subgroup and a solvable subgroup is solvable. Here the two subgroups are given by homomorphisms. -/
lemma isSolvable_of_mul {X Y Z : Type*} [Group X] [Group Y] [Group Z] [Group.IsSolvable X] [Group.IsSolvable Y] (f : X →* Z) (g : Y →* Z)
    (hf : ∀ (z : Z) (x : X), ∃ x', z * f x * z⁻¹ = f x') (h : ∀ z, ∃ x y, z = f x * g y) : Group.IsSolvable Z := by
  have hn : f.range.Normal := ⟨by
    rintro _ ⟨x, rfl⟩ z
    obtain ⟨x', hx'⟩ := hf z x
    exact ⟨x', hx'.symm⟩⟩
  have h1 : Function.Surjective ((QuotientGroup.mk' f.range).comp g) := fun q ↦ by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective f.range q
    obtain ⟨x, y, rfl⟩ := h z
    refine ⟨y, ?_⟩
    have h2 : QuotientGroup.mk' f.range (f x) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
    rw [MonoidHom.comp_apply, map_mul, h2, one_mul]
  have h2 : Group.IsSolvable (Z ⧸ f.range) := Group.isSolvable_of_surjective h1
  refine Group.isSolvable_of_ker_le_range f (QuotientGroup.mk' f.range) ?_
  rw [QuotientGroup.ker_mk']

/-- The ideal `J` defines an integral normal closed subgroup with solvable group of rational points. -/
def IsSolvableNormal (J : Ideal C) : Prop :=
  ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra k D) (π : C →ₐc[k] D), Function.Surjective π ∧ RingHom.ker (π : C →+* D) = J ∧ IsDomain D ∧ Group.IsSolvable (Pt k D k) ∧
    HopfNormal.IsNormal π

variable [IsAlgClosed k] [Algebra.FiniteType k C] [IsDomain C]

/-- Two integral normal subgroups with solvable groups of rational points are contained in a third one. -/
theorem exists_solvable_product {J J' : Ideal C} (hJ : IsSolvableNormal (k := k) J) (hJ' : IsSolvableNormal (k := k) J') : ∃ I, IsSolvableNormal (k := k) I ∧ I ≤ J ∧ I ≤ J' := by
  obtain ⟨D, _, _, π, hπ, rfl, hD, hDs, hDn⟩ := hJ
  obtain ⟨E, _, _, ρ, hρ, rfl, hE, hEs, hEn⟩ := hJ'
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
  · -- solvable
    obtain ⟨π', hπ'⟩ := exists_bialgHom_factor σ hσ π hIπ
    obtain ⟨ρ', hρ'⟩ := exists_bialgHom_factor σ hσ ρ hIρ
    have hπn : HopfNormal.IsNormal π' := isNormal_factor hσ (by rw [hπ']; exact hDn)
    refine isSolvable_of_mul (res π' : Pt k D k →* Pt k W k) (res ρ' : Pt k E k →* Pt k W k) (fun g x ↦ hπn k g x) fun g ↦ ?_
    obtain ⟨x, y, hxy⟩ := exists_mul_of_closure hDn hσ hσ0 g
    refine ⟨x, y, res_injective hσ ?_⟩
    rw [hxy, map_mul, ← hπ', ← hρ']
    rfl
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
/-- The trivial subgroup is an integral normal solvable subgroup. -/
lemma isSolvableNormal_counit : IsSolvableNormal (k := k) (RingHom.ker (Bialgebra.counitAlgHom k C : C →+* k)) := by
  have h0 (A : Type u) [CommRing A] [Algebra k A] (n : Pt k k A) : n = 1 := pt_ext fun r ↦ (n.ofConv.commutes r).trans ((1 : Pt k k A).ofConv.commutes r).symm
  refine ⟨k, inferInstance, inferInstance, Bialgebra.counitBialgHom k C, fun r ↦ ⟨algebraMap k C r, Bialgebra.counit_algebraMap r⟩, rfl, inferInstance,
    Group.isSolvable_of_comm fun a b ↦ by rw [h0 k a, h0 k b], fun A _ _ g n ↦ ⟨1, ?_⟩⟩
  rw [h0 A n, map_one, mul_one, mul_inv_cancel]

variable (k C) in
/-- XIX 1.2 for the algebras of functions: there is a largest integral normal closed subgroup with solvable group of rational points, the radical. (The smallest ideal `J`.) -/
theorem exists_solvableRadical : ∃ J : Ideal C, IsSolvableNormal (k := k) J ∧ ∀ J', IsSolvableNormal (k := k) J' → J ≤ J' := by
  classical
  have hnoeth : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have hprime (J : Ideal C) (hJ : IsSolvableNormal (k := k) J) : J.IsPrime := by
    obtain ⟨D, _, _, π, -, rfl, hD, -⟩ := hJ
    exact RingHom.ker_isPrime (π : C →+* D)
  have hex : ∃ n : ℕ, ∃ J : Ideal C, IsSolvableNormal (k := k) J ∧ J.height = n := by
    have h1 := isSolvableNormal_counit k C
    have h2 := hprime _ h1
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := RingHom.ker (Bialgebra.counitAlgHom k C : C →+* k)))
    exact ⟨n, _, h1, hn.symm⟩
  obtain ⟨J, hJ, hJh⟩ := Nat.find_spec hex
  refine ⟨J, hJ, fun J' hJ' ↦ ?_⟩
  obtain ⟨I, hI, hIJ, hIJ'⟩ := exists_solvable_product hJ hJ'
  have hIp := hprime I hI
  have hJp := hprime J hJ
  rcases hIJ.eq_or_lt with rfl | hlt
  · exact hIJ'
  · have h1 := Ideal.height_strict_mono_of_isPrime hlt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := I))
    rw [hJh, ← hn] at h1
    exact absurd ⟨I, hI, hn.symm⟩ (Nat.find_min hex (by exact_mod_cast h1))

end HopfRadical
