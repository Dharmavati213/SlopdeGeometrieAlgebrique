/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.BaseChangeCover
import SGA.SGA1.ExposeXI.ArtinSchreierCohomology
import SGA.SGA1.ExposeXI.PicardComparison

/-!
# SGA 1, Exposé XI, 6.6 and 6.10: the examples

XI.6.6 says `H¹(S, μ_n) ≅ ₙPic(S)` if every element of `A = Γ(S, 𝒪_S)` is an `n`-th power, and XI.6.10
says `H¹(S, ℤ/p) ≅ H¹(S, 𝒪_S)^F` if every element of `A` has the form `b - bᵖ`. SGA gives examples:

* `A` is a product of algebraically closed fields (`kummerRightPic_bijective_of_pi`,
  `artinSchreierRight_bijective_of_pi`);
* XI.6.6: `S` is reduced and proper over an algebraically closed field
  (`kummerRightPic_bijective_of_isProper`);
* XI.6.10: `S` is proper over an algebraically closed field
  (`artinSchreierRight_bijective_of_isProper`).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA1.ExposeXI

section Algebra

/-- In a product of algebraically closed fields every element is an `n`-th power. -/
lemma exists_pow_eq_of_pi {A : Type*} [CommRing A] {ι : Type*} {K : ι → Type*} [∀ i, Field (K i)]
    [∀ i, IsAlgClosed (K i)] (e : A ≃+* ∀ i, K i) (n : ℕ) [NeZero n] (a : A) : ∃ b, b ^ n = a := by
  choose c hc using fun i ↦ IsAlgClosed.exists_pow_nat_eq (e a i) (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨e.symm c, e.injective ?_⟩
  rw [map_pow, e.apply_symm_apply]
  exact funext hc

/-- In a product of algebraically closed fields every element has the form `b - bᵖ`. -/
lemma exists_sub_pow_eq_of_pi {A : Type*} [CommRing A] {ι : Type*} {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)] (e : A ≃+* ∀ i, K i) (p : ℕ) (hp : 1 < p) (a : A) :
    ∃ b, b - b ^ p = a := by
  have key (i : ι) : ∃ c : K i, c - c ^ p = e a i := by
    let f : Polynomial (K i) := Polynomial.X ^ p - Polynomial.X + Polynomial.C (e a i)
    have hlt : (-Polynomial.X + Polynomial.C (e a i) : Polynomial (K i)).degree < (p : ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · rw [Polynomial.degree_neg, Polynomial.degree_X]
        exact_mod_cast hp
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by omega : 0 < p))
    have hf : f.degree = p := by
      have : f = Polynomial.X ^ p + (-Polynomial.X + Polynomial.C (e a i)) := by ring
      rw [this, Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root f (by
      rw [hf]
      exact_mod_cast (by omega : p ≠ 0))
    refine ⟨c, ?_⟩
    have : c ^ p - c + e a i = 0 := by simpa [f, Polynomial.IsRoot] using hc
    linear_combination -this
  choose c hc using key
  refine ⟨e.symm c, e.injective ?_⟩
  rw [map_sub, map_pow, e.apply_symm_apply]
  exact funext hc

variable (k : Type*) [Field k] [IsAlgClosed k]

/-- A finite reduced algebra over an algebraically closed field is a product of copies of it. -/
lemma exists_ringEquiv_pi (A : Type u) [CommRing A] [Algebra k A] [Module.Finite k A]
    [IsReduced A] : ∃ ι : Type u, Nonempty (A ≃+* (ι → k)) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  refine ⟨MaximalSpectrum A, 
    ⟨(IsArtinianRing.equivPi A).toRingEquiv.trans (RingEquiv.piCongrRight fun m ↦ ?_)⟩⟩
  have : m.asIdeal.IsMaximal := m.isMaximal
  let := Ideal.Quotient.field m.asIdeal
  have : Module.Finite k (A ⧸ m.asIdeal) :=
    .of_surjective (Ideal.Quotient.mkₐ k m.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
  exact (RingEquiv.ofBijective (algebraMap k (A ⧸ m.asIdeal))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral)).symm

/-- In a finite reduced algebra over an algebraically closed field every element is an `n`-th
power. -/
lemma exists_pow_eq_of_finite (A : Type u) [CommRing A] [Algebra k A] [Module.Finite k A]
    [IsReduced A] (n : ℕ) [NeZero n] (a : A) : ∃ b, b ^ n = a := by
  obtain ⟨ι, ⟨e⟩⟩ := exists_ringEquiv_pi k A
  exact exists_pow_eq_of_pi e n a

/-- In a finite algebra over an algebraically closed field of characteristic `p`, every element has the
form `b - bᵖ`. First solve the equation modulo nilpotent elements. A nilpotent element `c` is equal to
`b - bᵖ` for the finite sum `b = c + cᵖ + c^{p²} + ⋯`. -/
lemma exists_sub_pow_eq_of_finite (A : Type u) [CommRing A] [Algebra k A] [Module.Finite k A] (p : ℕ)
    [Fact p.Prime] [CharP A p] (a : A) : ∃ b, b - b ^ p = a := by
  -- modulo the nilradical
  let N := nilradical A
  have : IsReduced (A ⧸ N) := (Ideal.isRadical_iff_quotient_reduced N).mp
    (Ideal.radical_isRadical ⊥)
  have : Module.Finite k (A ⧸ N) :=
    .of_surjective (Ideal.Quotient.mkₐ k N).toLinearMap Ideal.Quotient.mk_surjective
  obtain ⟨ι, ⟨e⟩⟩ := exists_ringEquiv_pi k (A ⧸ N)
  obtain ⟨b₀, hb₀⟩ := exists_sub_pow_eq_of_pi e p (Fact.out : p.Prime).one_lt (Ideal.Quotient.mk N a)
  obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective b₀
  obtain ⟨m, hm⟩ : IsNilpotent (a - (b₁ - b₁ ^ p)) := by
    rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_pow, hb₀, sub_self]
  set c := a - (b₁ - b₁ ^ p)
  -- the nilpotent part
  let s (r : ℕ) : A := ∑ i ∈ Finset.range r, c ^ p ^ i
  have hs (r : ℕ) : s r - s r ^ p = c - c ^ p ^ r := by
    induction r with
    | zero => simp [s, (Fact.out : p.Prime).ne_zero]
    | succ r ih =>
      have h₁ : s (r + 1) = s r + c ^ p ^ r := Finset.sum_range_succ _ _
      have h₂ : s (r + 1) ^ p = s r ^ p + c ^ p ^ (r + 1) := by
        rw [h₁, add_pow_char, ← pow_mul, ← pow_succ]
      rw [h₂, h₁]
      linear_combination ih
  have hzero : c ^ p ^ m = 0 :=
    pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hm
  refine ⟨b₁ + s m, ?_⟩
  have h := hs m
  rw [hzero, sub_zero] at h
  rw [add_pow_char]
  have hc : c = a - (b₁ - b₁ ^ p) := rfl
  linear_combination h + hc

end Algebra

section Kummer

variable {S : Scheme.{u}} (n : ℕ) [NeZero n]

/-- XI.6.6, first example: `Γ(S, 𝒪_S)` is a product of algebraically closed fields. -/
theorem kummerRightPic_bijective_of_pi {ι : Type*} {K : ι → Type*} [∀ i, Field (K i)]
    [∀ i, IsAlgClosed (K i)] (e : Γ(S, ⊤) ≃+* ∀ i, K i) :
    Function.Bijective (kummerRightPic (S := S) n) :=
  kummerRightPic_bijective n (exists_pow_eq_of_pi e n)

/-- The ring of global functions of a proper scheme over a field is finite over the field. -/
lemma finite_specStructureRingHom {k : Type u} [Field k] (f : S ⟶ Spec (.of k)) [IsProper f] :
    f.specStructureRingHom.Finite := by
  rw [Scheme.Hom.specStructureRingHom, CommRingCat.hom_comp]
  exact RingHom.Finite.comp
    (CohomologyAux.finite_app_of_isProper f (isAffineOpen_top (Spec (.of k))))
    (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2)

/-- XI.6.6, second example: `S` is reduced and proper over an algebraically closed field. -/
theorem kummerRightPic_bijective_of_isProper {k : Type u} [Field k] [IsAlgClosed k]
    (f : S ⟶ Spec (.of k)) [IsProper f] [AlgebraicGeometry.IsReduced S] :
    Function.Bijective (kummerRightPic (S := S) n) := by
  let := f.specStructureRingHom.toAlgebra
  have : Module.Finite k Γ(S, ⊤) := finite_specStructureRingHom f
  exact kummerRightPic_bijective n (exists_pow_eq_of_finite k Γ(S, ⊤) n)

end Kummer

section ArtinSchreier

variable (S : Scheme.{u}) (p : ℕ) [hp : Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- XI.6.10, first example: `Γ(S, 𝒪_S)` is a product of algebraically closed fields. -/
theorem artinSchreierRight_bijective_of_pi {ι : Type*} {K : ι → Type*} [∀ i, Field (K i)]
    [∀ i, IsAlgClosed (K i)] (e : Γ(S, ⊤) ≃+* ∀ i, K i) :
    Function.Bijective (artinSchreierRight S p hS) :=
  artinSchreierRight_bijective S p hS (exists_sub_pow_eq_of_pi e p hp.out.one_lt)

/-- XI.6.10, second example: `S` is proper over an algebraically closed field. (It need not be
reduced.) -/
theorem artinSchreierRight_bijective_of_isProper {k : Type u} [Field k] [IsAlgClosed k]
    (f : S ⟶ Spec (.of k)) [IsProper f] : Function.Bijective (artinSchreierRight S p hS) := by
  let := f.specStructureRingHom.toAlgebra
  have : Module.Finite k Γ(S, ⊤) := finite_specStructureRingHom f
  refine artinSchreierRight_bijective S p hS fun a ↦ ?_
  rcases subsingleton_or_nontrivial Γ(S, ⊤) with h | h
  · exact ⟨0, Subsingleton.elim _ _⟩
  · have : CharP Γ(S, ⊤) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hS
    exact exists_sub_pow_eq_of_finite k Γ(S, ⊤) p a

end ArtinSchreier

end SGA.SGA1.ExposeXI
