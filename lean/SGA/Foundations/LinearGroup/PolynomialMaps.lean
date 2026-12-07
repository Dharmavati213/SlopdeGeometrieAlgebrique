/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Nullstellensatz

/-!
# Closed sets of points over an algebraically closed field, and polynomial maps

Let `k` be a field and `σ` a finite type. A set of points of `σ → k` is closed for the Zariski topology if it is the set of zeros of an ideal of
polynomials (`MvPolynomial.IsZariskiClosed`).

* `evalMap P`: the polynomial map defined by a family `P` of polynomials. The preimage of a closed set is closed.
* `mem_of_infinite_curve`: if a polynomial curve is in a closed set for infinitely many values, it is in this set for all values.
* `exists_evalMap_eq_evalMap`: over an algebraically closed field, two polynomial maps on closed sets, whose images have the same closure, have a common
  value.
-/

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace MvPolynomial

section Field

variable {k : Type*} [Field k] {σ τ : Type*}

/-- A set of points is closed for the Zariski topology if it is the set of zeros of an ideal. -/
def IsZariskiClosed (Z : Set (σ → k)) : Prop := ∃ I : Ideal (MvPolynomial σ k), Z = zeroLocus k I

lemma isZariskiClosed_iff {Z : Set (σ → k)} : IsZariskiClosed Z ↔ ∀ x, (∀ f ∈ vanishingIdeal k Z, eval x f = 0) → x ∈ Z := by
  constructor
  · rintro ⟨I, rfl⟩ x hx
    rw [mem_zeroLocus_iff]
    intro f hf
    rw [aeval_eq_eval]
    exact hx f (le_vanishingIdeal_zeroLocus I hf)
  · intro h
    refine ⟨vanishingIdeal k Z, Set.Subset.antisymm (zeroLocus_vanishingIdeal_le Z) fun x hx ↦ h x fun f hf ↦ ?_⟩
    have h1 := (mem_zeroLocus_iff.mp hx) f hf
    rwa [aeval_eq_eval] at h1

lemma mem_vanishingIdeal_iff_eval {Z : Set (σ → k)} {f : MvPolynomial σ k} : f ∈ vanishingIdeal k Z ↔ ∀ x ∈ Z, eval x f = 0 := by
  rw [mem_vanishingIdeal_iff]
  simp only [aeval_eq_eval]

/-- The closure of a set. -/
lemma isZariskiClosed_zeroLocus (I : Ideal (MvPolynomial σ k)) : IsZariskiClosed (zeroLocus k I) := ⟨I, rfl⟩

lemma isZariskiClosed_univ : IsZariskiClosed (Set.univ : Set (σ → k)) := isZariskiClosed_iff.mpr fun _ _ ↦ trivial

lemma IsZariskiClosed.inter {Z Z' : Set (σ → k)} (h : IsZariskiClosed Z) (h' : IsZariskiClosed Z') : IsZariskiClosed (Z ∩ Z') := by
  rw [isZariskiClosed_iff] at h h' ⊢
  exact fun x hx ↦ ⟨h x fun f hf ↦ hx f (vanishingIdeal_anti_mono Set.inter_subset_left hf),
    h' x fun f hf ↦ hx f (vanishingIdeal_anti_mono Set.inter_subset_right hf)⟩

lemma isZariskiClosed_setOf_forall {ι : Type*} (f : ι → MvPolynomial σ k) : IsZariskiClosed {x | ∀ i, eval x (f i) = 0} :=
  isZariskiClosed_iff.mpr fun _ hx i ↦ hx (f i) (mem_vanishingIdeal_iff_eval.mpr fun _ hy ↦ hy i)

lemma IsZariskiClosed.zeroLocus_subset {Z Z' : Set (σ → k)} (h : IsZariskiClosed Z') (hle : Z ⊆ Z') : zeroLocus k (vanishingIdeal k Z) ⊆ Z' :=
  fun x hx ↦ isZariskiClosed_iff.mp h x fun f hf ↦ by
    have h1 := (mem_zeroLocus_iff.mp hx) f (vanishingIdeal_anti_mono hle hf)
    rwa [aeval_eq_eval] at h1

/-- The polynomial map defined by a family of polynomials. -/
noncomputable def evalMap (P : τ → MvPolynomial σ k) (x : σ → k) (t : τ) : k := eval x (P t)

lemma eval_evalMap (P : τ → MvPolynomial σ k) (x : σ → k) (f : MvPolynomial τ k) : eval (evalMap P x) f = eval x (aeval P f) := by
  have h1 := comp_aeval_apply P (aeval (R := k) x) f
  rw [aeval_eq_eval] at h1
  rw [h1]
  rfl

lemma IsZariskiClosed.preimage {Z : Set (τ → k)} (h : IsZariskiClosed Z) (P : τ → MvPolynomial σ k) : IsZariskiClosed (evalMap P ⁻¹' Z) := by
  rw [isZariskiClosed_iff] at h ⊢
  refine fun x hx ↦ h _ fun f hf ↦ ?_
  rw [eval_evalMap]
  refine hx _ (mem_vanishingIdeal_iff_eval.mpr fun y hy ↦ ?_)
  rw [← eval_evalMap]
  exact mem_vanishingIdeal_iff_eval.mp hf _ hy

/-- If a polynomial curve is in a closed set for infinitely many values, it is in this set for all values. -/
lemma IsZariskiClosed.mem_of_infinite_curve {Z : Set (σ → k)} (h : IsZariskiClosed Z) (w : σ → Polynomial k) {A : Set k} (hA : A.Infinite)
    (hw : ∀ a ∈ A, (fun s ↦ (w s).eval a) ∈ Z) (a : k) : (fun s ↦ (w s).eval a) ∈ Z := by
  refine isZariskiClosed_iff.mp h _ fun f hf ↦ ?_
  have h1 (b : k) : eval (fun s ↦ (w s).eval b) f = (aeval w f).eval b := by
    have h2 := comp_aeval_apply w (Polynomial.aeval (R := k) b) f
    rw [Polynomial.coe_aeval_eq_eval] at h2
    rw [h2]
    rfl
  have h2 : aeval w f = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (hA.mono fun b hb ↦ by
    change (aeval w f).eval b = 0
    rw [← h1]
    exact mem_vanishingIdeal_iff_eval.mp hf _ (hw b hb))
  rw [h1, h2, Polynomial.eval_zero]

end Field

section AlgClosed

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {σ σ' τ : Type} [Finite σ] [Finite σ']

omit [IsAlgClosed k] in
/-- A fibre product of two injective ring maps from a ring that is not zero is not zero. -/
lemma nontrivial_tensorProduct_of_injective {B R R' : Type u} [CommRing B] [Nontrivial B] [CommRing R] [CommRing R'] [Algebra B R] [Algebra B R']
    (h : Function.Injective (algebraMap B R)) (h' : Function.Injective (algebraMap B R')) : Nontrivial (R ⊗[B] R') := by
  obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal B)) bot_ne_top
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective h p hp
  obtain ⟨q', hq', hqp'⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective h' p hp
  let f : Spec (.of R) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (algebraMap B R))
  let g : Spec (.of R') ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (algebraMap B R'))
  obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) (⟨q, hq⟩ : PrimeSpectrum R) (⟨q', hq'⟩ : PrimeSpectrum R')
    (PrimeSpectrum.ext (hqp.trans hqp'.symm))
  have z' : PrimeSpectrum (R ⊗[B] R') := (pullbackSpecIso B R R').hom z
  exact ⟨⟨0, 1, fun h01 ↦ z'.2.ne_top ((Ideal.eq_top_iff_one _).mpr (h01 ▸ zero_mem _))⟩⟩

/-- Over an algebraically closed field, let `P` and `P'` be polynomial maps on closed sets `Y` and `Y'`, with `Y` not empty. If the images have the same
closure (the same polynomials vanish on them), then they meet. -/
theorem exists_evalMap_eq_evalMap {Y : Set (σ → k)} {Y' : Set (σ' → k)} (hY : IsZariskiClosed Y) (hY' : IsZariskiClosed Y') (hne : Y.Nonempty)
    (P : τ → MvPolynomial σ k) (P' : τ → MvPolynomial σ' k)
    (h : ∀ f : MvPolynomial τ k, (∀ y ∈ Y, eval (evalMap P y) f = 0) ↔ ∀ y ∈ Y', eval (evalMap P' y) f = 0) :
    ∃ y ∈ Y, ∃ y' ∈ Y', evalMap P y = evalMap P' y' := by
  let J := vanishingIdeal k Y
  let J' := vanishingIdeal k Y'
  let φ : MvPolynomial τ k →+* MvPolynomial σ k ⧸ J := (Ideal.Quotient.mk J).comp (aeval P).toRingHom
  let φ' : MvPolynomial τ k →+* MvPolynomial σ' k ⧸ J' := (Ideal.Quotient.mk J').comp (aeval P').toRingHom
  have hφ (f : MvPolynomial τ k) : φ f = 0 ↔ ∀ y ∈ Y, eval (evalMap P y) f = 0 := by
    refine Ideal.Quotient.eq_zero_iff_mem.trans (mem_vanishingIdeal_iff_eval.trans ?_)
    simp only [eval_evalMap]
    rfl
  have hφ' (f : MvPolynomial τ k) : φ' f = 0 ↔ ∀ y ∈ Y', eval (evalMap P' y) f = 0 := by
    refine Ideal.Quotient.eq_zero_iff_mem.trans (mem_vanishingIdeal_iff_eval.trans ?_)
    simp only [eval_evalMap]
    rfl
  have hker (f : MvPolynomial τ k) : f ∈ RingHom.ker φ → φ' f = 0 := fun hf ↦ (hφ' f).mpr ((h f).mp ((hφ f).mp hf))
  let B := MvPolynomial τ k ⧸ RingHom.ker φ
  let a : B →+* MvPolynomial σ k ⧸ J := Ideal.Quotient.lift _ φ fun f hf ↦ hf
  let a' : B →+* MvPolynomial σ' k ⧸ J' := Ideal.Quotient.lift _ φ' hker
  have ha : Function.Injective a := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have ha' : Function.Injective a' := RingHom.lift_injective_of_ker_le_ideal _ _ fun f hf ↦ (hφ f).mpr ((h f).mpr ((hφ' f).mp hf))
  let := a.toAlgebra
  let := a'.toAlgebra
  have hB : Nontrivial B := by
    obtain ⟨y, hy⟩ := hne
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    have h1 : (1 : MvPolynomial τ k) ∈ RingHom.ker φ := htop ▸ Submodule.mem_top
    have h2 := (hφ 1).mp h1 y hy
    rw [map_one] at h2
    exact one_ne_zero h2
  let T := (MvPolynomial σ k ⧸ J) ⊗[B] (MvPolynomial σ' k ⧸ J')
  have hT : Nontrivial T := nontrivial_tensorProduct_of_injective ha ha'
  let i : MvPolynomial σ k →+* T := (Algebra.TensorProduct.includeLeftRingHom).comp (Ideal.Quotient.mk J)
  let i' : MvPolynomial σ' k →+* T := (Algebra.TensorProduct.includeRight (R := B) (A := MvPolynomial σ k ⧸ J)).toRingHom.comp (Ideal.Quotient.mk J')
  have hii (f : MvPolynomial τ k) : i (aeval P f) = i' (aeval P' f) := by
    have h1 : i (aeval P f) = algebraMap B T (Ideal.Quotient.mk _ f) := rfl
    have h2 : i' (aeval P' f) = algebraMap B T (Ideal.Quotient.mk _ f) :=
      (Algebra.TensorProduct.includeRight (R := B) (A := MvPolynomial σ k ⧸ J)).commutes (Ideal.Quotient.mk _ f)
    rw [h1, h2]
  let ψ : MvPolynomial (σ ⊕ σ') k →+* T := eval₂Hom (i.comp C) (Sum.elim (fun s ↦ i (X s)) fun s ↦ i' (X s))
  have hψl (f : MvPolynomial σ k) : ψ (rename Sum.inl f) = i f := by
    have h1 : ψ.comp (rename Sum.inl : MvPolynomial σ k →ₐ[k] _).toRingHom = i := by
      refine ringHom_ext (fun c ↦ ?_) fun s ↦ ?_
      · simp [ψ]
      · simp [ψ]
    exact congr($h1 f)
  have hψr (f : MvPolynomial σ' k) : ψ (rename Sum.inr f) = i' f := by
    have h1 : ψ.comp (rename Sum.inr : MvPolynomial σ' k →ₐ[k] _).toRingHom = i' := by
      refine ringHom_ext (fun c ↦ ?_) fun s ↦ ?_
      · have h2 := hii (C c)
        rw [aeval_C, aeval_C] at h2
        simpa [ψ] using h2
      · simp [ψ]
    exact congr($h1 f)
  have hL : RingHom.ker ψ ≠ ⊤ := RingHom.ker_ne_top ψ
  obtain ⟨z, hz⟩ : (zeroLocus k (RingHom.ker ψ)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h1 := vanishingIdeal_zeroLocus_eq_radical (K := k) (RingHom.ker ψ)
    rw [hempty, vanishingIdeal_empty] at h1
    exact hL (Ideal.radical_eq_top.mp h1.symm)
  have hz' (f : MvPolynomial (σ ⊕ σ') k) (hf : ψ f = 0) : eval z f = 0 := by
    have h1 := mem_zeroLocus_iff.mp hz f hf
    rwa [aeval_eq_eval] at h1
  refine ⟨z ∘ Sum.inl, isZariskiClosed_iff.mp hY _ fun f hf ↦ ?_, z ∘ Sum.inr, isZariskiClosed_iff.mp hY' _ fun f hf ↦ ?_, funext fun t ↦ ?_⟩
  · rw [← eval_rename]
    refine hz' _ ((hψl f).trans ?_)
    change Algebra.TensorProduct.includeLeftRingHom (Ideal.Quotient.mk J f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  · rw [← eval_rename]
    refine hz' _ ((hψr f).trans ?_)
    change Algebra.TensorProduct.includeRight (R := B) (Ideal.Quotient.mk J' f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  · change eval (z ∘ Sum.inl) (P t) = eval (z ∘ Sum.inr) (P' t)
    rw [← eval_rename, ← eval_rename, ← sub_eq_zero, ← map_sub]
    refine hz' _ ?_
    have h1 := hii (X t)
    rw [aeval_X, aeval_X] at h1
    rw [map_sub, hψl, hψr, h1, sub_self]

end AlgClosed

end MvPolynomial
