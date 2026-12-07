/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Henselian

/-!
# Hensel's lemma for standard étale algebras

For a standard étale algebra `B = A[t, g(t)⁻¹]/(p(t))` (`StandardEtalePresentation`):

* `StandardEtalePresentation.ringHom_ext`: ring homomorphisms out of `B` agreeing on `A` and on
  `t` are equal;
* `StandardEtalePresentation.exists_root`: for a henselian local ring `R` with `c : A → R` and a
  homomorphism `ev : R → K` to a field with kernel `𝔪_R`, a `K`-point of `B` over `ev ∘ c` whose
  value at `t` is a value of `ev` lifts to a root `τ ∈ R` of `p` with `g(τ)` a unit, i.e. to an
  `A`-algebra map `B → R` (Hensel's lemma; Stacks Project, Tag 04GG).
-/

noncomputable section

open Polynomial IsLocalRing

variable {A Bh : Type*} [CommRing A] [CommRing Bh] [Algebra A Bh]

lemma Polynomial.apply_aeval_eq_eval_map {K : Type*} [CommRing K]
    (χ : Bh →+* K) (b : Bh) (p : A[X]) :
    χ (aeval b p) = (p.map (χ.comp (algebraMap A Bh))).eval (χ b) := by
  rw [aeval_def, eval_map, hom_eval₂]

/-- Two ring homomorphisms out of a standard étale algebra `A[t, g(t)⁻¹]/(p(t))` agreeing on `A`
and on `t` are equal. -/
lemma StandardEtalePresentation.ringHom_ext {K : Type*} [CommRing K]
    (P : StandardEtalePresentation A Bh) {ψ₁ ψ₂ : Bh →+* K}
    (hA : ψ₁.comp (algebraMap A Bh) = ψ₂.comp (algebraMap A Bh)) (hx : ψ₁ P.x = ψ₂ P.x) :
    ψ₁ = ψ₂ := by
  let : Algebra A K := (ψ₁.comp (algebraMap A Bh)).toAlgebra
  let ψ₁' : Bh →ₐ[A] K := { ψ₁ with commutes' := fun a ↦ rfl }
  let ψ₂' : Bh →ₐ[A] K := { ψ₂ with commutes' := fun a ↦ (congrArg (· a) hA).symm }
  have : ψ₁'.comp P.equivRing.symm.toAlgHom = ψ₂'.comp P.equivRing.symm.toAlgHom :=
    StandardEtalePair.hom_ext (by simpa [ψ₁', ψ₂'] using hx)
  ext b
  have := congrArg (fun φ ↦ φ (P.equivRing b)) this
  simpa [ψ₁', ψ₂'] using this

/-- **Hensel's lemma for standard étale algebras**: let `R` be a henselian local ring with a
homomorphism `c : A → R` and a homomorphism `ev : R → K` to a field with kernel `𝔪_R`. A point
`χ : A[t, g(t)⁻¹]/(p(t)) → K` over `ev ∘ c` whose value `χ(t)` is a value of `ev` lifts to a root
`τ ∈ R` of `p` with `ev(τ) = χ(t)` and `g(τ)` invertible. -/
lemma StandardEtalePresentation.exists_root {R K : Type*} [CommRing R] [HenselianLocalRing R]
    [Field K] (P : StandardEtalePresentation A Bh) (c : A →+* R) (ev : R →+* K)
    (hev : RingHom.ker ev = maximalIdeal R) (χ : Bh →+* K)
    (hχ : χ.comp (algebraMap A Bh) = ev.comp c) {a₀ : R} (ha₀ : ev a₀ = χ P.x) :
    ∃ τ : R, (P.f.map c).IsRoot τ ∧ ev τ = χ P.x ∧ IsUnit ((P.g.map c).eval τ) := by
  have key (p : A[X]) (r : R) : ev ((p.map c).eval r) = (p.map (ev.comp c)).eval (ev r) := by
    rw [eval_map, hom_eval₂, ← eval_map]
  have hunit (r : R) (hr : ev r ≠ 0) : IsUnit r := by
    by_contra h
    exact hr (RingHom.mem_ker.mp (hev ▸ (mem_maximalIdeal r).mpr h))
  have hf : (P.f.map c).eval a₀ ∈ maximalIdeal R := by
    rw [← hev, RingHom.mem_ker, key, ha₀, ← hχ, ← Polynomial.apply_aeval_eq_eval_map,
      P.hasMap.1, map_zero]
  have hf' : IsUnit ((P.f.map c).derivative.eval a₀) := by
    refine hunit _ ?_
    rw [derivative_map, key, ha₀, ← hχ, ← Polynomial.apply_aeval_eq_eval_map]
    exact (P.hasMap.isUnit_derivative_f.map χ).ne_zero
  obtain ⟨τ, hτ, hτa⟩ := HenselianLocalRing.is_henselian _ (P.monic_f.map c) a₀ hf hf'
  have hτ' : ev τ = χ P.x := by
    rw [← hev, RingHom.mem_ker, map_sub, sub_eq_zero] at hτa
    rw [hτa, ha₀]
  refine ⟨τ, hτ, hτ', hunit _ ?_⟩
  rw [key, hτ', ← hχ, ← Polynomial.apply_aeval_eq_eval_map]
  exact (P.hasMap.2.map χ).ne_zero
