/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.RingTheory.LocalRing.Module

/-!
# SGA 1, Exposé XI, 5.2: alternating forms and quadratic forms

XI.5.2 says that torsors under the symplectic group `Sp(2n)` are locally trivial, because a
nondegenerate alternating form on a locally free module is locally isomorphic to the standard form,
and that the same is false for the orthogonal group, already over a field, because there are quadratic
forms over a field which are not isomorphic to the standard form. Here are the two facts about forms:

* `exists_symplectic_equiv`: over a local ring, every nondegenerate alternating form on a finite free
  module is isomorphic to the standard form;
* `not_equivalent_neg_sq`: the quadratic form `-x²` over `ℝ` is not isomorphic to the form `x²`.

The translation to torsors (the descent of modules with a form) is not formalized.
-/

namespace SGA.SGA1.ExposeXI

open LinearMap

variable {R : Type*} [CommRing R]

/-- The standard alternating form on `Rᵏ × Rᵏ`. -/
def standardAlternating (k : ℕ) (p q : (Fin k → R) × (Fin k → R)) : R :=
  ∑ i, (p.1 i * q.2 i - p.2 i * q.1 i)

lemma standardAlternating_succ (k : ℕ) (p q : (Fin (k + 1) → R) × (Fin (k + 1) → R)) :
    standardAlternating (k + 1) p q = (p.1 0 * q.2 0 - p.2 0 * q.1 0) +
      standardAlternating k (Fin.tail p.1, Fin.tail p.2) (Fin.tail q.1, Fin.tail q.2) := by
  rw [standardAlternating, Fin.sum_univ_succ]
  rfl

section Step

variable {M : Type*} [AddCommGroup M] [Module R M] (B : LinearMap.BilinForm R M) (hB : B.IsAlt) (e f : M)

/-- The vectors orthogonal to `e` and `f`. -/
def orthogonalPair : Submodule R M := ker (B e) ⊓ ker (B f)

variable (hef : B e f = 1)

include hB hef in
lemma sub_mem_orthogonalPair (x : M) :
    x - (B x f • e + B e x • f) ∈ orthogonalPair B e f := by
  have hfe : B f e = -1 := by rw [← hB.neg_eq e f, hef]
  have hxf : B f x = - B x f := (hB.neg_eq x f).symm
  have hee : B e e = 0 := hB.self_eq_zero e
  have hff : B f f = 0 := hB.self_eq_zero f
  exact ⟨by simp [mem_ker, hef, hee], by simp [mem_ker, hfe, hff, hxf]⟩

/-- The projection to the vectors orthogonal to `e` and `f`. -/
def projOrthogonalPair : M →ₗ[R] orthogonalPair B e f where
  toFun x := ⟨x - (B x f • e + B e x • f), sub_mem_orthogonalPair B hB e f hef x⟩
  map_add' x y := by
    ext
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, add_smul]
    abel
  map_smul' r x := by
    ext
    simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul, RingHom.id_apply, smul_eq_mul,
      mul_smul, smul_sub, smul_add]

lemma projOrthogonalPair_coe (x : orthogonalPair B e f) :
    projOrthogonalPair B hB e f hef x = x := by
  have h₁ : B e x = 0 := x.2.1
  have h₂ : B (x : M) f = 0 := by
    rw [← hB.neg_eq f (x : M), show B f x = 0 from x.2.2, neg_zero]
  ext
  simp [projOrthogonalPair, h₁, h₂]

end Step

/-- XI.5.2, the fact about alternating forms: over a local ring `R`, every nondegenerate alternating
form on a finite free `R`-module is isomorphic to the standard alternating form on some `Rᵏ × Rᵏ`
(nondegenerate: the form is an isomorphism of `M` onto its dual).

SGA says it for a locally free module on a scheme, where the isomorphism exists locally. -/
theorem exists_symplectic_equiv [IsLocalRing R] (n : ℕ) : ∀ {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Free R M] (B : LinearMap.BilinForm R M), B.IsAlt →
    Function.Bijective B → Module.finrank R M < n →
    ∃ (k : ℕ) (φ : ((Fin k → R) × (Fin k → R)) ≃ₗ[R] M),
      ∀ p q, B (φ p) (φ q) = standardAlternating k p q := by
  induction n with
  | zero =>
    intro M _ _ _ _ B hB hbij hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro M _ _ _ _ B hB hbij hn
    rcases subsingleton_or_nontrivial M with hM | hM
    · refine ⟨0, LinearEquiv.ofSubsingleton _ _, fun p q ↦ ?_⟩
      simp [standardAlternating, Subsingleton.elim (LinearEquiv.ofSubsingleton _ M p) 0]
    -- a pair `e`, `f` with `B e f = 1`
    let c := Module.Free.chooseBasis R M
    obtain ⟨i₀⟩ : Nonempty (Module.Free.ChooseBasisIndex R M) := c.index_nonempty
    let e := c i₀
    obtain ⟨v, hv⟩ := hbij.2 (-(c.coord i₀))
    have hef : B e v = 1 := by
      rw [← hB.neg_eq v e, hv]
      simp [e]
    have hve : B v e = -1 := by rw [← hB.neg_eq e v, hef]
    have hee : B e e = 0 := hB.self_eq_zero e
    have hvv : B v v = 0 := hB.self_eq_zero v
    let N := orthogonalPair B e v
    let π := projOrthogonalPair B hB e v hef
    have hπ : π.comp N.subtype = LinearMap.id :=
      LinearMap.ext fun x ↦ projOrthogonalPair_coe B hB e v hef x
    have hπs : Function.Surjective π := fun x ↦ ⟨x, LinearMap.congr_fun hπ x⟩
    have : Module.Finite R N := Module.Finite.of_surjective π hπs
    have : Module.Projective R N := Module.Projective.of_split N.subtype π hπ
    have : Module.Free R N := Module.free_of_flat_of_isLocalRing
    -- the decomposition of a vector
    have hdec (x : M) : x = (B x v • e + B e x • v) + (π x : M) := by
      simp [π, projOrthogonalPair]
    have hNe (x : N) : B (x : M) e = 0 := by
      rw [← hB.neg_eq e (x : M), show B e x = 0 from x.2.1, neg_zero]
    have hNv (x : N) : B (x : M) v = 0 := by
      rw [← hB.neg_eq v (x : M), show B v x = 0 from x.2.2, neg_zero]
    let BN : LinearMap.BilinForm R N := (B.domRestrict₁₂ N N)
    have hBN : BN.IsAlt := fun x ↦ hB (x : M)
    have hBNbij : Function.Bijective BN := by
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro x hx
        have h0 : B (x : M) = 0 := by
          ext y
          rw [hdec y, map_add, map_add, map_smul, map_smul, hNe, hNv]
          have : B (x : M) (π y : M) = 0 := LinearMap.congr_fun hx (π y)
          simp [this]
        exact Subtype.ext (hbij.1 (h0.trans (map_zero B).symm))
      · intro ψ
        obtain ⟨x, hx⟩ := hbij.2 (ψ.comp π)
        refine ⟨π x, LinearMap.ext fun y ↦ ?_⟩
        have h1 : B x (y : M) = ψ y := by
          rw [hx]
          exact congrArg ψ (projOrthogonalPair_coe B hB e v hef y)
        have h2 : B x (y : M) = B (π x : M) (y : M) := by
          conv_lhs => rw [hdec x]
          simp [show B e (y : M) = 0 from y.2.1, show B v (y : M) = 0 from y.2.2]
        exact h2.symm.trans h1
    -- the three parts of `a e + b v + x`
    have hBv (a b : R) (x : N) : B (a • e + b • v + (x : M)) v = a := by
      simp [hef, hvv, hNv]
    have hBe (a b : R) (x : N) : B e (a • e + b • v + (x : M)) = b := by
      simp [hef, hee, show B e (x : M) = 0 from x.2.1]
    have hπ' (a b : R) (x : N) : π (a • e + b • v + (x : M)) = x := by
      ext
      change (a • e + b • v + (x : M)) - (B (a • e + b • v + (x : M)) v • e +
        B e (a • e + b • v + (x : M)) • v) = x
      rw [hBv, hBe]
      abel
    let T : ((R × R) × N) ≃ₗ[R] M :=
      { toFun := fun t ↦ t.1.1 • e + t.1.2 • v + (t.2 : M)
        map_add' := fun t t' ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
          abel
        map_smul' := fun r t ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, mul_smul,
            smul_add, RingHom.id_apply]
        invFun := fun x ↦ ((B x v, B e x), π x)
        left_inv := fun t ↦ by
          simp only [hBv, hBe, hπ']
        right_inv := fun x ↦ (hdec x).symm }
    have hlt : Module.finrank R N < n := by
      have h₁ := T.finrank_eq
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h₁
      omega
    obtain ⟨k, φ, hφ⟩ := ih BN hBN hBNbij hlt
    let L : ((Fin (k + 1) → R) × (Fin (k + 1) → R)) ≃ₗ[R] M :=
      { toFun := fun p ↦ p.1 0 • e + p.2 0 • v + (φ (Fin.tail p.1, Fin.tail p.2) : M)
        map_add' := fun p q ↦ by
          have : (Fin.tail (p + q).1, Fin.tail (p + q).2) =
              (Fin.tail p.1, Fin.tail p.2) + (Fin.tail q.1, Fin.tail q.2) := rfl
          rw [this, map_add]
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, add_smul]
          abel
        map_smul' := fun r p ↦ by
          have : (Fin.tail (r • p).1, Fin.tail (r • p).2) =
              r • (Fin.tail p.1, Fin.tail p.2) := rfl
          rw [this, map_smul]
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul,
            mul_smul, smul_add, RingHom.id_apply]
        invFun := fun x ↦ (Fin.cons (B x v) (φ.symm (π x)).1, Fin.cons (B e x) (φ.symm (π x)).2)
        left_inv := fun p ↦ by
          simp only [hBv, hBe, hπ', LinearEquiv.symm_apply_apply, Fin.cons_self_tail]
        right_inv := fun x ↦ by
          simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta, LinearEquiv.apply_symm_apply]
          exact (hdec x).symm }
    refine ⟨k + 1, L, fun p q ↦ ?_⟩
    have hN₁ (x : N) : B e (x : M) = 0 := x.2.1
    have hN₂ (x : N) : B v (x : M) = 0 := x.2.2
    have hN₃ (x y : N) : B (x : M) (y : M) = BN x y := rfl
    change B (p.1 0 • e + p.2 0 • v + (φ (Fin.tail p.1, Fin.tail p.2) : M))
      (q.1 0 • e + q.2 0 • v + (φ (Fin.tail q.1, Fin.tail q.2) : M)) = _
    rw [standardAlternating_succ, ← hφ, ← hN₃]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hee, hvv,
      hef, hve, hNe, hNv, hN₁, hN₂]
    ring

/-- XI.5.2, the remark on the orthogonal group: the quadratic form `-x²` of rank `1` over
`ℝ` is not isomorphic to the standard form `x²`. (That `-x²` is nondegenerate is clear and is not part
of the statement.) -/
theorem not_equivalent_neg_sq :
    ¬ (-(QuadraticMap.sq : QuadraticForm ℝ ℝ)).Equivalent (QuadraticMap.sq : QuadraticForm ℝ ℝ) := by
  rintro ⟨e⟩
  have h := e.map_app 1
  simp only [QuadraticMap.sq_apply, _root_.neg_apply, mul_one] at h
  nlinarith [mul_self_nonneg (e 1)]

end SGA.SGA1.ExposeXI
