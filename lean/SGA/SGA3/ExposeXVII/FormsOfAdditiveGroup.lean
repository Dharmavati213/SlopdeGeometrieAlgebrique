/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.GaloisDescentSpan
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic


/-!
# SGA 3, Exposé XVII, 2.3 bis: forms of the additive group split by a Galois extension

Let `K / k` be a finite Galois extension and `B` a bialgebra over `k` (the algebra of functions of
an affine `k`-group `G`). That `G_K` is isomorphic to `𝔾_a` means that `K ⊗ B` is a polynomial
algebra `K[x]` on a primitive element `x` (`Δ x = x ⊗ 1 + 1 ⊗ x`).

* `exists_primitive_generator`: **2.3 bis**. Then `B` is a polynomial algebra `k[y]` on a primitive
  element `y`, i.e. `G ≅ 𝔾_a`.

SGA's proof: the automorphisms of `𝔾_a` are the homotheties, and `H¹(K/k, Kˣ) = 0` (Hilbert 90).
Here: `σ ∈ Gal(K/k)` acts on `K ⊗ B` by a semilinear ring automorphism (`galoisAlgHom`) that keeps
the counit, so it sends `x` to `c_σ x` (`exists_galoisAlgHom_eq_smul`, comparing degrees). `c` is
a cocycle; by Hilbert 90 (`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`)
`β⁻¹ x` is invariant for some `β`, so it is `1 ⊗ y` (`SGA.Foundations.sum_galoisAction`, with an
element of trace `1`). `k[y] → B` is bijective because its base change to `K` is (`K` is faithfully
flat over `k`).

Difference with SGA: groups are affine and given by their bialgebras; "trivialized by a finite
separable extension" is read with a Galois extension (SGA reduces to this case).
-/

open TensorProduct Polynomial

namespace SGA.SGA3.ExposeXVII

variable {k K B : Type*} [Field k] [Field K] [Algebra k K] [CommRing B] [Bialgebra k B]

variable (k B) in
/-- `b ↦ Δ b - b ⊗ 1 - 1 ⊗ b`: `b` is primitive iff this vanishes. -/
noncomputable def primDefect : B →ₗ[k] B ⊗[k] B :=
  Coalgebra.comul - (TensorProduct.mk k B B).flip 1 - TensorProduct.mk k B B 1

variable (k K B) in
/-- The counit of `K ⊗ B`, a `K`-algebra map to `K`. -/
noncomputable def counitK : K ⊗[k] B →ₐ[K] K :=
  (Algebra.TensorProduct.rid k K K).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K K) (Bialgebra.counitAlgHom k B))

lemma counitK_tmul (c : K) (b : B) :
    counitK k K B (c ⊗ₜ b) = Coalgebra.counit (R := k) (A := B) b • c := by
  simp [counitK, Algebra.smul_def, mul_comm]

/-- A primitive element has counit `0`. -/
lemma counitK_eq_zero_of_primitive {x : K ⊗[k] B}
    (hx : (primDefect k B).baseChange K x = 0) : counitK k K B x = 0 := by
  let e : B ⊗[k] B →ₗ[k] k := Coalgebra.counit ∘ₗ (TensorProduct.lid k B).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := B)).rTensor B
  have key (y : K ⊗[k] B) : TensorProduct.rid k K
      ((e.baseChange K) ((primDefect k B).baseChange K y)) = - counitK k K B y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz, neg_add]
    | tmul c b =>
      rw [counitK_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        TensorProduct.rid_tmul]
      have h1 : e (primDefect k B b) = - Coalgebra.counit (R := k) (A := B) b := by
        simp only [e, primDefect, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
          Coalgebra.rTensor_counit_comul, LinearMap.flip_apply, TensorProduct.mk_apply,
          LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
          Bialgebra.counit_one, map_smul, smul_eq_mul, mul_one, one_smul]
        ring
      rw [h1, neg_smul]
  have := key x
  rw [hx, map_zero, map_zero] at this
  exact neg_eq_zero.1 this.symm

variable (B) in
/-- The action of `σ ∈ Gal(K/k)` on `K ⊗ B`, as a ring automorphism (semilinear over `K`). -/
noncomputable abbrev galoisAlgHom (σ : Gal(K/k)) : K ⊗[k] B →ₐ[k] K ⊗[k] B :=
  Algebra.TensorProduct.map (σ : K →ₐ[k] K) (AlgHom.id k B)

lemma galoisAlgHom_algebraMap (σ : Gal(K/k)) (c : K) :
    galoisAlgHom B σ (algebraMap K (K ⊗[k] B) c) = algebraMap K (K ⊗[k] B) (σ c) := by
  simp [Algebra.TensorProduct.algebraMap_apply]

lemma galoisAlgHom_aeval (σ : Gal(K/k)) (x : K ⊗[k] B) (q : K[X]) :
    galoisAlgHom B σ (aeval x q) = aeval (galoisAlgHom B σ x) (q.map (σ : K →+* K)) := by
  rw [aeval_def, aeval_def, eval₂_map]
  change ((galoisAlgHom B σ : K ⊗[k] B →ₐ[k] K ⊗[k] B) : K ⊗[k] B →+* K ⊗[k] B)
    (eval₂ (algebraMap K (K ⊗[k] B)) x q) = _
  rw [Polynomial.hom_eval₂]
  congr 1

lemma galoisAlgHom_mul (σ τ : Gal(K/k)) (x : K ⊗[k] B) :
    galoisAlgHom B (σ * τ) x = galoisAlgHom B σ (galoisAlgHom B τ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c b => rfl

lemma counitK_galoisAlgHom (σ : Gal(K/k)) (x : K ⊗[k] B) :
    counitK k K B (galoisAlgHom B σ x) = σ (counitK k K B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c b =>
    rw [Algebra.TensorProduct.map_tmul, counitK_tmul, counitK_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, map_smul]

lemma galoisAlgHom_one (z : K ⊗[k] B) : galoisAlgHom B (1 : Gal(K/k)) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c b => rfl

/-- A semilinear automorphism of `K[x]` fixing the counit sends `x` to a multiple of `x`. -/
lemma exists_galoisAlgHom_eq_smul [FiniteDimensional k K] {x : K ⊗[k] B}
    (hx : Function.Bijective (aeval x : K[X] →ₐ[K] K ⊗[k] B)) (hε : counitK k K B x = 0)
    (σ : Gal(K/k)) : ∃ c : K, c ≠ 0 ∧ galoisAlgHom B σ x = c • x := by
  obtain ⟨f, hf⟩ := hx.2 (galoisAlgHom B σ x)
  obtain ⟨g, hg⟩ := hx.2 (galoisAlgHom B σ⁻¹ x)
  have hinv : galoisAlgHom B σ (galoisAlgHom B σ⁻¹ x) = x := by
    rw [← galoisAlgHom_mul, mul_inv_cancel, galoisAlgHom_one]
  have hcomp : aeval x (X : K[X]) = aeval x ((g.map (σ : K →+* K)).comp f) := by
    rw [aeval_X, aeval_comp, hf, ← galoisAlgHom_aeval, hg, hinv]
  have hXf := hx.1 hcomp
  have hdeg : f.natDegree = 1 := by
    have h := congrArg natDegree hXf
    rw [natDegree_X, natDegree_comp] at h
    exact (Nat.eq_one_of_mul_eq_one_left h.symm)
  have hf1 : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    eq_X_add_C_of_natDegree_le_one hdeg.le
  have hc : f.coeff 1 ≠ 0 := by
    have : f.leadingCoeff ≠ 0 := by
      rw [Ne, leadingCoeff_eq_zero]
      rintro rfl
      simp at hdeg
    rwa [leadingCoeff, hdeg] at this
  have h0 : f.coeff 0 = 0 := by
    have h := counitK_galoisAlgHom (B := B) σ x
    rw [hε, map_zero, ← hf, ← Polynomial.aeval_algHom_apply, hε, ← coeff_zero_eq_aeval_zero] at h
    exact h
  refine ⟨f.coeff 1, hc, ?_⟩
  rw [← hf, hf1, h0, C_0, add_zero, map_mul, aeval_C, aeval_X, Algebra.smul_def]
  simp only [coeff_C_mul_X, ↓reduceIte]

lemma galoisAction_eq (σ : Gal(K/k)) (z : K ⊗[k] B) :
    SGA.Foundations.galoisAction B σ z = galoisAlgHom B σ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c b => rfl

omit [Bialgebra k B] in
lemma tmul_injective_of_trace {V : Type*} [AddCommGroup V] [Module k V] {t : K}
    (ht : Algebra.trace k K t = 1) : Function.Injective fun v : V ↦ (1 : K) ⊗ₜ[k] v := by
  intro v w h
  let φ : K →ₗ[k] k := Algebra.trace k K ∘ₗ LinearMap.mulLeft k t
  have key (v : V) : TensorProduct.lid k V (φ.rTensor V ((1 : K) ⊗ₜ[k] v)) = v := by
    simp [φ, ht]
  rw [← key v, ← key w]
  exact congrArg _ (congrArg _ h)

variable [FiniteDimensional k K] [IsGalois k K]

/-- **XVII 2.3 bis**, for Hopf algebras: let `K / k` be a finite Galois extension and `B` a
bialgebra over `k`. If `K ⊗ B` is the polynomial algebra `K[x]` on a primitive element `x`, then
`B` is the polynomial algebra `k[y]` on a primitive element `y`. -/
theorem exists_primitive_generator {x : K ⊗[k] B}
    (hprim : (primDefect k B).baseChange K x = 0)
    (hx : Function.Bijective (aeval x : K[X] →ₐ[K] K ⊗[k] B)) :
    ∃ y : B, primDefect k B y = 0 ∧ Function.Bijective (aeval y : k[X] →ₐ[k] B) := by
  classical
  have hε := counitK_eq_zero_of_primitive hprim
  have hx0 : x ≠ 0 := by
    intro h
    have := hx.1 (show aeval x (X : K[X]) = aeval x 0 by rw [aeval_X, map_zero, h])
    exact X_ne_zero this
  choose c hc0 hc using exists_galoisAlgHom_eq_smul hx hε
  let u : Gal(K/k) → Kˣ := fun σ ↦ Units.mk0 (c σ) (hc0 σ)
  have hsmul (σ : Gal(K/k)) (a : K) (z : K ⊗[k] B) :
      galoisAlgHom B σ (a • z) = σ a • galoisAlgHom B σ z := by
    rw [Algebra.smul_def, map_mul, galoisAlgHom_algebraMap, ← Algebra.smul_def]
  have hcoc : groupCohomology.IsMulCocycle₁ u := by
    intro σ τ
    ext
    have h1 := galoisAlgHom_mul σ τ x
    rw [hc, hc, hsmul, hc, smul_smul] at h1
    have h2 : (c (σ * τ) - σ (c τ) * c σ) • x = 0 := by rw [sub_smul, h1, sub_self]
    have h3 := (smul_eq_zero.1 h2).resolve_right hx0
    simpa [u, sub_eq_zero] using h3
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units u hcoc
  have hβ' (σ : Gal(K/k)) : σ (β : K) = c σ * β := by
    have h := congrArg Units.val (hβ σ)
    rw [Units.val_div_eq_div_val, div_eq_iff (Units.ne_zero β)] at h
    simpa [u, AlgEquiv.smul_units_def] using h
  set b : K := (β : K)⁻¹ with hb
  have hb0 : b ≠ 0 := inv_ne_zero (Units.ne_zero β)
  set y' : K ⊗[k] B := b • x with hy'
  have hinv (σ : Gal(K/k)) : galoisAlgHom B σ y' = y' := by
    rw [hy', hsmul, hc, smul_smul, hb, map_inv₀, hβ', mul_inv, mul_assoc, mul_left_comm,
      inv_mul_cancel₀ (hc0 σ), mul_one]
  -- `y'` is invariant, hence comes from `B`
  obtain ⟨t, ht⟩ := Algebra.trace_surjective (K := k) (L := K) 1
  have hy'eq : y' = (1 : K) ⊗ₜ[k] (TensorProduct.lid k B
      ((Algebra.trace k K).rTensor B (t • y'))) := by
    rw [← SGA.Foundations.sum_galoisAction]
    simp only [galoisAction_eq, hsmul, hinv, ← Finset.sum_smul]
    rw [← trace_eq_sum_automorphisms, ht, map_one, one_smul]
  set y : B := TensorProduct.lid k B ((Algebra.trace k K).rTensor B (t • y')) with hy
  refine ⟨y, ?_, ?_⟩
  · apply tmul_injective_of_trace (K := K) ht
    change (1 : K) ⊗ₜ[k] primDefect k B y = (1 : K) ⊗ₜ[k] 0
    rw [tmul_zero, ← LinearMap.baseChange_tmul, ← hy'eq, hy', map_smul, hprim, smul_zero]
  · -- `aeval y'` is bijective: it is `aeval x` after the substitution `X ↦ b X`
    have hcomp (p : K[X]) : aeval y' p = aeval x (p.comp (C b * X)) := by
      rw [aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]
    have hsub : Function.Bijective fun p : K[X] ↦ p.comp (C b * X) := by
      refine Function.bijective_iff_has_inverse.2 ⟨fun p ↦ p.comp (C b⁻¹ * X), fun p ↦ ?_,
        fun p ↦ ?_⟩ <;>
      · simp only [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
          mul_inv_cancel₀ hb0, inv_mul_cancel₀ hb0, C_1, one_mul, comp_X]
    have hy'bij : Function.Bijective (aeval y' : K[X] →ₐ[K] K ⊗[k] B) := by
      have : ((aeval y' : K[X] →ₐ[K] K ⊗[k] B) : K[X] → K ⊗[k] B) =
          fun p : K[X] ↦ aeval x (p.comp (C b * X)) := funext hcomp
      rw [this]
      exact hx.comp hsub
    -- the base change of `aeval y` is `aeval y'`
    have hbase (p : K[X]) : (aeval y : k[X] →ₐ[k] B).toLinearMap.lTensor K
        (polyEquivTensor' k K p) = aeval y' p := by
      have h : (Algebra.TensorProduct.map (AlgHom.id K K) (aeval y : k[X] →ₐ[k] B)).comp
          (polyEquivTensor' k K).toAlgHom = aeval y' := by
        refine Polynomial.algHom_ext ?_
        simp [polyEquivTensor_apply, hy'eq]
      exact congr($h p)
    have hlt : Function.Bijective ((aeval y : k[X] →ₐ[k] B).toLinearMap.lTensor K) := by
      have : ((aeval y : k[X] →ₐ[k] B).toLinearMap.lTensor K : K ⊗[k] k[X] → K ⊗[k] B) =
          (aeval y' : K[X] →ₐ[K] K ⊗[k] B) ∘ (polyEquivTensor' k K).symm := by
        funext z
        obtain ⟨p, rfl⟩ := (polyEquivTensor' k K).surjective z
        rw [Function.comp_apply, AlgEquiv.symm_apply_apply, hbase]
      rw [this]
      exact hy'bij.comp (polyEquivTensor' k K).symm.bijective
    exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective k K _).1 hlt

end SGA.SGA3.ExposeXVII
