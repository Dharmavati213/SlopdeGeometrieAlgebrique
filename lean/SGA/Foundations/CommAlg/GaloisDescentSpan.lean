/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis


/-!
# Galois descent for subspaces, and linear forms with no rational zero in common

Let `K / k` be a finite Galois extension and `V` a `k`-vector space; `Gal(K/k)` acts on `K ⊗ V`
through the first factor (`galoisAction`).

* `exists_galoisDualBasis`: there are `a i`, `b i ∈ K` with `∑ i, a i * g (b i) = [g = 1]` for
  `g ∈ Gal(K/k)` (the trace-dual basis of a basis, and Dedekind's independence of characters).
* `eq_span_tmul_of_galoisAction_mem` (Speiser's lemma): a `K`-subspace of `K ⊗ V` stable under
  `Gal(K/k)` is spanned by its elements `1 ⊗ v`. The sum of the conjugates of any `z ∈ K ⊗ V` is
  of this form (`sum_galoisAction`), and `w = ∑ i, a i • ∑ g, g (b i • w)`.
* `exists_forall_evalTensorDual_ne_zero` (SGA 3 XIV, appendix, lemma 4): if `θ₁, …, θ_n` is a basis
  of `K ⊗ V^∨`, with `V` finite-dimensional, some `x ∈ V` has `θ_i(x) ≠ 0` for all `i`.
-/

open TensorProduct

namespace SGA.Foundations

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]

variable (k K) in
open Classical in
/-- A finite Galois extension has a "dual basis for its Galois group": elements `a i`, `b i` with
`∑ i, a i * g (b i) = [g = 1]`. Take a basis `b` and the dual basis `a` for the trace form; then
`x = ∑ g, (∑ i, a i * g (b i)) * g x`, and the automorphisms are linearly independent (Dedekind). -/
theorem exists_galoisDualBasis : ∃ (n : ℕ) (a b : Fin n → K),
    ∀ g : Gal(K/k), ∑ i, a i * g (b i) = if g = 1 then 1 else 0 := by
  classical
  let bk : Module.Basis (Fin (Module.finrank k K)) k K := Module.finBasis k K
  have hnd := traceForm_nondegenerate k K
  let ak := (Algebra.traceForm k K).dualBasis hnd bk
  refine ⟨_, ak, bk, ?_⟩
  set c : Gal(K/k) → K := fun g ↦ ∑ i, ak i * g (bk i)
  have hx (x : K) : x = ∑ i, algebraMap k K (Algebra.trace k K (x * bk i)) * ak i := by
    conv_lhs => rw [← ak.sum_repr x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, Algebra.smul_def]
  have hsum (x : K) : ∑ g, c g * g x = x := by
    conv_rhs => rw [hx x]
    simp only [trace_eq_sum_automorphisms, map_mul, c, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring
  -- Dedekind
  let φ : Gal(K/k) → (K →* K) := fun g ↦ (g : K ≃+* K).toMonoidHom
  have hφ : Function.Injective φ := fun g h hgh ↦ AlgEquiv.ext fun x ↦ DFunLike.congr_fun hgh x
  have hli := (linearIndependent_monoidHom K K).comp φ hφ
  intro g
  have := Fintype.linearIndependent_iff.1 hli (fun g ↦ c g - if g = 1 then 1 else 0) (by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, φ]
    rw [sub_eq_zero]
    exact (hsum x).trans rfl) g
  rwa [sub_eq_zero] at this

variable {V : Type*} [AddCommGroup V] [Module k V]

variable (V) in
/-- The action of `g ∈ Gal(K/k)` on `K ⊗ V`, through the first factor. -/
noncomputable abbrev galoisAction (g : Gal(K/k)) : K ⊗[k] V →ₗ[k] K ⊗[k] V :=
  g.toLinearMap.rTensor V

omit [FiniteDimensional k K] [IsGalois k K] in
lemma galoisAction_smul (g : Gal(K/k)) (c : K) (z : K ⊗[k] V) :
    galoisAction V g (c • z) = g c • galoisAction V g z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul l v =>
    rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.smul_tmul', AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
      smul_eq_mul, smul_eq_mul, map_mul]

omit [FiniteDimensional k K] [IsGalois k K] in
lemma galoisAction_one (z : K ⊗[k] V) : galoisAction V (1 : Gal(K/k)) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul l v => rfl

/-- The sum of the conjugates of an element of `K ⊗ V` comes from `V`. -/
lemma sum_galoisAction (z : K ⊗[k] V) : ∑ g : Gal(K/k), galoisAction V g z =
    (1 : K) ⊗ₜ[k] (TensorProduct.lid k V ((Algebra.trace k K).rTensor V z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy, tmul_add]
  | tmul l v =>
    simp only [LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply, TensorProduct.lid_tmul]
    rw [← TensorProduct.sum_tmul, ← trace_eq_sum_automorphisms, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]

/-- **Galois descent for subspaces** (Speiser): a `K`-subspace of `K ⊗ V` which is stable under
`Gal(K/k)` is spanned by its elements of the form `1 ⊗ v`. -/
theorem eq_span_tmul_of_galoisAction_mem (W : Submodule K (K ⊗[k] V))
    (hW : ∀ g : Gal(K/k), ∀ w ∈ W, galoisAction V g w ∈ W) :
    W = Submodule.span K ((fun v : V ↦ (1 : K) ⊗ₜ[k] v) '' {v | (1 : K) ⊗ₜ[k] v ∈ W}) := by
  classical
  refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.2 fun _ ⟨v, hv, h⟩ ↦ h ▸ hv)
  obtain ⟨n, a, b, hab⟩ := exists_galoisDualBasis k K
  have hw' : w = ∑ i, a i • ∑ g : Gal(K/k), galoisAction V g (b i • w) := by
    simp only [galoisAction_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hab, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, galoisAction_one]
  rw [hw']
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [sum_galoisAction]
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  change _ ∈ W
  rw [← sum_galoisAction]
  exact Submodule.sum_mem _ fun g _ ↦ hW g _ (W.smul_mem _ hw)


omit [FiniteDimensional k K] [IsGalois k K] in
lemma galoisAction_mul (g h : Gal(K/k)) (z : K ⊗[k] V) :
    galoisAction V (g * h) z = galoisAction V g (galoisAction V h z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c v => rfl

section LinearForms

variable (K) in
/-- The evaluation at `x ∈ V` of the elements of `K ⊗ V^∨`, linear forms on `K ⊗ V`. -/
noncomputable def evalTensorDual (x : V) : K ⊗[k] Module.Dual k V →ₗ[K] K :=
  (AlgebraTensorModule.rid k K K).toLinearMap ∘ₗ (Module.Dual.eval k V x).baseChange K

omit [FiniteDimensional k K] [IsGalois k K] in
lemma evalTensorDual_tmul (x : V) (c : K) (φ : Module.Dual k V) :
    evalTensorDual K x (c ⊗ₜ φ) = algebraMap k K (φ x) * c := by
  simp [evalTensorDual, Algebra.smul_def]

omit [FiniteDimensional k K] [IsGalois k K] in
lemma evalTensorDual_galoisAction (x : V) (g : Gal(K/k)) (θ : K ⊗[k] Module.Dual k V) :
    evalTensorDual K x (galoisAction (Module.Dual k V) g θ) = g (evalTensorDual K x θ) := by
  induction θ using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul c φ =>
    rw [LinearMap.rTensor_tmul, evalTensorDual_tmul, evalTensorDual_tmul, AlgEquiv.toLinearMap_apply, map_mul,
      AlgEquiv.commutes]


open Classical in
/-- **SGA 3 XIV, appendix, lemma 4**: let `K / k` be a finite Galois extension, `V` a
finite-dimensional `k`-vector space and `θ₁, …, θ_n` a basis of `K ⊗ V^∨`, the linear forms on
`K ⊗ V`. Then some `x ∈ V` has `θ_i(x) ≠ 0` for every `i`. (SGA: `k` finite, `θ_i` over `k̄`; they
are defined over a finite Galois extension.) The span `W_i` of the conjugates of `θ_i` is spanned
by elements `1 ⊗ u` (`eq_span_tmul_of_galoisAction_mem`); expanding the determinant of the `θ_i`
gives such `u_i ∈ W_i` forming a basis of `V^∨`; any `x` with `u_i(x) = 1` will do. -/
theorem exists_forall_evalTensorDual_ne_zero [FiniteDimensional k V] {n : ℕ}
    (θ : Fin n → K ⊗[k] Module.Dual k V) (hθ : LinearIndependent K θ)
    (hn : n = Module.finrank k V) : ∃ x : V, ∀ i, evalTensorDual K x (θ i) ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · exact ⟨0, fun i ↦ i.elim0⟩
  have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  set U := Module.Dual k V
  let W : Fin n → Submodule K (K ⊗[k] U) := fun i ↦
    Submodule.span K (Set.range fun g : Gal(K/k) ↦ galoisAction U g (θ i))
  have hWstable (i : Fin n) : ∀ g : Gal(K/k), ∀ w ∈ W i, galoisAction U g w ∈ W i := by
    intro g w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h, rfl⟩ := hy
      rw [← galoisAction_mul]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [galoisAction_smul]; exact Submodule.smul_mem _ _ hy
  have hθW (i : Fin n) : θ i ∈ W i := Submodule.subset_span ⟨1, galoisAction_one _⟩
  -- `θ i` is a combination of elements `1 ⊗ u` of `W i`
  have hrep (i : Fin n) : ∃ l : U →₀ K, (↑l.support : Set U) ⊆ {u | (1 : K) ⊗ₜ[k] u ∈ W i} ∧
      θ i = ∑ u ∈ l.support, l u • ((1 : K) ⊗ₜ[k] u) := by
    have h := hθW i
    rw [eq_span_tmul_of_galoisAction_mem (W i) (hWstable i)] at h
    obtain ⟨l, hl, hl'⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 h
    exact ⟨l, hl, by rw [← hl', Finsupp.linearCombination_apply, Finsupp.sum]⟩
  choose l hlsupp hlθ using hrep
  -- the determinant of the `θ_i` in a basis of `K ⊗ U`
  have hU : Module.finrank k U = n := by rw [hn, Subspace.dual_finrank_eq]
  let f : Module.Basis (Fin n) k U := Module.finBasisOfFinrankEq k U hU
  let B := Algebra.TensorProduct.basis K f
  have hdet : B.det θ ≠ 0 := by
    have hspan : Submodule.span K (Set.range θ) = ⊤ :=
      hθ.span_eq_top_of_card_eq_finrank' (by
        rw [Module.finrank_baseChange, hU, Fintype.card_fin])
    exact ((Module.Basis.is_basis_iff_det B).1 ⟨hθ, hspan⟩).ne_zero
  have hθ' : θ = fun i ↦ ∑ u ∈ (l i).support, l i u • ((1 : K) ⊗ₜ[k] u) := funext hlθ
  rw [hθ', ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum_finset] at hdet
  obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  rw [MultilinearMap.map_smul_univ, AlternatingMap.coe_multilinearMap] at hrne
  have hdet' : B.det (fun i ↦ (1 : K) ⊗ₜ[k] r i) ≠ 0 := right_ne_zero_of_smul hrne
  have hliK : LinearIndependent K (fun i ↦ (1 : K) ⊗ₜ[k] r i) :=
    ((Module.Basis.is_basis_iff_det B).2 (Ne.isUnit hdet')).1
  have hlik : LinearIndependent k r :=
    LinearIndependent.of_comp (TensorProduct.mk k K U 1) (hliK.restrict_scalars' k)
  have hru (i : Fin n) : (1 : K) ⊗ₜ[k] r i ∈ W i :=
    hlsupp i (Fintype.mem_piFinset.1 hr i)
  -- `r` is a basis of `U`; take `x` with `r i x = 1` for every `i`
  let rb : Module.Basis (Fin n) k U :=
    basisOfLinearIndependentOfCardEqFinrank hlik (by rw [Fintype.card_fin, hU])
  let e := rb.dualBasis
  let x : V := (Module.evalEquiv k V).symm (∑ j, e j)
  have hx (i : Fin n) : r i x = 1 := by
    have h1 : r i x = (Module.evalEquiv k V x) (r i) := rfl
    rw [h1, LinearEquiv.apply_symm_apply, LinearMap.sum_apply]
    have h2 : r i = rb i := by simp [rb]
    rw [h2]
    simp [e]
  refine ⟨x, fun i h0 ↦ ?_⟩
  have hvan : ∀ w ∈ W i, evalTensorDual K x w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      rw [evalTensorDual_galoisAction, h0, map_zero]
    | zero => rw [map_zero]
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]
  have := hvan _ (hru i)
  rw [evalTensorDual_tmul, hx i, map_one, mul_one] at this
  exact one_ne_zero this

end LinearForms

end SGA.Foundations
