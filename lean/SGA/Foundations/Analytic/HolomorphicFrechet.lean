/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FrechetCompactPerturbation
import SGA.Foundations.Analytic.OsgoodWeierstrass
import SGA.Foundations.Analytic.Sheaf
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# The Fréchet space of holomorphic functions on an open subset of `ℂⁿ`

Let `σ` be a finite type and `W ⊆ ℂ^σ` an open set. The holomorphic (= analytic, by Osgood's
lemma) functions on `W` form a closed subspace `holomorphicFunctions W` of the space `C(W, ℂ)` of
continuous functions with the topology of compact convergence
(`AnalyticGeometry.isClosed_holomorphicFunctions`; this is Weierstrass's theorem
`AnalyticGeometry.analyticAt_of_tendstoLocallyUniformlyOn`). Hence `𝒪(W)` is a Fréchet space: a
complete, metrizable (first countable), Hausdorff, locally convex topological vector space. The
corresponding instances (`IsUniformAddGroup`, `ContinuousSMul ℂ`, `FirstCountableTopology`,
`CompleteSpace`, `T2Space`, `LocallyConvexSpace ℝ`) are available on `holomorphicFunctions W`
and on the finite products `Fin r → holomorphicFunctions W`.

## Main definitions

* `AnalyticGeometry.holomorphicFunctions W`: the closed `ℂ`-subspace of `C(W, ℂ)` of holomorphic
  functions.
* `AnalyticGeometry.holomorphicFunctionsEquiv W`: its identification with the sections
  `analyticSections ℂ W` of the structure sheaf `analyticSheaf ℂ (σ → ℂ)`.
* `AnalyticGeometry.holomorphicRestrict`: restriction `𝒪(W) →L[ℂ] 𝒪(W')` for `W' ⊆ W`.
* `AnalyticGeometry.holomorphicMul`: multiplication by a fixed holomorphic function.
* `AnalyticGeometry.holomorphicMatrixMul`: the continuous linear map `𝒪(W)^q → 𝒪(W)^r` given by a
  matrix of holomorphic functions.

Montel's theorem is in `SGA.Foundations.Analytic.HolomorphicFrechetMontel`, the continuity of the
Taylor coefficients in `SGA.Foundations.Analytic.HolomorphicFrechetCoeff`.

References: Gunning–Rossi, *Analytic functions of several complex variables*, Chapter I;
Grauert–Remmert, *Theory of Stein spaces*, Chapter V (Fréchet topologies on section spaces).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace AnalyticGeometry

/-! ### Generalities on the topology of compact convergence -/

/-- An open subset of a locally compact space is locally compact. -/
instance instLocallyCompactSpaceOpens {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    (W : Opens X) : LocallyCompactSpace W :=
  W.2.locallyCompactSpace

/-- A subspace of a uniform additive group is a uniform additive group. -/
theorem isUniformAddGroup_submodule {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    [UniformSpace E] [IsUniformAddGroup E] (p : Submodule R E) : IsUniformAddGroup p :=
  ⟨((uniformContinuous_subtype_val.comp uniformContinuous_fst).sub
    (uniformContinuous_subtype_val.comp uniformContinuous_snd)).subtype_mk _⟩

/-- An analytic function on an open subset is continuous. -/
theorem IsAnalyticOn.continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    {f : U → ℂ} (hf : IsAnalyticOn ℂ f) : Continuous f := by
  have hf' : f = extendByZero f ∘ Subtype.val := funext fun x ↦ (extendByZero_coe f x).symm
  rw [continuous_iff_continuousAt]
  intro x
  rw [hf']
  exact (hf x).continuousAt.comp continuous_subtype_val.continuousAt

/-! ### Holomorphic functions on an open subset of `ℂ^σ` -/

variable {σ : Type} [Fintype σ]

/-- The holomorphic functions on an open set `W ⊆ ℂ^σ`, as a subspace of the space `C(W, ℂ)` of
continuous functions with the topology of compact convergence. A function is holomorphic if it is
analytic at every point (equivalently, by Osgood's lemma
`AnalyticGeometry.analyticAt_of_differentiableOn`, complex differentiable on `W`); the condition is
the one defining the sections `analyticSections ℂ W` of the structure sheaf. -/
def holomorphicFunctions (W : Opens (σ → ℂ)) : Submodule ℂ C(W, ℂ) where
  carrier := {f | IsAnalyticOn ℂ (f : W → ℂ)}
  add_mem' {f g} hf hg := (analyticSections ℂ W).add_mem (x := ⇑f) (y := ⇑g) hf hg
  zero_mem' := (analyticSections ℂ W).zero_mem
  smul_mem' c f hf := (analyticSections ℂ W).smul_mem (x := ⇑f) hf c

@[simp] lemma mem_holomorphicFunctions {W : Opens (σ → ℂ)} {f : C(W, ℂ)} :
    f ∈ holomorphicFunctions W ↔ IsAnalyticOn ℂ (f : W → ℂ) :=
  Iff.rfl

lemma mul_mem_holomorphicFunctions {W : Opens (σ → ℂ)} {f g : C(W, ℂ)}
    (hf : f ∈ holomorphicFunctions W) (hg : g ∈ holomorphicFunctions W) :
    f * g ∈ holomorphicFunctions W :=
  (analyticSections ℂ W).mul_mem (x := ⇑f) (y := ⇑g) hf hg

/-- A holomorphic function on `W`, extended by zero, is analytic at every point of `W`. -/
lemma analyticAt_extendByZero {W : Opens (σ → ℂ)} (f : holomorphicFunctions W) {x : σ → ℂ}
    (hx : x ∈ W) : AnalyticAt ℂ (extendByZero ⇑(f : C(W, ℂ))) x :=
  f.2 ⟨x, hx⟩

/-- **Weierstrass's theorem**: the holomorphic functions form a closed subspace of `C(W, ℂ)` for
the topology of compact convergence. -/
theorem isClosed_holomorphicFunctions (W : Opens (σ → ℂ)) :
    IsClosed (holomorphicFunctions W : Set C(W, ℂ)) := by
  refine isClosed_of_closure_subset fun g hg ↦ ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hg
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly] at hlim
  have hlim' : TendstoLocallyUniformlyOn (fun n ↦ extendByZero ⇑(u n)) (extendByZero ⇑g) atTop
      (W : Set (σ → ℂ)) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have h1 : (fun n (x : (W : Set (σ → ℂ))) ↦ extendByZero ⇑(u n) (x : σ → ℂ)) =
        fun n x ↦ u n x := funext fun n ↦ funext fun x ↦ extendByZero_coe _ x
    have h2 : extendByZero ⇑g ∘ Subtype.val = fun x : (W : Set (σ → ℂ)) ↦ g x :=
      funext fun x ↦ extendByZero_coe _ x
    rw [h1, h2]
    exact hlim
  exact fun x ↦ analyticAt_of_tendstoLocallyUniformlyOn W.2
    (Eventually.of_forall fun n z hz ↦ (hu n : IsAnalyticOn ℂ ⇑(u n)) ⟨z, hz⟩) hlim' x.2

/-! ### The Fréchet space structure -/

instance (W : Opens (σ → ℂ)) : CompleteSpace (holomorphicFunctions W) :=
  (isClosed_holomorphicFunctions W).completeSpace_coe

instance (W : Opens (σ → ℂ)) : IsUniformAddGroup (holomorphicFunctions W) :=
  isUniformAddGroup_submodule _

instance (W : Opens (σ → ℂ)) : LocallyConvexSpace ℝ (holomorphicFunctions W) :=
  LocallyConvexSpace.induced ((holomorphicFunctions W).subtype.restrictScalars ℝ)

/-- `𝒪(W)` is also a topological vector space over `ℝ`. -/
instance (W : Opens (σ → ℂ)) : ContinuousSMul ℝ (holomorphicFunctions W) :=
  ⟨continuous_induced_rng.2 (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))⟩

instance (W : Opens (σ → ℂ)) : FirstCountableTopology (holomorphicFunctions W) :=
  firstCountableTopology_induced _ _ Subtype.val

instance (W : Opens (σ → ℂ)) : MetrizableSpace (holomorphicFunctions W) :=
  Topology.IsEmbedding.subtypeVal.metrizableSpace

/-! The remaining Fréchet space instances are found by instance search. -/

example (W : Opens (σ → ℂ)) : ContinuousSMul ℂ (holomorphicFunctions W) := inferInstance
example (W : Opens (σ → ℂ)) : T2Space (holomorphicFunctions W) := inferInstance
example (W : Opens (σ → ℂ)) (r : ℕ) : IsUniformAddGroup (Fin r → holomorphicFunctions W) :=
  inferInstance
example (W : Opens (σ → ℂ)) (r : ℕ) : ContinuousSMul ℂ (Fin r → holomorphicFunctions W) :=
  inferInstance
example (W : Opens (σ → ℂ)) (r : ℕ) : FirstCountableTopology (Fin r → holomorphicFunctions W) :=
  inferInstance
example (W : Opens (σ → ℂ)) (r : ℕ) : CompleteSpace (Fin r → holomorphicFunctions W) :=
  inferInstance
example (W : Opens (σ → ℂ)) (r : ℕ) : T2Space (Fin r → holomorphicFunctions W) :=
  inferInstance
example (W : Opens (σ → ℂ)) (r : ℕ) : LocallyConvexSpace ℝ (Fin r → holomorphicFunctions W) :=
  inferInstance
example (W : Opens (σ → ℂ)) (r : ℕ) : ContinuousSMul ℝ (Fin r → holomorphicFunctions W) :=
  inferInstance

/-! ### Comparison with the sections of the structure sheaf -/

/-- The holomorphic functions on `W` are the sections over `W` of the sheaf `𝒪` of analytic
functions on `ℂ^σ` (`AnalyticGeometry.analyticSheaf ℂ (σ → ℂ)`). -/
def holomorphicFunctionsEquiv (W : Opens (σ → ℂ)) :
    holomorphicFunctions W ≃ₗ[ℂ] analyticSections ℂ W where
  toFun f := ⟨⇑(f : C(W, ℂ)), f.2⟩
  invFun s := ⟨⟨s.1, IsAnalyticOn.continuous s.2⟩, s.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma holomorphicFunctionsEquiv_apply {W : Opens (σ → ℂ)} (f : holomorphicFunctions W)
    (x : W) : (holomorphicFunctionsEquiv W f).1 x = (f : C(W, ℂ)) x :=
  rfl

@[simp] lemma holomorphicFunctionsEquiv_symm_apply {W : Opens (σ → ℂ)}
    (s : analyticSections ℂ W) (x : W) :
    ((holomorphicFunctionsEquiv W).symm s : C(W, ℂ)) x = s.1 x :=
  rfl

/-! ### Restriction and multiplication -/

/-- Restriction of holomorphic functions from `W` to an open subset `W' ⊆ W`, a continuous linear
map `𝒪(W) → 𝒪(W')`. -/
def holomorphicRestrict {W W' : Opens (σ → ℂ)} (h : W' ≤ W) :
    holomorphicFunctions W →L[ℂ] holomorphicFunctions W' where
  toFun f := ⟨(f : C(W, ℂ)).comp ⟨Set.inclusion h, continuous_inclusion h⟩, fun x ↦
    (f.2 ⟨x, h x.2⟩).congr (extendByZero_eventuallyEq W'.2 h _ _ (fun _ ↦ rfl) x.2).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_induced_rng.2
    ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val)

@[simp] lemma holomorphicRestrict_apply {W W' : Opens (σ → ℂ)} (h : W' ≤ W)
    (f : holomorphicFunctions W) (x : W') :
    (holomorphicRestrict h f : C(W', ℂ)) x = (f : C(W, ℂ)) ⟨x, h x.2⟩ :=
  rfl

/-- Multiplication by a fixed holomorphic function `g`, a continuous linear map `𝒪(W) → 𝒪(W)`. -/
def holomorphicMul {W : Opens (σ → ℂ)} (g : holomorphicFunctions W) :
    holomorphicFunctions W →L[ℂ] holomorphicFunctions W where
  toFun f := ⟨(g : C(W, ℂ)) * f, mul_mem_holomorphicFunctions g.2 f.2⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' c _ := Subtype.ext (mul_smul_comm c _ _)
  cont := continuous_induced_rng.2 (continuous_const.mul continuous_subtype_val)

@[simp] lemma holomorphicMul_apply {W : Opens (σ → ℂ)} (g f : holomorphicFunctions W) (x : W) :
    (holomorphicMul g f : C(W, ℂ)) x = (g : C(W, ℂ)) x * (f : C(W, ℂ)) x :=
  rfl

/-- The continuous linear map `𝒪(W)^q → 𝒪(W)^r`, `f ↦ A f`, given by an `r × q` matrix `A` of
holomorphic functions. -/
def holomorphicMatrixMul {W : Opens (σ → ℂ)} {r q : Type*} [Fintype q]
    (A : r → q → holomorphicFunctions W) :
    (q → holomorphicFunctions W) →L[ℂ] (r → holomorphicFunctions W) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j, (holomorphicMul (A i j)).comp (ContinuousLinearMap.proj j)

lemma holomorphicMatrixMul_apply {W : Opens (σ → ℂ)} {r q : Type*} [Fintype q]
    (A : r → q → holomorphicFunctions W) (f : q → holomorphicFunctions W) (i : r) :
    holomorphicMatrixMul A f i = ∑ j, holomorphicMul (A i j) (f j) := by
  simp [holomorphicMatrixMul]

end AnalyticGeometry
