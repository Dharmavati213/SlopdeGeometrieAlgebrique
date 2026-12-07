/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FrechetOpenMapping
import Mathlib.LinearAlgebra.Prod
import Mathlib.Topology.Algebra.Module.Equiv

/-!
# The closed graph theorem for Fréchet spaces

Consequences of the open mapping theorem for complete first countable (metrizable) topological
vector spaces over a nontrivially normed field
(`ContinuousLinearMap.isOpenMap_of_firstCountableTopology`), as mathlib has them for Banach
spaces (`Mathlib.Analysis.Normed.Operator.Banach`).

* `LinearEquiv.continuous_symm_of_firstCountableTopology`,
  `ContinuousLinearEquiv.ofBijectiveOfFirstCountable`: a continuous linear bijection between such
  spaces is a homeomorphism.
* `ContinuousLinearMap.isOpenQuotientMap_of_firstCountableTopology`: a surjective continuous
  linear map between such spaces is an open quotient map.
* `LinearMap.continuous_of_isClosed_graph_of_firstCountableTopology` (**closed graph theorem**)
  and its sequential form `LinearMap.continuous_of_seq_closed_graph_of_firstCountableTopology`.

Reference: W. Rudin, *Functional analysis*, 2.12 and 2.15; N. Bourbaki, *Espaces vectoriels
topologiques*, I, §3, no. 3.
-/

noncomputable section

open Filter Topology Function

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul 𝕜 E] [FirstCountableTopology E] [CompleteSpace E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
  [ContinuousSMul 𝕜 F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]

namespace ContinuousLinearMap

/-- A surjective continuous linear map between complete first countable topological vector
spaces is an open quotient map. -/
theorem isOpenQuotientMap_of_firstCountableTopology (f : E →L[𝕜] F) (hf : Surjective f) :
    IsOpenQuotientMap f :=
  ⟨hf, f.continuous, f.isOpenMap_of_firstCountableTopology hf⟩

end ContinuousLinearMap

namespace LinearEquiv

/-- **Inverse mapping theorem** for complete first countable topological vector spaces: the
inverse of a continuous linear bijection is continuous. -/
theorem continuous_symm_of_firstCountableTopology (e : E ≃ₗ[𝕜] F) (h : Continuous e) :
    Continuous e.symm := by
  rw [continuous_def]
  intro s hs
  rw [← e.image_eq_preimage_symm]
  exact ContinuousLinearMap.isOpenMap_of_firstCountableTopology ⟨e.toLinearMap, h⟩ e.surjective
    s hs

/-- A continuous linear bijection between complete first countable topological vector spaces, as
a continuous linear equivalence. -/
def toContinuousLinearEquivOfFirstCountable (e : E ≃ₗ[𝕜] F) (h : Continuous e) : E ≃L[𝕜] F :=
  { e with
    continuous_toFun := h
    continuous_invFun := e.continuous_symm_of_firstCountableTopology h }

@[simp]
theorem coe_toContinuousLinearEquivOfFirstCountable (e : E ≃ₗ[𝕜] F) (h : Continuous e) :
    ⇑(e.toContinuousLinearEquivOfFirstCountable h) = e :=
  rfl

@[simp]
theorem coe_toContinuousLinearEquivOfFirstCountable_symm (e : E ≃ₗ[𝕜] F) (h : Continuous e) :
    ⇑(e.toContinuousLinearEquivOfFirstCountable h).symm = e.symm :=
  rfl

end LinearEquiv

namespace ContinuousLinearEquiv

/-- A bijective continuous linear map between complete first countable topological vector spaces
is a continuous linear equivalence (in particular a homeomorphism). -/
def ofBijectiveOfFirstCountable (f : E →L[𝕜] F) (hf : Bijective f) : E ≃L[𝕜] F :=
  (LinearEquiv.ofBijective (f : E →ₗ[𝕜] F) hf).toContinuousLinearEquivOfFirstCountable
    f.continuous

@[simp]
theorem coe_ofBijectiveOfFirstCountable (f : E →L[𝕜] F) (hf : Bijective f) :
    ⇑(ofBijectiveOfFirstCountable f hf) = f :=
  rfl

/-- A bijective continuous linear map between complete first countable topological vector spaces
is a homeomorphism. -/
theorem isHomeomorph_of_bijective_of_firstCountableTopology (f : E →L[𝕜] F) (hf : Bijective f) :
    IsHomeomorph f :=
  (ofBijectiveOfFirstCountable f hf).toHomeomorph.isHomeomorph

end ContinuousLinearEquiv

namespace LinearMap

omit [T2Space F] in
/-- **Closed graph theorem** for complete first countable topological vector spaces (e.g. Fréchet
spaces): a linear map whose graph is closed is continuous. -/
theorem continuous_of_isClosed_graph_of_firstCountableTopology [T2Space E] (g : E →ₗ[𝕜] F)
    (hg : IsClosed (g.graph : Set (E × F))) : Continuous g := by
  let G := g.graph
  have : IsUniformAddGroup G := G.toAddSubgroup.isUniformAddGroup
  have : FirstCountableTopology G := Topology.IsInducing.subtypeVal.firstCountableTopology
  have : CompleteSpace G := hg.completeSpace_coe
  -- the first projection `G → E` is a continuous linear bijection
  let p : G →ₗ[𝕜] E := (LinearMap.fst 𝕜 E F).comp G.subtype
  have hp : Bijective p := by
    refine ⟨fun a b hab => Subtype.ext (Prod.ext hab ?_), fun x => ⟨⟨(x, g x), ?_⟩, rfl⟩⟩
    · have ha := (mem_graph_iff (f := g) _).1 a.2
      have hb := (mem_graph_iff (f := g) _).1 b.2
      change (a : E × F).1 = (b : E × F).1 at hab
      rw [ha, hb, hab]
    · exact (mem_graph_iff (f := g) _).2 rfl
  let e : G ≃ₗ[𝕜] E := LinearEquiv.ofBijective p hp
  have he : Continuous e.symm :=
    e.continuous_symm_of_firstCountableTopology (continuous_fst.comp continuous_subtype_val)
  have hg' : ⇑g = fun x => ((e.symm x : G) : E × F).2 := by
    funext x
    have h1 := (mem_graph_iff (f := g) _).1 (e.symm x).2
    have h2 : ((e.symm x : G) : E × F).1 = x := e.apply_symm_apply x
    rw [h1, h2]
  rw [hg']
  exact continuous_snd.comp (continuous_subtype_val.comp he)

omit [T2Space F] in
/-- **Closed graph theorem**, sequential form: a linear map `g` between complete first countable
topological vector spaces is continuous as soon as `uₙ → x` and `g uₙ → y` imply `y = g x`. -/
theorem continuous_of_seq_closed_graph_of_firstCountableTopology [T2Space E] (g : E →ₗ[𝕜] F)
    (hg : ∀ (u : ℕ → E) (x y), Tendsto u atTop (𝓝 x) → Tendsto (g ∘ u) atTop (𝓝 y) → y = g x) :
    Continuous g := by
  refine g.continuous_of_isClosed_graph_of_firstCountableTopology (IsSeqClosed.isClosed ?_)
  rintro φ ⟨x, y⟩ hφg hφ
  refine hg (Prod.fst ∘ φ) x y ((continuous_fst.tendsto _).comp hφ) ?_
  have : g ∘ Prod.fst ∘ φ = Prod.snd ∘ φ := by
    ext n
    exact ((mem_graph_iff (f := g) _).1 (hφg n)).symm
  rw [this]
  exact (continuous_snd.tendsto _).comp hφ

end LinearMap
