/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Quotients of Fréchet spaces and compact operators

Complements on quotients `E ⧸ S` of topological vector spaces by subspaces, used to put Fréchet
space structures on spaces of sections of coherent analytic sheaves.

* `Submodule.Quotient.locallyConvexSpace`: a quotient of a locally convex space is locally convex.
* `Submodule.Quotient.completeSpace_rightUniformSpace`: a quotient of a complete first countable
  uniform additive group, with its uniformity of topological group, is complete (mathlib's
  `QuotientAddGroup.completeSpace_right`, for submodules).
* `IsCompactOperator.mapQ`: the map induced on quotients by a compact operator is compact.
* `IsCompactOperator.piMap`: a finite product of compact operators is compact.

Reference: N. Bourbaki, *Espaces vectoriels topologiques*, II, §4; *Topologie générale*, IX, §3,
no. 1, Proposition 4.
-/

noncomputable section

open Filter Topology Set

namespace Submodule

variable {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

/-- A quotient of a locally convex space by a subspace is locally convex. The convexity is over
any ordered semiring of scalars `R` acting compatibly with the ring `𝕜` of the subspace (e.g.
`R = ℝ` and `𝕜 = ℂ`). -/
instance Quotient.locallyConvexSpace {R : Type*} [Semiring R] [PartialOrder R] [SMul R 𝕜]
    [Module R E] [IsScalarTower R 𝕜 E] [LocallyConvexSpace R E] (S : Submodule 𝕜 E) :
    LocallyConvexSpace R (E ⧸ S) := by
  have hlin : IsLinearMap R (S.mkQ : E → E ⧸ S) :=
    ⟨fun x y => Quotient.mk_add S, fun c x => Quotient.mk_smul S c x⟩
  refine LocallyConvexSpace.ofBasisZero R (E ⧸ S) (fun s => S.mkQ '' s)
    (fun s => s ∈ 𝓝 (0 : E) ∧ Convex R s) ?_ fun s hs => hs.2.is_linear_image hlin
  have h0 : 𝓝 (0 : E ⧸ S) = Filter.map S.mkQ (𝓝 0) := by
    simpa using ((S.isOpenQuotientMap_mkQ).map_nhds_eq 0).symm
  rw [h0]
  exact (LocallyConvexSpace.convex_basis_zero R E).map _

/-- A quotient of a complete first countable uniform additive group by a subspace is complete for
its uniformity of topological additive group (`IsTopologicalAddGroup.rightUniformSpace`). -/
theorem Quotient.completeSpace_rightUniformSpace {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [FirstCountableTopology E] [CompleteSpace E]
    (S : Submodule 𝕜 E) :
    @CompleteSpace (E ⧸ S) (IsTopologicalAddGroup.rightUniformSpace (E ⧸ S)) :=
  QuotientAddGroup.completeSpace_right E S.toAddSubgroup

end Submodule

namespace IsCompactOperator

/-- The map induced on quotients by a compact operator is a compact operator. -/
theorem mapQ {𝕜 E F : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (S : Submodule 𝕜 E) (T : Submodule 𝕜 F) {f : E →ₗ[𝕜] F} (hf : IsCompactOperator f)
    (h : S ≤ T.comap f) : IsCompactOperator (S.mapQ T f h) := by
  obtain ⟨K, hK, hKf⟩ := hf
  refine ⟨T.mkQ '' K, hK.image T.continuous_mkQ, ?_⟩
  have hU : S.mkQ '' (f ⁻¹' K) ∈ 𝓝 (0 : E ⧸ S) := by
    simpa using S.isOpenMap_mkQ.image_mem_nhds hKf
  refine mem_of_superset hU ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f x, hx, rfl⟩

/-- A finite product of compact operators is a compact operator. -/
theorem piMap {ι : Type*} [Finite ι] {E F : ι → Type*} [∀ i, Zero (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (F i)] {f : ∀ i, E i → F i}
    (hf : ∀ i, IsCompactOperator (f i)) :
    IsCompactOperator fun (x : ∀ i, E i) i => f i (x i) := by
  choose K hK hKf using hf
  refine ⟨univ.pi K, isCompact_univ_pi hK, ?_⟩
  have : (fun (x : ∀ i, E i) i => f i (x i)) ⁻¹' univ.pi K = univ.pi fun i => f i ⁻¹' K i := by
    ext x
    simp
  rw [this]
  exact set_pi_mem_nhds finite_univ fun i _ => hKf i

end IsCompactOperator
