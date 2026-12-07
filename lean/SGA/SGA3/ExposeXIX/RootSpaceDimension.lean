/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.RootDecomposition
import SGA.Foundations.GroupScheme.LieDimension
import SGA.SGA3.ExposeXII.SolvableGroups

/-!
# SGA 3, Exposé XIX, 1.10: the dimension of `G` is the sum of the dimensions of the `𝔤^α`

Let `G` be a smooth connected affine group over a field `k` and `j : D(M) ⟶ G` a homomorphism from a diagonalizable group.

* `exists_hopf_weightSpace`: there are a Hopf algebra `C`, an isomorphism `G ≅ Spec C` and the map of Hopf algebras
  `ψ : C → k[M]` of `j`, such that `Lie(G) ≃ Der_k(C, k)` sends SGA's `𝔤^α` onto the weight space `weightSpace ψ α`. The
  dimension of `𝔤^α` is then the dimension of `weightSpace ψ α` over `k`.
* `topologicalKrullDim_eq_finrank`: II 3.3 and VI_B 1.3 for a smooth connected affine group: `dim G = dim_k Lie(G)`.
* `topologicalKrullDim_eq_finrank_add_sum`: `dim G = dim 𝔤^0 + Σ_{α ∈ R} dim 𝔤^α`.

SGA's 1.10.4 is `dim G - rgred G = Card R`. It adds two facts for a reductive `G` and a maximal torus `T`:
`dim 𝔤^0 = dim T = rgred G` (from 1.10.2 and 1.6.2 (ii)) and `dim 𝔤^α = 1` (BIBLE 13.18). Neither is proved here.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry HopfAdjoint LieAffineScheme
open SGA.SGA3.ExposeIX (specGrp)

namespace SGA.SGA3.ExposeXIX

section Sum

/-- If a finite-dimensional space is the direct sum of a family of subspaces, and the subspaces outside a finite set `s` are zero,
then its dimension is the sum of the dimensions of the subspaces in `s`. -/
lemma finrank_eq_sum_of_isInternal {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq ι] {A : ι → Submodule K V} (h : DirectSum.IsInternal A) (s : Finset ι) (hs : ∀ i ∉ s, A i = ⊥) :
    Module.finrank K V = ∑ i ∈ s, Module.finrank K (A i) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h
  have h' : DirectSum.IsInternal fun i : s ↦ A i := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep.comp h.1 Subtype.val_injective, eq_top_iff.mpr (h.2.symm.le.trans (iSup_le fun i ↦ ?_))⟩
    by_cases hi : i ∈ s
    · exact le_iSup_of_le (⟨i, hi⟩ : s) le_rfl
    · rw [hs i hi]
      exact bot_le
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i : s ↦ A i) h').finrank_eq, Module.finrank_directSum]
  exact Finset.sum_coe_sort s fun i ↦ Module.finrank K (A i)

end Sum

section Presentation

variable {R : Type u} [CommRing R] {G : Grp (Over (Spec (.of R)))} {M : Type u} [CommGroup M]
  (j : specGrp R (MonoidAlgebra R M) ⟶ G)

/-- XIX 1.10: an affine group `G` is `Spec C` for a Hopf algebra `C`, and `j : D(M) ⟶ G` comes from a map of Hopf algebras
`ψ : C → R[M]`. The bijection `Lie(G) ≃ Der_R(C, R)` sends SGA's `𝔤^α` onto the weight space `weightSpace ψ α`. -/
theorem exists_hopf_weightSpace [IsAffineHom G.X.hom] :
    ∃ (C : Type u) (_ : CommRing C) (_ : HopfAlgebra R C) (eG : G ≅ specGrp R C) (ψ : C →ₐc[R] MonoidAlgebra R M),
      ∀ (α : M) (X : GroupLie G), X ∈ weightSubgroup j α ↔ lieTransport eG X ∈ weightSpace ψ α := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := ExposeIX.exists_specGrp_iso G
  obtain ⟨ψ, hψ⟩ := exists_bialgHom_toAlgHom (j ≫ eG.hom)
  exact ⟨C, _, _, eG, ψ, fun α X ↦ mem_weightSubgroup_iff j eG ψ (fun Z t ↦ hψ Z t) α X⟩

/-- The roots of `G` are the roots of the comodule `Lie(G)`. -/
lemma groupRoots_eq {C : Type u} [CommRing C] [HopfAlgebra R C] (eG : G ≅ specGrp R C) (ψ : C →ₐc[R] MonoidAlgebra R M)
    (h : ∀ (α : M) (X : GroupLie G), X ∈ weightSubgroup j α ↔ lieTransport eG X ∈ weightSpace ψ α) :
    groupRoots j = roots ψ := by
  ext α
  refine and_congr_right fun _ ↦ not_congr ⟨fun hbot ↦ ?_, fun hbot ↦ ?_⟩
  · refine (Submodule.eq_bot_iff _).mpr fun D hD ↦ ?_
    obtain ⟨X, rfl⟩ := (lieTransport eG).surjective D
    have hX : X ∈ weightSubgroup j α := (h α X).mpr hD
    rw [hbot, AddSubgroup.mem_bot] at hX
    rw [hX, map_zero]
  · refine (AddSubgroup.eq_bot_iff_forall _).mpr fun X hX ↦ ?_
    have hD := (h α X).mp hX
    rw [hbot, Submodule.mem_bot] at hD
    exact (lieTransport eG).map_eq_zero_iff.mp hD

end Presentation

section Field

variable {k : Type u} [Field k] {G : Grp (Over (Spec (.of k)))} {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- II 3.3 and VI_B 1.3, for a smooth connected affine group `G ≅ Spec C` over a field: `dim G = dim_k Lie(G)`, where the Lie
algebra is the space of derivations at the unit `C → k`. -/
theorem topologicalKrullDim_eq_finrank [Smooth G.X.hom] [ConnectedSpace G.X.left] (eG : G ≅ specGrp k C) :
    topologicalKrullDim G.X.left = Module.finrank k (pointDerivations k C k) := by
  have : IsDomain C := ExposeXII.isDomain_of_specGrp_iso eG
  have hiso : IsIso eG.inv.hom.hom.left :=
    ⟨eG.hom.hom.hom.left, congr(($(eG.inv_hom_id)).hom.hom.left), congr(($(eG.hom_inv_id)).hom.hom.left)⟩
  have : Algebra.Smooth k C := by
    have h1 : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k C))) := by
      have h2 : eG.inv.hom.hom.left ≫ G.X.hom = (specGrp k C).X.hom := Over.w _
      have : Smooth (specGrp k C).X.hom := by
        rw [← h2]
        infer_instance
      exact this
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at h1
    exact RingHom.smooth_algebraMap.mp h1
  have hiso' : IsIso eG.hom.hom.hom.left :=
    ⟨eG.inv.hom.hom.left, congr(($(eG.hom_inv_id)).hom.hom.left), congr(($(eG.inv_hom_id)).hom.hom.left)⟩
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Scheme.Hom.homeomorph eG.hom.hom.hom.left).isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum C) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, HopfTangent.finrank_pointDerivations_eq_ringKrullDim]

variable {M : Type u} [CommGroup M] [DecidableEq M]

/-- XIX 1.10, the count of dimensions: let `G` be a smooth connected affine group over a field `k`, `T = D(M)` a diagonalizable
group and `j : T ⟶ G` a homomorphism. With `ψ` and `Lie(G) ≃ Der_k(C, k)` as in `exists_hopf_weightSpace` (under which `𝔤^α`
is `weightSpace ψ α`):
`dim G = dim 𝔤^0 + Σ_{α ∈ R} dim 𝔤^α`.
SGA's 1.10.4 is `dim G - rgred G = Card R` for a reductive `G` and a maximal torus `T`. It needs two more facts, not proved here:
`dim 𝔤^0 = rgred G` and `dim 𝔤^α = 1`. Here `k` is any field, `G` need not be reductive, and `T` need not be a torus. -/
theorem topologicalKrullDim_eq_finrank_add_sum [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    (j : specGrp k (MonoidAlgebra k M) ⟶ G) :
    ∃ (C : Type u) (_ : CommRing C) (_ : HopfAlgebra k C) (eG : G ≅ specGrp k C) (ψ : C →ₐc[k] MonoidAlgebra k M)
      (hR : (groupRoots j).Finite),
      (∀ (α : M) (X : GroupLie G), X ∈ weightSubgroup j α ↔ lieTransport eG X ∈ weightSpace ψ α) ∧
      topologicalKrullDim G.X.left = ((Module.finrank k (weightSpace ψ 1) +
        ∑ α ∈ hR.toFinset, Module.finrank k (weightSpace ψ α) : ℕ) : WithBot ℕ∞) := by
  obtain ⟨C, _, _, eG, ψ, h⟩ := exists_hopf_weightSpace j
  have : Algebra.FiniteType k C := finiteType_of_grpIso eG
  have : Module.Finite k (pointDerivations k C k) := finite_pointDerivations
  obtain ⟨hint, hfin⟩ := isInternal_weightSpace_and_finite_roots ψ
  have hroots := groupRoots_eq j eG ψ h
  have hR : (groupRoots j).Finite := hroots ▸ hfin
  refine ⟨C, _, _, eG, ψ, hR, h, ?_⟩
  have h1 : (1 : M) ∉ hR.toFinset := fun h1 ↦ ((Set.Finite.mem_toFinset hR).mp h1).1 rfl
  have hs : ∀ α ∉ insert 1 hR.toFinset, weightSpace ψ α = ⊥ := fun α hα ↦ by
    rw [Finset.mem_insert, not_or, Set.Finite.mem_toFinset, hroots] at hα
    by_contra hne
    exact hα.2 ⟨hα.1, hne⟩
  rw [topologicalKrullDim_eq_finrank eG, finrank_eq_sum_of_isInternal hint _ hs, Finset.sum_insert h1]

end Field

end SGA.SGA3.ExposeXIX
