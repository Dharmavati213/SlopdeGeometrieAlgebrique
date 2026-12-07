/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.Constructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.GlobalStratification

/-!
# SGA 4 IX 2.4 (i): a constructible sheaf has one stratification of the whole scheme

SGA 4 IX 2.4 (i): on a quasi-compact quasi-separated scheme `X`, a sheaf is constructible iff `X` is
a finite disjoint union of constructible locally closed subschemes on each of which the sheaf is
locally constant, with values of finite presentation. For sheaves of `Λ`-modules, `Λ` noetherian, on
mathlib's small étale site, "if" is `isConstructibleEtaleModule_of_stratification`
(`SGA.SGA4.ExposeIX.Constructible`). This file proves "only if"
(`exists_stratification_of_isConstructibleEtaleModule`, from Stacks 095E) and the equivalence
(`isConstructibleEtaleModule_iff_exists_stratification`).
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeIX

attribute [local instance] SmallEtale.isRightAdjointPushforward_moduleCat
  SmallEtale.hasWeakSheafifyOver_moduleCat Stacks.EtaleCohomology.moduleCat_hasLimitsOfSize

variable (Λ : Type r) [CommRing Λ] {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

/-- IX.2.4 (i), "only if" (Stacks 095E): let `X` be quasi-compact and quasi-separated and `F` a
constructible sheaf of `Λ`-modules on `X_ét`. Then `X` is the disjoint union of finitely many
constructible subsets `j_i(T_i)`, `j_i : T_i ⟶ X` immersions, such that every `j_i^* F` is locally
constant of finite type. -/
theorem exists_stratification_of_isConstructibleEtaleModule (F : EtaleModules.{u, r} Λ X)
    (hF : IsConstructibleEtaleModule Λ F) :
    ∃ (n : ℕ) (T : Fin n → Scheme.{u}) (j : ∀ i, T i ⟶ X),
      (∀ i, IsImmersion (j i)) ∧ (∀ i, Topology.IsConstructible (Set.range (j i).base)) ∧
      (∀ i i', i ≠ i' → Disjoint (Set.range (j i).base) (Set.range (j i').base)) ∧
      ⋃ i, Set.range (j i).base = Set.univ ∧
      ∀ i, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, r}
        (T i).smallEtaleTopology Λ ((etaleModuleInverseImage.{u, r} Λ (j i)).obj F) := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  have : CompactSpace (B.obj X hX).obj := ‹CompactSpace X›
  have : QuasiSeparatedSpace (B.obj X hX).obj := ‹QuasiSeparatedSpace X›
  rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hX,
    isConstructibleModuleSheaf_iff_exists_stratification] at hF
  obtain ⟨s, hs⟩ := hF
  refine ⟨s.n, fun i ↦ (s.piece i).obj, fun i ↦ B.inclusion.map (s.inclusion i), s.isImmersion,
    fun i ↦ ?_, s.pairwise_disjoint, s.covers.symm, fun i ↦ ?_⟩
  · have hr : Set.range (⊤ : X.Opens).ι.base = Set.univ := by simp
    refine (Topology.isConstructible_preimage_iff_of_isOpenEmbedding
      (⊤ : X.Opens).ι.isOpenEmbedding ?_ ?_).1 (s.constructible i)
    · rw [hr]
      exact .univ
    · rw [hr]
      exact Set.subset_univ _
  · exact (isFiniteTypeLocallyConstant_sheafPullback_etaleModuleToBoundedSite_iff Λ B
      (s.inclusion i) F).1 (hs i)

/-- IX.2.4 (i), for sheaves of modules over a noetherian ring `Λ` (Stacks 095E, 09YR): on a
quasi-compact quasi-separated scheme `X`, a sheaf of `Λ`-modules `F` on `X_ét` is constructible iff
`X` is the disjoint union of finitely many constructible subsets `j_i(T_i)`, `j_i : T_i ⟶ X`
immersions, such that every `j_i^* F` is locally constant of finite type (which is the same as of
finite presentation, `Λ` being noetherian). -/
theorem isConstructibleEtaleModule_iff_exists_stratification [IsNoetherianRing Λ]
    (F : EtaleModules.{u, r} Λ X) :
    IsConstructibleEtaleModule Λ F ↔
      ∃ (n : ℕ) (T : Fin n → Scheme.{u}) (j : ∀ i, T i ⟶ X),
        (∀ i, IsImmersion (j i)) ∧ (∀ i, Topology.IsConstructible (Set.range (j i).base)) ∧
        (∀ i i', i ≠ i' → Disjoint (Set.range (j i).base) (Set.range (j i').base)) ∧
        ⋃ i, Set.range (j i).base = Set.univ ∧
        ∀ i, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, r}
          (T i).smallEtaleTopology Λ ((etaleModuleInverseImage.{u, r} Λ (j i)).obj F) := by
  refine ⟨exists_stratification_of_isConstructibleEtaleModule Λ F, ?_⟩
  rintro ⟨n, T, j, hj, hc, -, hcover, hF⟩
  exact isConstructibleEtaleModule_of_stratification Λ F T j hc hcover hF

end SGA.SGA4.ExposeIX
