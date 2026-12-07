/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.FinitenessTheorem
import SGA.Foundations.CommAlg.RegularProjectiveDimension
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.ArtinRees
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization

/-!
# SGA 2, Exposé VIII, 2.4: projective dimension is bounded on a regular scheme

This file proves `ProjectiveDimensionBoundedStatement` (SGA 2 VIII.2.4). On an affine open `V` the
module `Γ(V, F)` is finite over the regular ring `Γ(V, 𝒪_X)`, so it has a finite projective
dimension `n_V` (`IsRegularRing.exists_hasProjectiveDimensionLE`), and the projective dimension of
the stalks on `V` is at most `n_V`, because stalks are localizations. Finitely many affine opens
cover `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

namespace SGA.SGA2.ExposeVIII

/-- The local form of SGA 2 VIII.2.4: on an affine open `V` of a locally noetherian scheme with
regular local rings, the projective dimension of the stalks of a coherent module is bounded. -/
theorem exists_hasProjectiveDimensionLE_stalk_of_isAffineOpen {X : Scheme.{u}}
    [IsLocallyNoetherian X] (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (F : X.Modules) [F.IsCoherent] {V : X.Opens} (hV : IsAffineOpen V) :
    ∃ N : ℕ, ∀ x ∈ V,
      HasProjectiveDimensionLE (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)) N := by
  have : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  have : IsRegularRing Γ(X, V) := hV.isRegularRing hX
  have : Module.Finite Γ(X, V) Γ(F, V) := AlgebraicGeometry.moduleFinite_sections F ⟨V, hV⟩
  obtain ⟨n, hn⟩ := IsRegularRing.exists_hasProjectiveDimensionLE (R := Γ(X, V)) Γ(F, V)
  refine ⟨n, fun x hx => ?_⟩
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  let := Stacks.ModuleStalkSpecialization.stalkModule F x
  let := Stacks.ModuleStalkSpecialization.sectionsStalkModule F hx
  have : IsScalarTower Γ(X, V) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    Stacks.ModuleStalkSpecialization.isScalarTower_sectionsStalk F hx
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have hloc := Stacks.ModuleStalkSpecialization.isLocalizedModule_germₗ F hV hx
  exact ModuleCat.hasProjectiveDimensionLE_of_isLocalizedModule (S := X.presheaf.stalk x)
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal (Stacks.ModuleStalkSpecialization.germₗ F hx) n

/-- **SGA 2 VIII.2.4.** On a noetherian scheme whose local rings are regular, the projective
dimension of the stalks `F_x` of a coherent module `F` is bounded. -/
theorem projectiveDimensionBoundedStatement : ProjectiveDimensionBoundedStatement.{u} := by
  intro X _ hX F _
  have hloc : ∀ x : X, ∃ (V : X.Opens) (N : ℕ), x ∈ V ∧ ∀ y ∈ V,
      HasProjectiveDimensionLE (ModuleCat.of (X.presheaf.stalk y) (F.presheaf.stalk y)) N := by
    intro x
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    obtain ⟨N, hN⟩ := exists_hasProjectiveDimensionLE_stalk_of_isAffineOpen hX F hV
    exact ⟨V, N, hxV, hN⟩
  choose V N hxV hN using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  refine ⟨t.sup N, fun y => ?_⟩
  obtain ⟨x, hxt, hy⟩ : ∃ x ∈ t, y ∈ (V x : Set X) := by
    simpa only [Set.mem_iUnion, exists_prop] using ht (Set.mem_univ y)
  have hle : N x ≤ t.sup N := Finset.le_sup hxt
  have : HasProjectiveDimensionLT
      (ModuleCat.of (X.presheaf.stalk y) (F.presheaf.stalk y)) (N x + 1) := hN x y hy
  exact hasProjectiveDimensionLT_of_ge _ (N x + 1) (t.sup N + 1) (by omega)

end SGA.SGA2.ExposeVIII
