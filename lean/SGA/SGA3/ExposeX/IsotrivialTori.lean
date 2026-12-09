/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.ClassificationFiniteType

/-!
# SGA 3, Exposé X, 1.5: isotrivial tori

Let `S` be a connected scheme and `π` its fundamental group at a geometric point. By X 1.2
(`ftCharModule`), the isotrivial groups of multiplicative type and of finite type over `S` are
anti-equivalent to the finitely generated Galois modules under `π`. SGA's 1.5: the isotrivial tori
of relative dimension `n` correspond to the representations `π ⟶ GL(n, ℤ)` with open kernel.

* `isOfType_iff_nonempty_mulEquiv`: an isotrivial group is of type `N` iff its characters at the
  geometric point form a group isomorphic to `N`.
* `isOfType_iff_ftCharModule`: so it is a torus of relative dimension `n` (of type `ℤⁿ`) iff its
  Galois module is `ℤⁿ`.
* `isOpen_setOf_forall_ρ_eq`: the action of `π` on a finitely generated Galois module has an open
  kernel.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme SGA.SGA1.ExposeV PreGaloisCategory

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} [ConnectedSpace S] {s : PointedFibre S} [FiberFunctor s.F]
  [ConnectedSpace s.base.left] {H : Grp (Over S)}

attribute [local instance] connectedSpace_toOver

/-- An isotrivial group over a connected scheme is of type `N` iff its group of characters at the
geometric point is isomorphic to `N`. -/
theorem isOfType_iff_nonempty_mulEquiv (hH : IsIsotrivial H) (N : Type u) [CommGroup N] :
    IsOfType H N ↔ Nonempty (Chars H s.base ≃* N) := by
  obtain ⟨A, hA, hsplit⟩ := exists_isGalois_split hH
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected s.F A
  obtain ⟨M, _, ⟨e⟩⟩ := id hsplit
  have hM : IsSplitBy ((GroupScheme.baseChange (toOver A).hom).obj H) M := ⟨e⟩
  have ε : M ≃* Chars H s.base :=
    (charEquiv e (𝟙 (toOver A))).trans (MulEquiv.ofBijective _ (bijective_resPt hsplit a))
  have := nonempty_left_of_isGalois A
  obtain ⟨y⟩ : Nonempty A.left := inferInstance
  constructor
  · rintro ⟨-, hN⟩
    obtain ⟨e'⟩ := (hM.hasType y).unique (hN _)
    exact ⟨ε.symm.trans e'⟩
  · rintro ⟨e'⟩
    refine ⟨hH.isLocallyIsotrivial.isQuasiIsotrivial.isMultiplicativeType, fun t ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (FEt.range_eq_univ A).ge (Set.mem_univ t)
    exact (hM.of_mulEquiv (ε.trans e')).hasType y

/-- **X 1.5**: an isotrivial group of finite type over a connected scheme is a torus of relative
dimension `n` (of type `ℤⁿ`) iff its Galois module (X 1.2) is `ℤⁿ` as a group. So, through the
anti-equivalence `ftCharModule` of X 1.2, the isotrivial tori of relative dimension `n` are the
Galois modules `ℤⁿ`, i.e. the representations `π ⟶ GL(n, ℤ)` with open kernel. -/
theorem isOfType_iff_ftCharModule (H : (ftIsotrivialGroups S).FullSubcategory) (n : ℕ) :
    IsOfType H.obj (Multiplicative (ULift.{u} (Fin n) → ℤ)) ↔
      Nonempty (((ftCharModule s).obj (op H)).obj.V ≃* Multiplicative (ULift.{u} (Fin n) → ℤ)) := by
  rw [isOfType_iff_nonempty_mulEquiv (s := s) H.property.1]
  exact ⟨fun ⟨e⟩ ↦ ⟨(Shrink.mulEquiv).trans e⟩, fun ⟨e⟩ ↦ ⟨(Shrink.mulEquiv).symm.trans e⟩⟩


/-- X 1.5: the action of `π` on a finitely generated Galois module has an open kernel (so a Galois
module `ℤⁿ` is a representation `π ⟶ GL(n, ℤ)` with open kernel). -/
theorem isOpen_setOf_forall_ρ_eq {π : Type*} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
    {A : Action CommGrpCat.{u} π} (hA : IsFGGaloisModule π A) :
    IsOpen {σ : π | ∀ m : A.V, (A.ρ σ).hom m = m} := by
  obtain ⟨T, hT⟩ := hA.1
  have h : {σ : π | ∀ m : A.V, (A.ρ σ).hom m = m} = ⋂ t ∈ T, {σ : π | (A.ρ σ).hom t = t} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h t _ ↦ h t, fun h m ↦ ?_⟩
    have hm : m ∈ Subgroup.closure (T : Set A.V) := by
      rw [hT]
      trivial
    induction hm using Subgroup.closure_induction with
    | mem x hx => exact h x hx
    | one => exact map_one _
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    | inv x _ hx => rw [map_inv, hx]
  rw [h]
  exact isOpen_biInter_finset fun t _ ↦ hA.2 t

end SGA.SGA3.ExposeX
