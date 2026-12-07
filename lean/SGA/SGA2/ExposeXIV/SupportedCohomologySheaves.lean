/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthComplexes
import SGA.Foundations.Triangulated.KilledObjects

/-!
# SGA 2, XIV.1: the sheaves `ℋ^i_Y(K)` as functors, with their long exact sequence

Let `U` be an open subset of `X` with complement `Y`, and `ι : U ⟶ X` the inclusion. The complexes `K` with
`ι^* K = 0` form a triangulated subcategory of the derived category of abelian étale sheaves on `X`. Its
inclusion has a right adjoint, and `supportedDerived U` (`RΓ_Y` of SGA 2 XIV.1, SGA 4 V 4.3) is the composite.
For every `K` there is a distinguished triangle `RΓ_Y K ⟶ K ⟶ Rι_* ι^* K ⟶` (`supportedDerived_distTriang`).
The sheaves with support in `Y` are `ℋ^i_Y(K) = H^i(RΓ_Y K)` (`supportedCohomologySheaf`).

* `hasEtaleDepthComplex_iff_isZero_supportedCohomologySheaf`: the depth of XIV.1.2 is read off these sheaves.
  This compares the functor with the cone of `K → Rι_* ι^* K`, used in `EtaleDepthComplexes`.
* `hasEtaleDepthComplex_iff_of_distTriang`: for a distinguished triangle `A ⟶ B ⟶ C ⟶ A[1]`, `A` has
  `Y`-depth `≥ n` if and only if `ℋ^i_Y(B) ⟶ ℋ^i_Y(C)` is bijective for `i < n - 1` and injective for
  `i = n - 1`. This is the argument of XIV.4.1 (i) ⇔ (ii).

As `RΓ_Y` is a functor, the map `ℋ^i_Y(B) ⟶ ℋ^i_Y(C)` is the canonical one.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

variable {X : Scheme.{u}} (U : X.Opens)

/-- `RΓ_Y` with values in the subcategory of complexes killed by `ι^*`: the right adjoint of its inclusion. -/
def supportedCoreflector :
    EtaleDerived X ⥤ (etaleAbelianDerivedInverseImage.{u, 0} U.ι).killedObjects.FullSubcategory :=
  Functor.killedCoreflector (etaleAbelianDerivedAdjunction.{u, 0} U.ι) (isIso_map_openUnit (U := U))

/-- `RΓ_Y`, for `Y` the complement of `U` (SGA 2 XIV.1, SGA 4 V 4.3). -/
def supportedDerived : EtaleDerived X ⥤ EtaleDerived X :=
  supportedCoreflector U ⋙ (etaleAbelianDerivedInverseImage.{u, 0} U.ι).killedObjects.ι

instance supportedDerived_commShift : (supportedDerived U).CommShift ℤ := by
  dsimp only [supportedDerived, supportedCoreflector]
  infer_instance

instance supportedDerived_isTriangulated : (supportedDerived U).IsTriangulated := by
  dsimp only [supportedDerived, supportedCoreflector]
  infer_instance

/-- The sheaf `ℋ^i_Y(K)` of SGA 2 XIV.1, as a functor of `K`. -/
def supportedCohomologySheaf (i : ℤ) :
    EtaleDerived X ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  supportedDerived U ⋙ DerivedCategory.homologyFunctor _ i

/-- The distinguished triangle `RΓ_Y K ⟶ K ⟶ Rι_* ι^* K ⟶ (RΓ_Y K)[1]`, whose second map is `K → Rι_* ι^* K`. -/
lemma supportedDerived_distTriang (K : EtaleDerived X) :
    ∃ (a : (supportedDerived U).obj K ⟶ K) (δ : (openDerived U).obj K ⟶ ((supportedDerived U).obj K)⟦(1 : ℤ)⟧),
      Triangle.mk a (openUnit U K) δ ∈ distTriang _ := by
  obtain ⟨δ, hδ⟩ := Functor.killedCoreflector_distTriang (etaleAbelianDerivedAdjunction.{u, 0} U.ι)
    (isIso_map_openUnit (U := U)) K
  exact ⟨_, δ, hδ⟩

/-- **SGA 2 XIV.1.2**, complexes: `K` has `Y`-depth `≥ n` if and only if `ℋ^i_Y(K) = 0` for `i < n`. The
definition `HasEtaleDepthComplex` uses the cone of `K → Rι_* ι^* K` instead. -/
theorem hasEtaleDepthComplex_iff_isZero_supportedCohomologySheaf (K : EtaleDerived X) (n : ℤ) :
    HasEtaleDepthComplex U K n ↔ ∀ i < n, IsZero ((supportedCohomologySheaf U i).obj K) := by
  obtain ⟨a, δ, hT⟩ := supportedDerived_distTriang U K
  have hT' := rot_of_distTriang _ hT
  change _ ↔ ∀ i < n, IsZero ((DerivedCategory.homologyFunctor _ i).obj ((supportedDerived U).obj K))
  rw [← DerivedCategory.isGE_iff, DerivedCategory.IsGE,
    ← DerivedCategory.TStructure.t.isGE_shift_iff ((supportedDerived U).obj K) n 1 (n - 1)]
  constructor
  · intro h
    exact h _ _ hT'
  · intro h
    exact isCoconnected_of_distTriang hT' h

/-- The long exact sequence of the sheaves `ℋ^i_Y`, in the form used by **SGA 2 XIV.4.1, (i) ⇔ (ii)**: for a
distinguished triangle `A ⟶ B ⟶ C ⟶ A[1]`, `A` has `Y`-depth `≥ n` if and only if the map
`ℋ^i_Y(B) ⟶ ℋ^i_Y(C)` is bijective for `i < n - 1` and injective for `i = n - 1`. -/
theorem hasEtaleDepthComplex_iff_of_distTriang (T : Triangle (EtaleDerived X)) (hT : T ∈ distTriang _)
    (n : ℤ) :
    HasEtaleDepthComplex U T.obj₁ n ↔
      (∀ i < n - 1, IsIso ((supportedCohomologySheaf U i).map T.mor₂)) ∧
        Mono ((supportedCohomologySheaf U (n - 1)).map T.mor₂) := by
  rw [hasEtaleDepthComplex_iff_isZero_supportedCohomologySheaf]
  exact Functor.forall_isZero_homology_mor₁_iff (supportedDerived U) T hT n

end SGA.SGA2.ExposeXIV
