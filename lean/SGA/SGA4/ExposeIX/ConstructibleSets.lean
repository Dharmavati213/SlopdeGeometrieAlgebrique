/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleEmbedding.Sets
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLimitsSets
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ModuleColimitOfConstructibles
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ConstructibleAscendingChainSetsAbelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Restriction.CompactConstructibleSetsViaPresentation

/-!
# SGA 4, Exposé IX, §2: constructible sheaves of sets

The definition (2.3) is Stacks' `Stacks.EtaleCohomology.IsConstructibleEtaleSetSheaf`, for étale
sheaves with values in the next universe. Stacks proves the results below on its bounded étale site;
here they are moved to mathlib's étale site.

* 2.6 (i), (i bis): finite limits and finite colimits of constructible sheaves of sets are
  constructible (`isConstructibleEtaleSetSheaf_limit`, `isConstructibleEtaleSetSheaf_colimit`).
* 2.7.2: if `X` is quasi-compact and quasi-separated, every sheaf of sets is a filtered colimit of
  constructible ones (`exists_isFilteredColimit_isConstructibleEtaleSetSheaf`).
* 2.7.3: for such `X` and `F` constructible, `Hom(F, -)` commutes with filtered colimits
  (`isFinitelyPresentable_of_isConstructibleEtaleSetSheaf`).
* 2.9 (ii), one direction: if `X` is noetherian, constructible sheaves of sets are noetherian
  objects (`isNoetherianObject_of_isConstructibleEtaleSetSheaf`). The other direction is in
  `SGA.SGA4.ExposeIX.NoetherianSets`.
-/

universe u v

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace CategoryTheory

/-- An object is noetherian if its image under an equivalence of categories is noetherian. -/
theorem Equivalence.isNoetherianObject_of_obj {C D : Type*} [Category C] [Category D] (e : C ≌ D)
    {A : C} (h : IsNoetherianObject (e.functor.obj A)) : IsNoetherianObject A := by
  let φ : Subobject A → Subobject (e.functor.obj A) := fun S =>
    Subobject.mk (e.functor.map S.arrow)
  have hφ : StrictMono φ := by
    intro S T hST
    refine lt_of_le_not_ge ?_ fun hle => hST.not_ge ?_
    · exact Subobject.mk_le_mk_of_comm (e.functor.map (Subobject.ofLE S T hST.le)) (by
        rw [← Functor.map_comp, Subobject.ofLE_arrow])
    · have h1 : Subobject.ofMkLEMk _ _ hle ≫ e.functor.map S.arrow = e.functor.map T.arrow :=
        Subobject.ofMkLEMk_comp hle
      refine Subobject.le_of_comm (e.functor.preimage (Subobject.ofMkLEMk _ _ hle)) ?_
      apply e.functor.map_injective
      rw [Functor.map_comp, Functor.map_preimage, h1]
  have : WellFoundedGT (Subobject (e.functor.obj A)) := inferInstance
  exact ⟨hφ.wellFoundedGT⟩

end CategoryTheory

namespace SGA.SGA4.ExposeIX

theorem hasSheafify_smallEtale_type_succ (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology (Type (u + 1)) :=
  instHasSheafifyType.{u, u + 1} X.smallEtaleTopology

theorem hasSheafify_boundedSite_type_succ (X : Scheme.{u}) :
    HasSheafify (SmallEtale.topology (BigEtaleSite.containing X) X
      (BigEtaleSite.contains_containing X)) (Type (u + 1)) :=
  SmallEtale.hasSheafify_type (BigEtaleSite.containing X)
    ((BigEtaleSite.containing X).obj X (BigEtaleSite.contains_containing X))

attribute [local instance 10000] hasSheafify_smallEtale_type_succ hasSheafify_boundedSite_type_succ
attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (X : Scheme.{u})

/-- Stacks' bounded étale site of `X`, with respect to the smallest big étale site we know. -/
noncomputable abbrev boundedTopology : GrothendieckTopology
    (SmallEtale (BigEtaleSite.containing X) X (BigEtaleSite.contains_containing X)) :=
  SmallEtale.topology (BigEtaleSite.containing X) X (BigEtaleSite.contains_containing X)

/-- Sheaves of sets on the bounded étale site and on mathlib's étale site are the same. -/
noncomputable abbrev boundedEquiv :
    Sheaf (boundedTopology X) (Type (u + 1)) ≌ Sheaf X.smallEtaleTopology (Type (u + 1)) :=
  SmallEtale.sheafEquiv (BigEtaleSite.containing X) X (BigEtaleSite.contains_containing X)
    (Type (u + 1))

/-- `X` as an object of the big étale site. -/
noncomputable abbrev boundedObj : (BigEtaleSite.containing X).Scheme :=
  (BigEtaleSite.containing X).obj X (BigEtaleSite.contains_containing X)

variable {X}

theorem isConstructibleEtaleSetSheaf_congr {F G : Sheaf X.smallEtaleTopology (Type (u + 1))}
    (e : F ≅ G) (hF : IsConstructibleEtaleSetSheaf F) : IsConstructibleEtaleSetSheaf G :=
  isConstructibleSetSheaf_congr _ (boundedObj X) ((boundedEquiv X).inverse.mapIso e) hF

theorem isConstructibleEtaleSetSheaf_functor (F : Sheaf (boundedTopology X) (Type (u + 1)))
    (hF : IsConstructibleSetSheaf _ (boundedObj X) F) :
    IsConstructibleEtaleSetSheaf ((boundedEquiv X).functor.obj F) :=
  isConstructibleSetSheaf_congr _ (boundedObj X) ((boundedEquiv X).unitIso.app F) hF

section Limits

variable {I : Type} [SmallCategory I] [FinCategory I]
  (F : I ⥤ Sheaf X.smallEtaleTopology (Type (u + 1)))
  (hF : ∀ i, IsConstructibleEtaleSetSheaf (F.obj i))

include hF in
/-- IX.2.6 (i), (i bis): a finite limit of constructible sheaves of sets is constructible. -/
theorem isConstructibleEtaleSetSheaf_limit : IsConstructibleEtaleSetSheaf (limit F) :=
  isConstructibleSetSheaf_congr _ (boundedObj X)
    (preservesLimitIso (boundedEquiv X).inverse F).symm
    (isConstructibleSetSheaf_limit _ (boundedObj X) (F ⋙ (boundedEquiv X).inverse) hF)

include hF in
/-- IX.2.6 (i), (i bis): a finite colimit of constructible sheaves of sets is constructible. -/
theorem isConstructibleEtaleSetSheaf_colimit : IsConstructibleEtaleSetSheaf (colimit F) :=
  isConstructibleSetSheaf_congr _ (boundedObj X)
    (preservesColimitIso (boundedEquiv X).inverse F).symm
    (isConstructibleSetSheaf_colimit _ (boundedObj X) (F ⋙ (boundedEquiv X).inverse) hF)

end Limits

/-- IX.2.7.2 for sheaves of sets (Stacks 03SA (1)): if `X` is quasi-compact and quasi-separated,
every sheaf of sets on `X` is the colimit of a filtered diagram of constructible ones. -/
theorem exists_isFilteredColimit_isConstructibleEtaleSetSheaf [CompactSpace X]
    [QuasiSeparatedSpace X] (F : Sheaf X.smallEtaleTopology (Type (u + 1))) :
    ∃ (I : Type (u + 1)) (_ : SmallCategory I) (_ : IsFiltered I)
      (D : I ⥤ Sheaf X.smallEtaleTopology (Type (u + 1))) (c : Cocone D),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ F) ∧
        ∀ i, IsConstructibleEtaleSetSheaf (D.obj i) := by
  have h1 : CompactSpace (boundedObj X).obj := ‹CompactSpace X›
  have h2 : QuasiSeparatedSpace (boundedObj X).obj := ‹QuasiSeparatedSpace X›
  obtain ⟨I, hI, hI', D, ι, ⟨hc⟩, hD⟩ :=
    exists_isFilteredColimit_isConstructibleSetSheaf_of_qcqs (BigEtaleSite.containing X)
      (boundedObj X) ((boundedEquiv X).inverse.obj F)
  exact ⟨I, hI, hI', D ⋙ (boundedEquiv X).functor, (boundedEquiv X).functor.mapCocone _,
    ⟨isColimitOfPreserves (boundedEquiv X).functor hc⟩, ⟨(boundedEquiv X).counitIso.app F⟩,
    fun i => isConstructibleEtaleSetSheaf_functor _ (hD i)⟩

/-- IX.2.7.3 for sheaves of sets (Stacks 09Z4): if `X` is quasi-compact and quasi-separated and `F`
is constructible, then `Hom(F, -)` commutes with filtered colimits. -/
theorem isFinitelyPresentable_of_isConstructibleEtaleSetSheaf [CompactSpace X]
    [QuasiSeparatedSpace X] (F : Sheaf X.smallEtaleTopology (Type (u + 1)))
    (hF : IsConstructibleEtaleSetSheaf F) : IsFinitelyPresentable.{u + 1} F := by
  have h1 : CompactSpace (boundedObj X).obj := ‹CompactSpace X›
  have h2 : QuasiSeparatedSpace (boundedObj X).obj := ‹QuasiSeparatedSpace X›
  have h3 : IsFinitelyPresentable.{u + 1} ((boundedEquiv X).inverse.obj F) :=
    IsConstructibleSetSheaf.isFinitelyPresentable (BigEtaleSite.containing X) (boundedObj X) _ hF
  have h4 : IsFinitelyPresentable.{u + 1}
      (((boundedEquiv X).inverse ⋙ (boundedEquiv X).functor).obj F) :=
    (boundedEquiv X).toAdjunction.isCardinalPresentable_leftAdjoint_obj _ _
  exact isCardinalPresentable_of_iso ((boundedEquiv X).counitIso.app F) _

/-- IX.2.9 (ii) for sheaves of sets, one direction: if `X` is noetherian, constructible sheaves of
sets are noetherian objects (Stacks 09YV). -/
theorem isNoetherianObject_of_isConstructibleEtaleSetSheaf [IsNoetherian X]
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) (hF : IsConstructibleEtaleSetSheaf F) :
    IsNoetherianObject F := by
  have h1 : IsNoetherian (boundedObj X).obj := ‹IsNoetherian X›
  have h2 : IsNoetherianObject ((boundedEquiv X).inverse.obj F) :=
    isNoetherianObject_of_isConstructibleSetSheaf' (BigEtaleSite.containing X) (boundedObj X) _ hF
  exact (boundedEquiv X).symm.isNoetherianObject_of_obj h2

end SGA.SGA4.ExposeIX
