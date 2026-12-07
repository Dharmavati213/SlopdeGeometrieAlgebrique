/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# The objects killed by a triangulated functor

Let `L : C ⥤ D` be a triangulated functor with a right adjoint `R`, and assume that `L` sends each unit
`X ⟶ R L X` to an isomorphism (for instance, `R` is fully faithful). The objects `X` with `L X = 0` form a
triangulated subcategory `L.killedObjects`. Its inclusion has a right adjoint `Γ`
(`Functor.killedCoreflector`), which is triangulated, and for every `X` there is a distinguished triangle
`Γ X ⟶ X ⟶ R L X ⟶ (Γ X)[1]` whose first map is the counit and whose second map is the unit
(`Functor.killedCoreflector_distTriang`).

This is the formal part of cohomology with supports. For the inclusion `ι` of an open subset `U` of a space
`X`, with `L = ι^*` and `R = Rι_*`, the functor `Γ` is `RΓ_Y` for `Y = X - U` (SGA 4 V 4.3, SGA 2 XIV.1). As
`Γ` is a functor, the map of cones induced by a morphism is the canonical one.

Last, `Functor.forall_isZero_homology_mor₁_iff`: for a distinguished triangle `A ⟶ B ⟶ C ⟶ A[1]` and a
triangulated functor `Φ` to a derived category, `H^i(Φ A) = 0` for `i < n` if and only if `H^i(Φ B) ⟶ H^i(Φ C)`
is bijective for `i < n - 1` and injective for `i = n - 1`.
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated
open scoped ZeroObject

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

/-- The objects `X` with `L X = 0`. -/
def killedObjects (L : C ⥤ D) : ObjectProperty C := fun X ↦ IsZero (L.obj X)

lemma killedObjects_iff {L : C ⥤ D} (X : C) : L.killedObjects X ↔ IsZero (L.obj X) := Iff.rfl

variable [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

section Kernel

variable (L : C ⥤ D) [L.CommShift ℤ] [L.IsTriangulated]

instance killedObjects_isTriangulated : L.killedObjects.IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, L.map_isZero (isZero_zero C)⟩
  isStableUnderShiftBy n :=
    { le_shift := fun X hX ↦ ((shiftFunctor D n).map_isZero hX).of_iso ((L.commShiftIso n).app X) }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _
    (Triangle.isZero₂_of_isZero₁₃ _ (L.map_distinguished T hT) h₁ h₃)

end Kernel

section Coreflector

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (hL : ∀ X : C, IsIso (L.map (adj.unit.app X)))

omit [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] in
include adj in
/-- Maps from an object killed by `L` to an object `R M` are zero. -/
lemma killedObjects_hom_eq_zero_of_shift_zero {Y : C} (hY : L.killedObjects Y) (M : D)
    (g : Y ⟶ R.obj M) : g = 0 :=
  (adj.homEquiv _ _).symm.injective (hY.eq_of_src _ _)

omit [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D] in
include adj in
/-- Maps from an object killed by `L` to a shift of an object `R M` are zero. -/
lemma killedObjects_hom_eq_zero [L.CommShift ℤ] {Y : C} (hY : L.killedObjects Y) (M : D) (a : ℤ)
    (g : Y ⟶ (R.obj M)⟦a⟧) : g = 0 := by
  have hY' : L.killedObjects (Y⟦-a⟧) :=
    ((shiftFunctor D (-a)).map_isZero hY).of_iso ((L.commShiftIso (-a)).app Y)
  have h₀ := killedObjects_hom_eq_zero_of_shift_zero adj hY' M
    ((shiftFunctor C (-a)).map g ≫ (shiftFunctorCompIsoId C a (-a) (by lia)).hom.app _)
  refine (shiftFunctor C (-a)).map_injective ?_
  rw [Functor.map_zero, ← cancel_mono ((shiftFunctorCompIsoId C a (-a) (by lia)).hom.app _), h₀]
  simp

/-- The distinguished triangle `Γ X ⟶ X ⟶ R L X ⟶ (Γ X)[1]` that defines `Γ X`, chosen once for each `X`. -/
def killedTriangle (X : C) : Triangle C :=
  Triangle.mk (distinguished_cocone_triangle₁ (adj.unit.app X)).choose_spec.choose (adj.unit.app X)
    (distinguished_cocone_triangle₁ (adj.unit.app X)).choose_spec.choose_spec.choose

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Preadditive D]
  [HasShift D ℤ] in
lemma killedTriangle_distTriang (X : C) : killedTriangle adj X ∈ distTriang C :=
  (distinguished_cocone_triangle₁ (adj.unit.app X)).choose_spec.choose_spec.choose_spec

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Preadditive D]
  [HasShift D ℤ] in
lemma killedTriangle_mor₂ (X : C) : (killedTriangle adj X).mor₂ = adj.unit.app X := rfl

/-- The map `Γ X ⟶ X`, the first map of the chosen triangle. -/
def killedCounit (X : C) : (killedTriangle adj X).obj₁ ⟶ X := (killedTriangle adj X).mor₁

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Preadditive D]
  [HasShift D ℤ] in
lemma killedCounit_eq (X : C) : killedCounit adj X = (killedTriangle adj X).mor₁ := rfl

omit [HasZeroObject D] [Pretriangulated D] in
/-- Composing with `Γ X ⟶ X` is bijective on maps from an object killed by `L`. -/
lemma bijective_comp_killedCounit [L.CommShift ℤ] {Y : C} (hY : L.killedObjects Y) (X : C) :
    Function.Bijective (fun φ : Y ⟶ (killedTriangle adj X).obj₁ ↦ φ ≫ killedCounit adj X) := by
  have hT := killedTriangle_distTriang adj X
  refine ⟨fun φ ψ h ↦ ?_, fun ψ ↦ ?_⟩
  · rw [← sub_eq_zero]
    have h' : (φ - ψ) ≫ (killedTriangle adj X).mor₁ = 0 := by
      simp only [Preadditive.sub_comp]
      exact sub_eq_zero.2 h
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (φ - ψ) h'
    rw [hg, show g = 0 from killedObjects_hom_eq_zero adj hY (L.obj X) (-1) g]
    exact zero_comp
  · obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₂ _ hT ψ
      (killedObjects_hom_eq_zero_of_shift_zero adj hY (L.obj X) _)
    exact ⟨φ, hφ.symm⟩

variable [L.CommShift ℤ] [L.IsTriangulated]

include hL in
lemma killedObjects_killedTriangle_obj₁ (X : C) : L.killedObjects (killedTriangle adj X).obj₁ :=
  Triangle.isZero₁_of_isIso₂ _ (L.map_distinguished _ (killedTriangle_distTriang adj X)) (hL X)

/-- `Γ X`, as an object of the subcategory of objects killed by `L`. -/
def killedCoreflectorObj (X : C) : L.killedObjects.FullSubcategory :=
  ⟨(killedTriangle adj X).obj₁, killedObjects_killedTriangle_obj₁ adj hL X⟩

/-- The bijection `Hom(Y, X) ≃ Hom(Y, Γ X)` for `Y` killed by `L`. -/
def killedCoreflectorEquiv (Y : L.killedObjects.FullSubcategory) (X : C) :
    (L.killedObjects.ι.obj Y ⟶ X) ≃ (Y ⟶ killedCoreflectorObj adj hL X) :=
  ((Equiv.ofBijective _ (bijective_comp_killedCounit adj Y.2 X)).symm).trans
    (L.killedObjects.fullyFaithfulι.homEquiv (X := Y) (Y := killedCoreflectorObj adj hL X)).symm

lemma killedCoreflectorEquiv_symm_apply (Y : L.killedObjects.FullSubcategory) (X : C)
    (φ : Y ⟶ killedCoreflectorObj adj hL X) :
    (killedCoreflectorEquiv adj hL Y X).symm φ = L.killedObjects.ι.map φ ≫ killedCounit adj X := rfl

/-- The right adjoint `Γ` of the inclusion of the objects killed by `L`. -/
def killedCoreflector : C ⥤ L.killedObjects.FullSubcategory :=
  Adjunction.rightAdjointOfEquiv (killedCoreflectorEquiv adj hL) (by
    intro Y' Y X f g
    apply (killedCoreflectorEquiv adj hL Y' X).symm.injective
    rw [Equiv.symm_apply_apply, killedCoreflectorEquiv_symm_apply, Functor.map_comp]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← killedCoreflectorEquiv_symm_apply, Equiv.symm_apply_apply])

/-- The adjunction `ι ⊣ Γ`. -/
def killedCoreflectorAdjunction : L.killedObjects.ι ⊣ killedCoreflector adj hL :=
  Adjunction.adjunctionOfEquivRight _ _

lemma killedCoreflector_obj (X : C) : (killedCoreflector adj hL).obj X = killedCoreflectorObj adj hL X :=
  rfl

/-- The counit `Γ X ⟶ X` is the first map of the chosen triangle. -/
lemma killedCoreflectorAdjunction_counit_app (X : C) :
    (killedCoreflectorAdjunction adj hL).counit.app X = killedCounit adj X := by
  change ((killedCoreflectorEquiv adj hL _ X).symm (𝟙 _)) = _
  rw [killedCoreflectorEquiv_symm_apply, Functor.map_id]
  exact Category.id_comp _

/-- The distinguished triangle `Γ X ⟶ X ⟶ R L X ⟶ (Γ X)[1]`: its first map is the counit of `ι ⊣ Γ` and its
second map is the unit of `L ⊣ R`. -/
lemma killedCoreflector_distTriang (X : C) :
    ∃ δ : R.obj (L.obj X) ⟶ (L.killedObjects.ι.obj ((killedCoreflector adj hL).obj X))⟦(1 : ℤ)⟧,
      Triangle.mk ((killedCoreflectorAdjunction adj hL).counit.app X) (adj.unit.app X) δ ∈ distTriang C := by
  refine ⟨(killedTriangle adj X).mor₃, ?_⟩
  rw [killedCoreflectorAdjunction_counit_app]
  exact killedTriangle_distTriang adj X

instance killedCoreflector_commShift : (killedCoreflector adj hL).CommShift ℤ :=
  (killedCoreflectorAdjunction adj hL).rightAdjointCommShift ℤ

instance killedCoreflectorAdjunction_commShift : (killedCoreflectorAdjunction adj hL).CommShift ℤ :=
  (killedCoreflectorAdjunction adj hL).commShift_of_leftAdjoint ℤ

/-- `Γ` is triangulated, being the right adjoint of a triangulated functor. -/
instance killedCoreflector_isTriangulated : (killedCoreflector adj hL).IsTriangulated :=
  (killedCoreflectorAdjunction adj hL).isTriangulated_rightAdjoint

end Coreflector

section LongExactSequence

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] (Φ : C ⥤ DerivedCategory A)
  [Φ.CommShift ℤ] [Φ.IsTriangulated]

/-- For a distinguished triangle `A ⟶ B ⟶ C ⟶ A[1]` and a triangulated functor `Φ` to a derived category,
`H^i(Φ A) = 0` for all `i < n` if and only if `H^i(Φ B) ⟶ H^i(Φ C)` is bijective for `i < n - 1` and injective
for `i = n - 1`. -/
theorem forall_isZero_homology_mor₁_iff (T : Triangle C) (hT : T ∈ distTriang C) (n : ℤ) :
    (∀ i < n, IsZero ((DerivedCategory.homologyFunctor A i).obj (Φ.obj T.obj₁))) ↔
      (∀ i < n - 1, IsIso ((DerivedCategory.homologyFunctor A i).map (Φ.map T.mor₂))) ∧
        Mono ((DerivedCategory.homologyFunctor A (n - 1)).map (Φ.map T.mor₂)) := by
  have hT' := Φ.map_distinguished T hT
  let H (i : ℤ) := DerivedCategory.homologyFunctor A i
  have mono_iff (i : ℤ) : Mono ((H i).map (Φ.map T.mor₂)) ↔ (H i).map (Φ.map T.mor₁) = 0 :=
    DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT' i
  have epi_iff (i j : ℤ) (hij : i + 1 = j) : Epi ((H i).map (Φ.map T.mor₂)) ↔
      DerivedCategory.HomologySequence.δ (Φ.mapTriangle.obj T) i j hij = 0 :=
    DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT' i j hij
  constructor
  · intro h
    have hmono (i : ℤ) (hi : i < n) : Mono ((H i).map (Φ.map T.mor₂)) :=
      (mono_iff i).2 ((h i hi).eq_of_src _ _)
    refine ⟨fun i hi ↦ ?_, hmono _ (by lia)⟩
    have : Mono ((H i).map (Φ.map T.mor₂)) := hmono i (by lia)
    have : Epi ((H i).map (Φ.map T.mor₂)) := (epi_iff i (i + 1) rfl).2 ((h _ (by lia)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  · rintro ⟨hiso, hmono⟩ i hi
    have h₁ : (H i).map (Φ.map T.mor₁) = 0 := by
      rcases lt_or_eq_of_le (show i ≤ n - 1 by lia) with h | h
      · have := hiso i h
        exact (mono_iff i).1 inferInstance
      · subst h
        exact (mono_iff _).1 hmono
    have h₂ : DerivedCategory.HomologySequence.δ (Φ.mapTriangle.obj T) (i - 1) i (by lia) = 0 := by
      have := hiso (i - 1) (by lia)
      exact (epi_iff (i - 1) i (by lia)).1 inferInstance
    exact (DerivedCategory.HomologySequence.exact₁ _ hT' (i - 1) i).isZero_of_both_zeros h₂ h₁

end LongExactSequence

end CategoryTheory.Functor
