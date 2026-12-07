/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# The first nonzero derived functor of a composite

Let `A : C ⥤ D` and `B : D ⥤ E` be additive functors of abelian categories, where `A` keeps
injective objects and `B` is left exact, and let `G` be an object of `C` with `RⁱA(G) = 0` for
`i < n`. Then `Rⁱ(B ∘ A)(G) = 0` for `i < n` and `Rⁿ(B ∘ A)(G) ≅ B(RⁿA(G))`
(`isZero_rightDerived_comp_of_lt`, `rightDerivedCompIsoOfIsZero`). This is the corner of the
Grothendieck spectral sequence; the proof uses no spectral sequence: a complex of injectives which
is exact in degrees `< n` is split there, so `B` keeps its cohomology up to degree `n`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {E : Type u₃} [Category.{v₃} E] [Abelian E]

/-- If `d ≫ s ≫ d = d`, every additive functor keeps the cokernel of `d`. -/
theorem preservesColimit_parallelPair_of_regular {X Y : C} (d : X ⟶ Y) (s : Y ⟶ X)
    (hs : d ≫ s ≫ d = d) (F : C ⥤ D) [F.Additive] :
    PreservesColimit (parallelPair d 0) F := by
  let σ : cokernel d ⟶ Y := cokernel.desc d (𝟙 Y - s ≫ d) (by simp [hs])
  have hπσ : cokernel.π d ≫ σ = 𝟙 Y - s ≫ d := cokernel.π_desc _ _ _
  have hσπ : σ ≫ cokernel.π d = 𝟙 _ := by
    rw [← cancel_epi (cokernel.π d), ← Category.assoc, hπσ, Preadditive.sub_comp, Category.assoc,
      cokernel.condition, comp_zero, sub_zero, Category.id_comp, Category.comp_id]
  have : IsSplitEpi (cokernel.π d) := ⟨⟨σ, hσπ⟩⟩
  refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel d) ?_
  refine (isColimitMapCoconeCoforkEquiv' F (cokernel.condition d)).symm ?_
  refine CokernelCofork.IsColimit.ofπ' _ _ fun {W} k hk => ⟨F.map σ ≫ k, ?_⟩
  rw [← Category.assoc, ← F.map_comp, hπσ, F.map_sub, Preadditive.sub_comp, F.map_id,
    Category.id_comp, F.map_comp, Category.assoc, hk, comp_zero, sub_zero]

/-- In an exact sequence `X₁ ⟶ X₂ ⟶ X₃` with `X₂` injective, if the first map `f` satisfies
`f ≫ s ≫ f = f` for some `s`, so does the second. -/
theorem ShortComplex.Exact.exists_regular {T : ShortComplex C} (hT : T.Exact) [Injective T.X₂]
    (s : T.X₂ ⟶ T.X₁) (hs : T.f ≫ s ≫ T.f = T.f) : ∃ t : T.X₃ ⟶ T.X₂, T.g ≫ t ≫ T.g = T.g := by
  have he : T.f ≫ (𝟙 T.X₂ - s ≫ T.f) = 0 := by
    rw [Preadditive.comp_sub, hs, Category.comp_id, sub_self]
  refine ⟨hT.descToInjective _ he, ?_⟩
  rw [← Category.assoc, hT.comp_descToInjective, Preadditive.sub_comp, Category.assoc, T.zero,
    comp_zero, sub_zero, Category.id_comp]

/-- A complex of injective objects which is exact in degrees `< n` is split there. -/
theorem exists_regular_of_exactAt_of_injective (K : CochainComplex C ℕ)
    [∀ i, Injective (K.X i)] {n : ℕ} (hK : ∀ i < n, K.ExactAt i) (j : ℕ) (hj : j < n) :
    ∃ s : K.X (j + 1) ⟶ K.X j, K.d j (j + 1) ≫ s ≫ K.d j (j + 1) = K.d j (j + 1) := by
  induction j with
  | zero =>
    have h := (HomologicalComplex.exactAt_iff' K 0 0 1 (by simp) (by simp)).mp (hK 0 hj)
    have : Injective (K.sc' 0 0 1).X₂ := inferInstanceAs (Injective (K.X 0))
    have hz : (K.sc' 0 0 1).f = 0 := K.shape 0 0 (by simp)
    exact h.exists_regular 0 (by rw [hz]; simp)
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih (by omega)
    have h := (HomologicalComplex.exactAt_iff' K j (j + 1) (j + 2) (by simp) (by simp)).mp
      (hK (j + 1) hj)
    have : Injective (K.sc' j (j + 1) (j + 2)).X₂ := inferInstanceAs (Injective (K.X (j + 1)))
    exact h.exists_regular s hs

/-- Let `K` be a complex of injective objects, exact in degrees `< n`, and `F` a left exact additive
functor. Then `F` keeps the cohomology of `K` in degree `n`. -/
theorem preservesRightHomologyOf_of_exactAt_of_injective (K : CochainComplex C ℕ)
    [∀ i, Injective (K.X i)] {n : ℕ} (hK : ∀ i < n, K.ExactAt i)
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] :
    F.PreservesRightHomologyOf (K.sc n) := by
  have : PreservesColimit (parallelPair (K.sc n).f 0) F := by
    cases n with
    | zero =>
      have hz : (K.sc 0).f = 0 := K.shape _ _ (by simp)
      exact preservesColimit_parallelPair_of_regular (K.sc 0).f 0 (by rw [hz]; simp) F
    | succ j =>
      obtain ⟨s, hs⟩ := exists_regular_of_exactAt_of_injective K hK j (by omega)
      have hp : (ComplexShape.up ℕ).prev (j + 1) = j := by simp
      have key : ∃ t : (K.sc (j + 1)).X₂ ⟶ (K.sc (j + 1)).X₁,
          (K.sc (j + 1)).f ≫ t ≫ (K.sc (j + 1)).f = (K.sc (j + 1)).f := by
        change ∃ t : K.X (j + 1) ⟶ K.X ((ComplexShape.up ℕ).prev (j + 1)),
          K.d ((ComplexShape.up ℕ).prev (j + 1)) (j + 1) ≫ t ≫
            K.d ((ComplexShape.up ℕ).prev (j + 1)) (j + 1) =
              K.d ((ComplexShape.up ℕ).prev (j + 1)) (j + 1)
        rw [hp]
        exact ⟨s, hs⟩
      obtain ⟨t, ht⟩ := key
      exact preservesColimit_parallelPair_of_regular _ t ht F
  let h := (K.sc n).rightHomologyData
  have hp : h.IsPreservedBy F := { f := this, g' := inferInstance }
  exact Functor.PreservesRightHomologyOf.mk' F h

section RightDerived

variable [HasInjectiveResolutions C]
  (A : C ⥤ D) (B : D ⥤ E) [A.Additive] [B.Additive] [A.PreservesInjectiveObjects]
  [PreservesFiniteLimits B]

/-- **The first nonzero derived functor of a composite.** If `RⁱA(G) = 0` for `i < n`, then
`Rⁿ(B ∘ A)(G) ≅ B(RⁿA(G))`. -/
noncomputable def rightDerivedCompIsoOfIsZero (G : C) (n : ℕ)
    (h : ∀ i < n, IsZero ((A.rightDerived i).obj G)) :
    ((A ⋙ B).rightDerived n).obj G ≅ B.obj ((A.rightDerived n).obj G) := by
  let I := injectiveResolution G
  let K := (A.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  have hinj : ∀ i, Injective (K.X i) := fun i =>
    inferInstanceAs (Injective (A.obj (I.cocomplex.X i)))
  have hK : ∀ i < n, K.ExactAt i := fun i hi => by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (h i hi).of_iso (I.isoRightDerivedObj A i).symm
  have := preservesRightHomologyOf_of_exactAt_of_injective K hK B
  exact I.isoRightDerivedObj (A ⋙ B) n ≪≫ (K.sc n).mapHomologyIso' B ≪≫
    B.mapIso (I.isoRightDerivedObj A n).symm

/-- If `RⁱA(G) = 0` for `i < n`, then `Rⁱ(B ∘ A)(G) = 0` for `i < n`. -/
theorem isZero_rightDerived_comp_of_lt (G : C) (n : ℕ)
    (h : ∀ i < n, IsZero ((A.rightDerived i).obj G)) (i : ℕ) (hi : i < n) :
    IsZero (((A ⋙ B).rightDerived i).obj G) :=
  (B.map_isZero (h i hi)).of_iso
    (rightDerivedCompIsoOfIsZero A B G i fun j hj => h j (hj.trans hi))

end RightDerived

end CategoryTheory
