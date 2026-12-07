/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.ConstructibleSets
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FinitePresentationPushforward
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.SurjectiveDescent
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ZariskiDescent

/-!
# SGA 4, Exposé IX, 2.4, 2.8 and 2.14 for sheaves of sets

Étale sheaves have values in the next universe. The results are proved by Stacks on its bounded
étale site; here they are moved to mathlib's étale site.

* 2.4 (i): `isConstructible_iff_exists_stratification`.
* 2.4 (ii): `isConstructible_iff_forall_openCover`.
* 2.4 (iii): `isConstructible_inverseImage`.
* 2.8: `isConstructible_inverseImage_iff_of_surjective`, for quasi-compact and quasi-separated
  schemes; `f` is any surjective morphism.
* 2.14 (i): `isConstructible_directImage_of_isFinite`.
* 2.14 (ii), for `X` noetherian: `exists_mono_pi_directImage_constant`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeIX

attribute [local instance 10000] CategoryTheory.hasSheafify_type_succ

variable {X Y : Scheme.{u}}

/-- IX.2.4 (i) for sheaves of sets (Stacks 095E, 09YR): let `X` be quasi-compact and
quasi-separated. Then `F` is constructible if and only if `X` is the disjoint union of finitely
many constructible locally closed pieces on which `F` is locally constant with finite values. -/
theorem isConstructible_iff_exists_stratification [CompactSpace X] [QuasiSeparatedSpace X]
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) :
    IsConstructibleEtaleSetSheaf F ↔
      ∃ (n : ℕ) (T : Fin n → Scheme.{u}) (j : ∀ i, T i ⟶ X),
        (∀ i, IsImmersion (j i)) ∧ (∀ i, Topology.IsConstructible (Set.range (j i).base)) ∧
        (∀ i i', i ≠ i' → Disjoint (Set.range (j i).base) (Set.range (j i').base)) ∧
        ⋃ i, Set.range (j i).base = Set.univ ∧
        ∀ i, Stacks.ConstantSheaf.IsFiniteLocallyConstant (T i).smallEtaleTopology
          ((smallEtaleInverseImage.{u, 0} (j i)).obj F) :=
  isConstructibleEtaleSetSheaf_iff_stratification F

/-- IX.2.4 (iii) for sheaves of sets (Stacks 095G): the inverse image of a constructible sheaf is
constructible. -/
theorem isConstructible_inverseImage (f : X ⟶ Y) (F : Sheaf Y.smallEtaleTopology (Type (u + 1)))
    (hF : IsConstructibleEtaleSetSheaf F) :
    IsConstructibleEtaleSetSheaf ((smallEtaleInverseImage.{u, 0} f).obj F) :=
  isConstructibleEtaleSetSheaf_inverseImage f F hF

/-- In a big étale site, "the inverse image of `F` is constructible" means the same on the bounded
étale site and on mathlib's étale site. -/
theorem isConstructibleSetSheaf_sheafPullback_iff (B : BigEtaleSite.{u}) {X Y : B.Scheme}
    (f : X ⟶ Y) (F : Sheaf Y.obj.smallEtaleTopology (Type (u + 1))) :
    IsConstructibleSetSheaf B X (((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPullback
        (Type (u + 1)) (SmallEtale.topology B Y.obj Y.property)
        (SmallEtale.topology B X.obj X.property)).obj
          ((SmallEtale.sheafEquiv B Y.obj Y.property (Type (u + 1))).inverse.obj F)) ↔
      IsConstructibleEtaleSetSheaf
        ((smallEtaleInverseImage.{u, 0} (B.inclusion.map f)).obj F) := by
  let e := (SmallEtale.restrictionPullbackBaseChangeIso B (Type (u + 1)) f
    (smallEtaleInverseImageAdjunction.{u, 0} (B.inclusion.map f))
    (Functor.sheafAdjunctionContinuous _ _ _ _)).app F
  have h := isConstructibleEtaleSetSheaf_iff_of_contains B X.property
    ((smallEtaleInverseImage.{u, 0} (B.inclusion.map f)).obj F)
  refine Iff.trans ?_ h.symm
  exact ⟨fun h' => isConstructibleSetSheaf_congr B X e h',
    fun h' => isConstructibleSetSheaf_congr B X e.symm h'⟩

/-- IX.2.4 (ii) for sheaves of sets: "constructible" can be tested on an open covering. -/
theorem isConstructible_iff_forall_openCover (𝒰 : X.OpenCover)
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) :
    IsConstructibleEtaleSetSheaf F ↔
      ∀ i, IsConstructibleEtaleSetSheaf ((smallEtaleInverseImage.{u, 0} (𝒰.f i)).obj F) := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  have hU : ∀ i, B.Contains (𝒰.X i) := fun i =>
    Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit (𝒰.f i) hX
  let j : ∀ i, B.obj (𝒰.X i) (hU i) ⟶ B.obj X hX := fun i => ObjectProperty.homMk (𝒰.f i)
  rw [isConstructibleEtaleSetSheaf_iff_of_contains B hX]
  refine (isConstructibleFiniteSheaf_iff_forall_restrict B (B.obj X hX) _ _ j
    (fun i => inferInstanceAs (IsOpenImmersion (𝒰.f i))) ?_).trans
    (forall_congr' fun i => isConstructibleSetSheaf_sheafPullback_iff B (j i) F)
  refine (Set.eq_univ_of_forall fun x => ?_).symm
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
  exact Set.mem_iUnion.2 ⟨i, y, hy⟩

/-- IX.2.8 for sheaves of sets: let `f : X → Y` be a surjective morphism of quasi-compact and
quasi-separated schemes. Then `F` is constructible if and only if `f^* F` is. (SGA asks that `f` is
locally of finite presentation, and nothing of `X` and `Y`.) -/
theorem isConstructible_inverseImage_iff_of_surjective [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y) [Surjective f]
    (F : Sheaf Y.smallEtaleTopology (Type (u + 1))) :
    IsConstructibleEtaleSetSheaf F ↔
      IsConstructibleEtaleSetSheaf ((smallEtaleInverseImage.{u, 0} f).obj F) := by
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small ({X, Y} : Set Scheme.{u})
  have hX : B.Contains X := hB X (by simp)
  have hY : B.Contains Y := hB Y (by simp)
  let f' : B.obj X hX ⟶ B.obj Y hY := ObjectProperty.homMk f
  rw [isConstructibleEtaleSetSheaf_iff_of_contains B hY]
  exact (isConstructibleSetSheaf_pullback_iff_unconditional B f' (Surjective.surj (f := f))
    ‹_› ‹_› ‹_› ‹_› _).trans (isConstructibleSetSheaf_sheafPullback_iff B f' F)

/-- IX.2.14 (i) for sheaves of sets (Stacks 095R): the direct image of a constructible sheaf along a
finite morphism of finite presentation is constructible. -/
theorem isConstructible_directImage_of_isFinite (f : X ⟶ Y) [IsFinite f] (hf : FinitePresentation f)
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) (hF : IsConstructibleEtaleSetSheaf F) :
    IsConstructibleEtaleSetSheaf ((smallEtalePushforward f (Type (u + 1))).obj F) := by
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small ({X, Y} : Set Scheme.{u})
  have hX : B.Contains X := hB X (by simp)
  have hY : B.Contains Y := hB Y (by simp)
  let f' : B.obj X hX ⟶ B.obj Y hY := ObjectProperty.homMk f
  have : IsFinite (B.inclusion.map f') := ‹IsFinite f›
  rw [isConstructibleEtaleSetSheaf_iff_of_contains B hX] at hF
  rw [isConstructibleEtaleSetSheaf_iff_of_contains B hY]
  exact isConstructibleSetSheaf_congr B (B.obj Y hY)
    ((SmallEtale.toEtaleSitePushforwardBaseChangeIso B f' (Type (u + 1))).symm.app F)
    (isConstructibleSetSheaf_pushforward_of_isFinite B f' hf _ hF)

/-- A monomorphism to a product gives maps to the factors which are jointly injective. -/
theorem exists_jointly_mono_of_mono_pi {C : Type*} [Category C] {F : C} {ι : Type*} {G : ι → C}
    {_ : HasProduct G} (φ : F ⟶ ∏ᶜ G) (_ : Mono φ) : ∃ ψ : ∀ i, F ⟶ G i,
      ∀ (T : C) (a b : T ⟶ F), (∀ i, a ≫ ψ i = b ≫ ψ i) → a = b :=
  ⟨fun i => φ ≫ Pi.π G i, fun T a b h => (cancel_mono φ).1 (Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Category.assoc, h i])⟩

/-- IX.2.14 (ii) for sheaves of sets, `X` noetherian (Stacks 09Z6): a constructible sheaf `F` has
finitely many maps `φ k`, jointly injective, to direct images along finite morphisms of constant
sheaves with finite values. (So `F` is a subsheaf of the product of these. SGA: `X` quasi-compact
and quasi-separated.) -/
theorem exists_mono_pi_directImage_constant [IsNoetherian X]
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) (hF : IsConstructibleEtaleSetSheaf F) :
    ∃ (n : ℕ) (Y : Fin n → Scheme.{u}) (f : ∀ k, Y k ⟶ X) (_ : ∀ k, IsFinite (f k))
      (E : Fin n → Type (u + 1)) (_ : ∀ k, Finite (E k))
      (φ : ∀ k, F ⟶ (smallEtalePushforward (f k) (Type (u + 1))).obj
        ((constantSheaf (Y k).smallEtaleTopology (Type (u + 1))).obj (E k))),
      ∀ (G : Sheaf X.smallEtaleTopology (Type (u + 1))) (a b : G ⟶ F),
        (∀ k, a ≫ φ k = b ≫ φ k) → a = b := by
  obtain ⟨n, Y, f, hf, -, E, hE, φ, hφ, -⟩ :=
    exists_mono_pi_smallEtalePushforward_constantSheaf F hF
  obtain ⟨ψ, hψ⟩ := exists_jointly_mono_of_mono_pi φ hφ
  exact ⟨n, Y, f, hf, E, hE, ψ, hψ⟩

end SGA.SGA4.ExposeIX
