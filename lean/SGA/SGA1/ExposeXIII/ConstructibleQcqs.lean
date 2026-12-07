/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstructibleUniverseBridge
import SGA.SGA1.ExposeXIII.GenericConstructibleSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLimitsSets
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FinitePresentationPushforward
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FinitePushforwardEmbedding
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Restriction.CompactModuleSheaves

/-!
# Constructible sheaves of sets on a quasi-compact and quasi-separated scheme

Results of the Stacks library on constructible sheaves of sets (values in `Type (u + 1)`), moved to the
sheaves of this repository (values in `Type u`) with `isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf`.
Here `X` is quasi-compact and quasi-separated; no noetherian hypothesis.

* `isConstructibleSheaf_limit_of_qcqs`, `isConstructibleSheaf_colimit_of_qcqs`: finite limits and colimits
  (SGA 4 IX 2.6, Stacks 03RZ).
* `isConstructibleSheaf_pushforward_of_isFinite`: direct images along finite morphisms of finite presentation
  (SGA 4 IX 2.14 (i), Stacks 095R).
* `exists_mono_pi_pushforward_constant_of_isFinite`: a constructible sheaf embeds in a finite product of direct
  images of finite constant sheaves along finite morphisms of finite presentation (SGA 4 IX 2.14 (ii), Stacks 09Z7).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme (etalePushforward etaleSheafULift IsConstructibleSheaf)
open Stacks.EtaleCohomology (IsConstructibleEtaleSetSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X : Scheme.{u}}

/-- Raising the universe of étale sheaves of sets preserves limits of a small shape. -/
instance preservesLimitsOfShape_etaleSheafULift {I : Type} [SmallCategory I] :
    PreservesLimitsOfShape I (etaleSheafULift X) := by
  have : PreservesLimitsOfShape I (etaleSheafULift X ⋙ sheafToPresheaf X.smallEtaleTopology (Type (u + 1))) :=
    inferInstanceAs (PreservesLimitsOfShape I
      (sheafToPresheaf X.smallEtaleTopology (Type u) ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1, u}))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf X.smallEtaleTopology (Type (u + 1)))

/-- Raising the universe of étale sheaves of sets preserves finite colimits. -/
instance preservesColimitsOfShape_etaleSheafULift {I : Type} [SmallCategory I] [FinCategory I] :
    PreservesColimitsOfShape I (etaleSheafULift X) :=
  Sheaf.preservesColimitsOfShape_sheafCompose X.smallEtaleTopology uliftFunctor.{u + 1, u}

/-- Finite products of étale sheaves of sets with values in `Type (u + 1)`. (A high priority, so that Lean
finds it before instances in which the universes get stuck.) -/
noncomputable instance (priority := 10000) hasLimit_discrete_etaleSheafSucc (X : Scheme.{u}) {κ : Type} [Finite κ]
    (G : κ → Sheaf X.smallEtaleTopology (Type (u + 1))) :
    HasLimit (Discrete.functor G : Discrete κ ⥤ Sheaf X.smallEtaleTopology (Type (u + 1))) :=
  @HasLimitsOfShape.has_limit _ _ _ _ (@hasLimitsOfShape_discrete _ _
    (hasFiniteProducts_sheaf_free.{u, u + 1, u + 1, u + 2} X.smallEtaleTopology (D := Type (u + 1))) κ _) _

/-- The same, as limits of a shape. -/
noncomputable instance (priority := 10000) hasLimitsOfShape_discrete_etaleSheafSucc (X : Scheme.{u}) (κ : Type) [Finite κ] :
    HasLimitsOfShape (Discrete κ) (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
  @hasLimitsOfShape_discrete _ _ (hasFiniteProducts_sheaf_free.{u, u + 1, u + 1, u + 2} X.smallEtaleTopology (D := Type (u + 1))) κ _

variable [CompactSpace X] [QuasiSeparatedSpace X]

/-- A finite limit of constructible sheaves of sets on a quasi-compact and quasi-separated scheme is
constructible (SGA 4 IX 2.6, Stacks 03RZ). -/
theorem isConstructibleSheaf_limit_of_qcqs {I : Type} [SmallCategory I] [FinCategory I]
    (D : I ⥤ Sheaf X.smallEtaleTopology (Type u)) (hD : ∀ i, IsConstructibleSheaf (D.obj i)) :
    IsConstructibleSheaf (limit D) := by
  rw [isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf]
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  let E := SmallEtale.sheafEquiv B X hX (Type (u + 1))
  have h₁ : IsConstructibleSetSheaf B (B.obj X hX) (limit ((D ⋙ etaleSheafULift X) ⋙ E.inverse)) :=
    isConstructibleSetSheaf_limit B (B.obj X hX) _ fun i ↦ (isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf _).1 (hD i)
  let e : E.inverse.obj ((etaleSheafULift X).obj (limit D)) ≅ limit ((D ⋙ etaleSheafULift X) ⋙ E.inverse) :=
    E.inverse.mapIso (preservesLimitIso (etaleSheafULift X) D) ≪≫ preservesLimitIso E.inverse _
  exact isConstructibleSetSheaf_congr B _ e.symm h₁

/-- A finite colimit of constructible sheaves of sets on a quasi-compact and quasi-separated scheme is
constructible (SGA 4 IX 2.6, Stacks 03RZ). -/
theorem isConstructibleSheaf_colimit_of_qcqs {I : Type} [SmallCategory I] [FinCategory I]
    (D : I ⥤ Sheaf X.smallEtaleTopology (Type u)) (hD : ∀ i, IsConstructibleSheaf (D.obj i)) :
    IsConstructibleSheaf (colimit D) := by
  rw [isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf]
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  let E := SmallEtale.sheafEquiv B X hX (Type (u + 1))
  have h₁ : IsConstructibleSetSheaf B (B.obj X hX) (colimit ((D ⋙ etaleSheafULift X) ⋙ E.inverse)) :=
    isConstructibleSetSheaf_colimit B (B.obj X hX) _ fun i ↦ (isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf _).1 (hD i)
  let e : E.inverse.obj ((etaleSheafULift X).obj (colimit D)) ≅ colimit ((D ⋙ etaleSheafULift X) ⋙ E.inverse) :=
    E.inverse.mapIso (preservesColimitIso (etaleSheafULift X) D) ≪≫ preservesColimitIso E.inverse _
  exact isConstructibleSetSheaf_congr B _ e.symm h₁

/-- The direct image of a constructible sheaf of sets along a finite morphism of finite presentation
is constructible (SGA 4 IX 2.14 (i), Stacks 095R). -/
theorem isConstructibleSheaf_pushforward_of_isFinite {T : Scheme.{u}} (τ : T ⟶ X) [IsFinite τ] (hτ : FinitePresentation τ)
    {A : Sheaf T.smallEtaleTopology (Type u)} (hA : IsConstructibleSheaf A) :
    IsConstructibleSheaf ((etalePushforward τ).obj A) := by
  have : QuasiCompact τ := hτ.2.1
  have : QuasiSeparated τ := hτ.2.2
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace τ
  have : QuasiSeparatedSpace T := quasiSeparatedSpace_of_quasiSeparated τ
  rw [isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf] at hA ⊢
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small ({T, X} : Set Scheme.{u})
  have hT : B.Contains T := hB T (by simp)
  have hX : B.Contains X := hB X (by simp)
  let τ' : B.obj T hT ⟶ B.obj X hX := ObjectProperty.homMk τ
  have : IsFinite (B.inclusion.map τ') := ‹IsFinite τ›
  rw [Stacks.EtaleCohomology.isConstructibleEtaleSetSheaf_iff_of_contains B hT] at hA
  rw [Stacks.EtaleCohomology.isConstructibleEtaleSetSheaf_iff_of_contains B hX]
  exact isConstructibleSetSheaf_congr B (B.obj X hX)
    ((SmallEtale.toEtaleSitePushforwardBaseChangeIso B τ' (Type (u + 1))).symm.app ((etaleSheafULift T).obj A))
    (isConstructibleSetSheaf_pushforward_of_isFinite B τ' hτ _ hA)

/-- A constructible sheaf of sets `F` on a quasi-compact and quasi-separated scheme `X` embeds in a
finite product `∏ τ_k* E_k` of direct images of finite constant sheaves, along finite morphisms
`τ_k` of finite presentation (SGA 4 IX 2.14 (ii), Stacks 09Z7). -/
theorem exists_mono_pi_pushforward_constant_of_isFinite {F : Sheaf X.smallEtaleTopology (Type u)} (hF : IsConstructibleSheaf F) :
    ∃ (n : ℕ) (T : Fin n → Scheme.{u}) (τ : ∀ k, T k ⟶ X) (_ : ∀ k, IsFinite (τ k)) (_ : ∀ k, FinitePresentation (τ k))
      (E : Fin n → Type u) (_ : ∀ k, Finite (E k))
      (φ : F ⟶ ∏ᶜ fun k ↦ (etalePushforward (τ k)).obj ((constantSheaf (T k).smallEtaleTopology (Type u)).obj (E k))), Mono φ := by
  rw [isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf] at hF
  obtain ⟨n, T, τ, hτ, hτp, E, hE, φ, hφ⟩ :=
    Stacks.EtaleCohomology.exists_mono_pi_smallEtalePushforward_constantSheaf_of_qcqs X _ hF
  -- copies of the finite sets `E k` in `Type u`
  let E₀ : Fin n → Type u := fun k ↦ ULift (Fin (Nat.card (E k)))
  have hE₀ (k : Fin n) : Finite (E₀ k) := inferInstance
  let eE (k : Fin n) : E k ≃ ULift.{u + 1} (E₀ k) :=
    have := hE k
    (Finite.equivFin (E k)).trans (Equiv.ulift.symm.trans Equiv.ulift.symm)
  let G₀ : Fin n → Sheaf X.smallEtaleTopology (Type u) := fun k ↦
    (etalePushforward (τ k)).obj ((constantSheaf (T k).smallEtaleTopology (Type u)).obj (E₀ k))
  -- the target of `φ` is the lift of `∏ G₀ k`
  let c (k : Fin n) : (constantSheaf (T k).smallEtaleTopology (Type (u + 1))).obj (E k) ≅
      (etaleSheafULift (T k)).obj ((constantSheaf (T k).smallEtaleTopology (Type u)).obj (E₀ k)) :=
    (constantSheaf (T k).smallEtaleTopology (Type (u + 1))).mapIso (eE k).toIso ≪≫
      ((constantCommuteCompose (T k).smallEtaleTopology uliftFunctor.{u + 1, u}).app (E₀ k)).symm
  let e : (∏ᶜ fun k ↦ (Stacks.EtaleCohomology.smallEtalePushforward (τ k) (Type (u + 1))).obj
        ((constantSheaf (T k).smallEtaleTopology (Type (u + 1))).obj (E k))) ≅
      (etaleSheafULift X).obj (∏ᶜ G₀) :=
    Pi.mapIso (fun k ↦ (Stacks.EtaleCohomology.smallEtalePushforward (τ k) (Type (u + 1))).mapIso (c k)) ≪≫
      (PreservesProduct.iso (etaleSheafULift X) G₀).symm
  let hU := fullyFaithfulSheafCompose X.smallEtaleTopology fullyFaithfulULiftFunctor.{u + 1, u}
  refine ⟨n, T, τ, hτ, hτp, E₀, hE₀, hU.preimage (φ ≫ e.hom), ?_⟩
  have : Mono ((etaleSheafULift X).map (hU.preimage (φ ≫ e.hom))) := by
    rw [hU.map_preimage]
    exact mono_comp _ _
  exact (etaleSheafULift X).mono_of_mono_map this

end SGA.SGA1.ExposeXIII
