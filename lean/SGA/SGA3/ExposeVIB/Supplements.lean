/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.OverField
import SGA.SGA3.ExposeVIB.Fibres
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnTarget.Dominant
import StacksFrontier.AlgebraicGeometry.GroupScheme.Subgroups.Separation

/-!
# SGA 3, Exposé VI_B, 1.2.1 and 5.2

* `isDominant_pullback_map`: 1.2.1, over a field, a product of two quasi-compact dominant morphisms is
  quasi-compact and dominant.
* `isSeparated_of_discreteTopology`: 5.2, a group scheme over a discrete scheme is separated.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

/-- VI_B 1.2.1, over a field: the product of two quasi-compact dominant morphisms is quasi-compact
and dominant. SGA's case, an artinian local ring, is `isDominant_pullback_map_of_isArtinianRing`
(`ArtinianMorphisms`). -/
theorem isDominant_pullback_map {k : Type u} [Field k] {X X' Y Y' : Scheme.{u}}
    (f : X' ⟶ X) (g : Y' ⟶ Y) (pX : X ⟶ Spec (.of k)) (pY : Y ⟶ Spec (.of k))
    [QuasiCompact f] [IsDominant f] [QuasiCompact g] [IsDominant g] :
    (@QuasiCompact ⊓ @IsDominant : MorphismProperty Scheme.{u})
      (pullback.map (f ≫ pX) (g ≫ pY) pX pY f g (𝟙 _) (by simp) (by simp)) := by
  have hstep : ∀ {A' A B' B : Scheme.{u}} {p : B' ⟶ A'} {a' : B' ⟶ B} {a : A' ⟶ A} {q : B ⟶ A},
      IsPullback p a' a q → Flat q → QuasiCompact a → IsDominant a →
      QuasiCompact a' ∧ IsDominant a' := by
    intro A' A B' B p a' a q h hq h1 h2
    exact (Stacks.Descent.IsStableUnderFlatBaseChange.isStableUnderBaseChangeAlong
      (P := (@QuasiCompact ⊓ @IsDominant : MorphismProperty Scheme.{u})) q).of_isPullback h ⟨h1, h2⟩
  -- first `f × Y'`, then `X × g`
  let m₁ : pullback (f ≫ pX) (g ≫ pY) ⟶ pullback pX (g ≫ pY) :=
    pullback.map _ _ _ _ f (𝟙 _) (𝟙 _) (by simp) (by simp)
  let m₂ : pullback pX (g ≫ pY) ⟶ pullback pX pY :=
    pullback.map _ _ _ _ (𝟙 _) g (𝟙 _) (by simp) (by simp)
  have hm : pullback.map (f ≫ pX) (g ≫ pY) pX pY f g (𝟙 _) (by simp) (by simp) = m₁ ≫ m₂ := by
    apply pullback.hom_ext <;> simp [m₁, m₂]
  have h1 : IsPullback (pullback.fst (f ≫ pX) (g ≫ pY)) m₁ f (pullback.fst pX (g ≫ pY)) := by
    refine IsPullback.of_bot (h₃₁ := g ≫ pY) (v₂₁ := pullback.snd pX (g ≫ pY)) (v₂₂ := pX) ?_
      (by simp [m₁]) (IsPullback.of_hasPullback pX (g ≫ pY))
    have : m₁ ≫ pullback.snd pX (g ≫ pY) = pullback.snd (f ≫ pX) (g ≫ pY) := by simp [m₁]
    rw [this]
    exact IsPullback.of_hasPullback _ _
  have h2 : IsPullback (pullback.snd pX (g ≫ pY)) m₂ g (pullback.snd pX pY) := by
    refine IsPullback.of_bot (h₃₁ := pX) (v₂₁ := pullback.fst pX pY) (v₂₂ := pY) ?_
      (by simp [m₂]) (IsPullback.of_hasPullback pX pY).flip
    have : m₂ ≫ pullback.fst pX pY = pullback.fst pX (g ≫ pY) := by simp [m₂]
    rw [this]
    exact (IsPullback.of_hasPullback _ _).flip
  obtain ⟨h3, h4⟩ := hstep h1 inferInstance ‹_› ‹_›
  obtain ⟨h5, h6⟩ := hstep h2 inferInstance ‹_› ‹_›
  rw [hm]
  exact ⟨inferInstance, inferInstance⟩

/-- A group scheme over a scheme with one point is separated. -/
lemma isSeparated_of_subsingleton {S : Scheme.{u}} [Subsingleton S] (G : Over S) [GrpObj G] :
    IsSeparated G.hom := by
  let _ := grpObjOverMk G
  rw [isSeparated_iff_isClosedImmersion_one G.hom]
  let ε : S ⟶ G.left := (η[G] : 𝟙_ (Over S) ⟶ G).left
  change IsClosedImmersion ε
  have hε : ε ≫ G.hom = 𝟙 S := Over.w η[G]
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _
    (iSup_affineOpens_eq_top G.left)]
  intro U
  by_cases hU : ∃ s, ε s ∈ U.1
  · obtain ⟨s, hs⟩ := hU
    have hpre : ε ⁻¹ᵁ U.1 = ⊤ := top_le_iff.mp fun t _ ↦ by
      rw [Subsingleton.elim t s]
      exact hs
    have hiso : IsIso (ε ⁻¹ᵁ U.1).ι := by
      rw [hpre]
      infer_instance
    have hS : IsSeparated (U.1.ι ≫ G.hom) := by
      have : IsAffine U.1.toScheme := U.2
      have h1 : IsSeparated ((U.1.ι ≫ G.hom) ≫ terminal.from S) := by
        rw [Subsingleton.elim ((U.1.ι ≫ G.hom) ≫ terminal.from S) (terminal.from _)]
        infer_instance
      exact IsSeparated.of_comp _ (terminal.from S)
    have h1 : IsClosedImmersion ((ε ∣_ U.1) ≫ U.1.ι ≫ G.hom) := by
      rw [morphismRestrict_ι_assoc, hε, Category.comp_id]
      infer_instance
    exact IsClosedImmersion.of_comp (ε ∣_ U.1) (U.1.ι ≫ G.hom)
  · have : IsEmpty (ε ⁻¹ᵁ U.1).toScheme := ⟨fun t ↦ hU ⟨t.1, t.2⟩⟩
    infer_instance

/-- VI_B 5.2: if `S` is discrete, every group scheme over `S` is separated. -/
theorem isSeparated_of_discreteTopology {S : Scheme.{u}} [DiscreteTopology S] (G : Over S)
    [GrpObj G] : IsSeparated G.hom := by
  let T : S → S.Opens := fun s ↦ ⟨{s}, isOpen_discrete _⟩
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsSeparated) (T : S → S.Opens)
    (top_le_iff.mp fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s, rfl⟩)]
  intro s
  have : Subsingleton (T s).toScheme := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  have h1 := isSeparated_of_subsingleton ((Over.pullback (T s).ι).obj G)
  have h2 : IsSeparated (pullback.snd G.hom (T s).ι) := h1
  rw [← (isPullback_morphismRestrict G.hom (T s)).flip.isoPullback_hom_snd]
  infer_instance

end SGA.SGA3.ExposeVIB
