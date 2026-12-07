/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import SGA.SGA4.ExposeII.Pretopologies
import SGA.SGA4.ExposeIII.Functoriality
import SGA.SGA4.ExposeIII.InducedTopologies

/-!
# SGA 4, Exposé III: 1.6 and 3.3 with few fibre products, 1.9, 2.3 (2), 2.7

* 1.6: let `T` be a pretopology on `C`. If `u` keeps the fibre products of the families of `T`, then
  `u` is continuous if and only if it sends the families of `T` to covering families
  (`continuous_tfae`).
* 3.3: covering families for the induced topology, for arrows whose fibre products exist
  (`generate_mem_inducedTopology_iff`).
* 1.9.1, 1.9.2, 2.7: the functors between the open sets of two topological spaces.
* 2.3 (2): for a cocontinuous functor, `u^*` agrees with the associated sheaf functors.
-/

universe w v₁ v₂ u₁ u₂ w'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIII

section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (K : GrothendieckTopology D) (u : C ⥤ D)

/-- The image of a presieve generates the same sieve as the image of the sieve that it
generates. -/
theorem generate_map_eq {X : C} (R : Presieve X) :
    Sieve.generate (R.map u) = (Sieve.generate R).functorPushforward u := by
  apply le_antisymm
  · rw [Sieve.generate_le_iff]
    rintro _ _ ⟨hf⟩
    exact Sieve.image_mem_functorPushforward u _ (Sieve.le_generate R _ _ hf)
  · rintro Z _ ⟨W, a, b, ⟨V, c, d, hd, rfl⟩, rfl⟩
    exact ⟨u.obj V, b ≫ u.map c, u.map d, Presieve.map.of hd, by
      rw [Category.assoc, ← u.map_comp]⟩

section Pretopology

variable (T : Precoverage C) [T.HasPullbacks] [T.IsStableUnderBaseChange]
  [T.PullbacksPreservedBy u]

/-- III.1.6, (iii) ⇒ (i): if `u` keeps the fibre products of the families of a pretopology `T`, and
sends these families to covering families, then `u` is continuous. -/
theorem isContinuous_of_precoverage
    (h : ∀ ⦃X : C⦄ (R : Presieve X), R ∈ T X → Sieve.generate (R.map u) ∈ K (u.obj X)) :
    u.IsContinuous T.toGrothendieck K where
  op_comp_isSheaf_of_types G := by
    rw [ExposeII.isSheaf_precoverage_iff]
    intro X R hR
    have : u.PreservesPairwisePullbacks R := T.preservesPairwisePullbacks_of_mem hR
    have : R.HasPairwisePullbacks := T.hasPairwisePullbacks_of_mem hR
    rw [Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks,
      Presieve.isSheafFor_iff_generate]
    exact (isSheaf_iff_isSheaf_of_type _ _).1 G.property _ (h R hR)

/-- III.1.6: let `T` be a pretopology on `C`. Suppose that `u` keeps the fibre products of the
families of `T`. These are equivalent: `u` is continuous; it sends covering sieves to covering
families; it sends the families of `T` to covering families. -/
theorem continuous_tfae : List.TFAE [u.IsContinuous T.toGrothendieck K,
    CoverPreserving T.toGrothendieck K u,
    ∀ ⦃X : C⦄ (R : Presieve X), R ∈ T X → Sieve.generate (R.map u) ∈ K (u.obj X)] := by
  tfae_have 1 → 2 := fun _ => coverPreserving_of_isContinuous _ _ u
  tfae_have 2 → 3 := fun h X R hR => by
    rw [generate_map_eq]
    exact h.cover_preserve (Precoverage.generate_mem_toGrothendieck hR)
  tfae_have 3 → 1 := isContinuous_of_precoverage K u T
  tfae_finish

end Pretopology

variable [PreservesLimitsOfShape WalkingCospan u]

/-- III.3.3: suppose that `u` keeps fibre products. A family of arrows (given by a presieve `R`)
which have all base changes covers for the induced topology if and only if its image covers. -/
theorem generate_mem_inducedTopology_iff {X : C} (R : Presieve X)
    (hR : ∀ ⦃Y : C⦄ (g : Y ⟶ X), R.HasPullbacks g) :
    Sieve.generate R ∈ u.inducedTopology K X ↔ Sieve.generate (R.map u) ∈ K (u.obj X) := by
  constructor
  · intro h
    rw [generate_map_eq]
    exact (coverPreserving_of_isContinuous (u.inducedTopology K) K u).cover_preserve h
  · intro h
    refine (ExposeII.mem_finestTopology_iff _ _).2 ?_
    rintro _ ⟨G, rfl⟩ Y g
    have := hR g
    rw [← Sieve.pullbackArrows_comm, ← Presieve.isSheafFor_iff_generate]
    have hp : (R.pullbackArrows g).HasPairwisePullbacks := by
      refine ⟨?_⟩
      rintro A B _ ⟨V, a, ha⟩ b _
      have h₁ := (hR (b ≫ g)).hasPullback ha
      have h₂ := (hR g).hasPullback ha
      let l : pullback a (b ≫ g) ⟶ pullback a g :=
        pullback.lift (pullback.fst a (b ≫ g)) (pullback.snd a (b ≫ g) ≫ b) (by
          rw [Category.assoc]
          exact pullback.condition)
      have hl₁ : l ≫ pullback.fst a g = pullback.fst a (b ≫ g) := pullback.lift_fst _ _ _
      have hl₂ : l ≫ pullback.snd a g = pullback.snd a (b ≫ g) ≫ b := pullback.lift_snd _ _ _
      have hs : IsPullback (l ≫ pullback.fst a g) (pullback.snd a (b ≫ g)) a (b ≫ g) := by
        rw [hl₁]
        exact IsPullback.of_hasPullback a (b ≫ g)
      exact (IsPullback.of_right hs hl₂ (IsPullback.of_hasPullback a g)).hasPullback
    rw [Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks,
      Presieve.isSheafFor_iff_generate]
    refine (isSheaf_iff_isSheaf_of_type _ _).1 G.property _
      (K.superset_covering ?_ (K.pullback_stable (u.map g) h))
    rintro Z z ⟨_, b, _, ⟨ha⟩, hz⟩
    rename_i V a
    have h₂ := (hR g).hasPullback ha
    have hp' := (IsPullback.of_hasPullback a g).map u
    refine ⟨u.obj (pullback a g), hp'.lift b z hz, u.map (pullback.snd a g),
      Presieve.map.of (Presieve.pullbackArrows.mk V a ha), hp'.lift_snd _ _ _⟩

end

section Cocontinuous

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D) [u.IsCocontinuous J K]

/-- III.2.3 (2): for a cocontinuous functor `u`, the functor `u^*` on sheaves, after the associated
sheaf functor, is the functor `F ↦ F ∘ u` on presheaves, followed by the associated sheaf
functor. -/
noncomputable def presheafToSheafCompPullbackCocontinuousIso (A : Type w) [Category.{w'} A]
    [HasSheafify J A] [HasSheafify K A] [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F] :
    presheafToSheaf K A ⋙ u.sheafPullbackCocontinuous A J K ≅
      (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op ⋙ presheafToSheaf J A :=
  ((sheafificationAdjunction K A).comp (u.sheafAdjunctionPullbackCocontinuous A J K)).leftAdjointUniq
    (((u.op.ranAdjunction A).comp (sheafificationAdjunction J A)).ofNatIsoRight
      (u.sheafPushforwardCocontinuousCompSheafToPresheafIso A J K).symm)

end Cocontinuous

section Spaces

open TopologicalSpace Topology

/-- III.1.9.1: for a continuous map `f : X → Y`, the functor `U ↦ f⁻¹(U)` on open sets is
continuous and keeps finite limits. -/
theorem isContinuous_opensMap {X Y : TopCat.{w}} (f : X ⟶ Y) :
    (Opens.map f).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) ∧
      PreservesFiniteLimits (Opens.map f) :=
  ⟨inferInstance, preservesFiniteLimits_of_flat (Opens.map f)⟩

/-- III.1.9.2, 2.7: for an open embedding `f : X → Y`, the functor `U ↦ f(U)` on open sets is
continuous and cocontinuous, and it is left adjoint to `U ↦ f⁻¹(U)`. (SGA: `X` is an open subset of
`Y`.) -/
theorem isOpenEmbedding_functor {X Y : TopCat.{w}} {f : X ⟶ Y} (hf : IsOpenEmbedding f) :
    hf.functor.IsContinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) ∧
      hf.functor.IsCocontinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) ∧
      Nonempty (hf.functor ⊣ Opens.map f) :=
  ⟨hf.functor_isContinuous, isOpenMap_functor_isCocontinuous hf.isOpenMap,
    ⟨hf.isOpenMap.adjunction⟩⟩

end Spaces

end SGA.SGA4.ExposeIII
