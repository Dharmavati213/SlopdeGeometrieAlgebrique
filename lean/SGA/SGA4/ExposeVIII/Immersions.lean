/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.Restriction
import SGA.SGA4.ExposeVIII.ClosedImmersions
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DirectImageSystem

/-!
# SGA 4, Exposé VIII, 5.7: direct images along immersions

Let `f : X → Y` be an immersion. Then `f^* f_* F → F` is an isomorphism for every étale sheaf of
sets `F` on `X`, in other words `f_*` is fully faithful (`isIso_counit_of_isImmersion`,
`fullyFaithful_pushforward_of_isImmersion`). An immersion is a closed immersion followed by an open
one; for an open immersion, `f^*` is restriction.

The sheaves have values in the next universe.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeVIII

variable {X Y : Scheme.{u}}

/-- Let `F ⊣ G` be adjoint continuous functors between sites. If `F` is fully faithful, then so is
the functor `P ↦ P ∘ G` on sheaves. -/
noncomputable def _root_.CategoryTheory.Adjunction.sheafPushforwardFullyFaithful
    {C D E : Type*} [Category C] [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [F.IsContinuous J K]
    [G.IsContinuous K J] [F.Full] [F.Faithful] :
    (G.sheafPushforwardContinuous E K J).FullyFaithful := by
  have : (F ⋙ G).IsContinuous J J := Functor.isContinuous_comp F G J K J
  exact (adj.sheafPushforwardContinuous (E := E) J K).fullyFaithfulROfCompIsoId
    ((Functor.sheafPushforwardContinuousComp' (Iso.refl (F ⋙ G)) E J K J) ≪≫
      Functor.sheafPushforwardContinuousId' (asIso adj.unit).symm E J)

theorem _root_.CategoryTheory.Adjunction.isIso_counit_of_fullyFaithful {C D : Type*} [Category C]
    [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (h : R.Full) (h' : R.Faithful) :
    IsIso adj.counit :=
  inferInstance

/-- The functor from étale `U`-schemes to étale `X`-schemes is fully faithful if `U → X` is a
monomorphism. -/
noncomputable def etaleMapFullyFaithful (f : X ⟶ Y) [Etale f] [Mono f] :
    (Scheme.Etale.map f).FullyFaithful where
  preimage {V W} g := MorphismProperty.Over.homMk g.left (by
    have h : g.left ≫ W.hom ≫ f = V.hom ≫ f := MorphismProperty.Over.w g
    exact (cancel_mono f).1 ((Category.assoc g.left W.hom f).trans h))

/-- For an open immersion `j`, the direct image of étale sheaves along `j` is fully faithful. -/
noncomputable def fullyFaithful_pushforward_of_isOpenImmersion (j : X ⟶ Y) [IsOpenImmersion j] :
    (smallEtalePushforward j (Type (u + 1))).FullyFaithful := by
  have := (etaleMapFullyFaithful j).full
  have := (etaleMapFullyFaithful j).faithful
  exact (Scheme.Etale.mapPullbackAdj j).sheafPushforwardFullyFaithful X.smallEtaleTopology
    Y.smallEtaleTopology

/-- VIII.5.7: the direct image `f_*` of étale sheaves of sets along an immersion `f` is fully
faithful. -/
theorem fullyFaithful_pushforward_of_isImmersion (f : X ⟶ Y) [IsImmersion f] :
    (smallEtalePushforward f (Type (u + 1))).Full ∧
      (smallEtalePushforward f (Type (u + 1))).Faithful := by
  have h1 := full_and_faithful_smallEtalePushforward_of_isClosedImmersion f.liftCoborder
  have h2 := fullyFaithful_pushforward_of_isOpenImmersion f.coborderRange.ι
  have := h1.1
  have := h1.2
  have e : smallEtalePushforward f.liftCoborder (Type (u + 1)) ⋙
      smallEtalePushforward f.coborderRange.ι (Type (u + 1)) ≅
        smallEtalePushforward f (Type (u + 1)) :=
    smallEtalePushforwardComp' f.liftCoborder f.coborderRange.ι f f.liftCoborder_ι.symm _
  have h3 : (smallEtalePushforward f.liftCoborder (Type (u + 1))).FullyFaithful :=
    .ofFullyFaithful _
  have h4 := (h3.comp h2).ofIso e
  exact ⟨h4.full, h4.faithful⟩

/-- VIII.5.7: for an immersion `f`, the canonical map `f^* f_* F → F` is an isomorphism, for every
étale sheaf of sets `F`. -/
theorem isIso_counit_of_isImmersion (f : X ⟶ Y) [IsImmersion f] :
    IsIso (smallEtaleInverseImageAdjunction.{u, 0} f).counit := by
  obtain ⟨h1, h2⟩ := fullyFaithful_pushforward_of_isImmersion f
  exact (smallEtaleInverseImageAdjunction.{u, 0} f).isIso_counit_of_fullyFaithful h1 h2

end SGA.SGA4.ExposeVIII
