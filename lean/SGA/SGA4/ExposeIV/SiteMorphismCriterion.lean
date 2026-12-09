/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIII.ContinuousFunctors
import StacksFrontier.CategoryTheory.Sites.MorphismOfSites
import Mathlib.CategoryTheory.Sites.Canonical

/-!
# SGA 4 IV 4.9.2: a morphism of sites between finitely complete sites is left exact

Let `u : C ⥤ D` be a continuous functor between small sites. If `C` has finite limits and `u` is
left exact, `u` is a morphism of sites (`ExposeIV.isMorphismOfSites_of_preservesFiniteLimits`,
Stacks). Conversely (`preservesFiniteLimits_of_isMorphismOfSites`), if `C` has finite limits and the
topology of `D` is coarser than the canonical one, a morphism of sites `u` is left exact: `ε_D` is
then fully faithful (it is the Yoneda embedding into sheaves, `epsilonIsoYoneda`), so it reflects
limits, and `u ⋙ ε_D ≅ ε_C ⋙ u^s` is left exact (III 1.4).
-/

universe w

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

variable {C : Type w} [SmallCategory C] {D : Type w} [SmallCategory D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D)

/-- For a topology coarser than the canonical one, `ε = a ∘ yoneda : D ⥤ D~` is the Yoneda embedding
into sheaves. -/
noncomputable def epsilonIsoYoneda [K.Subcanonical] : ExposeIII.epsilon K ≅ K.yoneda :=
  letI : HasSheafify K (Type w) := inferInstanceAs (HasSheafify K (Type (max w w)))
  Functor.isoWhiskerLeft K.yoneda (asIso (sheafificationAdjunction K (Type w)).counit) ≪≫
    Functor.rightUnitor _

/-- **IV.4.9.2**, necessity: if `C` has finite limits and the topology of `D` is coarser than the
canonical topology, every morphism of sites `u : C ⥤ D` (from `D` to `C`, in SGA's direction) is
left exact. -/
theorem preservesFiniteLimits_of_isMorphismOfSites [HasFiniteLimits C] [K.Subcanonical]
    (h : u.IsMorphismOfSites J K) : PreservesFiniteLimits u := by
  let : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  let : HasSheafify K (Type w) := inferInstanceAs (HasSheafify K (Type (max w w)))
  have := h.isContinuous
  have := h.preservesFiniteLimits
  have : (ExposeIII.epsilon K).Full := Functor.Full.of_iso (epsilonIsoYoneda K).symm
  have : (ExposeIII.epsilon K).Faithful := Functor.Faithful.of_iso (epsilonIsoYoneda K).symm
  have : PreservesFiniteLimits (ExposeIII.epsilon J) := inferInstance
  have : PreservesFiniteLimits (u ⋙ ExposeIII.epsilon K) :=
    preservesFiniteLimits_of_natIso (ExposeIII.epsilonCompSheafPullbackIso J K u)
  constructor
  intro I _ _
  constructor
  intro F
  exact preservesLimit_of_reflects_of_preserves u (ExposeIII.epsilon K)

end SGA.SGA4.ExposeIV
