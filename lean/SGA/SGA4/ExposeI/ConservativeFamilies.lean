/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.Tactic.TFAE

/-!
# SGA 4, Exposé I, 6.2 and 6.3: faithful and conservative families of functors

A family of functors `φ i : E → F i` is conservative if an arrow `u` is an isomorphism as soon as
all `φ i (u)` are (mathlib: `JointlyReflectIsomorphisms`). It is faithful if two arrows are equal
as soon as all their images are (mathlib: `JointlyFaithful`).

* 6.2 (i)–(v): relations between these properties, when the `φ i` keep some limits or colimits.
* 6.3: with enough limits and colimits, all these properties are the same. We add a condition that
  SGA leaves out (see `faithful_conservative_tfae`).
-/

open CategoryTheory Limits

namespace SGA.SGA4.ExposeI

variable {E : Type*} [Category* E] {I : Type*} {F : I → Type*} [∀ i, Category* (F i)]
  (φ : ∀ i, E ⥤ F i)

/-- I.6.1: a family of functors is conservative for monomorphisms if a monomorphism `u` is an
isomorphism as soon as all `φ i (u)` are. -/
def ConservativeForMono : Prop :=
  ∀ ⦃X Y : E⦄ (u : X ⟶ Y) [Mono u], (∀ i, IsIso ((φ i).map u)) → IsIso u

/-- I.6.1: a family of functors is conservative for epimorphisms if an epimorphism `u` is an
isomorphism as soon as all `φ i (u)` are. -/
def ConservativeForEpi : Prop :=
  ∀ ⦃X Y : E⦄ (u : X ⟶ Y) [Epi u], (∀ i, IsIso ((φ i).map u)) → IsIso u

variable {φ}

/-- I.6.2 (i), kernels: if `E` has kernels of pairs of arrows and the `φ i` keep them, then a
family that is conservative for monomorphisms is faithful. (SGA asks that the family be
conservative.) -/
theorem jointlyFaithful_of_conservativeForMono [HasEqualizers E]
    [∀ i, PreservesLimitsOfShape WalkingParallelPair (φ i)] (h : ConservativeForMono φ) :
    JointlyFaithful φ :=
  JointlyFaithful.of_jointly_reflects_isIso_of_mono fun _ _ f _ hf => h f hf

/-- I.6.2 (i), cokernels: if `E` has cokernels of pairs of arrows and the `φ i` keep them, then a
family that is conservative for epimorphisms is faithful. (SGA asks that the family be
conservative.) -/
theorem jointlyFaithful_of_conservativeForEpi [HasCoequalizers E]
    [∀ i, PreservesColimitsOfShape WalkingParallelPair (φ i)] (h : ConservativeForEpi φ) :
    JointlyFaithful φ where
  map_injective {X Y} f g hfg := by
    have := h (coequalizer.π f g) fun i => by
      let hc := isColimitCoforkMapOfIsColimit (φ i) _ (coequalizerIsCoequalizer f g)
      obtain ⟨l, hl⟩ := Cofork.IsColimit.desc' hc (𝟙 _) (by simpa using hfg i)
      refine ⟨l, hl, Cofork.IsColimit.hom_ext hc ?_⟩
      have hl' : (φ i).map (coequalizer.π f g) ≫ l = 𝟙 _ := hl
      change (φ i).map (coequalizer.π f g) ≫ l ≫ (φ i).map (coequalizer.π f g) =
        (φ i).map (coequalizer.π f g) ≫ 𝟙 _
      rw [reassoc_of% hl', Category.comp_id]
    rw [← cancel_mono (coequalizer.π f g), coequalizer.condition]

/-- I.6.2 (i): if `E` has kernels, or cokernels, of pairs of arrows and the `φ i` keep them, then a
conservative family is faithful. -/
theorem jointlyFaithful_of_conservative
    (h' : (HasEqualizers E ∧ ∀ i, PreservesLimitsOfShape WalkingParallelPair (φ i)) ∨
      (HasCoequalizers E ∧ ∀ i, PreservesColimitsOfShape WalkingParallelPair (φ i)))
    (h : JointlyReflectIsomorphisms φ) : JointlyFaithful φ := by
  obtain ⟨_, _⟩ | ⟨_, _⟩ := h'
  · exact jointlyFaithful_of_conservativeForMono fun _ _ f _ hf => h.isIso f
  · exact jointlyFaithful_of_conservativeForEpi fun _ _ f _ hf => h.isIso f

/-- I.6.2 (ii), monomorphisms: suppose that `E` has fibre products and that the `φ i` keep them. If
the family is faithful or conservative, then an arrow `u` is a monomorphism if and only if all
`φ i (u)` are. -/
theorem mono_iff_of_faithful_or_conservative [HasPullbacks E]
    [∀ i, PreservesLimitsOfShape WalkingCospan (φ i)]
    (h : JointlyFaithful φ ∨ JointlyReflectIsomorphisms φ) {X Y : E} (u : X ⟶ Y) :
    Mono u ↔ ∀ i, Mono ((φ i).map u) := by
  refine ⟨fun _ i => inferInstanceAs (Mono ((φ i).map u)), fun _ => ?_⟩
  obtain h | h := h
  · exact h.jointlyReflectMonomorphisms.mono u
  · exact h.jointlyReflectMonomorphisms.mono u

/-- I.6.2 (ii), epimorphisms: suppose that `E` has amalgamated sums and that the `φ i` keep them.
If the family is faithful or conservative, then an arrow `u` is an epimorphism if and only if all
`φ i (u)` are. -/
theorem epi_iff_of_faithful_or_conservative [HasPushouts E]
    [∀ i, PreservesColimitsOfShape WalkingSpan (φ i)]
    (h : JointlyFaithful φ ∨ JointlyReflectIsomorphisms φ) {X Y : E} (u : X ⟶ Y) :
    Epi u ↔ ∀ i, Epi ((φ i).map u) := by
  refine ⟨fun _ i => inferInstanceAs (Epi ((φ i).map u)), fun _ => ?_⟩
  obtain h | h := h
  · exact h.jointlyReflectEpimorphisms.epi u
  · exact h.jointlyReflectEpimorphisms.epi u

/-- I.6.2 (iii): if every arrow of `E` that is a monomorphism and an epimorphism is an isomorphism,
then a faithful family is conservative. (SGA also asks for fibre products and amalgamated sums.) -/
theorem conservative_of_jointlyFaithful [Balanced E] (h : JointlyFaithful φ) :
    JointlyReflectIsomorphisms φ :=
  h.jointlyReflectsIsomorphisms

/-- I.6.2 (iv), monomorphisms: if `E` has fibre products and the `φ i` keep them, then a family
that is conservative for monomorphisms is conservative. -/
theorem conservative_of_conservativeForMono [HasPullbacks E]
    [∀ i, PreservesLimitsOfShape WalkingCospan (φ i)] (h : ConservativeForMono φ) :
    JointlyReflectIsomorphisms φ where
  isIso {X Y} u hu := by
    have : IsIso (pullback.diagonal u) := h _ fun i => by
      have e : (φ i).map (pullback.diagonal u) ≫ (φ i).map (pullback.fst u u) = 𝟙 _ := by
        rw [← (φ i).map_comp, pullback.diagonal_fst, (φ i).map_id]
      have hs : IsIso ((φ i).map (pullback.fst u u)) :=
        ((IsPullback.of_hasPullback u u).map (φ i)).isIso_fst_of_isIso
      have : IsIso ((φ i).map (pullback.diagonal u) ≫ (φ i).map (pullback.fst u u)) := by
        rw [e]
        infer_instance
      exact IsIso.of_isIso_comp_right _ ((φ i).map (pullback.fst u u))
    have : Mono u := (pullback.isIso_diagonal_iff u).1 inferInstance
    exact h u hu

/-- I.6.2 (iv), epimorphisms: if `E` has amalgamated sums and the `φ i` keep them, then a family
that is conservative for epimorphisms is conservative. -/
theorem conservative_of_conservativeForEpi [HasPushouts E]
    [∀ i, PreservesColimitsOfShape WalkingSpan (φ i)] (h : ConservativeForEpi φ) :
    JointlyReflectIsomorphisms φ where
  isIso {X Y} u hu := by
    have : IsSplitEpi (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout u u ⟶ Y) :=
      ⟨⟨⟨pushout.inl u u, pushout.inl_desc _ _ _⟩⟩⟩
    have : IsIso (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout u u ⟶ Y) := h _ fun i => by
      have e : (φ i).map (pushout.inl u u) ≫ (φ i).map (pushout.desc (𝟙 Y) (𝟙 Y) rfl) = 𝟙 _ := by
        rw [← (φ i).map_comp, pushout.inl_desc, (φ i).map_id]
      have hs : IsIso ((φ i).map (pushout.inl u u)) :=
        ((IsPushout.of_hasPushout u u).map (φ i)).isIso_inl_of_isIso
      have : IsIso ((φ i).map (pushout.inl u u) ≫
          (φ i).map (pushout.desc (𝟙 Y) (𝟙 Y) rfl)) := by
        rw [e]
        infer_instance
      exact IsIso.of_isIso_comp_left ((φ i).map (pushout.inl u u)) _
    have : Epi u := ⟨fun a b hab => by
      have e : pushout.inl u u = pushout.inr u u := by
        have : Mono (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout u u ⟶ Y) := inferInstance
        rw [← cancel_mono (pushout.desc (𝟙 Y) (𝟙 Y) rfl : pushout u u ⟶ Y), pushout.inl_desc,
          pushout.inr_desc]
      rw [← pushout.inl_desc a b hab, e, pushout.inr_desc]⟩
    exact h u hu

/-- I.6.2 (v), projective limits: if the family is conservative, if `E` has the limits of shape `D`
and the `φ i` keep them, then a cone is a limit if and only if all its images are. -/
theorem nonempty_isLimit_iff {D : Type*} [Category* D] [HasLimitsOfShape D E]
    [∀ i, PreservesLimitsOfShape D (φ i)] (h : JointlyReflectIsomorphisms φ) {G : D ⥤ E}
    (c : Cone G) : Nonempty (IsLimit c) ↔ ∀ i, Nonempty (IsLimit ((φ i).mapCone c)) := by
  refine ⟨fun ⟨hc⟩ i => ⟨isLimitOfPreserves (φ i) hc⟩, fun hc => ?_⟩
  have : IsIso ((limit.isLimit G).lift c) := by
    refine @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ h _ _ _ fun i => ?_
    have e : (φ i).map ((limit.isLimit G).lift c) =
        (isLimitOfPreserves (φ i) (limit.isLimit G)).lift ((φ i).mapCone c) := by
      refine (isLimitOfPreserves (φ i) (limit.isLimit G)).hom_ext fun j => ?_
      rw [IsLimit.fac, Functor.mapCone_π_app, Functor.mapCone_π_app, ← Functor.map_comp,
        IsLimit.fac]
    rw [e]
    exact ((hc i).some.conePointUniqueUpToIso
      (isLimitOfPreserves (φ i) (limit.isLimit G))).isIso_hom
  exact ⟨IsLimit.ofPointIso (limit.isLimit G)⟩

/-- I.6.2 (v), inductive limits: if the family is conservative, if `E` has the colimits of shape
`D` and the `φ i` keep them, then a cocone is a colimit if and only if all its images are. -/
theorem nonempty_isColimit_iff {D : Type*} [Category* D] [HasColimitsOfShape D E]
    [∀ i, PreservesColimitsOfShape D (φ i)] (h : JointlyReflectIsomorphisms φ) {G : D ⥤ E}
    (c : Cocone G) : Nonempty (IsColimit c) ↔ ∀ i, Nonempty (IsColimit ((φ i).mapCocone c)) := by
  refine ⟨fun ⟨hc⟩ i => ⟨isColimitOfPreserves (φ i) hc⟩, fun hc => ?_⟩
  have : IsIso ((colimit.isColimit G).desc c) := by
    refine @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ h _ _ _ fun i => ?_
    have e : (φ i).map ((colimit.isColimit G).desc c) =
        (isColimitOfPreserves (φ i) (colimit.isColimit G)).desc ((φ i).mapCocone c) := by
      refine (isColimitOfPreserves (φ i) (colimit.isColimit G)).hom_ext fun j => ?_
      rw [IsColimit.fac, Functor.mapCocone_ι_app, Functor.mapCocone_ι_app, ← Functor.map_comp,
        IsColimit.fac]
    rw [e]
    exact ((isColimitOfPreserves (φ i) (colimit.isColimit G)).coconePointUniqueUpToIso
      (hc i).some).isIso_hom
  exact ⟨IsColimit.ofPointIso (colimit.isColimit G)⟩

/-- I.6.3: suppose that `E` has fibre products and amalgamated sums, and kernels or cokernels of
pairs of arrows, and that the `φ i` keep them. Then these are equivalent: the family is faithful; it
is conservative; it is conservative for monomorphisms; it is conservative for epimorphisms.

We add the hypothesis of 6.2 (iii), which SGA leaves out: an arrow of `E` that is a monomorphism and
an epimorphism is an isomorphism (`Balanced E`). It is needed: if `E` is the ordered set `{0 < 1}`,
then the functor from `E` to a point is exact and faithful, but not conservative. -/
theorem faithful_conservative_tfae [HasPullbacks E] [HasPushouts E] [Balanced E]
    [∀ i, PreservesLimitsOfShape WalkingCospan (φ i)]
    [∀ i, PreservesColimitsOfShape WalkingSpan (φ i)]
    (h' : (HasEqualizers E ∧ ∀ i, PreservesLimitsOfShape WalkingParallelPair (φ i)) ∨
      (HasCoequalizers E ∧ ∀ i, PreservesColimitsOfShape WalkingParallelPair (φ i))) :
    List.TFAE [JointlyFaithful φ, JointlyReflectIsomorphisms φ, ConservativeForMono φ,
      ConservativeForEpi φ] := by
  tfae_have 1 → 2 := conservative_of_jointlyFaithful
  tfae_have 2 → 1 := jointlyFaithful_of_conservative h'
  tfae_have 2 → 3 := fun h _ _ u _ hu => h.isIso u
  tfae_have 2 → 4 := fun h _ _ u _ hu => h.isIso u
  tfae_have 3 → 2 := conservative_of_conservativeForMono
  tfae_have 4 → 2 := conservative_of_conservativeForEpi
  tfae_finish

end SGA.SGA4.ExposeI
