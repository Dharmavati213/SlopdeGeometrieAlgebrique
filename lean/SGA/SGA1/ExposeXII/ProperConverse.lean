/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.Proper
import SGA.SGA1.ExposeXII.SchemeLimits
import SGA.SGA1.ExposeXII.ClosureComparison
import SGA.SGA1.ExposeXII.MorphismComparisonPoints
import StacksFrontier.AlgebraicGeometry.General.Basic

/-!
# SGA 1, Exposé XII, 3.2 (v): `f` is proper if and only if `f^an` is

Let `f : X → Y` be a morphism of finite type between schemes locally of finite type over `ℂ`.

* `SchemePoints.isProper_iff`: `f` is proper if and only if `X(ℂ) → Y(ℂ)` is proper and separated.
* `AnalyticGluing.isProper_iff_isProperMap_analyticMap`: for `X` and `Y` separated, `f` is proper if and only
  if the continuous map `f^an : X^an → Y^an` is proper.

The direct implication was known here (`SchemePoints.isProperMap_map_of_isProper`). For the converse we follow
SGA: the inverse image of a proper map `X(ℂ) → Y(ℂ)` under `(Y × 𝔸ⁿ)(ℂ) → Y(ℂ)` is proper, so
`X × 𝔸ⁿ → Y × 𝔸ⁿ` is closed by XII.2.2; and a morphism which stays closed after multiplication with all
affine spaces is universally closed (Stacks 05JX).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Topology Set

namespace SGA.SGA1.ExposeXII

/-- The base change of a proper map is proper. -/
lemma isProperMap_pullback_snd {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] {f : A → B} (hf : IsProperMap f) {g : Z → B} (hg : Continuous g) :
    IsProperMap (fun p : {p : A × Z // f p.1 = g p.2} ↦ p.1.2) := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨by fun_prop, fun U z hU ↦ ?_⟩
  have hgU : Filter.Tendsto (fun p : {p : A × Z // f p.1 = g p.2} ↦ f p.1.1) U (𝓝 (g z)) := by
    have := (hg.tendsto z).comp hU
    refine this.congr fun p ↦ ?_
    exact p.2.symm
  obtain ⟨a, ha, haU⟩ := (isProperMap_iff_ultrafilter.mp hf).2
    (𝒰 := U.map fun p : {p : A × Z // f p.1 = g p.2} ↦ p.1.1) (y := g z) hgU
  refine ⟨⟨(a, z), ha⟩, rfl, ?_⟩
  rw [nhds_subtype_eq_comap, nhds_prod_eq, ← Filter.map_le_iff_le_comap]
  exact Filter.tendsto_prod_iff'.mpr ⟨haU, hU⟩

namespace SchemePoints

attribute [local instance] pullbackOver isOver_pullback_fst isOver_pullback_snd

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] (f : X ⟶ Y)
  [f.IsOver (Spec (.of ℂ))]

/-- If `X(ℂ) → Y(ℂ)` is proper and `f` is of finite type, `f` is universally closed. -/
theorem universallyClosed_of_isProperMap_map [QuasiCompact f] (hf : IsProperMap (map (K := ℂ) f)) :
    UniversallyClosed f := by
  refine Stacks.AlgebraicGeometry.Tag05JXGeneral.universallyClosed_of_forall_isClosedMap_affineSpaceMap
    f fun n ↦ ?_
  let N := ULift.{0} (Fin n)
  let g : 𝔸(N; Y) ⟶ Y := 𝔸(N; Y) ↘ Y
  let : 𝔸(N; Y).Over (Spec (.of ℂ)) := .ofHom (g ≫ Y ↘ Spec (.of ℂ))
  have hgo : g.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (𝔸(N; Y) ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (g ≫ Y ↘ Spec (.of ℂ)))
  let P := pullback f g
  have : LocallyOfFiniteType (f ≫ Y ↘ Spec (.of ℂ)) := by rw [comp_over]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (Y ↘ Spec (.of ℂ))
  have : LocallyOfFiniteType (P ↘ Spec (.of ℂ)) :=
    show LocallyOfFiniteType (pullback.fst f g ≫ X ↘ Spec (.of ℂ)) from inferInstance
  -- the projection `P → Y × 𝔸ⁿ` is closed
  have hproper : IsProperMap (map (K := ℂ) (pullback.snd f g)) := by
    have h₁ := isProperMap_pullback_snd hf (g := map (K := ℂ) g) (continuous_map g)
    have h₂ : IsProperMap (fun p : SchemePoints ℂ P ↦ (pullbackHomeomorph (K := ℂ) f g p).1.2) :=
      h₁.comp (pullbackHomeomorph (K := ℂ) f g).isProperMap
    exact h₂
  have hclosed : IsClosedMap (pullback.snd f g) :=
    isClosedMap_of_isProperMap_map closureComparison (pullback.snd f g) hproper
  -- and it is the map `X × 𝔸ⁿ → Y × 𝔸ⁿ`
  have hpb := AffineSpace.isPullback_map (n := N) f
  have he : AffineSpace.map N f = hpb.flip.isoPullback.hom ≫ pullback.snd f g := by
    rw [IsPullback.isoPullback_hom_snd]
  rw [he]
  have hc : ⇑(hpb.flip.isoPullback.hom ≫ pullback.snd f g) =
      ⇑(pullback.snd f g) ∘ ⇑hpb.flip.isoPullback.hom :=
    funext fun z ↦ Scheme.Hom.comp_apply _ _ z
  rw [hc]
  exact hclosed.comp (Scheme.homeoOfIso hpb.flip.isoPullback).isClosedMap

/-- **XII.3.2 (v)**, on points: a morphism `f` of finite type between schemes locally of finite type over `ℂ`
is proper if and only if `X(ℂ) → Y(ℂ)` is proper and separated (SGA's "proper" for spaces includes
"separated"). Stated in universe `0`. -/
theorem isProper_iff [QuasiCompact f] :
    IsProper f ↔ IsProperMap (map (K := ℂ) f) ∧ IsSeparatedMap (map (K := ℂ) f) := by
  have : LocallyOfFiniteType (f ≫ Y ↘ Spec (.of ℂ)) := by rw [comp_over]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (Y ↘ Spec (.of ℂ))
  constructor
  · intro _
    exact ⟨isProperMap_map_of_isProper f, isSeparatedMap_map (K := ℂ) f⟩
  · rintro ⟨h₁, h₂⟩
    have : IsSeparated f := (isSeparated_iff_isSeparatedMap closureComparison f).mpr h₂
    have : UniversallyClosed f := universallyClosed_of_isProperMap_map f h₁
    exact { }

end SchemePoints

namespace AnalyticGluing

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))] (f : X ⟶ Y)
  [f.IsOver (Spec (.of ℂ))]

/-- **XII.3.2 (v)**: for `X`, `Y` separated and locally of finite type over `ℂ` and `f : X → Y` of finite type,
`f` is proper if and only if the continuous map `f^an : X^an → Y^an` is proper. SGA does not ask `X` and `Y`
to be separated; here `X^an` is built for separated `X` only, so `f^an` is always separated. -/
theorem isProper_iff_isProperMap_analyticMap [QuasiCompact f] :
    IsProper f ↔ IsProperMap (analyticMap f).base := by
  refine ⟨fun _ ↦ isProperMap_analyticMap f, fun h ↦ (SchemePoints.isProper_iff f).mpr ⟨?_, ?_⟩⟩
  · have hm : SchemePoints.map (K := ℂ) f =
        pointsHomeomorph Y ∘ (analyticMap f).base ∘ (pointsHomeomorph X).symm := by
      funext p
      simp only [Function.comp_apply]
      rw [pointsHomeomorph_analyticMap, Homeomorph.apply_symm_apply]
    rw [hm]
    exact (pointsHomeomorph Y).isProperMap.comp (h.comp (pointsHomeomorph X).symm.isProperMap)
  · have : T2Space (SchemePoints ℂ X) := SchemePoints.t2Space ℂ X
    exact T2Space.isSeparatedMap _

end AnalyticGluing

end SGA.SGA1.ExposeXII
