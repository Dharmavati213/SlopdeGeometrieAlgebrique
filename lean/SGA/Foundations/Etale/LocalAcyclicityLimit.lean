/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
import SGA.Foundations.Etale.LocalAcyclicity
import SGA.Foundations.StrictLocalizationOfLimit

/-!
# Local acyclicity passes to limits

Let `X` be the limit of a cofiltered diagram of schemes `Xᵢ` over a scheme `S`. Let `P` be a property of schemes which passes to cofiltered limits
of affine schemes. If every `Xᵢ ⟶ S` is locally acyclic for `P`, then so is `X ⟶ S`, and the same holds for "universally" (SGA 4 XV 1.3, the
limit argument).

* `Scheme.pullbackConstDiagram ρ t`: for maps `ρᵢ : Gᵢ ⟶ B` and `t : T ⟶ B`, the diagram `i ↦ Gᵢ ×_B T`.
* `Scheme.isLimitPullbackConstCone`: if `Y = X ×_B T` and `X` is the limit of the `Gᵢ`, then `Y` is the limit of the `Gᵢ ×_B T`.
* `Scheme.Hom.IsLocallyAcyclicFor.of_isLimit`, `Scheme.Hom.IsUniversallyLocallyAcyclicFor.of_isLimit`: the main results.

No hypothesis is put on the transition maps of the diagram: the Milnor fibres are limits anyway, by
`Scheme.Hom.isLimitStrictLocalizationCone`.
-/

universe u

open CategoryTheory Limits

noncomputable section

-- As in `SGA.Foundations.StrictLocalizationFunctorial`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

section PullbackDiagram

variable {I : Type u} [Category.{u} I] {G : I ⥤ Scheme.{u}} {B T : Scheme.{u}} (ρ : G ⟶ (Functor.const I).obj B) (t : T ⟶ B)

lemma map_comp_app_eq {i j : I} (g : i ⟶ j) : G.map g ≫ ρ.app j = ρ.app i :=
  (ρ.naturality g).trans (Category.comp_id _)

/-- The diagram `i ↦ Gᵢ ×_B T`. -/
@[simps]
def pullbackConstDiagram : I ⥤ Scheme.{u} where
  obj i := pullback (ρ.app i) t
  map {i j} g := pullback.map _ _ _ _ (G.map g) (𝟙 T) (𝟙 B) (by simp [map_comp_app_eq ρ g]) (by simp)
  map_id i := by apply pullback.hom_ext <;> simp
  map_comp f g := by apply pullback.hom_ext <;> simp

/-- The projections `Gᵢ ×_B T ⟶ Gᵢ`. -/
@[simps]
def pullbackConstDiagramFst : pullbackConstDiagram ρ t ⟶ G where
  app i := pullback.fst _ _
  naturality i j g := by simp

/-- The projections `Gᵢ ×_B T ⟶ T`. -/
@[simps]
def pullbackConstDiagramSnd : pullbackConstDiagram ρ t ⟶ (Functor.const I).obj T where
  app i := pullback.snd _ _
  naturality i j g := by simp

variable (c : Cone G) {ρc : c.pt ⟶ B} (hρ : ∀ i, c.π.app i ≫ ρ.app i = ρc) {Y : Scheme.{u}} {a : Y ⟶ c.pt} {b : Y ⟶ T}
  (h : IsPullback a b ρc t)

/-- The cone of the maps `Y ⟶ Gᵢ ×_B T`, for a cartesian square `Y = c.pt ×_B T`. -/
@[simps]
def pullbackConstCone : Cone (pullbackConstDiagram ρ t) where
  pt := Y
  π.app i := pullback.lift (a ≫ c.π.app i) b (by rw [Category.assoc, hρ, h.w])
  π.naturality i j g := by apply pullback.hom_ext <;> simp [c.w]

lemma isPullback_pullbackConstCone (i : I) :
    IsPullback ((pullbackConstCone ρ t c hρ h).π.app i) a (pullback.fst (ρ.app i) t) (c.π.app i) := by
  refine IsPullback.of_right (h₁₂ := pullback.snd (ρ.app i) t) (h₂₂ := ρ.app i) (v₁₃ := t) ?_ (by simp)
    (IsPullback.of_hasPullback _ _).flip
  simpa [hρ] using h.flip

attribute [local instance] IsCofiltered.isConnected in
/-- If `c.pt` is the limit of the `Gᵢ` and `Y = c.pt ×_B T`, then `Y` is the limit of the `Gᵢ ×_B T`. -/
def isLimitPullbackConstCone [IsCofiltered I] (hc : IsLimit c) : IsLimit (pullbackConstCone ρ t c hρ h) :=
  isLimitOfIsPullbackOfIsConnected (pullbackConstDiagramFst ρ t) _ c
    { hom := a
      w i := by simp }
    (isPullback_pullbackConstCone ρ t c hρ h) hc

end PullbackDiagram

namespace Hom

variable {Ω : Type u} [Field Ω] {X S : Scheme.{u}}

/-- The Milnor fibres of a locally acyclic morphism have the property `P`, also when the strict localization of the base is written with a
geometric point which is only equal to `x ≫ f`. -/
lemma IsLocallyAcyclicFor.prop_pullback_strictLocalizationHom {P : ObjectProperty Scheme.{u}} {f : X ⟶ S} (hf : f.IsLocallyAcyclicFor P)
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) (s : Spec (.of Ω) ⟶ S) (e : x ≫ f = s) (K : Type u) [Field K] [IsSepClosed K]
    (t : Spec (.of K) ⟶ Spec s.strictLocalization) (ht : t.IsAlgebraicPoint) : P (pullback (f.strictLocalizationHom x s e) t) := by
  subst e
  have : f.strictLocalizationHom x (x ≫ f) rfl = f.strictLocalizationMap x :=
    (eq_strictLocalizationHom f x _ rfl (strictLocalizationMap_fromSpecStrictLocalization x f)
      (toSpecStrictLocalization_strictLocalizationMap x f)).symm
  rw [this]
  exact hf Ω x K t ht

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}} {c : Cone D} (hc : IsLimit c)
  (q : D ⟶ (Functor.const I).obj S) {f : c.pt ⟶ S} (hf : ∀ i, c.π.app i ≫ q.app i = f) {P : ObjectProperty Scheme.{u}}
  (hP : ∀ (E : I ⥤ Scheme.{u}) (d : Cone E), IsLimit d → (∀ i, IsAffine (E.obj i)) → (∀ i, P (E.obj i)) → P d.pt)

include hc hf hP in
/-- **Local acyclicity passes to limits.** Let `X` be the limit of a cofiltered diagram of schemes `Xᵢ` over `S`, and `P` a property of schemes
which passes to limits of cofiltered diagrams of affine schemes (indexed by the same category). If every `Xᵢ ⟶ S` is locally acyclic for `P`, so is
`X ⟶ S`: its Milnor fibres are the limits of those of the `Xᵢ ⟶ S`. -/
theorem IsLocallyAcyclicFor.of_isLimit (h : ∀ i, (q.app i).IsLocallyAcyclicFor P) : f.IsLocallyAcyclicFor P := by
  intro Ω _ _ x K _ _ t ht
  have e (i : I) : (x ≫ c.π.app i) ≫ q.app i = x ≫ f := by rw [Category.assoc, hf]
  -- the maps from the strict localizations of the `Xᵢ` to the one of `S`
  let ρ : strictLocalizationDiagram c x ⟶ (Functor.const I).obj (Spec (x ≫ f).strictLocalization) :=
    { app i := (q.app i).strictLocalizationHom (x ≫ c.π.app i) (x ≫ f) (e i)
      naturality i j g := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        rw [strictLocalizationDiagram_map]
        refine eq_strictLocalizationHom _ _ _ _ ?_ ?_
        · rw [Category.assoc, strictLocalizationHom_fromSpecStrictLocalization, strictLocalizationHom_fromSpecStrictLocalization_assoc,
            map_comp_app_eq q g]
        · rw [toSpecStrictLocalization_strictLocalizationHom_assoc, toSpecStrictLocalization_strictLocalizationHom] }
  have hρ (i : I) : (strictLocalizationCone c x).π.app i ≫ ρ.app i = f.strictLocalizationMap x := by
    change (c.π.app i).strictLocalizationHom x (x ≫ c.π.app i) rfl ≫ (q.app i).strictLocalizationHom (x ≫ c.π.app i) (x ≫ f) (e i) = _
    refine eq_strictLocalizationMap x f ?_ ?_
    · rw [Category.assoc, strictLocalizationHom_fromSpecStrictLocalization, strictLocalizationHom_fromSpecStrictLocalization_assoc, hf]
    · rw [toSpecStrictLocalization_strictLocalizationHom_assoc, toSpecStrictLocalization_strictLocalizationHom]
  have hsq := IsPullback.of_hasPullback (f.strictLocalizationMap x) t
  have hlim := isLimitPullbackConstCone ρ t (strictLocalizationCone c x) hρ hsq (isLimitStrictLocalizationCone c x hc)
  refine hP _ _ hlim (fun i ↦ ?_) fun i ↦ ?_
  · have : IsAffine ((strictLocalizationDiagram c x).obj i) := inferInstanceAs (IsAffine (Spec (x ≫ c.π.app i).strictLocalization))
    have : IsAffine (((Functor.const I).obj (Spec (x ≫ f).strictLocalization)).obj i) :=
      inferInstanceAs (IsAffine (Spec (x ≫ f).strictLocalization))
    exact Pullback.isAffine_of_isAffine_isAffine_isAffine (ρ.app i) t
  · exact (h i).prop_pullback_strictLocalizationHom (x ≫ c.π.app i) (x ≫ f) (e i) K t ht

include hc hf hP in
/-- **Universal local acyclicity passes to limits**, under the hypotheses of `IsLocallyAcyclicFor.of_isLimit`: a base change of `X` is the limit
of the base changes of the `Xᵢ`. -/
theorem IsUniversallyLocallyAcyclicFor.of_isLimit (h : ∀ i, (q.app i).IsUniversallyLocallyAcyclicFor P) :
    f.IsUniversallyLocallyAcyclicFor P := by
  intro S' X' g g' f' hsq
  have hlim := isLimitPullbackConstCone q g c hf hsq hc
  refine IsLocallyAcyclicFor.of_isLimit hlim (pullbackConstDiagramSnd q g) (fun i ↦ by simp) hP fun i ↦ ?_
  exact h i g (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)

end Hom

end AlgebraicGeometry.Scheme
