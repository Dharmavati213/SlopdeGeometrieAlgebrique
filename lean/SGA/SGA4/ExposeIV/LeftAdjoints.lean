/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import SGA.SGA4.ExposeIV.LocalNature
import SGA.SGA4.ExposeIV.RingedTopoi

/-!
# SGA 4 IV 1.8: functors out of a topos with a left adjoint

* `isCoseparating_powers`: let `Ω` classify subobjects. If the objects `G` of a family generate by
  epimorphisms, then the objects `Ω^G` cogenerate by monomorphisms. So a topos has a small
  cogenerating family (I 7.13).
* `isRightAdjoint_iff_preservesLimits_topos`: a functor out of a topos has a left adjoint if and
  only if it commutes with small limits (IV 1.8).
-/

universe w u u'

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace SGA.SGA4.ExposeIV

section

variable {E : Type u} [Category.{w} E] [CartesianMonoidalCategory E] [MonoidalClosed E]
  (c : Subobject.Classifier E)

/-- The objects `Ω^G`, for `G` in a class of objects. -/
def powers (P : ObjectProperty E) : ObjectProperty E :=
  ObjectProperty.ofObj fun G : Subtype P ↦ (ihom G.1).obj c.Ω

instance (P : ObjectProperty E) [ObjectProperty.Small.{w} P] :
    ObjectProperty.Small.{w} (powers c P) :=
  have : Small.{w} (Subtype P) := inferInstanceAs (Small.{w} (Subtype P))
  inferInstanceAs (ObjectProperty.Small.{w} (ObjectProperty.ofObj _))

/-- If the objects `G` generate by epimorphisms, the objects `Ω^G` cogenerate by monomorphisms. Two
elements `y₁ ≠ y₂` of `Y(G)` are separated by the map `Y → Ω^G` of the graph of `y₁`. -/
theorem isCoseparating_powers {P : ObjectProperty E} (hP : P.IsSeparating) :
    (powers c P).IsCoseparating := by
  intro X Y f g hfg
  refine hP f g fun G hG x ↦ ?_
  -- the graph of `x ≫ f`
  let m : G ⟶ G ⊗ Y := lift (𝟙 G) (x ≫ f)
  have hm : Mono m := by
    have : Mono (m ≫ fst G Y) := by
      rw [lift_fst]
      infer_instance
    exact mono_of_mono m (fst G Y)
  let φ : Y ⟶ (ihom G).obj c.Ω := MonoidalClosed.curry (c.χ m)
  have hφ : f ≫ φ = g ≫ φ := hfg _ (ObjectProperty.ofObj_apply _ (⟨G, hG⟩ : Subtype P)) φ
  -- so the two points have the same image under the characteristic map
  have key (h : X ⟶ Y) : lift (𝟙 G) (x ≫ h) ≫ c.χ m =
      lift (𝟙 G) x ≫ MonoidalClosed.uncurry (h ≫ φ) := by
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, lift_whiskerLeft_assoc]
  have h : lift (𝟙 G) (x ≫ g) ≫ c.χ m = m ≫ c.χ m := by
    rw [key g, ← hφ, ← key f]
  have hp := c.isPullback m
  have hw : lift (𝟙 G) (x ≫ g) ≫ c.χ m = c.χ₀ G ≫ c.truth := h.trans hp.w
  have hl := hp.lift_fst (lift (𝟙 G) (x ≫ g)) (c.χ₀ G) hw
  have h₁ : hp.lift (lift (𝟙 G) (x ≫ g)) (c.χ₀ G) hw = 𝟙 G := by
    have := congrArg (· ≫ fst G Y) hl
    simpa [m] using this
  have h₂ := congrArg (· ≫ snd G Y) hl
  rw [h₁] at h₂
  simpa [m] using h₂

end

/-- IV.1.8 for the sheaves on a small site: a functor that commutes with small limits has a left
adjoint. -/
theorem isRightAdjoint_of_preservesLimits_sheaf {C : Type w} [SmallCategory C]
    (J : GrothendieckTopology C) {E : Type u} [Category.{w} E] (f : Sheaf J (Type w) ⥤ E)
    [PreservesLimitsOfSize.{w, w} f] : f.IsRightAdjoint := by
  have hJ : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  obtain ⟨⟨c⟩⟩ := sheaf_hasSubobjectClassifier J
  have : WellPowered.{w} (Sheaf J (Type w)) := wellPowered_topos _
  obtain ⟨P, _, hP⟩ := exists_small_isSeparating (Sheaf J (Type w))
  let hc : CartesianMonoidalCategory (Sheaf J (Type w)) := inferInstance
  obtain ⟨hm⟩ := sheaf_monoidalClosed J
  have hmc : @MonoidalClosed (Sheaf J (Type w)) _ hc.toMonoidalCategory := hm
  have : HasLimitsOfSize.{w, w} (Sheaf J (Type w)) := inferInstance
  have : LocallySmall.{w} (Sheaf J (Type w)) := locallySmall_self _
  have : LocallySmall.{w} E := locallySmall_self _
  have hQ := @isCoseparating_powers (Sheaf J (Type w)) _ hc hmc c P hP
  have : ObjectProperty.Small.{w} (@powers (Sheaf J (Type w)) _ hc hmc c P) := inferInstance
  exact isRightAdjoint_of_preservesLimits_of_isCoseparating.{w} hQ f

/-- IV.1.8: a functor from a topos to a category with small sets of arrows has a left adjoint if and
only if it commutes with small limits. -/
theorem isRightAdjoint_iff_preservesLimits_topos {E : Type u} [Category.{w} E]
    (hE : IsGrothendieckTopos.{w} E) {E' : Type u'} [Category.{w} E'] (f : E ⥤ E') :
    f.IsRightAdjoint ↔ PreservesLimitsOfSize.{w, w} f := by
  refine ⟨fun h ↦ (Adjunction.ofIsRightAdjoint f).rightAdjoint_preservesLimits, fun h ↦ ?_⟩
  obtain ⟨C, _, J, ⟨e⟩⟩ := hE
  have : PreservesLimitsOfSize.{w, w} e.inverse := inferInstance
  have : (e.inverse ⋙ f).IsRightAdjoint := isRightAdjoint_of_preservesLimits_sheaf J _
  have : (e.functor ⋙ e.inverse ⋙ f).IsRightAdjoint := inferInstance
  exact Functor.isRightAdjoint_of_iso (F := e.functor ⋙ e.inverse ⋙ f)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm f ≪≫
      f.leftUnitor)

end SGA.SGA4.ExposeIV
