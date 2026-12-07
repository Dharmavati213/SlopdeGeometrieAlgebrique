/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import SGA.Foundations.GroupScheme.LocalPropertyOverField
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness
import StacksFrontier.AlgebraicGeometry.Groupoids.More.EtaleLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

/-!
# Local properties at a point and base change

Let `f' : X' ⟶ Y'` be the base change of `f : X ⟶ Y` along `q : Y' ⟶ Y`, and `x'` a point of `X'` over
`x`. `AlgebraicGeometry.HoldsAt P f x` means that `f` has property `P` on an open neighbourhood of
`x`. Each of the following holds for `f'` at `x'` iff it holds for `f` at `x`.

* "Flat and locally of finite presentation", "smooth", "étale", if `q` is flat and locally of finite
  presentation: `HoldsAt.flat_iff`, `HoldsAt.smooth_iff`, `HoldsAt.etale_iff`.
* "Universally open", if `q` is universally open: `HoldsAt.universallyOpen_iff`.

## References

* EGA IV 14.3.4, 17.7.4.
* SGA 3, Exposé VI_B, 2.2.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- If `f ≫ g` is universally open and `f` is surjective, then `g` is universally open. -/
lemma universallyOpen_of_surjective_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [UniversallyOpen (f ≫ g)] [Surjective f] : UniversallyOpen g := by
  constructor
  intro X' Y' i₁ i₂ f' H
  have h1 := UniversallyOpen.universally_isOpenMap _ _ _
    ((IsPullback.of_hasPullback i₁ f).paste_horiz H)
  intro U hU
  have hs : Surjective (pullback.fst i₁ f) := inferInstance
  have h2 : f' '' U = (pullback.fst i₁ f ≫ f') '' (pullback.fst i₁ f ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, rfl⟩ := hs.surj z
      exact ⟨w, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨pullback.fst i₁ f w, hw, rfl⟩
  rw [h2]
  exact h1 _ (hU.preimage (pullback.fst i₁ f).continuous)

/-- Let `f : X ⟶ Y` be a morphism whose image is in the open subscheme `U`. The factorization
`X ⟶ U` is the base change of `f` along `U ⟶ Y`. -/
lemma isPullback_lift_opens {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (h : Set.range f ⊆ Set.range U.ι) :
    IsPullback (𝟙 X) (IsOpenImmersion.lift U.ι f h) f U.ι := by
  refine IsPullback.of_isLimit' ⟨by rw [Category.id_comp, IsOpenImmersion.lift_fac]⟩
    (PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun s ↦ Category.comp_id _) (fun s ↦ ?_)
    (fun s m h₁ _ ↦ ?_))
  · rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, s.condition]
  · rw [← h₁, Category.comp_id]

namespace HoldsAt

variable {P Q : MorphismProperty Scheme.{u}} {X Y X' Y' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ Y'}
  {f : X ⟶ Y} {q : Y' ⟶ Y}

lemma mono_property {P' : MorphismProperty Scheme.{u}} (hP : P ≤ P') {x : X} (h : HoldsAt P f x) :
    HoldsAt P' f x :=
  let ⟨U, hxU, hU⟩ := h
  ⟨U, hxU, hP _ hU⟩

/-- A property at a point of a restriction to an open subscheme. -/
lemma comp_ι_iff [IsZariskiLocalAtSource P] (W : X.Opens) (w : W) :
    HoldsAt P (W.ι ≫ f) w ↔ HoldsAt P f w.1 := by
  refine ⟨fun h ↦ of_comp_isOpenImmersion h, ?_⟩
  rintro ⟨U, hxU, hU⟩
  refine ⟨W.ι ⁻¹ᵁ U, hxU, ?_⟩
  have : (W.ι ⁻¹ᵁ U).ι ≫ W.ι ≫ f = (W.ι ∣_ U) ≫ U.ι ≫ f := by
    rw [morphismRestrict_ι_assoc]
  rw [this]
  exact IsZariskiLocalAtSource.comp hU _

/-- Let `P` be a property which is stable under composition with morphisms with property `Q`, and
which can be checked after a surjective morphism with property `Q` on the source. If `q` has
property `Q` and the base change of `f` along `q` has property `P` at `x'`, then `f` has property `P`
at the image of `x'`. -/
lemma of_isPullback_of_descent [Q.IsStableUnderBaseChange] [IsZariskiLocalAtSource Q]
    (hcomp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), P f → Q g → P (f ≫ g))
    (hdesc : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), Q f → Surjective f → P (f ≫ g) → P g)
    (hopen : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), Q f → IsOpenMap f)
    (h : IsPullback p f' f q) (hq : Q q) {x' : X'} (hx : HoldsAt P f' x') : HoldsAt P f (p x') := by
  obtain ⟨U', hxU', hU'⟩ := hx
  have hp : Q p := MorphismProperty.of_isPullback h.flip hq
  let U : X.Opens := ⟨p '' U', hopen p hp _ U'.isOpen⟩
  have hr : Set.range (U'.ι ≫ p) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact ⟨z.1, z.2, rfl⟩
  let g : U'.toScheme ⟶ U := IsOpenImmersion.lift U.ι (U'.ι ≫ p) hr
  have hg : g ≫ U.ι = U'.ι ≫ p := IsOpenImmersion.lift_fac _ _ _
  have hgQ : Q g := MorphismProperty.of_isPullback (isPullback_lift_opens (U'.ι ≫ p) U hr)
    (IsZariskiLocalAtSource.comp hp _)
  have hgs : Surjective g := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨z, hz, hzy⟩ := y.2
    refine ⟨⟨z, hz⟩, U.ι.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hg]
    exact hzy
  refine ⟨U, ⟨x', hxU', rfl⟩, hdesc g _ hgQ hgs ?_⟩
  rw [← Category.assoc, hg, Category.assoc, h.w, ← Category.assoc]
  exact hcomp _ _ hU' hq

/-- "Universally open at a point" is compatible with universally open base changes. -/
theorem universallyOpen_iff (h : IsPullback p f' f q) (hq : UniversallyOpen q) (x' : X') :
    HoldsAt @UniversallyOpen f' x' ↔ HoldsAt @UniversallyOpen f (p x') := by
  refine ⟨of_isPullback_of_descent (Q := @UniversallyOpen)
    (fun f g hf hg ↦ MorphismProperty.comp_mem _ f g hf hg)
    (fun f g _ hs hfg ↦ @universallyOpen_of_surjective_of_comp _ _ _ f g hfg hs)
    (fun f _ ↦ f.isOpenMap) h hq, of_isPullback h⟩

/-- "Flat and locally of finite presentation at a point" is compatible with flat base changes locally
of finite presentation. -/
theorem flat_iff (h : IsPullback p f' f q)
    (hq : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) q) (x' : X') :
    HoldsAt (@Flat ⊓ @LocallyOfFinitePresentation) f' x' ↔
      HoldsAt (@Flat ⊓ @LocallyOfFinitePresentation) f (p x') := by
  refine ⟨of_isPullback_of_descent (Q := @Flat ⊓ @LocallyOfFinitePresentation)
    (fun f g hf hg ↦ MorphismProperty.comp_mem _ f g hf hg) (fun f g hf hs hfg ↦ ?_)
    (fun f hf ↦ ?_) h hq, of_isPullback h⟩
  · have := hf.1
    have := hf.2
    have := hfg.1
    have := hfg.2
    refine ⟨?_, locallyOfFinitePresentation_of_comp_of_fppf f g⟩
    refine Flat.of_stalkMap _ fun y ↦ ?_
    obtain ⟨x, rfl⟩ := f.surjective y
    exact isFlatAt_of_comp f g x (Flat.stalkMap f x) (Flat.stalkMap (f ≫ g) x)
  · have := hf.1
    have := hf.2
    exact f.isOpenMap

/-- For a morphism locally of finite presentation, "smooth at a point" means that the point is in the
smooth locus. -/
lemma smooth_iff_mem_smoothLocus [LocallyOfFinitePresentation f] (x : X) :
    HoldsAt @Smooth f x ↔ x ∈ f.smoothLocus := by
  constructor
  · rintro ⟨U, hxU, hU⟩
    have h1 : U.ι ⁻¹ᵁ f.smoothLocus = ⊤ := by
      rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top_iff]
      exact hU
    exact h1.ge (Set.mem_univ (⟨x, hxU⟩ : U.toScheme))
  · intro hx
    refine ⟨f.smoothLocus, hx, ?_⟩
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
    exact fun y _ ↦ y.2

lemma smooth_le : @Smooth ≤ (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
  fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩

/-- "Smooth at a point" is compatible with flat base changes locally of finite presentation. -/
theorem smooth_iff (h : IsPullback p f' f q)
    (hq : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) q) (x' : X') :
    HoldsAt @Smooth f' x' ↔ HoldsAt @Smooth f (p x') := by
  refine ⟨fun hx ↦ ?_, of_isPullback h⟩
  obtain ⟨W, hxW, hW⟩ := (flat_iff h hq x').mp (hx.mono_property smooth_le)
  have := hW.1
  have := hW.2
  have hsq := (isPullback_morphismRestrict p W).paste_vert h
  have hlfp : LocallyOfFinitePresentation ((p ⁻¹ᵁ W).ι ≫ f') :=
    MorphismProperty.of_isPullback hsq hW.2
  have h1 : HoldsAt @Smooth ((p ⁻¹ᵁ W).ι ≫ f') ⟨x', hxW⟩ := (comp_ι_iff (p ⁻¹ᵁ W) ⟨x', hxW⟩).mpr hx
  rw [smooth_iff_mem_smoothLocus,
    Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hsq (Or.inr hq.1)] at h1
  have h2 := (smooth_iff_mem_smoothLocus (f := W.ι ≫ f) ((p ∣_ W) ⟨x', hxW⟩)).mpr h1
  have h3 := (comp_ι_iff (f := f) (P := @Smooth) W _).mp h2
  have h4 : ((p ∣_ W) ⟨x', hxW⟩).1 = p x' := by
    change W.ι ((p ∣_ W) ⟨x', hxW⟩) = p x'
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
    rfl
  rwa [h4] at h3

/-- For a morphism locally of finite presentation, being étale on an open neighbourhood of a point
means that the point is a point of étaleness. -/
lemma etale_iff_etaleAt (x : X) : HoldsAt @Etale f x ↔ EtaleAt f x :=
  ⟨fun ⟨U, hxU, hU⟩ ↦
    Stacks.FundamentalGroup.ExtendedEtaleFold.etaleAt_of_etaleAt_isOpenImmersion_comp
      U.ι f ⟨x, hxU⟩ ((etale_iff_forall_etaleAt (U.ι ≫ f)).mp hU ⟨x, hxU⟩),
    fun hx ↦ exists_open_etale_of_etaleAt f hx⟩

lemma etale_le : @Etale ≤ (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
  fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩

/-- "Étale at a point" is compatible with flat base changes locally of finite presentation. -/
theorem etale_iff (h : IsPullback p f' f q)
    (hq : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) q) (x' : X') :
    HoldsAt @Etale f' x' ↔ HoldsAt @Etale f (p x') := by
  refine ⟨fun hx ↦ ?_, of_isPullback h⟩
  obtain ⟨W, hxW, hW⟩ := (flat_iff h hq x').mp (hx.mono_property etale_le)
  have := hW.1
  have := hW.2
  have hsq := (isPullback_morphismRestrict p W).paste_vert h
  have h1 : HoldsAt @Etale ((p ⁻¹ᵁ W).ι ≫ f') ⟨x', hxW⟩ := (comp_ι_iff (p ⁻¹ᵁ W) ⟨x', hxW⟩).mpr hx
  rw [etale_iff_etaleAt, ← etaleAt_iff_of_isPullback hsq (Or.inr hq.1), ← etale_iff_etaleAt] at h1
  have h3 := (comp_ι_iff (f := f) (P := @Etale) W _).mp h1
  have h4 : ((p ∣_ W) ⟨x', hxW⟩).1 = p x' := by
    change W.ι ((p ∣_ W) ⟨x', hxW⟩) = p x'
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
    rfl
  rwa [← h4]

end HoldsAt

end AlgebraicGeometry
