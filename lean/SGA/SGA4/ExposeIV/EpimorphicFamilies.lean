/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Comma.Over.Pullback
import SGA.SGA4.ExposeVI.LocallyCoherent

/-!
# Topoi as a class, and epimorphic families

`IsTopos E` is the class version of `IsGrothendieckTopos.{w} E`, for a category `E` with arrows in
`Type w`. It gives `E` finite limits, small limits and colimits, and it passes to `Over X`.

`EpimorphicFamily f` says that two arrows out of `Y` that agree after all `f i : X i ⟶ Y` are equal.
In a topos these are the covering families of the canonical topology (SGA 4 II 2.5 and IV 1.1.2).

* `EpimorphicFamily.pullback`: base change.
* `exists_epimorphicFamily`: a generating class of objects covers every object by a small family.
-/

universe w v u v' u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

/-- `E` is a topos (class version of `IsGrothendieckTopos`). -/
class IsTopos (E : Type u) [Category.{w} E] : Prop where
  isGrothendieckTopos : IsGrothendieckTopos.{w} E

namespace IsTopos

variable (E : Type u) [Category.{w} E] [IsTopos E]

theorem exactness : Giraud.Exactness.{w} E :=
  exactness_of_isGrothendieckTopos IsTopos.isGrothendieckTopos

instance (priority := 50) : HasFiniteLimits E := (exactness E).hasFiniteLimits

instance (priority := 50) : HasCoproducts.{w} E := (exactness E).hasCoproducts

instance (priority := 50) : HasColimitsOfSize.{w, w} E :=
  IsTopos.isGrothendieckTopos.hasColimitsOfSize

instance (priority := 50) : HasLimitsOfSize.{w, w} E :=
  IsTopos.isGrothendieckTopos.hasLimitsOfSize

instance (priority := 50) : HasFiniteColimits E :=
  hasFiniteColimits_of_hasColimitsOfSize.{w, w} E

instance (priority := 50) : Balanced E := ⟨fun f _ _ => (exactness E).isIso f⟩

end IsTopos

instance {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) :
    IsTopos (Sheaf J (Type w)) :=
  ⟨isGrothendieckTopos_sheaf J⟩

instance : IsTopos (Type w) := ⟨isGrothendieckTopos_punctual⟩

/-- IV.5.1: if `E` is a topos, then `E/X` is a topos. -/
instance {E : Type u} [Category.{w} E] [hE : IsTopos E] (X : E) : IsTopos (Over X) := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := hE.isGrothendieckTopos
  exact ⟨(isGrothendieckTopos_over (e.functor.obj X)).of_equivalence (Over.postEquiv X e)⟩

theorem isTopos_of_equivalence {E : Type u} [Category.{w} E] {E' : Type u'} [Category.{w} E']
    [hE : IsTopos E] (e : E ≌ E') : IsTopos E' :=
  ⟨hE.isGrothendieckTopos.of_equivalence e.symm⟩

/-- A family of arrows to `Y` is epimorphic if two arrows out of `Y` that agree on it are equal. -/
def EpimorphicFamily {E : Type u} [Category.{v} E] {ι : Type*} {X : ι → E} {Y : E}
    (f : ∀ i, X i ⟶ Y) : Prop :=
  ∀ ⦃Z : E⦄ (a b : Y ⟶ Z), (∀ i, f i ≫ a = f i ≫ b) → a = b

namespace EpimorphicFamily

section General

variable {E : Type u} [Category.{v} E] {ι : Type*} {X : ι → E} {Y : E} {f : ∀ i, X i ⟶ Y}

theorem of_refine {κ : Type*} {X' : κ → E} {g : ∀ k, X' k ⟶ Y} (hf : EpimorphicFamily f)
    (h : ∀ i, ∃ (k : κ) (t : X i ⟶ X' k), t ≫ g k = f i) : EpimorphicFamily g := by
  intro Z a b hab
  refine hf a b fun i => ?_
  obtain ⟨k, t, ht⟩ := h i
  rw [← ht, Category.assoc, Category.assoc, hab]

theorem trans {κ : ι → Type*} {X' : ∀ i, κ i → E} {g : ∀ i k, X' i k ⟶ X i}
    (hf : EpimorphicFamily f) (hg : ∀ i, EpimorphicFamily (g i)) :
    EpimorphicFamily fun s : Σ i, κ i => g s.1 s.2 ≫ f s.1 := by
  intro Z a b hab
  refine hf a b fun i => hg i _ _ fun k => ?_
  have := hab ⟨i, k⟩
  simpa using this

theorem of_epi (p : Y ⟶ X') [Epi p] : EpimorphicFamily (fun _ : PUnit => p) :=
  fun _ _ _ h => (cancel_epi p).1 (h ⟨⟩)

theorem epi (p : Y ⟶ X') (h : EpimorphicFamily (fun _ : PUnit => p)) : Epi p :=
  ⟨fun a b hab => h a b fun _ => hab⟩

theorem comp_epi (hf : EpimorphicFamily f) {Y' : E} (p : Y ⟶ Y') [Epi p] :
    EpimorphicFamily fun i => f i ≫ p := by
  intro Z a b hab
  rw [← cancel_epi p]
  exact hf _ _ fun i => by simpa using hab i

theorem reindex {κ : Type*} (e : κ → ι) (he : Function.Surjective e) (hf : EpimorphicFamily f) :
    EpimorphicFamily fun k => f (e k) :=
  hf.of_refine fun i => by
    obtain ⟨k, rfl⟩ := he i
    exact ⟨k, 𝟙 _, Category.id_comp _⟩

theorem of_reindex {κ : Type*} (e : κ → ι) (h : EpimorphicFamily fun k => f (e k)) :
    EpimorphicFamily f :=
  h.of_refine fun k => ⟨e k, 𝟙 _, Category.id_comp _⟩

theorem desc_iff [HasCoproduct X] : Epi (Sigma.desc f) ↔ EpimorphicFamily f := by
  refine ⟨fun _ Z h h' H => ?_, fun H => ⟨fun h h' hh => H _ _ fun i => ?_⟩⟩
  · rw [← cancel_epi (Sigma.desc f)]
    exact Sigma.hom_ext _ _ fun i => by simpa using H i
  · simpa using congrArg (fun t => Sigma.ι X i ≫ t) hh

theorem sigma_ι [HasCoproduct X] : EpimorphicFamily (Sigma.ι X) :=
  fun _ _ _ h => Sigma.hom_ext _ _ h

/-- A functor with a right adjoint keeps epimorphic families. -/
theorem map {E' : Type u'} [Category.{v'} E'] (F : E ⥤ E') [F.IsLeftAdjoint]
    (hf : EpimorphicFamily f) : EpimorphicFamily fun i => F.map (f i) := by
  intro Z a b hab
  let adj := Adjunction.ofIsLeftAdjoint F
  apply (adj.homEquiv _ _).injective
  refine hf _ _ fun i => ?_
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, hab]

/-- A faithful functor detects epimorphic families. -/
theorem of_map {E' : Type u'} [Category.{v'} E'] (F : E ⥤ E') [F.Faithful]
    (h : EpimorphicFamily fun i => F.map (f i)) : EpimorphicFamily f := by
  intro Z a b hab
  refine F.map_injective (h _ _ fun i => ?_)
  rw [← F.map_comp, ← F.map_comp, hab]

/-- An epimorphic family in `E/S` is epimorphic in `E`. -/
theorem over_left [HasBinaryProducts E] {S : E} {X : ι → Over S} {Y : Over S} {f : ∀ i, X i ⟶ Y}
    (hf : EpimorphicFamily f) : EpimorphicFamily fun i => (f i).left :=
  hf.map (Over.forget S)

theorem over_iff [HasBinaryProducts E] {S : E} {X : ι → Over S} {Y : Over S} {f : ∀ i, X i ⟶ Y} :
    EpimorphicFamily f ↔ EpimorphicFamily fun i => (f i).left :=
  ⟨over_left, of_map (Over.forget S)⟩

end General

section Topos

variable {E : Type u} [Category.{w} E] [IsTopos E]

/-- Epimorphic families in a topos are stable under base change. -/
theorem of_isPullback {ι : Type w} {X P : ι → E} {Y Y' : E} {f : ∀ i, X i ⟶ Y} {g : Y' ⟶ Y}
    {t : ∀ i, P i ⟶ X i} {s : ∀ i, P i ⟶ Y'} (hf : EpimorphicFamily f)
    (h : ∀ i, IsPullback (t i) (s i) (f i) g) : EpimorphicFamily s := by
  intro Z a b hab
  have : Epi (Sigma.desc f) := desc_iff.2 hf
  have hE := IsTopos.exactness E
  have : Epi (pullback.snd (Sigma.desc f) g) :=
    hE.epi_of_isPullback (IsPullback.of_hasPullback _ _)
  rw [← cancel_epi (pullback.snd (Sigma.desc f) g)]
  refine hE.hom_ext_of_sigma X (pullback.fst (Sigma.desc f) g) fun i W p q hpq => ?_
  have hw : q ≫ f i = (p ≫ pullback.snd (Sigma.desc f) g) ≫ g := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% hpq, Sigma.ι_desc]
  have hl : p ≫ pullback.snd (Sigma.desc f) g = (h i).lift q _ hw ≫ s i :=
    ((h i).lift_snd _ _ _).symm
  rw [reassoc_of% hl, reassoc_of% hl, hab i]

theorem pullback_snd {ι : Type w} {X : ι → E} {Y Y' : E} {f : ∀ i, X i ⟶ Y}
    (hf : EpimorphicFamily f) (g : Y' ⟶ Y) : EpimorphicFamily fun i => pullback.snd (f i) g :=
  hf.of_isPullback fun i => IsPullback.of_hasPullback (f i) g

theorem pullback_fst {ι : Type w} {X : ι → E} {Y Y' : E} {f : ∀ i, X i ⟶ Y}
    (hf : EpimorphicFamily f) (g : Y' ⟶ Y) : EpimorphicFamily fun i => pullback.fst g (f i) :=
  hf.of_isPullback fun i => (IsPullback.of_hasPullback g (f i)).flip

/-- Let `f i : X i → Y` and `g j : X' j → Y'` be epimorphic families of arrows over `Z`. Then the
fibre products `X i ×_Z X' j` cover `Y ×_Z Y'`. -/
theorem pullback_map {ι κ : Type w} {X : ι → E} {X' : κ → E} {Y Y' Z : E} {f : ∀ i, X i ⟶ Y}
    {g : ∀ k, X' k ⟶ Y'} (hf : EpimorphicFamily f) (hg : EpimorphicFamily g) (a : Y ⟶ Z)
    (b : Y' ⟶ Z) : EpimorphicFamily fun s : ι × κ => pullback.map (f s.1 ≫ a) (g s.2 ≫ b) a b
      (f s.1) (g s.2) (𝟙 Z) (by simp) (by simp) := by
  -- first cover by the parts over `X i`, then each of these by the parts over `X' k`
  have h₁ : EpimorphicFamily fun i => pullback.snd (f i) (pullback.fst a b) := hf.pullback_snd _
  have h₂ : ∀ i, EpimorphicFamily fun k => pullback.fst (pullback.snd (f i) (pullback.fst a b) ≫
      pullback.snd a b) (g k) := fun i => hg.pullback_fst _
  refine (h₁.trans h₂).of_refine fun s => ⟨(s.1, s.2), ?_⟩
  refine ⟨pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) ?_, ?_⟩
  · have h₃ : pullback.snd (f s.1) (pullback.fst a b) ≫ pullback.snd a b ≫ b =
        pullback.fst (f s.1) (pullback.fst a b) ≫ f s.1 ≫ a := by
      rw [← pullback.condition, reassoc_of% (pullback.condition (f := f s.1)
        (g := pullback.fst a b))]
    rw [← Category.assoc (pullback.snd _ _), ← pullback.condition]
    simp only [Category.assoc]
    rw [h₃]
  · refine pullback.hom_ext ?_ ?_
    · simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.condition]
    · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        pullback.condition]

end Topos

end EpimorphicFamily

section Generators

variable {E : Type u} [Category.{w} E] [hE : IsTopos E]

/-- A topos has a small generating family. -/
theorem exists_small_isSeparating (E : Type u) [Category.{w} E] [hE : IsTopos E] :
    ∃ P : ObjectProperty E, ObjectProperty.Small.{w} P ∧ P.IsSeparating := by
  obtain ⟨ι, G, hG⟩ :=
    (giraudConditions_of_isGrothendieckTopos hE.isGrothendieckTopos).exists_isSeparating
  exact ⟨_, inferInstance, hG⟩

/-- In a topos, every generating class of objects has a small generating subclass. -/
theorem exists_small_isSeparating_le {P : ObjectProperty E} (hP : P.IsSeparating) :
    ∃ Q : ObjectProperty E, Q ≤ P ∧ ObjectProperty.Small.{w} Q ∧ Q.IsSeparating := by
  obtain ⟨P₀, _, hP₀⟩ := exists_small_isSeparating E
  obtain ⟨Q, hQ, hQ', h⟩ :=
    ExposeVI.exists_small_isDetecting P₀ hP₀.isDetecting P hP.isDetecting
  exact ⟨Q, hQ, hQ', h.isSeparating⟩

/-- A generating class of objects of a topos covers every object by a small family. -/
theorem exists_epimorphicFamily {P : ObjectProperty E} (hP : P.IsSeparating) (X : E) :
    ∃ (ι : Type w) (G : ι → E) (f : ∀ i, G i ⟶ X), (∀ i, P (G i)) ∧ EpimorphicFamily f := by
  obtain ⟨Q, hQ, _, hsep⟩ := exists_small_isSeparating_le hP
  let I := Σ k : Shrink.{w} (Subtype Q), ((equivShrink _).symm k).1 ⟶ X
  refine ⟨I, fun i => ((equivShrink _).symm i.1).1, fun i => i.2,
    fun i => hQ _ ((equivShrink _).symm i.1).2, fun Y a b hab => hsep _ _ fun Z hZ t => ?_⟩
  have e : ((equivShrink (Subtype Q)).symm (equivShrink _ ⟨Z, hZ⟩)) = ⟨Z, hZ⟩ :=
    Equiv.symm_apply_apply _ _
  have h := hab ⟨equivShrink _ ⟨Z, hZ⟩, eqToHom (congrArg Subtype.val e) ≫ t⟩
  rw [Category.assoc, Category.assoc, cancel_epi] at h
  exact h

omit hE in
/-- A class of objects that covers every object is generating. -/
theorem isSeparating_of_exists {P : ObjectProperty E}
    (h : ∀ X : E, ∃ (ι : Type w) (G : ι → E) (f : ∀ i, G i ⟶ X),
      (∀ i, P (G i)) ∧ EpimorphicFamily f) : P.IsSeparating := by
  intro X Y a b hab
  obtain ⟨ι, G, f, hG, hf⟩ := h X
  exact hf a b fun i => hab _ (hG i) _

omit hE in
/-- The objects of `E/S` whose source is in a generating class generate `E/S`. -/
theorem isSeparating_over {P : ObjectProperty E} (hP : P.IsSeparating) (S : E) :
    ObjectProperty.IsSeparating (P.inverseImage (Over.forget S)) := by
  intro X Y a b hab
  ext
  refine hP _ _ fun G hG t => ?_
  have := hab (Over.mk (t ≫ X.hom)) hG (Over.homMk t)
  simpa using congrArg CommaMorphism.left this

end Generators

end SGA.SGA4.ExposeIV
