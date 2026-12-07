/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.Glossary

/-!
# SGA 4, Exposé I: easy remarks (1.3.2, 7.1.3, 10.3)

* 1.3.2: a bigger universe. The functor from presheaves in a small universe to presheaves in a big one is fully faithful
  (`enlargePresheavesFullyFaithful`), and it is compatible with `C ⥤ Ĉ` (`enlargePresheavesYonedaIso`).
* 7.1.3: let `P` be a class of objects of `E`, and `φ` the functor which sends `X` to the presheaf `Hom(-, X)` on `P`. Then `φ` is faithful if and only
  if `P` generates by epimorphisms, `φ` is conservative if and only if `P` generates, and the same for monomorphisms and strict monomorphisms.
* 10.3: the implications between the kinds of epimorphic families.

In 10.3 the families that are "universally" of some kind are families of arrows with all base changes.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

section Universes

variable (C : Type u) [Category.{v} C]

/-- I.1.3.2: presheaves with values in a small universe are presheaves with values in a bigger one. -/
abbrev enlargePresheaves : (Cᵒᵖ ⥤ Type v) ⥤ (Cᵒᵖ ⥤ Type (max w v)) := (Functor.whiskeringRight Cᵒᵖ _ _).obj uliftFunctor.{w, v}

/-- I.1.3.2: the functor from presheaves in the small universe to presheaves in the big universe is fully faithful. -/
def enlargePresheavesFullyFaithful : (enlargePresheaves.{w} C).FullyFaithful := fullyFaithfulULiftFunctor.whiskeringRight Cᵒᵖ

/-- I.1.3.2: the triangle of `C ⥤ Ĉ` for the two universes commutes. -/
def enlargePresheavesYonedaIso : yoneda (C := C) ⋙ enlargePresheaves.{w} C ≅ uliftYoneda.{w} := Iso.refl _

end Universes

section Generating

variable {E : Type u} [Category.{v} E] (P : ObjectProperty E)

/-- The functor `φ` of I.7.1.3: it sends `X` to the presheaf `G ↦ Hom(G, X)` on `P`. -/
abbrev restrictToGenerators : E ⥤ (P.FullSubcategoryᵒᵖ ⥤ Type v) := yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj P.ι.op

/-- The arrow `φ(f)` at an object `G` of `P` is the composition with `f`. -/
theorem isIso_restrictToGenerators_iff {X Y : E} (f : X ⟶ Y) : IsIso ((restrictToGenerators P).map f) ↔ ∀ G, IsIso ((homFunctors P G).map f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact ⟨fun h G ↦ h (op ⟨G.1, G.2⟩), fun h G ↦ h ⟨G.unop.1, G.unop.2⟩⟩

/-- I.7.1.3: `φ` is faithful if and only if `P` generates by epimorphisms. -/
theorem restrictToGenerators_faithful_iff : (restrictToGenerators P).Faithful ↔ P.IsSeparating := by
  constructor
  · intro h X Y f g hfg
    refine (restrictToGenerators P).map_injective ?_
    ext G t
    exact hfg G.unop.1 G.unop.2 t
  · intro h
    exact ⟨fun {X Y f g} hfg ↦ h f g fun G hG t ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hfg (op ⟨G, hG⟩)) t⟩

/-- I.7.1.3: `φ` is conservative if and only if `P` generates. -/
theorem restrictToGenerators_reflectsIsomorphisms_iff : (restrictToGenerators P).ReflectsIsomorphisms ↔ P.IsDetecting := by
  rw [isDetecting_iff_jointlyReflectIsomorphisms]
  constructor
  · intro h
    exact ⟨fun {X Y} f hf ↦ by
      have : IsIso ((restrictToGenerators P).map f) := (isIso_restrictToGenerators_iff P f).2 hf
      exact isIso_of_reflects_iso f (restrictToGenerators P)⟩
  · intro h
    exact ⟨fun {X Y} f hf ↦ by
      have := (isIso_restrictToGenerators_iff P f).1 hf
      exact h.isIso f⟩

/-- I.7.1.3: `φ` is conservative for monomorphisms if and only if `P` generates for monomorphisms. -/
theorem restrictToGenerators_mono_iff : (∀ ⦃X Y : E⦄ (f : X ⟶ Y) [Mono f], IsIso ((restrictToGenerators P).map f) → IsIso f) ↔ DetectsMono P := by
  rw [detectsMono_iff]
  exact forall_congr' fun X ↦ forall_congr' fun Y ↦ forall_congr' fun f ↦ forall_congr' fun _ ↦
    imp_congr (isIso_restrictToGenerators_iff P f) Iff.rfl

/-- I.7.1.3: `φ` is conservative for strict monomorphisms if and only if `P` generates for strict monomorphisms. -/
theorem restrictToGenerators_strictMono_iff :
    (∀ ⦃X Y : E⦄ (f : X ⟶ Y), IsStrictMono f → IsIso ((restrictToGenerators P).map f) → IsIso f) ↔ DetectsStrictMono P := by
  constructor
  · intro h X Y f hf hG
    have := hf.mono
    refine h f hf ((isIso_restrictToGenerators_iff P f).2 fun G ↦ (isIso_homFunctors_iff P f G).2 fun t ↦ ?_)
    obtain ⟨s, hs⟩ := hG G.1 G.2 t
    exact ⟨s, hs, fun s' hs' ↦ (cancel_mono f).1 (hs'.trans hs.symm)⟩
  · intro h X Y f hf hφ
    exact h f hf fun G hG t ↦ ((isIso_homFunctors_iff P f ⟨G, hG⟩).1 ((isIso_restrictToGenerators_iff P f).1 hφ ⟨G, hG⟩) t).exists

end Generating

section Epimorphic

variable {C : Type u} [Category.{v} C] {ι : Type*} {A : ι → C} {B : C}

/-- I.10.3: a family `p_i : A_i → B` is strict epimorphic if the arrows from `B` are the same thing as the families of arrows from the `A_i` which agree
wherever the `p_i` agree. -/
def StrictEpimorphicFamily (p : ∀ i, A i ⟶ B) : Prop :=
  ∀ ⦃Z : C⦄ (g : ∀ i, A i ⟶ Z), (∀ ⦃R : C⦄ (i j : ι) (a : R ⟶ A i) (b : R ⟶ A j), a ≫ p i = b ≫ p j → a ≫ g i = b ≫ g j) →
    ∃! d : B ⟶ Z, ∀ i, p i ≫ d = g i

/-- I.10.3: an effective epimorphic family is a strict epimorphic family for which the fibre products `A_i ×_B A_j` exist. -/
def EffectiveEpimorphicFamily (p : ∀ i, A i ⟶ B) : Prop := StrictEpimorphicFamily p ∧ ∀ i j, HasPullback (p i) (p j)

/-- I.10.3: a universally epimorphic family: the base changes exist, and they are epimorphic. -/
def UniversallyEpimorphicFamily (p : ∀ i, A i ⟶ B) : Prop :=
  ∀ ⦃T : C⦄ (f : T ⟶ B), ∃ _ : ∀ i, HasPullback f (p i), EpimorphicFamily fun i ↦ pullback.fst f (p i)

/-- I.10.3 (and II 2.5): a universally strict epimorphic family of arrows with base changes. -/
def UniversallyStrictEpimorphicFamily (p : ∀ i, A i ⟶ B) : Prop :=
  ∀ ⦃T : C⦄ (f : T ⟶ B), ∃ _ : ∀ i, HasPullback f (p i), StrictEpimorphicFamily fun i ↦ pullback.fst f (p i)

/-- I.10.3: a universally effective epimorphic family: the base changes exist, and they are effective epimorphic. -/
def UniversallyEffectiveEpimorphicFamily (p : ∀ i, A i ⟶ B) : Prop :=
  ∀ ⦃T : C⦄ (f : T ⟶ B), ∃ _ : ∀ i, HasPullback f (p i), EffectiveEpimorphicFamily fun i ↦ pullback.fst f (p i)

variable {p : ∀ i, A i ⟶ B}

/-- I.10.3: strict epimorphic implies epimorphic. -/
theorem StrictEpimorphicFamily.epimorphic (h : StrictEpimorphicFamily p) : EpimorphicFamily p := fun Z a b hab ↦
  (h (fun i ↦ p i ≫ a) fun R i j x y hxy ↦ by rw [← Category.assoc, hxy, Category.assoc]).unique (fun _ ↦ rfl) fun i ↦ (hab i).symm

/-- I.10.3: effective epimorphic implies strict epimorphic. -/
theorem EffectiveEpimorphicFamily.strict (h : EffectiveEpimorphicFamily p) : StrictEpimorphicFamily p := h.1

/-- I.10.3: universally effective epimorphic implies universally strict epimorphic. -/
theorem UniversallyEffectiveEpimorphicFamily.universallyStrict (h : UniversallyEffectiveEpimorphicFamily p) : UniversallyStrictEpimorphicFamily p :=
  fun _ f ↦ (h f).imp fun _ h' ↦ h'.1

/-- I.10.3: universally strict epimorphic implies universally epimorphic. -/
theorem UniversallyStrictEpimorphicFamily.universallyEpimorphic (h : UniversallyStrictEpimorphicFamily p) : UniversallyEpimorphicFamily p :=
  fun _ f ↦ (h f).imp fun _ h' ↦ h'.epimorphic

/-- I.10.3: universally epimorphic implies epimorphic. -/
theorem UniversallyEpimorphicFamily.epimorphic (h : UniversallyEpimorphicFamily p) : EpimorphicFamily p := by
  obtain ⟨_, h'⟩ := h (𝟙 B)
  refine fun Z a b hab ↦ h' a b fun i ↦ ?_
  have e : pullback.fst (𝟙 B) (p i) = pullback.snd (𝟙 B) (p i) ≫ p i := by rw [← pullback.condition, Category.comp_id]
  change pullback.fst (𝟙 B) (p i) ≫ a = pullback.fst (𝟙 B) (p i) ≫ b
  rw [e, Category.assoc, Category.assoc, hab]

/-- I.10.3: universally strict epimorphic implies strict epimorphic. -/
theorem UniversallyStrictEpimorphicFamily.strict (h : UniversallyStrictEpimorphicFamily p) : StrictEpimorphicFamily p := by
  obtain ⟨_, h'⟩ := h (𝟙 B)
  have e (i : ι) : pullback.fst (𝟙 B) (p i) = pullback.snd (𝟙 B) (p i) ≫ p i := by rw [← pullback.condition, Category.comp_id]
  intro Z g hg
  have key (d : B ⟶ Z) : (∀ i, p i ≫ d = g i) ↔ ∀ i, pullback.fst (𝟙 B) (p i) ≫ d = pullback.snd (𝟙 B) (p i) ≫ g i := by
    refine forall_congr' fun i ↦ ⟨fun hd ↦ by rw [e, Category.assoc, hd], fun hd ↦ ?_⟩
    have hd' := congrArg (pullback.lift (p i) (𝟙 (A i)) (by rw [Category.comp_id, Category.id_comp]) ≫ ·) hd
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp] using hd'
  refine (existsUnique_congr key).2 (h' _ fun R i j a b hab ↦ ?_)
  have hab' : (a ≫ pullback.snd (𝟙 B) (p i)) ≫ p i = (b ≫ pullback.snd (𝟙 B) (p j)) ≫ p j := by
    rw [Category.assoc, Category.assoc, ← e, ← e]
    exact hab
  simpa only [Category.assoc] using hg i j _ _ hab'

/-- I.10.3: for a family of arrows with base changes, universally strict epimorphic is the same as universally effective epimorphic. -/
theorem universallyStrict_iff_universallyEffective : UniversallyStrictEpimorphicFamily p ↔ UniversallyEffectiveEpimorphicFamily p := by
  refine ⟨fun h T f ↦ ?_, fun h ↦ h.universallyStrict⟩
  obtain ⟨hp, h'⟩ := h f
  refine ⟨hp, h', fun i j ↦ ?_⟩
  -- the fibre product of `T ×_B A_i` and `T ×_B A_j` over `T` is that of `T ×_B A_i` and `A_j` over `B`
  obtain ⟨hp', -⟩ := h (pullback.fst f (p i) ≫ f)
  let q : pullback (pullback.fst f (p i) ≫ f) (p j) ⟶ pullback f (p j) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst f (p i)) (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition)
  have hq : IsPullback q (pullback.fst (pullback.fst f (p i) ≫ f) (p j)) (pullback.fst f (p j)) (pullback.fst f (p i)) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f (p j)) (v₁₃ := p j) (h₂₂ := f) ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f (p j)).flip
    rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback _ _).flip
  exact hq.flip.hasPullback

/-- I.10.3: universally effective epimorphic implies effective epimorphic. -/
theorem UniversallyEffectiveEpimorphicFamily.effective (h : UniversallyEffectiveEpimorphicFamily p) : EffectiveEpimorphicFamily p :=
  ⟨h.universallyStrict.strict, fun i j ↦ (h (p i)).1 j⟩

end Epimorphic

end SGA.SGA4.ExposeI
