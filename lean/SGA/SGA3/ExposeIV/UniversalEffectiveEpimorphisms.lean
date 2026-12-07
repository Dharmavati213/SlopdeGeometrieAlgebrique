/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic

/-!
# SGA 3, Exposé IV, §1: universal effective epimorphisms

Everything is in an arbitrary category `C`. As in SGA, fibre products need not exist.

* `Quarrable`, `IsUniversalEpi`, `IsEffectiveEpi`, `IsUniversalEffectiveEpi`: the notions of 1.1, 1.3, 1.4.0.
* 1.4, 1.5, 1.7, 1.8, 1.9, 1.10, 1.11, 1.12: composition, cancellation, products, base change.
* 1.6: the same notions in a slice category.

The main tool is `isUniversalEffectiveEpi_iff`: if all fibre products of `u` exist, then `u` is a universal
effective epimorphism iff `u` covers for the canonical topology.
-/

universe v u

open CategoryTheory Limits

namespace SGA.SGA3.ExposeIV

variable {C : Type u} [Category.{v} C]

/-- IV.1.4.0: a morphism `u` is quarrable if all its fibre products exist. -/
structure Quarrable {T S : C} (u : T ⟶ S) : Prop where
  hasPullback_along : ∀ ⦃W : C⦄ (w : W ⟶ S), HasPullback w u

instance {T S : C} (u : T ⟶ S) : CoeFun (Quarrable u) fun _ ↦ ∀ ⦃W : C⦄ (w : W ⟶ S), HasPullback w u :=
  ⟨Quarrable.hasPullback_along⟩

/-- IV.1.1: `u` is a universal epimorphism if all its fibre products exist and are epimorphisms. -/
structure IsUniversalEpi {T S : C} (u : T ⟶ S) : Prop where
  quarrable : Quarrable u
  epi : ∀ ⦃T' S' : C⦄ ⦃t : T' ⟶ T⦄ ⦃s : S' ⟶ S⦄ ⦃u' : T' ⟶ S'⦄, IsPullback t u' u s → Epi u'

/-- IV.1.3: `u : T ⟶ S` is an effective epimorphism if `T ×_S T` exists and `S` is the cokernel of
`T ×_S T ⇉ T`. (mathlib's `EffectiveEpi` does not ask that `T ×_S T` exists.) -/
structure IsEffectiveEpi {T S : C} (u : T ⟶ S) : Prop where
  hasPullback : HasPullback u u
  effectiveEpi : EffectiveEpi u

/-- IV.1.3: `u` is a universal effective epimorphism if all its fibre products exist and are effective
epimorphisms. -/
structure IsUniversalEffectiveEpi {T S : C} (u : T ⟶ S) : Prop where
  quarrable : Quarrable u
  effectiveEpi : ∀ ⦃T' S' : C⦄ ⦃t : T' ⟶ T⦄ ⦃s : S' ⟶ S⦄ ⦃u' : T' ⟶ S'⦄, IsPullback t u' u s → EffectiveEpi u'

/-- A morphism is an effective epimorphism in mathlib's sense if every morphism that has equal values on all
pairs of points with equal image comes from a unique morphism. -/
lemma effectiveEpi_of_existsUnique {T S : C} (u : T ⟶ S)
    (h : ∀ ⦃W : C⦄ (e : T ⟶ W), (∀ ⦃Z : C⦄ (g₁ g₂ : Z ⟶ T), g₁ ≫ u = g₂ ≫ u → g₁ ≫ e = g₂ ≫ e) →
      ∃! d : S ⟶ W, u ≫ d = e) : EffectiveEpi u :=
  ⟨⟨{ desc := fun e he ↦ (h e fun _ ↦ he).choose
      fac := fun e he ↦ (h e fun _ ↦ he).choose_spec.1
      uniq := fun e he m hm ↦ (h e fun _ ↦ he).choose_spec.2 m hm }⟩⟩

section Basic

variable {T S : C} {u : T ⟶ S}

lemma IsEffectiveEpi.epi (h : IsEffectiveEpi u) : Epi u :=
  have := h.effectiveEpi
  inferInstance

lemma Quarrable.hasPullback (h : Quarrable u) {S' : C} (s : S' ⟶ S) : HasPullback u s :=
  have := h s
  hasPullback_symmetry s u

lemma Quarrable.of_isPullback (h : Quarrable u) {T' S' : C} {t : T' ⟶ T} {s : S' ⟶ S} {u' : T' ⟶ S'}
    (hp : IsPullback t u' u s) : Quarrable u' := by
  refine ⟨fun W w ↦ ?_⟩
  have := h (w ≫ s)
  have h₁ : IsPullback (pullback.snd (w ≫ s) u) (pullback.fst (w ≫ s) u) u (w ≫ s) :=
    (IsPullback.of_hasPullback (w ≫ s) u).flip
  have hw : pullback.snd (w ≫ s) u ≫ u = (pullback.fst (w ≫ s) u ≫ w) ≫ s := by rw [h₁.w, Category.assoc]
  have h₂ : IsPullback (hp.lift _ _ hw) (pullback.fst (w ≫ s) u) u' w :=
    IsPullback.of_right (by rwa [hp.lift_fst]) (hp.lift_snd _ _ hw) hp
  exact h₂.flip.hasPullback

lemma Quarrable.comp {U : C} {v : U ⟶ T} (hv : Quarrable v) (hu : Quarrable u) : Quarrable (v ≫ u) := by
  refine ⟨fun W w ↦ ?_⟩
  have := hu w
  have := hv (pullback.snd w u)
  exact ((IsPullback.of_hasPullback (pullback.snd w u) v).flip.paste_vert
    (IsPullback.of_hasPullback w u).flip).flip.hasPullback

/-- The first implications after IV.1.3. -/
lemma IsUniversalEffectiveEpi.isUniversalEpi (h : IsUniversalEffectiveEpi u) : IsUniversalEpi u where
  quarrable := h.quarrable
  epi _ _ _ _ _ hp :=
    have := h.effectiveEpi hp
    inferInstance

/-- The second implication after IV.1.3. -/
lemma IsUniversalEffectiveEpi.isEffectiveEpi (h : IsUniversalEffectiveEpi u) : IsEffectiveEpi u where
  hasPullback := h.quarrable u
  effectiveEpi := h.effectiveEpi (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 T) u u (𝟙 S))

/-- The third implication after IV.1.3. -/
lemma IsUniversalEpi.epi' (h : IsUniversalEpi u) : Epi u :=
  h.epi (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 T) u u (𝟙 S))

lemma IsUniversalEpi.of_isPullback (h : IsUniversalEpi u) {T' S' : C} {t : T' ⟶ T} {s : S' ⟶ S}
    {u' : T' ⟶ S'} (hp : IsPullback t u' u s) : IsUniversalEpi u' where
  quarrable := h.quarrable.of_isPullback hp
  epi _ _ _ _ _ hp' := h.epi (hp'.paste_horiz hp)

lemma IsUniversalEffectiveEpi.of_isPullback (h : IsUniversalEffectiveEpi u) {T' S' : C} {t : T' ⟶ T}
    {s : S' ⟶ S} {u' : T' ⟶ S'} (hp : IsPullback t u' u s) : IsUniversalEffectiveEpi u' where
  quarrable := h.quarrable.of_isPullback hp
  effectiveEpi _ _ _ _ _ hp' := h.effectiveEpi (hp'.paste_horiz hp)

/-- If all fibre products of `u` exist, `u` is a universal effective epimorphism iff it covers for the
canonical topology. -/
theorem isUniversalEffectiveEpi_iff (h : Quarrable u) :
    IsUniversalEffectiveEpi u ↔ Sieve.generateSingleton u ∈ Sheaf.canonicalTopology C S := by
  have key {T' S' : C} {t : T' ⟶ T} {s : S' ⟶ S} {u' : T' ⟶ S'} (hp : IsPullback t u' u s) :
      (Sieve.generateSingleton u).pullback s = Sieve.generateSingleton u' := by
    ext Z g
    constructor
    · rintro ⟨e, he⟩
      exact ⟨hp.lift e g he, hp.lift_snd _ _ _⟩
    · rintro ⟨e, rfl⟩
      exact ⟨e ≫ t, by rw [Category.assoc, hp.w, Category.assoc]⟩
  constructor
  · intro H
    refine Sheaf.mem_finestTopology_of_forall_isSheafFor ?_
    rintro _ ⟨X, rfl⟩ S' s
    have := h s
    have hp : IsPullback (pullback.snd s u) (pullback.fst s u) u s := (IsPullback.of_hasPullback s u).flip
    rw [key hp, ← Sieve.generateSingleton_eq]
    have := H.effectiveEpi hp
    exact (Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).mp
      ((Sieve.effectiveEpimorphic_singleton _).mpr this) X |> (Presieve.isSheafFor_iff_generate _).mp
  · refine fun H ↦ ⟨h, fun T' S' t s u' hp ↦ ?_⟩
    refine (Sieve.effectiveEpimorphic_singleton _).mp
      ((Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).mpr fun X ↦
        (Presieve.isSheafFor_iff_generate _).mpr ?_)
    rw [Sieve.generateSingleton_eq, ← key hp]
    exact Sheaf.isSheaf_yoneda_obj X _ ((Sheaf.canonicalTopology C).pullback_stable s H)

end Basic

section Composition

variable {U T S : C} {v : U ⟶ T} {u : T ⟶ S}

/-- IV.1.4 a): composites of epimorphisms, and `u` is an epimorphism if `v ≫ u` is. -/
theorem epi_comp_and_epi_of_epi_comp : (Epi v → Epi u → Epi (v ≫ u)) ∧ (Epi (v ≫ u) → Epi u) :=
  ⟨fun _ _ ↦ inferInstance, fun _ ↦ epi_of_epi v u⟩

/-- IV.1.4 b), first half: a composite of universal epimorphisms is a universal epimorphism. -/
theorem IsUniversalEpi.comp (hv : IsUniversalEpi v) (hu : IsUniversalEpi u) : IsUniversalEpi (v ≫ u) where
  quarrable := hv.quarrable.comp hu.quarrable
  epi T' S' t s u' hp := by
    have := hu.quarrable s
    have h₁ : IsPullback (pullback.snd s u) (pullback.fst s u) u s := (IsPullback.of_hasPullback s u).flip
    have hw : (t ≫ v) ≫ u = u' ≫ s := by rw [Category.assoc, hp.w]
    have h₂ : IsPullback t (h₁.lift (t ≫ v) u' hw) v (pullback.snd s u) :=
      IsPullback.of_bot (by rwa [h₁.lift_snd]) (h₁.lift_fst _ _ hw).symm h₁
    have := hv.epi h₂
    have := hu.epi h₁
    rw [← h₁.lift_snd _ _ hw]
    infer_instance

/-- IV.1.4 b), second half: if `v ≫ u` is a universal epimorphism and all fibre products of `u` exist, then `u`
is a universal epimorphism. -/
theorem IsUniversalEpi.of_comp (h : IsUniversalEpi (v ≫ u)) (hu : Quarrable u) : IsUniversalEpi u where
  quarrable := hu
  epi T' S' t s u' hp := by
    have := h.quarrable s
    have h₁ : IsPullback (pullback.snd s (v ≫ u)) (pullback.fst s (v ≫ u)) (v ≫ u) s :=
      (IsPullback.of_hasPullback s (v ≫ u)).flip
    have hw : (pullback.snd s (v ≫ u) ≫ v) ≫ u = pullback.fst s (v ≫ u) ≫ s := by
      rw [Category.assoc, h₁.w]
    have := h.epi h₁
    have : Epi (hp.lift _ _ hw ≫ u') := by rwa [hp.lift_snd]
    exact epi_of_epi (hp.lift _ _ hw) u'

/-- IV.1.7: if `u`, `v` are effective epimorphisms and `v` is a universal epimorphism, then `v ≫ u` is an
effective epimorphism. -/
theorem IsEffectiveEpi.comp (hv : IsEffectiveEpi v) (hu : IsEffectiveEpi u) (hv' : IsUniversalEpi v) :
    IsEffectiveEpi (v ≫ u) where
  hasPullback := by
    have := hu.hasPullback
    have := hv'.quarrable (pullback.fst u u)
    have h₂ := (IsPullback.of_hasPullback (pullback.fst u u) v).flip.paste_vert (IsPullback.of_hasPullback u u)
    have := hv'.quarrable (pullback.fst (pullback.fst u u) v ≫ pullback.snd u u)
    exact ((IsPullback.of_hasPullback
      (pullback.fst (pullback.fst u u) v ≫ pullback.snd u u) v).flip.paste_vert h₂.flip).hasPullback
  effectiveEpi := by
    have := hv.effectiveEpi
    have := hu.effectiveEpi
    refine effectiveEpi_of_existsUnique _ fun W e he ↦ ?_
    let d := EffectiveEpi.desc v e fun g₁ g₂ h ↦ he _ _ (by rw [reassoc_of% h])
    have hd : v ≫ d = e := EffectiveEpi.fac v e _
    have hd' {Z : C} (g₁ g₂ : Z ⟶ T) (h : g₁ ≫ u = g₂ ≫ u) : g₁ ≫ d = g₂ ≫ d := by
      have := hv'.quarrable g₁
      have h₁ : IsPullback (pullback.snd g₁ v) (pullback.fst g₁ v) v g₁ := (IsPullback.of_hasPullback g₁ v).flip
      let g₃ := pullback.fst g₁ v ≫ g₂
      have := hv'.quarrable g₃
      have h₂ : IsPullback (pullback.snd g₃ v) (pullback.fst g₃ v) v g₃ := (IsPullback.of_hasPullback g₃ v).flip
      have := hv'.epi h₁
      have := hv'.epi h₂
      rw [← cancel_epi (pullback.fst g₁ v), ← cancel_epi (pullback.fst g₃ v)]
      have e₁ : pullback.fst g₃ v ≫ pullback.fst g₁ v ≫ g₁ ≫ d =
          (pullback.fst g₃ v ≫ pullback.snd g₁ v) ≫ e := by
        rw [← hd, Category.assoc, reassoc_of% h₁.w]
      have e₂ : pullback.fst g₃ v ≫ pullback.fst g₁ v ≫ g₂ ≫ d = pullback.snd g₃ v ≫ e := by
        rw [← hd, reassoc_of% h₂.w]
        simp [g₃]
      rw [e₁, e₂]
      refine he _ _ ?_
      rw [Category.assoc, reassoc_of% h₁.w, reassoc_of% h₂.w, h]
      simp [g₃]
    refine ⟨EffectiveEpi.desc u d fun g₁ g₂ h ↦ hd' g₁ g₂ h, ?_, fun m hm ↦ ?_⟩
    · change (v ≫ u) ≫ _ = e
      rw [Category.assoc, EffectiveEpi.fac, hd]
    · rw [← cancel_epi u, ← cancel_epi v, EffectiveEpi.fac, hd, ← hm, Category.assoc]

/-- IV.1.8, first half: a composite of universal effective epimorphisms is one. -/
theorem IsUniversalEffectiveEpi.comp (hv : IsUniversalEffectiveEpi v) (hu : IsUniversalEffectiveEpi u) :
    IsUniversalEffectiveEpi (v ≫ u) := by
  rw [isUniversalEffectiveEpi_iff (hv.quarrable.comp hu.quarrable)]
  refine (Sheaf.canonicalTopology C).transitive ((isUniversalEffectiveEpi_iff hu.quarrable).mp hu) _ ?_
  rintro Y _ ⟨e, rfl⟩
  refine (Sheaf.canonicalTopology C).superset_covering ?_
    ((Sheaf.canonicalTopology C).pullback_stable e ((isUniversalEffectiveEpi_iff hv.quarrable).mp hv))
  rintro Z g ⟨e', he'⟩
  exact ⟨e', by rw [reassoc_of% he']⟩

/-- IV.1.8, second half: if `v ≫ u` is a universal effective epimorphism and all fibre products of `u` exist,
then `u` is a universal effective epimorphism. -/
theorem IsUniversalEffectiveEpi.of_comp (h : IsUniversalEffectiveEpi (v ≫ u)) (hu : Quarrable u) :
    IsUniversalEffectiveEpi u := by
  rw [isUniversalEffectiveEpi_iff hu]
  refine (Sheaf.canonicalTopology C).superset_covering ?_ ((isUniversalEffectiveEpi_iff h.quarrable).mp h)
  rintro Z _ ⟨e, rfl⟩
  exact ⟨e ≫ v, by simp⟩

/-- Used for IV.1.11: if `v ≫ u` is both an effective epimorphism and a universal epimorphism, and all fibre
products of `u` exist, then `u` is an effective epimorphism. -/
theorem IsEffectiveEpi.of_comp (h : IsEffectiveEpi (v ≫ u)) (h' : IsUniversalEpi (v ≫ u)) (hu : Quarrable u) :
    IsEffectiveEpi u where
  hasPullback := hu u
  effectiveEpi := by
    have := h.effectiveEpi
    have hepi : Epi u := (h'.of_comp hu).epi'
    refine effectiveEpi_of_existsUnique _ fun W x hx ↦ ?_
    let y := EffectiveEpi.desc (v ≫ u) (v ≫ x) fun g₁ g₂ hg ↦ by
      rw [← Category.assoc, ← Category.assoc]
      exact hx _ _ (by simpa using hg)
    have hy : (v ≫ u) ≫ y = v ≫ x := EffectiveEpi.fac _ _ _
    have hyx : u ≫ y = x := by
      have := h'.quarrable u
      have hp : IsPullback (pullback.snd u (v ≫ u)) (pullback.fst u (v ≫ u)) (v ≫ u) u :=
        (IsPullback.of_hasPullback u (v ≫ u)).flip
      have := h'.epi hp
      rw [← cancel_epi (pullback.fst u (v ≫ u)), ← reassoc_of% hp.w, ← Category.assoc v u, hy,
        ← Category.assoc]
      exact hx _ _ (by rw [Category.assoc, hp.w])
    exact ⟨y, hyx, fun m hm ↦ by rw [← cancel_epi u, hyx]; exact hm⟩

end Composition

section BaseChange

variable {T S T' S' : C} {u : T ⟶ S} {t : T' ⟶ T} {s : S' ⟶ S} {u' : T' ⟶ S'}

/-- IV.1.10: let `s : S' ⟶ S` be a universal effective epimorphism, and `u : T ⟶ S` a morphism whose fibre
products all exist. Then `u` is a universal effective epimorphism iff its base change `u'` is. -/
theorem isUniversalEffectiveEpi_iff_of_isPullback (hp : IsPullback t u' u s) (hs : IsUniversalEffectiveEpi s)
    (hu : Quarrable u) : IsUniversalEffectiveEpi u ↔ IsUniversalEffectiveEpi u' := by
  refine ⟨fun h ↦ h.of_isPullback hp, fun h ↦ ?_⟩
  have := h.comp hs
  rw [← hp.w] at this
  exact this.of_comp hu

/-- IV.1.11, for universal epimorphisms. -/
theorem isUniversalEpi_iff_of_isPullback (hp : IsPullback t u' u s) (hs : IsUniversalEpi s)
    (hu : Quarrable u) : IsUniversalEpi u ↔ IsUniversalEpi u' := by
  refine ⟨fun h ↦ h.of_isPullback hp, fun h ↦ ?_⟩
  have := h.comp hs
  rw [← hp.w] at this
  exact this.of_comp hu

/-- IV.1.11, for "universal and effective epimorphism": if `s` and the base change `u'` are effective
epimorphisms and universal epimorphisms, then so is `u`. (Only this direction, which is the one that SGA
proves.) -/
theorem isEffectiveEpi_of_isPullback (hp : IsPullback t u' u s) (hs : IsEffectiveEpi s) (hs' : IsUniversalEpi s)
    (hu : Quarrable u) (h : IsEffectiveEpi u') (h' : IsUniversalEpi u') : IsEffectiveEpi u ∧ IsUniversalEpi u := by
  have h₁ := h.comp hs h'
  have h₂ := h'.comp hs'
  rw [← hp.w] at h₁ h₂
  exact ⟨h₁.of_comp h₂ hu, h₂.of_comp hu⟩

/-- IV.1.11, for epimorphisms: if `s` and `u'` are epimorphisms, then `u` is one. -/
theorem epi_of_isPullback (hp : IsPullback t u' u s) [Epi s] [Epi u'] : Epi u := by
  have : Epi (t ≫ u) := by rw [hp.w]; infer_instance
  exact epi_of_epi t u

end BaseChange

section Products

variable {X Y X' Y' : C} {u : X ⟶ Y} {u' : X' ⟶ Y'}

/-- The argument for IV.1.5, 1.9 and 3.4.1 (a'): let `P` be a property of morphisms that is stable under base
change and composition. If `u`, `u'` have it, all their fibre products exist, and `Y × Y'` exists, then
`X × X'` exists and `u × u'` has the property. -/
theorem exists_prod_map_of_property (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] (hu : P u) (hu' : P u') (hq : Quarrable u) (hq' : Quarrable u')
    {c : BinaryFan Y Y'} (hc : IsLimit c) :
    ∃ (d : BinaryFan X X') (_ : IsLimit d) (w : d.pt ⟶ c.pt),
      w ≫ c.fst = d.fst ≫ u ∧ w ≫ c.snd = d.snd ≫ u' ∧ P w := by
  have := hq c.fst
  let p := pullback.fst c.fst u
  have h₁ : IsPullback (pullback.snd c.fst u) p u c.fst := (IsPullback.of_hasPullback c.fst u).flip
  have := hq' (p ≫ c.snd)
  let q := pullback.fst (p ≫ c.snd) u'
  have h₂ : IsPullback (pullback.snd (p ≫ c.snd) u') q u' (p ≫ c.snd) :=
    (IsPullback.of_hasPullback (p ≫ c.snd) u').flip
  refine ⟨BinaryFan.mk (q ≫ pullback.snd c.fst u) (pullback.snd (p ≫ c.snd) u'),
    BinaryFan.IsLimit.mk _ (fun {Z} a b ↦ h₂.lift b (h₁.lift a (BinaryFan.IsLimit.lift' hc (a ≫ u) (b ≫ u')).1
      (BinaryFan.IsLimit.lift' hc (a ≫ u) (b ≫ u')).2.1.symm) ?_) ?_ ?_ ?_, q ≫ p, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₁.lift_snd, (BinaryFan.IsLimit.lift' hc (a ≫ u) (b ≫ u')).2.2]
  · intro Z a b
    simp only [BinaryFan.mk_fst]
    rw [← Category.assoc, h₂.lift_snd, h₁.lift_fst]
  · intro Z a b
    simp only [BinaryFan.mk_snd]
    rw [h₂.lift_fst]
  · intro Z a b m hm₁ hm₂
    simp only [BinaryFan.mk_fst, BinaryFan.mk_snd] at hm₁ hm₂
    refine h₂.hom_ext (by rw [hm₂, h₂.lift_fst]) ?_
    rw [h₂.lift_snd]
    refine h₁.hom_ext (by rw [h₁.lift_fst, Category.assoc, hm₁]) ?_
    rw [h₁.lift_snd]
    refine BinaryFan.IsLimit.hom_ext hc ?_ ?_
    · rw [(BinaryFan.IsLimit.lift' hc (a ≫ u) (b ≫ u')).2.1, Category.assoc, Category.assoc, ← h₁.w, ← hm₁]
      simp only [Category.assoc]
    · rw [(BinaryFan.IsLimit.lift' hc (a ≫ u) (b ≫ u')).2.2, Category.assoc, Category.assoc, ← h₂.w, ← hm₂]
      simp only [Category.assoc]
  · simp only [BinaryFan.mk_fst, Category.assoc]
    rw [h₁.w]
  · simp only [BinaryFan.mk_snd, Category.assoc]
    rw [h₂.w]
  · exact P.comp_mem _ _ (P.of_isPullback h₂ hu') (P.of_isPullback h₁ hu)

/-- The property "universal epimorphism" of morphisms. -/
def universalEpis (C : Type u) [Category.{v} C] : MorphismProperty C := fun _ _ u ↦ IsUniversalEpi u

/-- IV.3.4.2: the property `M₀`, "universal effective epimorphism". -/
def universalEffectiveEpis (C : Type u) [Category.{v} C] : MorphismProperty C := fun _ _ u ↦ IsUniversalEffectiveEpi u

instance : (universalEpis C).IsStableUnderBaseChange := ⟨fun hp h ↦ h.of_isPullback hp⟩

instance : (universalEpis C).IsStableUnderComposition := ⟨fun _ _ hu hv ↦ hu.comp hv⟩

instance : (universalEffectiveEpis C).IsStableUnderBaseChange := ⟨fun hp h ↦ h.of_isPullback hp⟩

instance : (universalEffectiveEpis C).IsStableUnderComposition := ⟨fun _ _ hu hv ↦ hu.comp hv⟩

/-- IV.1.5: the product of two universal epimorphisms `u`, `u'` exists if `Y × Y'` exists, and is a universal
epimorphism. -/
theorem IsUniversalEpi.exists_prod_map (hu : IsUniversalEpi u) (hu' : IsUniversalEpi u') {c : BinaryFan Y Y'}
    (hc : IsLimit c) : ∃ (d : BinaryFan X X') (_ : IsLimit d) (w : d.pt ⟶ c.pt),
      w ≫ c.fst = d.fst ≫ u ∧ w ≫ c.snd = d.snd ≫ u' ∧ IsUniversalEpi w :=
  exists_prod_map_of_property (universalEpis C) hu hu' hu.quarrable hu'.quarrable hc

/-- IV.1.9: the product of two universal effective epimorphisms `u`, `u'` exists if `Y × Y'` exists, and is a
universal effective epimorphism. -/
theorem IsUniversalEffectiveEpi.exists_prod_map (hu : IsUniversalEffectiveEpi u)
    (hu' : IsUniversalEffectiveEpi u') {c : BinaryFan Y Y'} (hc : IsLimit c) :
    ∃ (d : BinaryFan X X') (_ : IsLimit d) (w : d.pt ⟶ c.pt),
      w ≫ c.fst = d.fst ≫ u ∧ w ≫ c.snd = d.snd ≫ u' ∧ IsUniversalEffectiveEpi w :=
  exists_prod_map_of_property (universalEffectiveEpis C) hu hu' hu.quarrable hu'.quarrable hc

end Products

section Sections

variable {T S : C} (u : T ⟶ S) [IsSplitEpi u]

/-- IV.1.12, the strengthened form: if `u` has a section, then `F(S) ⟶ F(T) ⇉ F(T ×_S T)` is exact for every
presheaf `F`. -/
theorem existsUnique_map_eq_of_isSplitEpi [HasPullback u u] (F : Cᵒᵖ ⥤ Type*) (x : F.obj (.op T))
    (hx : F.map (pullback.fst u u).op x = F.map (pullback.snd u u).op x) :
    ∃! y : F.obj (.op S), F.map u.op y = x := by
  refine ⟨F.map (section_ u).op x, ?_, fun y hy ↦ ?_⟩
  · let l : T ⟶ pullback u u := pullback.lift (u ≫ section_ u) (𝟙 T) (by simp)
    have e₁ : l ≫ pullback.fst u u = u ≫ section_ u := pullback.lift_fst _ _ _
    have e₂ : l ≫ pullback.snd u u = 𝟙 T := pullback.lift_snd _ _ _
    have := congrArg (F.map l.op) hx
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← F.map_comp, ← op_comp,
      ← op_comp, e₁, e₂, op_comp, F.map_comp, ConcreteCategory.comp_apply, op_id, F.map_id] at this
    exact this
  · simp only at hy
    rw [← hy, ← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, IsSplitEpi.id, op_id, F.map_id]
    rfl

/-- IV.1.12: a morphism with a section is an effective epimorphism if `T ×_S T` exists. -/
theorem isEffectiveEpi_of_isSplitEpi [HasPullback u u] : IsEffectiveEpi u := ⟨inferInstance, inferInstance⟩

/-- IV.1.12: a morphism with a section is a universal effective epimorphism if all its fibre products exist. -/
theorem isUniversalEffectiveEpi_of_isSplitEpi (h : Quarrable u) : IsUniversalEffectiveEpi u where
  quarrable := h
  effectiveEpi T' S' t s u' hp := by
    have : IsSplitEpi u' := ⟨⟨⟨hp.lift (s ≫ section_ u) (𝟙 S') (by simp), hp.lift_snd _ _ _⟩⟩⟩
    infer_instance

end Sections

section Slices

variable {S : C} {X Y : Over S} (u : X ⟶ Y)

/-- IV.1.6: fibre products of a morphism of `C_{/S}` exist iff those of the morphism of `C` exist. -/
theorem quarrable_left_iff : Quarrable u.left ↔ Quarrable u := by
  constructor
  · refine fun h ↦ ⟨fun W w ↦ ?_⟩
    have := h w.left
    have hb : pullback.snd w.left u.left ≫ X.hom = pullback.fst w.left u.left ≫ W.hom := by
      rw [← Over.w u, ← reassoc_of% (pullback.condition (f := w.left) (g := u.left)), Over.w w]
    let P : Over S := Over.mk (pullback.fst w.left u.left ≫ W.hom)
    let a : P ⟶ W := Over.homMk (pullback.fst w.left u.left) rfl
    let b : P ⟶ X := Over.homMk (pullback.snd w.left u.left) hb
    have hp : IsPullback ((Over.forget S).map a) ((Over.forget S).map b) ((Over.forget S).map w)
        ((Over.forget S).map u) := IsPullback.of_hasPullback w.left u.left
    exact (IsPullback.of_map (Over.forget S) (by ext; exact pullback.condition) hp).hasPullback
  · refine fun h ↦ ⟨fun W w ↦ ?_⟩
    let w' : Over.mk (w ≫ Y.hom) ⟶ Y := Over.homMk w rfl
    have := h w'
    have hsnd (s : PullbackCone w u.left) : s.snd ≫ X.hom = s.fst ≫ w ≫ Y.hom := by
      rw [← Over.w u, ← reassoc_of% s.condition]
    let l (s : PullbackCone w u.left) : Over.mk (s.fst ≫ w ≫ Y.hom) ⟶ pullback w' u :=
      pullback.lift (Over.homMk s.fst rfl) (Over.homMk s.snd (hsnd s)) (by ext; exact s.condition)
    have hw : (pullback.fst w' u).left ≫ w = (pullback.snd w' u).left ≫ u.left :=
      congrArg Over.Hom.left (pullback.condition (f := w') (g := u))
    refine IsPullback.hasPullback (fst := (pullback.fst w' u).left) (snd := (pullback.snd w' u).left)
      ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ (l s).left) ?_ ?_ ?_⟩⟩
    · intro s
      exact congrArg Over.Hom.left (pullback.lift_fst (f := w') (g := u) _ _ _)
    · intro s
      exact congrArg Over.Hom.left (pullback.lift_snd (f := w') (g := u) _ _ _)
    · intro s m h₁ h₂
      let m' : Over.mk (s.fst ≫ w ≫ Y.hom) ⟶ pullback w' u := Over.homMk m (by
        rw [← Over.w (pullback.fst w' u)]
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (w ≫ Y.hom)) h₁))
      refine congrArg Over.Hom.left (?_ : m' = l s)
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst]; ext; exact h₁
      · rw [pullback.lift_snd]; ext; exact h₂

/-- IV.1.6, sufficiency: if `u` is an epimorphism in `C`, it is one in `C_{/S}`. -/
theorem epi_of_epi_left [Epi u.left] : Epi u := Over.epi_of_epi_left u

/-- A morphism of `C` into `Z` is the same as a morphism of `C_{/S}` into `S × Z`. -/
lemma exists_toProd {Z : C} {c : BinaryFan S Z} (hc : IsLimit c) {W : Over S} (e : W.left ⟶ Z) :
    ∃ e' : W ⟶ Over.mk c.fst, e'.left ≫ c.snd = e :=
  ⟨Over.homMk (BinaryFan.IsLimit.lift' hc W.hom e).1 (BinaryFan.IsLimit.lift' hc W.hom e).2.1,
    (BinaryFan.IsLimit.lift' hc W.hom e).2.2⟩

lemma toProd_ext {Z : C} {c : BinaryFan S Z} (hc : IsLimit c) {W : Over S} {a b : W ⟶ Over.mk c.fst}
    (h : a.left ≫ c.snd = b.left ≫ c.snd) : a = b := by
  ext
  refine BinaryFan.IsLimit.hom_ext hc ?_ h
  exact (Over.w a).trans (Over.w b).symm

/-- IV.1.6, necessity: if `S` has products with all objects, an epimorphism of `C_{/S}` is an epimorphism of
`C`. -/
theorem epi_left_of_epi (hS : ∀ Z : C, HasBinaryProduct S Z) [Epi u] : Epi u.left := by
  refine ⟨fun {Z} a b h ↦ ?_⟩
  have := hS Z
  obtain ⟨a', rfl⟩ := exists_toProd (prodIsProd S Z) a
  obtain ⟨b', rfl⟩ := exists_toProd (prodIsProd S Z) b
  have : u ≫ a' = u ≫ b' := toProd_ext (prodIsProd S Z) (by simpa using h)
  rw [cancel_epi] at this
  rw [this]

/-- IV.1.6, sufficiency, for mathlib's effective epimorphisms. -/
theorem effectiveEpi_of_effectiveEpi_left [EffectiveEpi u.left] : EffectiveEpi u := by
  refine effectiveEpi_of_existsUnique _ fun W e he ↦ ?_
  have hd {Z : C} (g₁ g₂ : Z ⟶ X.left) (h : g₁ ≫ u.left = g₂ ≫ u.left) : g₁ ≫ e.left = g₂ ≫ e.left := by
    have := he (Z := Over.mk (g₁ ≫ X.hom)) (Over.homMk g₁) (Over.homMk g₂ (by
      simp only [Over.mk_hom, ← Over.w u]
      rw [reassoc_of% h])) (by ext; exact h)
    exact congrArg CommaMorphism.left this
  let d := EffectiveEpi.desc u.left e.left hd
  have hd' : u.left ≫ d = e.left := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk d ?_, by ext; exact hd', fun m hm ↦ ?_⟩
  · rw [← cancel_epi u.left, reassoc_of% hd', Over.w, Over.w]
  · ext
    rw [← cancel_epi u.left]
    simp only [Over.homMk_left, hd', ← hm, Over.comp_left]

/-- IV.1.6, necessity, for mathlib's effective epimorphisms. -/
theorem effectiveEpi_left_of_effectiveEpi (hS : ∀ Z : C, HasBinaryProduct S Z) [EffectiveEpi u] :
    EffectiveEpi u.left := by
  have := epi_left_of_epi u hS
  refine effectiveEpi_of_existsUnique _ fun Z e he ↦ ?_
  have := hS Z
  obtain ⟨e', rfl⟩ := exists_toProd (prodIsProd S Z) e
  let d := EffectiveEpi.desc u e' fun g₁ g₂ h ↦ toProd_ext (prodIsProd S Z) (by
    simpa using he g₁.left g₂.left (by rw [← Over.comp_left, h, Over.comp_left]))
  have hd : u ≫ d = e' := EffectiveEpi.fac _ _ _
  refine ⟨d.left ≫ prod.snd, ?_, fun m hm ↦ ?_⟩
  · simp only [← hd, Over.comp_left, Category.assoc]
    rfl
  · rw [← cancel_epi u.left]
    refine hm.trans ?_
    simp only [← hd, Over.comp_left, Category.assoc]
    rfl

/-- IV.1.6: for effective epimorphisms, if `S` has products with all objects. -/
theorem isEffectiveEpi_left_iff (hS : ∀ Z : C, HasBinaryProduct S Z) (h : Quarrable u) :
    IsEffectiveEpi u.left ↔ IsEffectiveEpi u :=
  ⟨fun H ↦ ⟨h u, have := H.effectiveEpi; effectiveEpi_of_effectiveEpi_left u⟩,
    fun H ↦ ⟨(quarrable_left_iff u).mpr h u.left, have := H.effectiveEpi; effectiveEpi_left_of_effectiveEpi u hS⟩⟩

lemma isPullback_left {X' Y' : Over S} {u : X ⟶ Y} {t : X' ⟶ X} {s : Y' ⟶ Y} {u' : X' ⟶ Y'}
    (hu : Quarrable u) (hp : IsPullback t u' u s) : IsPullback t.left u'.left u.left s.left := by
  have := ((quarrable_left_iff u).mpr hu).hasPullback s.left
  exact hp.map (Over.forget S)

lemma exists_isPullback_left {X Y : Over S} {u : X ⟶ Y} {X' Y' : C} {t : X' ⟶ X.left} {s : Y' ⟶ Y.left}
    {u' : X' ⟶ Y'} (hp : IsPullback t u' u.left s) :
    ∃ (t₁ : Over.mk (t ≫ X.hom) ⟶ X) (s₁ : Over.mk (s ≫ Y.hom) ⟶ Y)
      (u₁ : Over.mk (t ≫ X.hom) ⟶ Over.mk (s ≫ Y.hom)), u₁.left = u' ∧ IsPullback t₁ u₁ u s₁ := by
  refine ⟨Over.homMk t, Over.homMk s, Over.homMk u' ?_, rfl, ?_⟩
  · simp only [Over.mk_hom, ← Over.w u]
    rw [reassoc_of% hp.w]
  · refine IsPullback.of_map (Over.forget S) ?_ hp
    ext
    exact hp.w

/-- IV.1.6, for universal epimorphisms: sufficiency always, necessity if `S` has products with all objects. -/
theorem isUniversalEpi_left_iff (hS : ∀ Z : C, HasBinaryProduct S Z) :
    IsUniversalEpi u.left ↔ IsUniversalEpi u := by
  constructor
  · refine fun h ↦ ⟨(quarrable_left_iff u).mp h.quarrable, fun X' Y' t s u' hp ↦ ?_⟩
    have := h.epi (isPullback_left ((quarrable_left_iff u).mp h.quarrable) hp)
    exact epi_of_epi_left u'
  · refine fun h ↦ ⟨(quarrable_left_iff u).mpr h.quarrable, fun X' Y' t s u' hp ↦ ?_⟩
    obtain ⟨t₁, s₁, u₁, rfl, hp₁⟩ := exists_isPullback_left hp
    have := h.epi hp₁
    exact epi_left_of_epi u₁ hS

/-- IV.1.6, for universal effective epimorphisms: sufficiency. -/
theorem isUniversalEffectiveEpi_of_left (h : IsUniversalEffectiveEpi u.left) : IsUniversalEffectiveEpi u := by
  refine ⟨(quarrable_left_iff u).mp h.quarrable, fun X' Y' t s u' hp ↦ ?_⟩
  have := h.effectiveEpi (isPullback_left ((quarrable_left_iff u).mp h.quarrable) hp)
  exact effectiveEpi_of_effectiveEpi_left u'

/-- IV.1.6, for universal effective epimorphisms, if `S` has products with all objects. -/
theorem isUniversalEffectiveEpi_left_iff (hS : ∀ Z : C, HasBinaryProduct S Z) :
    IsUniversalEffectiveEpi u.left ↔ IsUniversalEffectiveEpi u := by
  refine ⟨isUniversalEffectiveEpi_of_left u, fun h ↦ ⟨(quarrable_left_iff u).mpr h.quarrable,
    fun X' Y' t s u' hp ↦ ?_⟩⟩
  obtain ⟨t₁, s₁, u₁, rfl, hp₁⟩ := exists_isPullback_left hp
  have := h.effectiveEpi hp₁
  exact effectiveEpi_left_of_effectiveEpi u₁ hS

end Slices

end SGA.SGA3.ExposeIV
