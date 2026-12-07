/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.EquivalenceRelation
import SGA.SGA4.ExposeVI.QuasiCompactInTopos

/-!
# SGA 4, Exposé VI, 1.9–1.20 and 1.25.1: rules for quasi-compact and coherent arrows in a topos

* 1.9.2, 1.9.3: arrows of `E/S`; constructible objects.
* 1.10, 1.11, 1.12: tests on coverings and sums.
* 1.14 (ii), 1.15–1.19: quasi-separated and coherent objects.
* 1.20.2: quasi-separated objects of `E/S`. 1.25.1: direct factors.

`E` is a topos, as a category (`IsTopos E`). "`E` has a generating class `P` of quasi-compact
objects" is given by `hP : P.IsSeparating` and `hqc : P ≤ quasiCompact E`.
-/

universe w u u'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeVI.Topos

open ExposeIV

variable {E : Type u} [Category.{w} E] [IsTopos E]

section Over

theorem isPullback_left {S : E} {P X Y Z : Over S} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) : IsPullback a.left b.left f.left g.left :=
  h.map (Over.forget S)

/-- VI.1.9.2, quasi-compact arrows: an arrow of `E/S` is quasi-compact if and only if it is
quasi-compact in `E`. -/
theorem quasiCompactArrow_over_iff {S : E} {X Y : Over S} (f : X ⟶ Y) :
    quasiCompactArrow (Over S) f ↔ quasiCompactArrow E f.left := by
  constructor
  · intro h T g hT
    let g' : Over.mk (g ≫ Y.hom) ⟶ Y := Over.homMk g
    have h₁ := h g' ((isQuasiCompact_over_iff _).2 hT)
    exact IsQuasiCompact.of_iso (isPullback_left (IsPullback.of_hasPullback f g')).isoPullback
      ((isQuasiCompact_over_iff _).1 h₁)
  · intro h T g hT
    exact (isQuasiCompact_over_iff _).2 (IsQuasiCompact.of_iso
      (isPullback_left (IsPullback.of_hasPullback f g)).isoPullback.symm
      (h g.left ((isQuasiCompact_over_iff _).1 hT)))

/-- VI.1.9.2, quasi-separated arrows. -/
theorem quasiSeparatedArrow_over_iff {S : E} {X Y : Over S} (f : X ⟶ Y) :
    quasiSeparatedArrow (Over S) f ↔ quasiSeparatedArrow E f.left := by
  have h := isPullback_left (IsPullback.of_hasPullback f f)
  have e : (pullback.diagonal f).left ≫ h.isoPullback.hom = pullback.diagonal f.left := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, h.isoPullback_hom_fst, pullback.diagonal_fst, ← Over.comp_left,
        pullback.diagonal_fst, Over.id_left]
    · rw [Category.assoc, h.isoPullback_hom_snd, pullback.diagonal_snd, ← Over.comp_left,
        pullback.diagonal_snd, Over.id_left]
  change quasiCompactArrow (Over S) (pullback.diagonal f) ↔
    quasiCompactArrow E (pullback.diagonal f.left)
  rw [quasiCompactArrow_over_iff, ← e]
  exact (MorphismProperty.cancel_right_of_respectsIso (quasiCompactArrow E) _ _).symm

/-- VI.1.9.2, coherent arrows. -/
theorem coherentArrow_over_iff {S : E} {X Y : Over S} (f : X ⟶ Y) :
    coherentArrow (Over S) f ↔ coherentArrow E f.left :=
  and_congr (quasiCompactArrow_over_iff f) (quasiSeparatedArrow_over_iff f)

/-- VI.1.20.2: an object of `E/S` is quasi-separated in `E/S` if and only if it is quasi-separated
in `E`. -/
theorem isQuasiSeparated_over_iff {S : E} (X : Over S) :
    IsQuasiSeparated X ↔ IsQuasiSeparated X.left := by
  constructor
  · intro h T f hT
    let f' : Over.mk (f ≫ X.hom) ⟶ X := Over.homMk f
    exact (quasiCompactArrow_over_iff f').1 (h f' ((isQuasiCompact_over_iff _).2 hT))
  · intro h T f hT
    exact (quasiCompactArrow_over_iff f).2 (h f.left ((isQuasiCompact_over_iff _).1 hT))

/-- VI.1.20.2: `X` is quasi-separated if and only if the final object of `E/X` is, that is, if and
only if the product in `E/X` of two quasi-compact objects is quasi-compact. -/
theorem isQuasiSeparated_iff_over (X : E) : IsQuasiSeparated X ↔ IsQuasiSeparated (Over.mk (𝟙 X)) :=
  (isQuasiSeparated_over_iff (Over.mk (𝟙 X))).symm

theorem isCoherent_over_iff {S : E} (X : Over S) : IsCoherent X ↔ IsCoherent X.left :=
  and_congr (isQuasiCompact_over_iff X) (isQuasiSeparated_over_iff X)

theorem isCoherent_iff_over (X : E) : IsCoherent X ↔ IsCoherent (Over.mk (𝟙 X)) :=
  (isCoherent_over_iff (Over.mk (𝟙 X))).symm

end Over

section Constructible

/-- VI.1.9.3: every arrow between constructible objects is coherent. -/
theorem coherentArrow_of_isConstructible {X Y : E} (hX : IsConstructible X) (hY : IsConstructible Y)
    (f : X ⟶ Y) : coherentArrow E f :=
  CoherentArrow.of_comp _ f (terminal.from Y) hY.2 (by
    rw [Subsingleton.elim (f ≫ terminal.from Y) (terminal.from X)]
    exact hX)

/-- VI.1.9.3: the final object is constructible. -/
theorem isConstructible_top : IsConstructible (⊤_ E) := by
  rw [IsConstructible, Subsingleton.elim (terminal.from (⊤_ E)) (𝟙 _)]
  exact MorphismProperty.id_mem (coherentArrow E) _

/-- VI.1.9.3: constructible objects are stable under fibre products. With `isConstructible_top` this
gives all finite limits. -/
theorem IsConstructible.pullback {X Y Z : E} (hX : IsConstructible X) (hY : IsConstructible Y)
    (hZ : IsConstructible Z) (f : X ⟶ Z) (g : Y ⟶ Z) : IsConstructible (pullback f g) := by
  have h : coherentArrow E (pullback.snd f g) :=
    MorphismProperty.pullback_snd _ _ (coherentArrow_of_isConstructible hX hZ f)
  rw [IsConstructible, Subsingleton.elim (terminal.from _) (pullback.snd f g ≫ terminal.from Y)]
  exact MorphismProperty.comp_mem _ _ _ h hY

end Constructible

section Equalizers

/-- Let `f : X → Y` be quasi-separated, `a, b : T → X` two arrows over `Y` with `T` quasi-compact,
and `e : Q → T` an equalizer of `a` and `b`. Then `Q` is quasi-compact. -/
theorem isQuasiCompact_of_fork {X Y : E} {f : X ⟶ Y} (hf : quasiSeparatedArrow E f) {T : E}
    (a b : T ⟶ X) (hab : a ≫ f = b ≫ f) (hT : IsQuasiCompact T) {Q : E} (e : Q ⟶ T)
    (he : e ≫ a = e ≫ b) (hu : ∀ ⦃K : E⦄ (t : K ⟶ T), t ≫ a = t ≫ b →
      ∃ l : K ⟶ Q, l ≫ e = t ∧ ∀ l' : K ⟶ Q, l' ≫ e = t → l' = l) : IsQuasiCompact Q := by
  have hl₁ : pullback.lift a b hab ≫ pullback.fst f f = a := pullback.lift_fst _ _ _
  have hl₂ : pullback.lift a b hab ≫ pullback.snd f f = b := pullback.lift_snd _ _ _
  have sq : IsPullback (e ≫ a) e (pullback.diagonal f) (pullback.lift a b hab) := by
    have hw {K : E} (x : K ⟶ X) (t : K ⟶ T)
        (h : x ≫ pullback.diagonal f = t ≫ pullback.lift a b hab) : t ≫ a = x ∧ t ≫ b = x := by
      constructor
      · have := congrArg (fun s => s ≫ pullback.fst f f) h
        simpa [hl₁] using this.symm
      · have := congrArg (fun s => s ≫ pullback.snd f f) h
        simpa [hl₂] using this.symm
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => (hu s.snd ((hw _ _ s.condition).1.trans (hw _ _ s.condition).2.symm)).choose)
      (fun s => ?_) (fun s => ?_) fun s m _ hm => ?_⟩⟩
    · refine pullback.hom_ext ?_ ?_
      · simp [hl₁]
      · simp [hl₂, he]
    · have h := (hu s.snd ((hw _ _ s.condition).1.trans (hw _ _ s.condition).2.symm)).choose_spec.1
      rw [reassoc_of% h]
      exact (hw _ _ s.condition).1
    · exact (hu s.snd ((hw _ _ s.condition).1.trans (hw _ _ s.condition).2.symm)).choose_spec.1
    · exact (hu s.snd ((hw _ _ s.condition).1.trans
        (hw _ _ s.condition).2.symm)).choose_spec.2 m hm
  exact (hf _ hT).of_iso sq.isoPullback.symm

/-- VI.1.7.1: `f : X → Y` is quasi-separated if and only if, for all `a, b : T → X` over `Y` with
`T` quasi-compact, the equalizer of `a` and `b` is quasi-compact. -/
theorem quasiSeparatedArrow_iff {X Y : E} (f : X ⟶ Y) : quasiSeparatedArrow E f ↔
    ∀ ⦃T : E⦄ (a b : T ⟶ X), IsQuasiCompact T → a ≫ f = b ≫ f →
      IsQuasiCompact (equalizer a b) := by
  refine ⟨fun hf T a b hT hab => isQuasiCompact_of_fork hf a b hab hT (equalizer.ι a b)
    (equalizer.condition a b) fun K t ht => ⟨equalizer.lift t ht, equalizer.lift_ι _ _,
      fun l hl => equalizer.hom_ext (hl.trans (equalizer.lift_ι _ _).symm)⟩, fun h T t hT => ?_⟩
  -- the fibre product of the diagonal with `t` is the equalizer of the two parts of `t`
  have h₁ := h (t ≫ pullback.fst f f) (t ≫ pullback.snd f f) hT (by
    rw [Category.assoc, Category.assoc, pullback.condition])
  have hd : pullback.snd (pullback.diagonal f) t ≫ t ≫ pullback.fst f f =
      pullback.snd (pullback.diagonal f) t ≫ t ≫ pullback.snd f f := by
    rw [← pullback.condition_assoc, ← pullback.condition_assoc, pullback.diagonal_fst,
      pullback.diagonal_snd]
  let i : pullback (pullback.diagonal f) t ⟶ equalizer (t ≫ pullback.fst f f)
      (t ≫ pullback.snd f f) := equalizer.lift (pullback.snd _ _) hd
  let j : equalizer (t ≫ pullback.fst f f) (t ≫ pullback.snd f f) ⟶
      pullback (pullback.diagonal f) t := pullback.lift
    (equalizer.ι _ _ ≫ t ≫ pullback.fst f f) (equalizer.ι _ _) (by
      refine pullback.hom_ext ?_ ?_
      · simp
      · simpa using equalizer.condition (t ≫ pullback.fst f f) (t ≫ pullback.snd f f))
  have hm : Mono (pullback.snd (pullback.diagonal f) t) := inferInstance
  refine h₁.of_iso ⟨j, i, equalizer.hom_ext ?_, ?_⟩
  · rw [Category.assoc, equalizer.lift_ι, pullback.lift_snd, Category.id_comp]
  · rw [← cancel_mono (pullback.snd (pullback.diagonal f) t), Category.assoc, pullback.lift_snd,
      equalizer.lift_ι, Category.id_comp]

end Equalizers

section Covering

variable {P : ObjectProperty E} (hP : P.IsSeparating) (hqc : P ≤ quasiCompact E)

include hP hqc

/-- VI.1.10 (ii), quasi-compact arrows: in a topos with a generating class of quasi-compact objects,
an arrow to `Y` is quasi-compact if its base changes to a covering of `Y` are. (The converse is
1.8 (ii).) -/
theorem quasiCompactArrow_of_cover {X Y : E} (f : X ⟶ Y) {ι : Type w} {Y' : ι → E}
    {g : ∀ i, Y' i ⟶ Y} (hg : EpimorphicFamily g)
    (h : ∀ i, quasiCompactArrow E (pullback.snd f (g i))) : quasiCompactArrow E f := by
  intro T t hT
  obtain ⟨κ, _, G, p, hG, hp, hfac⟩ := hT.exists_finite_refinement hP (hg.pullback_snd t)
  refine isQuasiCompact_of_epimorphicFamily _ (hp.pullback_fst (pullback.snd f t)) fun k => ?_
  obtain ⟨i, s, hs⟩ := hfac k
  -- `X ×_Y G k` is a fibre product of `X ×_Y Y' i` with `G k`
  have hw : (s ≫ pullback.fst (g i) t) ≫ g i = p k ≫ t := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs]
  have e : pullback (pullback.snd f t) (p k) ≅
      pullback (pullback.snd f (g i)) (s ≫ pullback.fst (g i) t) :=
    pullbackLeftPullbackSndIso f t (p k) ≪≫ pullback.congrHom rfl hw.symm ≪≫
      (pullbackLeftPullbackSndIso f (g i) (s ≫ pullback.fst (g i) t)).symm
  exact (quasiCompact E).prop_of_iso e.symm (h i _ (hqc _ (hG k)))

/-- VI.1.10 (ii): in a topos with a generating class of quasi-compact objects, an arrow to `Y` is
quasi-compact if and only if its base changes to a covering of `Y` are. -/
theorem quasiCompactArrow_iff_of_cover {X Y : E} (f : X ⟶ Y) {ι : Type w} {Y' : ι → E}
    {g : ∀ i, Y' i ⟶ Y} (hg : EpimorphicFamily g) :
    quasiCompactArrow E f ↔ ∀ i, quasiCompactArrow E (pullback.snd f (g i)) :=
  ⟨fun h _ => MorphismProperty.pullback_snd _ _ h, quasiCompactArrow_of_cover hP hqc f hg⟩

/-- VI.1.10 (ii), quasi-separated arrows. -/
theorem quasiSeparatedArrow_of_cover {X Y : E} (f : X ⟶ Y) {ι : Type w} {Y' : ι → E}
    {g : ∀ i, Y' i ⟶ Y} (hg : EpimorphicFamily g)
    (h : ∀ i, quasiSeparatedArrow E (pullback.snd f (g i))) : quasiSeparatedArrow E f := by
  rw [quasiSeparatedArrow_iff]
  intro T a b hT hab
  obtain ⟨κ, _, G, p, hG, hp, hfac⟩ := hT.exists_finite_refinement hP (hg.pullback_snd (a ≫ f))
  refine isQuasiCompact_of_epimorphicFamily _ (hp.pullback_fst (equalizer.ι a b)) fun k => ?_
  obtain ⟨i, s, hs⟩ := hfac k
  have hw : p k ≫ a ≫ f = (s ≫ pullback.fst (g i) (a ≫ f)) ≫ g i := by
    rw [Category.assoc, pullback.condition, reassoc_of% hs]
  -- the two maps from `G k` to `X ×_Y Y' i`
  let a' : G k ⟶ pullback f (g i) := pullback.lift (p k ≫ a) (s ≫ pullback.fst (g i) (a ≫ f))
    (by rw [Category.assoc, hw])
  let b' : G k ⟶ pullback f (g i) := pullback.lift (p k ≫ b) (s ≫ pullback.fst (g i) (a ≫ f))
    (by rw [Category.assoc, ← hab, hw])
  have ha' : a' ≫ pullback.fst f (g i) = p k ≫ a := pullback.lift_fst _ _ _
  have hb' : b' ≫ pullback.fst f (g i) = p k ≫ b := pullback.lift_fst _ _ _
  have hab' : a' ≫ pullback.snd f (g i) = b' ≫ pullback.snd f (g i) := by
    rw [pullback.lift_snd, pullback.lift_snd]
  refine isQuasiCompact_of_fork (h i) a' b' hab' (hqc _ (hG k))
    (pullback.snd (equalizer.ι a b) (p k)) ?_ fun K t ht => ?_
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, ha', hb', ← pullback.condition_assoc,
        ← pullback.condition_assoc, equalizer.condition]
    · rw [Category.assoc, Category.assoc, hab']
  · have ht' : (t ≫ p k) ≫ a = (t ≫ p k) ≫ b := by
      rw [Category.assoc, Category.assoc, ← ha', ← hb', reassoc_of% ht]
    exact ⟨pullback.lift (equalizer.lift (t ≫ p k) ht') t (equalizer.lift_ι _ _),
      pullback.lift_snd _ _ _, fun l hl => pullback.hom_ext (equalizer.hom_ext (by
        rw [Category.assoc, pullback.condition, reassoc_of% hl, pullback.lift_fst,
          equalizer.lift_ι])) (hl.trans (pullback.lift_snd _ _ _).symm)⟩

/-- VI.1.10 (ii): in a topos with a generating class of quasi-compact objects, an arrow to `Y` is
quasi-separated if and only if its base changes to a covering of `Y` are. -/
theorem quasiSeparatedArrow_iff_of_cover {X Y : E} (f : X ⟶ Y) {ι : Type w} {Y' : ι → E}
    {g : ∀ i, Y' i ⟶ Y} (hg : EpimorphicFamily g) :
    quasiSeparatedArrow E f ↔ ∀ i, quasiSeparatedArrow E (pullback.snd f (g i)) :=
  ⟨fun h _ => MorphismProperty.pullback_snd _ _ h, quasiSeparatedArrow_of_cover hP hqc f hg⟩

/-- VI.1.10 (ii): in a topos with a generating class of quasi-compact objects, an arrow to `Y` is
coherent if and only if its base changes to a covering of `Y` are. -/
theorem coherentArrow_iff_of_cover {X Y : E} (f : X ⟶ Y) {ι : Type w} {Y' : ι → E}
    {g : ∀ i, Y' i ⟶ Y} (hg : EpimorphicFamily g) :
    coherentArrow E f ↔ ∀ i, coherentArrow E (pullback.snd f (g i)) :=
  ⟨fun h _ => MorphismProperty.pullback_snd _ _ h, fun h =>
    ⟨quasiCompactArrow_of_cover hP hqc f hg fun i => (h i).1,
      quasiSeparatedArrow_of_cover hP hqc f hg fun i => (h i).2⟩⟩

/-- VI.1.10 (i): in a topos with a generating class `P` of quasi-compact objects, `f : X → Y` is
quasi-compact if and only if `X ×_Y S` is quasi-compact for all `S → Y` with `S` in `P`. -/
theorem quasiCompactArrow_iff_of_generators {X Y : E} (f : X ⟶ Y) : quasiCompactArrow E f ↔
    ∀ ⦃S⦄ (g : S ⟶ Y), P S → IsQuasiCompact (pullback f g) := by
  refine ⟨fun h S g hS => h g (hqc S hS), fun h T t hT => ?_⟩
  obtain ⟨κ, _, G, p, hG, hp⟩ := hT.exists_finite_cover hP
  refine isQuasiCompact_of_epimorphicFamily _ (hp.pullback_fst (pullback.snd f t)) fun k => ?_
  exact (h (p k ≫ t) (hG k)).of_iso (pullbackLeftPullbackSndIso f t (p k)).symm

omit hP hqc in
/-- VI.1.11 (i): let `f i : X i → Y` be a finite epimorphic family, and `g : Y → Z`. If all `g ∘ f
i` are quasi-compact, so is `g`. -/
theorem quasiCompactArrow_of_comp_cover {Y Z : E} (g : Y ⟶ Z) {ι : Type w} [Finite ι] {X : ι → E}
    {f : ∀ i, X i ⟶ Y} (hf : EpimorphicFamily f) (h : ∀ i, quasiCompactArrow E (f i ≫ g)) :
    quasiCompactArrow E g := fun _ t hT =>
  isQuasiCompact_of_epimorphicFamily _ (hf.pullback_snd (pullback.fst g t)) fun i =>
    (h i t hT).of_iso (pullbackRightPullbackFstIso g t (f i)).symm

/-- VI.1.11 (ii), quasi-separated arrows: let `f i : X i → Y` be an epimorphic family of
quasi-compact arrows, and `g : Y → Z`. If all `g ∘ f i` are quasi-separated, so is `g`. -/
theorem quasiSeparatedArrow_of_comp_cover {Y Z : E} (g : Y ⟶ Z) {ι : Type w} {X : ι → E}
    {f : ∀ i, X i ⟶ Y} (hf : EpimorphicFamily f) (hf' : ∀ i, quasiCompactArrow E (f i))
    (h : ∀ i, quasiSeparatedArrow E (f i ≫ g)) : quasiSeparatedArrow E g := by
  -- the `X i ×_Z Y` cover `Y ×_Z Y`, and the base change of the diagonal is the graph of `f i`
  have hcov := hf.pullback_fst (pullback.fst g g)
  refine quasiCompactArrow_of_cover hP hqc (pullback.diagonal g) hcov fun i => ?_
  let t : pullback (pullback.fst g g) (f i) ⟶ pullback g g := pullback.fst _ _
  let Γ : X i ⟶ pullback (pullback.fst g g) (f i) := pullback.lift (f i ≫ pullback.diagonal g)
    (𝟙 _) (by rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.id_comp])
  have hΓ : Γ ≫ t = f i ≫ pullback.diagonal g := pullback.lift_fst _ _ _
  have hΓ' : Γ ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  have sq : IsPullback Γ (f i) t (pullback.diagonal g) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := pullback.fst g g) (v₁₃ := f i)
      ?_ hΓ (IsPullback.of_hasPullback (pullback.fst g g) (f i)).flip
    rw [hΓ', pullback.diagonal_fst]
    exact IsPullback.id_horiz (f i)
  have hq : quasiSeparatedArrow E (t ≫ pullback.snd g g) :=
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback (pullback.fst g g) (f i)).paste_horiz
      (IsPullback.of_hasPullback g g).flip).flip (h i)
  have hΓq : quasiCompactArrow E Γ := by
    refine QuasiCompactArrow.of_comp _ Γ (t ≫ pullback.snd g g) hq ?_
    rw [reassoc_of% hΓ, pullback.diagonal_snd, Category.comp_id]
    exact hf' i
  have e : sq.flip.isoPullback.hom ≫ pullback.snd (pullback.diagonal g) t = Γ :=
    sq.flip.isoPullback_hom_snd
  rw [← e] at hΓq
  exact (MorphismProperty.cancel_left_of_respectsIso (quasiCompactArrow E) _ _).1 hΓq

/-- VI.1.11 (ii), coherent arrows: let `f i : X i → Y` be a finite epimorphic family of
quasi-compact arrows, and `g : Y → Z`. If all `g ∘ f i` are coherent, so is `g`. -/
theorem coherentArrow_of_comp_cover {Y Z : E} (g : Y ⟶ Z) {ι : Type w} [Finite ι] {X : ι → E}
    {f : ∀ i, X i ⟶ Y} (hf : EpimorphicFamily f) (hf' : ∀ i, quasiCompactArrow E (f i))
    (h : ∀ i, coherentArrow E (f i ≫ g)) : coherentArrow E g :=
  ⟨quasiCompactArrow_of_comp_cover g hf fun i => (h i).1,
    quasiSeparatedArrow_of_comp_cover hP hqc g hf hf' fun i => (h i).2⟩

end Covering

section Sums

variable {ι : Type w} (X : ι → E)

/-- The inclusions of a sum are coherent arrows. -/
theorem coherentArrow_sigma_ι (i : ι) : coherentArrow E (Sigma.ι X i) := by
  have hE := IsTopos.exactness E
  have hmono : Mono (Sigma.ι X i) := by
    have := hE.disjoint X
    exact Mono.ι_of_coproductDisjoint (X := X) i
  refine ⟨fun T t hT => ?_, quasiSeparatedArrow_of_mono _ _⟩
  obtain ⟨hc⟩ := hE.nonempty_isColimit_pullback X t _ _ _
    fun i => IsPullback.of_hasPullback t (Sigma.ι X i)
  have e : T ≅ ∐ fun i => pullback t (Sigma.ι X i) :=
    hc.coconePointUniqueUpToIso (coproductIsCoproduct _)
  exact (((isQuasiCompact_sigma_iff _).1 (hT.of_iso e)).1 i).of_iso (pullbackSymmetry _ _)

/-- VI.1.12, quasi-compact arrows. -/
theorem quasiCompactArrow_desc_iff [Finite ι] {Y : E} (f : ∀ i, X i ⟶ Y) :
    quasiCompactArrow E (Sigma.desc f) ↔ ∀ i, quasiCompactArrow E (f i) := by
  refine ⟨fun h i => ?_, fun h => quasiCompactArrow_of_comp_cover _
    EpimorphicFamily.sigma_ι fun i => by rw [Sigma.ι_desc]; exact h i⟩
  rw [← Sigma.ι_desc f i]
  exact MorphismProperty.comp_mem _ _ _ (coherentArrow_sigma_ι X i).1 h

/-- VI.1.12, quasi-separated arrows; the family may be infinite. -/
theorem quasiSeparatedArrow_desc_iff {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E) {Y : E} (f : ∀ i, X i ⟶ Y) :
    quasiSeparatedArrow E (Sigma.desc f) ↔ ∀ i, quasiSeparatedArrow E (f i) := by
  refine ⟨fun h i => ?_, fun h => quasiSeparatedArrow_of_comp_cover hP hqc _
    EpimorphicFamily.sigma_ι (fun i => (coherentArrow_sigma_ι X i).1) fun i => by
      rw [Sigma.ι_desc]; exact h i⟩
  rw [← Sigma.ι_desc f i]
  exact MorphismProperty.comp_mem _ _ _ (coherentArrow_sigma_ι X i).2 h

/-- VI.1.12, coherent arrows. -/
theorem coherentArrow_desc_iff [Finite ι] {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E) {Y : E} (f : ∀ i, X i ⟶ Y) :
    coherentArrow E (Sigma.desc f) ↔ ∀ i, coherentArrow E (f i) :=
  (and_congr (quasiCompactArrow_desc_iff X f) (quasiSeparatedArrow_desc_iff X hP hqc f)).trans
    forall_and.symm

/-- VI.1.15: a sum is quasi-separated if and only if all its terms are. -/
theorem isQuasiSeparated_sigma_iff : IsQuasiSeparated (∐ X) ↔ ∀ i, IsQuasiSeparated (X i) := by
  have hE := IsTopos.exactness E
  have hmono (i : ι) : Mono (Sigma.ι X i) := by
    have := hE.disjoint X
    exact Mono.ι_of_coproductDisjoint (X := X) i
  refine ⟨fun h i => QuasiSeparatedObject.of_mono (Sigma.ι X i) h, fun h => ?_⟩
  rw [isQuasiSeparated_iff]
  intro S T f g hS hT
  -- cut `S` and `T` into pieces
  have piece {S : E} (f : S ⟶ ∐ X) (hS : IsQuasiCompact S) :
      ∃ s : Set ι, s.Finite ∧ EpimorphicFamily (fun i : s => pullback.fst f (Sigma.ι X i.1)) := by
    exact hS ι _ _ (EpimorphicFamily.pullback_fst (f := Sigma.ι X) EpimorphicFamily.sigma_ι f)
  have hp {S : E} (f : S ⟶ ∐ X) (hS : IsQuasiCompact S) (i : ι) :
      IsQuasiCompact (pullback f (Sigma.ι X i)) :=
    ((coherentArrow_sigma_ι X i).1 f hS).of_iso (pullbackSymmetry _ _)
  obtain ⟨s, hs, hs'⟩ := piece f hS
  obtain ⟨t, ht, ht'⟩ := piece g hT
  have : Finite s := hs
  have : Finite t := ht
  refine isQuasiCompact_of_epimorphicFamily _ (hs'.pullback_map ht' f g) fun k => ?_
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := k
  let A := pullback f (Sigma.ι X i)
  let B := pullback g (Sigma.ι X j)
  let a : A ⟶ X i := pullback.snd _ _
  let b : B ⟶ X j := pullback.snd _ _
  have ha : pullback.fst f (Sigma.ι X i) ≫ f = a ≫ Sigma.ι X i := pullback.condition
  have hb : pullback.fst g (Sigma.ι X j) ≫ g = b ≫ Sigma.ι X j := pullback.condition
  refine IsQuasiCompact.of_iso (pullback.congrHom ha hb).symm ?_
  by_cases hij : i = j
  · subst hij
    have h₁ := (isQuasiSeparated_iff _).1 (h i) a b (hp f hS i) (hp g hT i)
    have sq : IsPullback (pullback.fst a b) (pullback.snd a b) (a ≫ Sigma.ι X i)
        (b ≫ Sigma.ι X i) := by
      refine ⟨⟨by rw [← Category.assoc, pullback.condition, Category.assoc]⟩,
        ⟨PullbackCone.isLimitOfCompMono a b (Sigma.ι X i) _ (pullback.isLimit a b)⟩⟩
    exact h₁.of_iso sq.isoPullback
  · obtain ⟨hI⟩ := hE.nonempty_isInitial_of_ne X hij (pullback.fst _ _ ≫ a)
      (pullback.snd (a ≫ Sigma.ι X i) (b ≫ Sigma.ι X j) ≫ b) (by
        rw [Category.assoc, pullback.condition, Category.assoc])
    exact isQuasiCompact_of_isInitial hI

/-- VI.1.15, coherent case: a sum is coherent if and only if all its terms are coherent and all but
finitely many are initial ("empty"). SGA leaves out the last condition, which is needed by 1.4: in
the topos of sets an infinite set is a sum of points, and it is not quasi-compact. -/
theorem isCoherent_sigma_iff : IsCoherent (∐ X) ↔
    (∀ i, IsCoherent (X i)) ∧ {i | ¬ Nonempty (IsInitial (X i))}.Finite := by
  rw [IsCoherent, isQuasiCompact_sigma_iff, isQuasiSeparated_sigma_iff]
  simp only [IsCoherent, forall_and]
  tauto

end Sums

section Objects

/-- VI.1.14 (i): if `Y` is quasi-separated, every arrow from a quasi-compact object to `Y` is
quasi-compact. -/
theorem IsQuasiSeparated.quasiCompactArrow {X Y : E} (hY : IsQuasiSeparated Y) (f : X ⟶ Y)
    (hX : IsQuasiCompact X) : quasiCompactArrow E f :=
  hY f hX

/-- VI.1.15: a subobject of a quasi-separated object is quasi-separated. -/
theorem IsQuasiSeparated.of_mono {X Y : E} (f : X ⟶ Y) [Mono f] (hY : IsQuasiSeparated Y) :
    IsQuasiSeparated X :=
  QuasiSeparatedObject.of_mono f hY

/-- VI.1.25.1: a direct factor of a coherent object is coherent. -/
theorem IsCoherent.of_retract {X X' : E} (r : Retract X' X) (hX : IsCoherent X) : IsCoherent X' :=
  have : Epi r.r := inferInstance
  have : Mono r.i := inferInstance
  ⟨hX.1.of_epi r.r, hX.2.of_mono r.i⟩

variable {P : ObjectProperty E} (hP : P.IsSeparating) (hqc : P ≤ quasiCompact E)

include hP hqc

/-- VI.1.16: let `Y' i` be a covering of `Y` by coherent objects. Then `f : X → Y` is quasi-compact
if and only if all `X ×_Y Y' i` are quasi-compact objects. -/
theorem quasiCompactArrow_iff_of_coherent_cover {X Y : E} (f : X ⟶ Y) {ι : Type w} {Y' : ι → E}
    {g : ∀ i, Y' i ⟶ Y} (hg : EpimorphicFamily g) (hY : ∀ i, IsCoherent (Y' i)) :
    quasiCompactArrow E f ↔ ∀ i, IsQuasiCompact (pullback f (g i)) :=
  (quasiCompactArrow_iff_of_cover hP hqc f hg).trans
    (forall_congr' fun i => quasiCompactArrow_iff (Q := quasiCompact E) (hY i).1 (hY i).2 _)

/-- VI.1.17: let `g i : Y' i → Y` be a covering by coherent objects. Then `Y` is quasi-separated if
and only if all `g i` are quasi-compact. -/
theorem isQuasiSeparated_iff_of_coherent_cover {Y : E} {ι : Type w} {Y' : ι → E}
    {g : ∀ i, Y' i ⟶ Y} (hg : EpimorphicFamily g) (hY : ∀ i, IsCoherent (Y' i)) :
    IsQuasiSeparated Y ↔ ∀ i, quasiCompactArrow E (g i) := by
  refine ⟨fun h i => h (g i) (hY i).1, fun h T f hT => ?_⟩
  refine (quasiCompactArrow_iff_of_coherent_cover hP hqc f hg hY).2 ?_
  exact fun i => (h i f hT).of_iso (pullbackSymmetry _ _)

/-- VI.1.17, second form: `Y` is quasi-separated if and only if all `Y' i ×_Y Y' j` are
quasi-compact. -/
theorem isQuasiSeparated_iff_of_coherent_cover' {Y : E} {ι : Type w} {Y' : ι → E}
    {g : ∀ i, Y' i ⟶ Y} (hg : EpimorphicFamily g) (hY : ∀ i, IsCoherent (Y' i)) :
    IsQuasiSeparated Y ↔ ∀ i j, IsQuasiCompact (pullback (g i) (g j)) :=
  (isQuasiSeparated_iff_of_coherent_cover hP hqc hg hY).trans
    (forall_congr' fun _ => quasiCompactArrow_iff_of_coherent_cover hP hqc _ hg hY)

/-- VI.1.17, finite covering: `Y` is coherent if and only if all `g i` are quasi-compact. -/
theorem isCoherent_iff_of_coherent_cover {Y : E} {ι : Type w} [Finite ι] {Y' : ι → E}
    {g : ∀ i, Y' i ⟶ Y} (hg : EpimorphicFamily g) (hY : ∀ i, IsCoherent (Y' i)) :
    IsCoherent Y ↔ ∀ i, quasiCompactArrow E (g i) := by
  rw [← isQuasiSeparated_iff_of_coherent_cover hP hqc hg hY]
  exact ⟨fun h => h.2, fun h => ⟨isQuasiCompact_of_epimorphicFamily g hg fun i => (hY i).1, h⟩⟩

/-- VI.1.17, finite covering, second form. -/
theorem isCoherent_iff_of_coherent_cover' {Y : E} {ι : Type w} [Finite ι] {Y' : ι → E}
    {g : ∀ i, Y' i ⟶ Y} (hg : EpimorphicFamily g) (hY : ∀ i, IsCoherent (Y' i)) :
    IsCoherent Y ↔ ∀ i j, IsQuasiCompact (pullback (g i) (g j)) :=
  (isCoherent_iff_of_coherent_cover hP hqc hg hY).trans
    (forall_congr' fun _ => quasiCompactArrow_iff_of_coherent_cover hP hqc _ hg hY)

/-- VI.1.17.1: let `X` be coherent, `R ⇉ X` an equivalence relation and `f : X → Y` the quotient.
Then `Y` is coherent if and only if `f` is quasi-compact, if and only if `R` is quasi-compact. That
`f` is the quotient is said as: `f` is an epimorphism and `R` is its kernel pair. -/
theorem isCoherent_quotient_tfae {X Y R : E} (hX : IsCoherent X) {p₁ p₂ : R ⟶ X} (f : X ⟶ Y)
    [Epi f] (hR : IsKernelPair f p₁ p₂) :
    List.TFAE [IsCoherent Y, quasiCompactArrow E f, IsQuasiCompact R] := by
  have hf : EpimorphicFamily (fun _ : PUnit.{w + 1} => f) := fun _ a b h => (cancel_epi f).1 (h ⟨⟩)
  tfae_have 1 ↔ 2 := (isCoherent_iff_of_coherent_cover hP hqc hf fun _ => hX).trans
    ⟨fun h => h ⟨⟩, fun h _ => h⟩
  tfae_have 1 ↔ 3 := (isCoherent_iff_of_coherent_cover' hP hqc hf fun _ => hX).trans
    ⟨fun h => (h ⟨⟩ ⟨⟩).of_iso hR.isoPullback.symm, fun h _ _ => h.of_iso hR.isoPullback⟩
  tfae_finish

/-- VI.1.18: `Y` is quasi-separated if and only if all arrows `X → Y` with `X` in the generating
class are quasi-compact. -/
theorem isQuasiSeparated_iff_of_generators (Y : E) :
    IsQuasiSeparated Y ↔ ∀ ⦃X⦄ (f : X ⟶ Y), P X → quasiCompactArrow E f := by
  refine ⟨fun h X f hX => h f (hqc X hX), fun h T f hT => ?_⟩
  refine (quasiCompactArrow_iff_of_generators hP hqc f).2 ?_
  exact fun X g hX => (h g hX f hT).of_iso (pullbackSymmetry _ _)

/-- VI.1.19: let `g i : Y' i → Y` be a covering by quasi-compact arrows with all `Y' i`
quasi-separated. Then `Y` is quasi-separated. -/
theorem isQuasiSeparated_of_cover {Y : E} {ι : Type w} {Y' : ι → E} {g : ∀ i, Y' i ⟶ Y}
    (hg : EpimorphicFamily g) (hY : ∀ i, IsQuasiSeparated (Y' i))
    (hg' : ∀ i, quasiCompactArrow E (g i)) : IsQuasiSeparated Y := fun _ f hT =>
  quasiCompactArrow_of_cover hP hqc f hg fun i =>
    hY i _ ((hg' i f hT).of_iso (pullbackSymmetry _ _))

end Objects

end SGA.SGA4.ExposeVI.Topos
