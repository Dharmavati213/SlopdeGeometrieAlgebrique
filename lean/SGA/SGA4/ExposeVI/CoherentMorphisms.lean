/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Comma.Over.Pullback
import SGA.SGA4.ExposeVI.SitesOfCoherentTopoi

/-!
# SGA 4, Exposé VI, 3.1–3.8: coherent morphisms of topoi

A morphism of topoi `f : E' → E` is quasi-compact (quasi-separated, coherent) if `f^*` keeps
quasi-compact objects (quasi-separated objects, both). Since only the functor `f^*` matters, the
notions are defined here for a functor `F : E ⥤ E'`.

* 3.1, 3.1.1, 3.2: definitions, composition, tests on generators.
* 3.4: the morphism `E/X → E/Y` of an arrow `X → Y`. Its inverse image is `Over.pullback f`.
* 3.5, 3.6, 3.7, 3.7.1, 3.8: locally coherent morphisms.

The proofs only use that `F` keeps finite limits and epimorphic families (`IsInverseImage`). This is
SGA's criterion IV 1.7 for an inverse image functor.

For `v : Y' → F(Y)` the functor `Over.post F ⋙ Over.pullback v`, which sends `X → Y` to
`F(X) ×_{F(Y)} Y' → Y'`, is the inverse image of SGA's morphism `f_v : E'/Y' → E/Y`.
-/

universe w u u' u''

open CategoryTheory Limits

namespace SGA.SGA4.ExposeVI.Topos

open ExposeIV

variable {E : Type u} [Category.{w} E] [IsTopos E] {E' : Type u'} [Category.{w} E'] [IsTopos E']
  {E'' : Type u''} [Category.{w} E''] [IsTopos E'']

section Definitions

/-- The condition of IV.1.7 on a functor between topoi: it keeps finite limits and epimorphic
families. -/
structure IsInverseImage (F : E ⥤ E') : Prop where
  preservesFiniteLimits : PreservesFiniteLimits F
  epimorphicFamily : ∀ {ι : Type w} {X : ι → E} {Y : E} {f : ∀ i, X i ⟶ Y}, EpimorphicFamily f →
    EpimorphicFamily fun i => F.map (f i)

omit [IsTopos E] [IsTopos E'] in
/-- The inverse image of a morphism of topoi satisfies the condition of IV.1.7. -/
theorem isInverseImage_of_morphism (f : MorphismOfTopoi E' E) : IsInverseImage f.inverseImage :=
  have : f.inverseImage.IsLeftAdjoint := ⟨_, ⟨f.adj⟩⟩
  ⟨f.preservesFiniteLimits, fun h => h.map _⟩

/-- VI.3.1: `F` is quasi-compact if it keeps quasi-compact objects. -/
def KeepsQuasiCompact (F : E ⥤ E') : Prop := ∀ X, IsQuasiCompact X → IsQuasiCompact (F.obj X)

/-- VI.3.1: `F` is quasi-separated if it keeps quasi-separated objects. -/
def KeepsQuasiSeparated (F : E ⥤ E') : Prop :=
  ∀ X, IsQuasiSeparated X → IsQuasiSeparated (F.obj X)

/-- VI.3.1: `F` is coherent if it is quasi-compact and quasi-separated. -/
def KeepsCoherent (F : E ⥤ E') : Prop := KeepsQuasiCompact F ∧ KeepsQuasiSeparated F

/-- VI.3.1: quasi-compact morphisms of topoi. -/
def IsQuasiCompactMorphism (f : MorphismOfTopoi E' E) : Prop := KeepsQuasiCompact f.inverseImage

/-- VI.3.1: quasi-separated morphisms of topoi. -/
def IsQuasiSeparatedMorphism (f : MorphismOfTopoi E' E) : Prop := KeepsQuasiSeparated f.inverseImage

/-- VI.3.1: coherent morphisms of topoi. -/
def IsCoherentMorphism (f : MorphismOfTopoi E' E) : Prop := KeepsCoherent f.inverseImage

/-- VI.3.1.1: the notions depend only on the isomorphism class of the functor. -/
theorem keeps_of_iso {F G : E ⥤ E'} (e : F ≅ G) :
    (KeepsQuasiCompact F → KeepsQuasiCompact G) ∧
      (KeepsQuasiSeparated F → KeepsQuasiSeparated G) ∧ (KeepsCoherent F → KeepsCoherent G) := by
  have h₁ : KeepsQuasiCompact F → KeepsQuasiCompact G := fun h X hX => (h X hX).of_iso (e.app X)
  have h₂ : KeepsQuasiSeparated F → KeepsQuasiSeparated G :=
    fun h X hX => (h X hX).of_iso (e.app X)
  exact ⟨h₁, h₂, fun h => ⟨h₁ h.1, h₂ h.2⟩⟩

/-- VI.3.1.1: the notions are stable under composition. -/
theorem keeps_comp (F : E ⥤ E') (G : E' ⥤ E'') :
    (KeepsQuasiCompact F → KeepsQuasiCompact G → KeepsQuasiCompact (F ⋙ G)) ∧
      (KeepsQuasiSeparated F → KeepsQuasiSeparated G → KeepsQuasiSeparated (F ⋙ G)) ∧
      (KeepsCoherent F → KeepsCoherent G → KeepsCoherent (F ⋙ G)) :=
  ⟨fun hF hG X hX => hG _ (hF X hX), fun hF hG X hX => hG _ (hF X hX),
    fun hF hG => ⟨fun X hX => hG.1 _ (hF.1 X hX), fun X hX => hG.2 _ (hF.2 X hX)⟩⟩

end Definitions

section Generators

variable {F : E ⥤ E'} (hF : IsInverseImage F) {P : ObjectProperty E} (hP : P.IsSeparating)

include hF hP

/-- VI.3.2, quasi-compact case: it is enough that `F` sends a generating class of quasi-compact
objects to quasi-compact objects. -/
theorem keepsQuasiCompact_iff (hqc : P ≤ quasiCompact E) :
    KeepsQuasiCompact F ↔ ∀ X, P X → IsQuasiCompact (F.obj X) := by
  refine ⟨fun h X hX => h X (hqc X hX), fun h X hX => ?_⟩
  obtain ⟨ι, _, G, g, hG, hg⟩ := hX.exists_finite_cover hP
  exact isQuasiCompact_of_epimorphicFamily _ (hF.epimorphicFamily hg) fun i => h _ (hG i)

/-- VI.3.2, coherent case: suppose that `E'` has a generating class of quasi-compact objects. It is
enough that `F` sends a generating class of coherent objects to coherent objects. -/
theorem keepsCoherent_iff (hcoh : P ≤ coherentObjects E) {P' : ObjectProperty E'}
    (hP' : P'.IsSeparating) (hqc' : P' ≤ quasiCompact E') :
    KeepsCoherent F ↔ ∀ X, P X → IsCoherent (F.obj X) := by
  have := hF.preservesFiniteLimits
  have hqc : P ≤ quasiCompact E := fun X hX => (hcoh X hX).1
  refine ⟨fun h X hX => ⟨h.1 X (hcoh X hX).1, h.2 X (hcoh X hX).2⟩, fun h => ?_⟩
  have h₁ : KeepsQuasiCompact F := (keepsQuasiCompact_iff hF hP hqc).2 fun X hX => (h X hX).1
  refine ⟨h₁, fun X hX => ?_⟩
  obtain ⟨ι, G, g, hG, hg⟩ := exists_epimorphicFamily hP X
  refine (isQuasiSeparated_iff_of_coherent_cover' hP' hqc' (hF.epimorphicFamily hg)
    fun i => h _ (hG i)).2 fun i j => ?_
  have h₂ := (isQuasiSeparated_iff X).1 hX (g i) (g j) (hqc _ (hG i)) (hqc _ (hG j))
  exact (h₁ _ h₂).of_iso ((IsPullback.of_hasPullback (g i) (g j)).map F).isoPullback

end Generators

section Over

/-- VI.3.4, quasi-compact case: the morphism `E/X → E/Y` is quasi-compact if and only if `f : X → Y`
is. -/
theorem keepsQuasiCompact_overPullback_iff {X Y : E} (f : X ⟶ Y) :
    KeepsQuasiCompact (Over.pullback f) ↔ quasiCompactArrow E f := by
  constructor
  · intro h T g hT
    exact ((isQuasiCompact_over_iff _).1 (h (Over.mk g) ((isQuasiCompact_over_iff _).2 hT))).of_iso
      (pullbackSymmetry g f)
  · intro h T hT
    exact (isQuasiCompact_over_iff _).2 (IsQuasiCompact.of_iso (pullbackSymmetry f T.hom)
      (h T.hom ((isQuasiCompact_over_iff _).1 hT)))

/-- VI.3.4, quasi-separated case, in a locally coherent topos. -/
theorem IsLocallyAlgebraic.keepsQuasiSeparated_overPullback_iff (hE : IsLocallyAlgebraic E)
    {X Y : E} (f : X ⟶ Y) : KeepsQuasiSeparated (Over.pullback f) ↔ quasiSeparatedArrow E f := by
  rw [hE.quasiSeparatedArrow_iff]
  constructor
  · intro h T g hT
    exact ((isQuasiSeparated_over_iff _).1
      (h (Over.mk g) ((isQuasiSeparated_over_iff _).2 hT))).of_iso (pullbackSymmetry g f)
  · intro h T hT
    exact (isQuasiSeparated_over_iff _).2 (IsQuasiSeparated.of_iso (pullbackSymmetry f T.hom)
      (h T.hom ((isQuasiSeparated_over_iff _).1 hT)))

/-- VI.3.4, coherent case, in a locally coherent topos. -/
theorem IsLocallyAlgebraic.keepsCoherent_overPullback_iff (hE : IsLocallyAlgebraic E)
    {X Y : E} (f : X ⟶ Y) : KeepsCoherent (Over.pullback f) ↔ coherentArrow E f :=
  and_congr (keepsQuasiCompact_overPullback_iff f) (hE.keepsQuasiSeparated_overPullback_iff f)

/-- The functor `f_v^*` from `E/Y` to `E'/Y'`, for `v : Y' → F(Y)`. -/
noncomputable abbrev overInverseImage (F : E ⥤ E') {Y : E} {Y' : E'} (v : Y' ⟶ F.obj Y) :
    Over Y ⥤ Over Y' :=
  Over.post F ⋙ Over.pullback v

theorem keepsQuasiCompact_over_iff (F : E ⥤ E') {Y : E} {Y' : E'} (v : Y' ⟶ F.obj Y) :
    KeepsQuasiCompact (overInverseImage F v) ↔
      ∀ ⦃X : E⦄ (g : X ⟶ Y), IsQuasiCompact X → IsQuasiCompact (pullback (F.map g) v) :=
  ⟨fun h _ g hX => (isQuasiCompact_over_iff _).1 (h (Over.mk g) ((isQuasiCompact_over_iff _).2 hX)),
    fun h X hX => (isQuasiCompact_over_iff _).2 (h X.hom ((isQuasiCompact_over_iff _).1 hX))⟩

theorem keepsQuasiSeparated_over_iff (F : E ⥤ E') {Y : E} {Y' : E'} (v : Y' ⟶ F.obj Y) :
    KeepsQuasiSeparated (overInverseImage F v) ↔
      ∀ ⦃X : E⦄ (g : X ⟶ Y), IsQuasiSeparated X → IsQuasiSeparated (pullback (F.map g) v) :=
  ⟨fun h _ g hX =>
      (isQuasiSeparated_over_iff _).1 (h (Over.mk g) ((isQuasiSeparated_over_iff _).2 hX)),
    fun h X hX => (isQuasiSeparated_over_iff _).2 (h X.hom ((isQuasiSeparated_over_iff _).1 hX))⟩

/-- The map `F(X) ×_{F(Y)} Y' → F(Z) ×_{F(Y)} Y'` of an arrow `X → Z` over `Y`. -/
noncomputable def overInverseImageMap (F : E ⥤ E') {Y : E} {Y' : E'} (v : Y' ⟶ F.obj Y)
    {X Z : Over Y}
    (u : X ⟶ Z) : pullback (F.map X.hom) v ⟶ pullback (F.map Z.hom) v :=
  ((overInverseImage F v).map u).left

omit [IsTopos E] in
/-- The base change of `F(X) → F(Z)` along `F(Z) ×_{F(Y)} Y' → F(Z)` is `F(X) ×_{F(Y)} Y'`. -/
theorem isPullback_overInverseImage (F : E ⥤ E') {Y : E} {Y' : E'} (v : Y' ⟶ F.obj Y) {X Z : Over Y}
    (u : X ⟶ Z) : IsPullback (pullback.fst (F.map X.hom) v) (overInverseImageMap F v u)
      (F.map u.left) (pullback.fst (F.map Z.hom) v) := by
  have hw : overInverseImageMap F v u ≫ pullback.snd (F.map Z.hom) v =
      pullback.snd (F.map X.hom) v := pullback.lift_snd _ _ _
  have hw' : overInverseImageMap F v u ≫ pullback.fst (F.map Z.hom) v =
      pullback.fst (F.map X.hom) v ≫ F.map u.left := pullback.lift_fst _ _ _
  refine IsPullback.of_bot (v₂₁ := pullback.snd (F.map Z.hom) v) (v₂₂ := F.map Z.hom) (h₃₁ := v) ?_
    hw'.symm (IsPullback.of_hasPullback _ _)
  rw [hw, ← F.map_comp, Over.w]
  exact IsPullback.of_hasPullback _ _

omit [IsTopos E] in
theorem isPullback_prod_map [HasBinaryProducts E] [HasTerminal E] {X Z : E} (u : X ⟶ Z) (Y : E) :
    IsPullback (prod.fst : X ⨯ Y ⟶ X) (prod.map u (𝟙 Y)) u (prod.fst : Z ⨯ Y ⟶ Z) := by
  refine IsPullback.of_bot (v₂₁ := prod.snd) (v₂₂ := terminal.from Z) (h₃₁ := terminal.from Y) ?_
    (by simp) (IsPullback.of_hasBinaryProduct' Z Y)
  rw [prod.map_snd, Category.comp_id, Subsingleton.elim (u ≫ terminal.from Z) (terminal.from X)]
  exact IsPullback.of_hasBinaryProduct' X Y

end Over

section LocallyCoherent

/-- VI.3.7, with 3.5 (i): `F` is locally coherent if it keeps quasi-compact arrows. -/
def KeepsQuasiCompactArrows (F : E ⥤ E') : Prop :=
  ∀ ⦃X Y : E⦄ (u : X ⟶ Y), quasiCompactArrow E u → quasiCompactArrow E' (F.map u)

/-- VI.3.7: locally coherent morphisms of topoi. -/
def IsLocallyCoherentMorphism (f : MorphismOfTopoi E' E) : Prop :=
  KeepsQuasiCompactArrows f.inverseImage

/-- VI.3.7.1: "locally coherent" depends only on the isomorphism class. -/
theorem KeepsQuasiCompactArrows.of_iso {F G : E ⥤ E'} (e : F ≅ G) (hF : KeepsQuasiCompactArrows F) :
    KeepsQuasiCompactArrows G := fun X Y u hu => by
  have h : G.map u = e.inv.app X ≫ F.map u ≫ e.hom.app Y := by simp
  rw [h]
  exact (MorphismProperty.cancel_left_of_respectsIso (quasiCompactArrow E') _ _).2
    ((MorphismProperty.cancel_right_of_respectsIso (quasiCompactArrow E') _ _).2 (hF u hu))

/-- VI.3.7.1: "locally coherent" is stable under composition. -/
theorem KeepsQuasiCompactArrows.comp {F : E ⥤ E'} {G : E' ⥤ E''} (hF : KeepsQuasiCompactArrows F)
    (hG : KeepsQuasiCompactArrows G) : KeepsQuasiCompactArrows (F ⋙ G) :=
  fun _ _ u hu => hG _ (hF u hu)

/-- `F` keeps quasi-separated arrows if it keeps quasi-compact ones. -/
theorem KeepsQuasiCompactArrows.quasiSeparated {F : E ⥤ E'} [PreservesFiniteLimits F]
    (hF : KeepsQuasiCompactArrows F) {X Y : E} (u : X ⟶ Y) (hu : quasiSeparatedArrow E u) :
    quasiSeparatedArrow E' (F.map u) := by
  have sq := (IsPullback.of_hasPullback u u).map F
  have e : F.map (pullback.diagonal u) ≫ sq.isoPullback.hom = pullback.diagonal (F.map u) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, sq.isoPullback_hom_fst, ← F.map_comp, pullback.diagonal_fst,
        pullback.diagonal_fst, F.map_id]
    · rw [Category.assoc, sq.isoPullback_hom_snd, ← F.map_comp, pullback.diagonal_snd,
        pullback.diagonal_snd, F.map_id]
  change quasiCompactArrow E' (pullback.diagonal (F.map u))
  rw [← e]
  exact (MorphismProperty.cancel_right_of_respectsIso (quasiCompactArrow E') _ _).2 (hF _ hu)

variable {F : E ⥤ E'} (hF : IsInverseImage F) {P : ObjectProperty E} (hP : P.IsSeparating)

include hF hP

/-- VI.3.5, (i bis) ⇒ (i): it is enough to test arrows between objects of a generating class of
coherent objects. -/
theorem keepsQuasiCompactArrows_iff (hcoh : P ≤ coherentObjects E) {P' : ObjectProperty E'}
    (hP' : P'.IsSeparating) (hqc' : P' ≤ quasiCompact E') : KeepsQuasiCompactArrows F ↔
      ∀ ⦃X Y : E⦄ (u : X ⟶ Y), P X → P Y → quasiCompactArrow E' (F.map u) := by
  have := hF.preservesFiniteLimits
  refine ⟨fun h X Y u hX hY => h u ((hcoh Y hY).2 u (hcoh X hX).1), fun h X Y u hu => ?_⟩
  obtain ⟨ι, G, g, hG, hg⟩ := exists_epimorphicFamily hP Y
  refine quasiCompactArrow_of_cover hP' hqc' (F.map u) (hF.epimorphicFamily hg) fun i => ?_
  obtain ⟨κ, _, H, k, hH, hk⟩ := (hu (g i) (hcoh _ (hG i)).1).exists_finite_cover hP
  have sq := (IsPullback.of_hasPullback u (g i)).map F
  have e : sq.isoPullback.hom ≫ pullback.snd (F.map u) (F.map (g i)) =
      F.map (pullback.snd u (g i)) := sq.isoPullback_hom_snd
  have h₁ : quasiCompactArrow E' (F.map (pullback.snd u (g i))) :=
    quasiCompactArrow_of_comp_cover _ (hF.epimorphicFamily hk) fun j => by
      rw [← F.map_comp]
      exact h _ (hH j) (hG i)
  rw [← e] at h₁
  exact (MorphismProperty.cancel_left_of_respectsIso (quasiCompactArrow E') _ _).1 h₁

/-- VI.3.6: a coherent morphism of locally coherent topoi is locally coherent: it keeps
quasi-compact arrows. (Here the two topoi only need generating classes of coherent and of
quasi-compact objects.) -/
theorem KeepsCoherent.keepsQuasiCompactArrows (hcoh : P ≤ coherentObjects E)
    {P' : ObjectProperty E'} (hP' : P'.IsSeparating) (hqc' : P' ≤ quasiCompact E')
    (h : KeepsCoherent F) : KeepsQuasiCompactArrows F :=
  (keepsQuasiCompactArrows_iff hF hP hcoh hP' hqc').2 fun X Y u hX hY =>
    h.2 Y (hcoh Y hY).2 (F.map u) (h.1 X (hcoh X hX).1)

omit hP in
/-- VI.3.5, (i) ⇒ (ii). -/
theorem KeepsQuasiCompactArrows.keepsCoherent_over (h : KeepsQuasiCompactArrows F) {Y : E} {Y' : E'}
    (hY : IsQuasiSeparated Y) (hY' : IsAlgebraicObject Y) (hY'' : IsCoherent Y')
    (v : Y' ⟶ F.obj Y) :
    KeepsCoherent (overInverseImage F v) := by
  have := hF.preservesFiniteLimits
  refine ⟨(keepsQuasiCompact_over_iff F v).2 fun X g hX => ?_,
    (keepsQuasiSeparated_over_iff F v).2 fun X g hX => ?_⟩
  · exact QuasiCompactArrow.source (Q := quasiCompact E')
      (MorphismProperty.pullback_snd _ _ (h g (hY g hX))) hY''.1
  · exact QuasiSeparatedArrow.source (MorphismProperty.pullback_snd _ _
      (h.quasiSeparated g (((isAlgebraicObject_iff Y).1 hY').2 g hX))) hY''.2

/-- VI.3.5, (ii bis) ⇒ (i): suppose that the final object of `E'` is covered by objects `Y' i`, with
arrows `v i : Y' i → F(Y i)` such that all `f_{v i} : E'/Y' i → E/Y i` are coherent. Then `F` is
locally coherent. -/
theorem keepsQuasiCompactArrows_of_over (hcoh : P ≤ coherentObjects E) {P' : ObjectProperty E'}
    (hP' : P'.IsSeparating) (hqc' : P' ≤ quasiCompact E') {ι : Type w} {Y' : ι → E'} {Y : ι → E}
    (v : ∀ i, Y' i ⟶ F.obj (Y i)) (hY' : EpimorphicFamily fun i => terminal.from (Y' i))
    (h : ∀ i, KeepsCoherent (overInverseImage F (v i))) : KeepsQuasiCompactArrows F := by
  have := hF.preservesFiniteLimits
  intro X Z u hu
  -- cover `Z × Y i` by objects of `P`
  choose κ G g hG hg using fun i => exists_epimorphicFamily hP (Z ⨯ Y i)
  let a (i : ι) (k : κ i) : G i k ⟶ Z := g i k ≫ prod.fst
  let b (i : ι) (k : κ i) : G i k ⟶ Y i := g i k ≫ prod.snd
  -- so the `F(G i k) ×_{F(Y i)} Y' i` cover `F(Z)`
  have hcov : EpimorphicFamily fun s : Σ i, κ i =>
      pullback.fst (F.map (b s.1 s.2)) (v s.1) ≫ F.map (a s.1 s.2) := by
    have h₁ : ∀ i, EpimorphicFamily fun k => F.map (g i k) := fun i => hF.epimorphicFamily (hg i)
    have h₂ := hY'.pullback_fst (terminal.from (F.obj Z))
    -- the map from `F(Z) × Y' i` to `F(Z × Y i)`
    have sq (i : ι) := (IsPullback.of_hasBinaryProduct' Z (Y i)).map F
    let m (i : ι) : pullback (terminal.from (F.obj Z)) (terminal.from (Y' i)) ⟶ F.obj (Z ⨯ Y i) :=
      (sq i).lift (pullback.fst _ _) (pullback.snd _ _ ≫ v i) (by
        refine (terminalIsTerminal.isTerminalObj F _).hom_ext _ _)
    have hm₁ (i : ι) : m i ≫ F.map prod.fst = pullback.fst _ _ := (sq i).lift_fst _ _ _
    have hm₂ (i : ι) : m i ≫ F.map prod.snd = pullback.snd _ _ ≫ v i := (sq i).lift_snd _ _ _
    refine (h₂.trans fun i => (h₁ i).pullback_fst (m i)).of_refine fun s => ⟨⟨s.1, s.2⟩, ?_⟩
    refine ⟨pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ pullback.snd _ _) ?_, ?_⟩
    · rw [F.map_comp, ← pullback.condition_assoc, hm₂, Category.assoc]
    · rw [pullback.lift_fst_assoc, F.map_comp, ← pullback.condition_assoc, hm₁]
  refine (quasiCompactArrow_iff_of_coherent_cover hP' hqc' (F.map u) hcov fun s => ?_).2 fun s => ?_
  · exact ⟨(keepsQuasiCompact_over_iff F (v s.1)).1 (h s.1).1 _ (hcoh _ (hG s.1 s.2)).1,
      (keepsQuasiSeparated_over_iff F (v s.1)).1 (h s.1).2 _ (hcoh _ (hG s.1 s.2)).2⟩
  · -- the fibre product is `F_v` of `X ×_Z G i k`
    have hW := (keepsQuasiCompact_over_iff F (v s.1)).1 (h s.1).1
      (pullback.snd u (a s.1 s.2) ≫ b s.1 s.2) (hu (a s.1 s.2) (hcoh _ (hG s.1 s.2)).1)
    let z := pullback.fst (F.map (b s.1 s.2)) (v s.1)
    have sq := (IsPullback.of_hasPullback u (a s.1 s.2)).map F
    have sq' : IsPullback (F.map (pullback.fst u (a s.1 s.2)))
        (F.map (pullback.snd u (a s.1 s.2))) (F.map u) (F.map (a s.1 s.2)) := sq
    have e₁ : pullback (F.map (pullback.snd u (a s.1 s.2) ≫ b s.1 s.2)) (v s.1) ≅
        pullback (F.map (pullback.snd u (a s.1 s.2)) ≫ F.map (b s.1 s.2)) (v s.1) :=
      pullback.congrHom (F.map_comp _ _) rfl
    have e₂ := pullbackRightPullbackFstIso (F.map (b s.1 s.2)) (v s.1)
      (F.map (pullback.snd u (a s.1 s.2)))
    have sq'' := (IsPullback.of_hasPullback (F.map (pullback.snd u (a s.1 s.2))) z).paste_horiz sq'
    exact hW.of_iso (e₁ ≪≫ e₂.symm ≪≫ sq''.isoPullback)

/-- VI.3.5: the equivalent conditions for "locally coherent". `P` is a generating class of coherent
algebraic objects of `E`. The fourth condition is (ii bis); as in SGA's proof, "algebraic" is not
used there. -/
theorem keepsQuasiCompactArrows_tfae (hP'' : ∀ X, P X → IsCoherent X ∧ IsAlgebraicObject X)
    (hE' : IsLocallyAlgebraic E') :
    List.TFAE [KeepsQuasiCompactArrows F,
      ∀ ⦃X Y : E⦄ (u : X ⟶ Y), P X → P Y → quasiCompactArrow E' (F.map u),
      ∀ ⦃Y : E⦄ ⦃Y' : E'⦄ (v : Y' ⟶ F.obj Y), IsCoherent Y' → IsCoherent Y ∧ IsAlgebraicObject Y →
        KeepsCoherent (overInverseImage F v),
      ∃ (ι : Type w) (Y' : ι → E') (Y : ι → E) (v : ∀ i, Y' i ⟶ F.obj (Y i)),
        (∀ i, IsCoherent (Y' i) ∧ IsAlgebraicObject (Y' i)) ∧
        (∀ i, IsCoherent (Y i) ∧ IsAlgebraicObject (Y i)) ∧
        (EpimorphicFamily fun i => terminal.from (Y' i)) ∧
        ∀ i, KeepsCoherent (overInverseImage F (v i))] := by
  have hcoh : P ≤ coherentObjects E := fun X hX => (hP'' X hX).1
  obtain ⟨P', hP', hqc', hpb'⟩ := id hE'
  have := hF.preservesFiniteLimits
  tfae_have 1 ↔ 2 := keepsQuasiCompactArrows_iff hF hP hcoh hP' hqc'
  tfae_have 1 → 3 := fun h Y Y' v hY' hY => h.keepsCoherent_over hF hY.1.2 hY.2 hY' v
  tfae_have 3 → 4 := fun h => by
    obtain ⟨ι, G, g, hG, hg⟩ := exists_epimorphicFamily hP (⊤_ E)
    choose κ H k hH hk using fun i => hE'.exists_cover (F.obj (G i))
    let v (s : Σ i, κ i) : H s.1 s.2 ⟶ F.obj (G s.1) := k s.1 s.2
    refine ⟨Σ i, κ i, fun s => H s.1 s.2, fun s => G s.1, v, fun s => hH s.1 s.2,
      fun s => hP'' _ (hG s.1), ?_, fun s => h (v s) (hH s.1 s.2).1 (hP'' _ (hG s.1))⟩
    have hc : EpimorphicFamily fun s : Σ i, κ i =>
        (k s.1 s.2 ≫ F.map (g s.1)) ≫ (PreservesTerminal.iso F).hom :=
      ((hF.epimorphicFamily hg).trans (g := k) hk).comp_epi (PreservesTerminal.iso F).hom
    have he : (fun s : Σ i, κ i => (k s.1 s.2 ≫ F.map (g s.1)) ≫ (PreservesTerminal.iso F).hom) =
        fun s : Σ i, κ i => terminal.from (H s.1 s.2) := funext fun s => Subsingleton.elim _ _
    exact he ▸ hc
  tfae_have 4 → 1 := fun ⟨ι, Y', Y, v, _, _, hc, h⟩ =>
    keepsQuasiCompactArrows_of_over hF hP hcoh hP' hqc' v hc h
  tfae_finish

/-- VI.3.5, (i) ⇔ (ii ter): given a generating family of coherent objects `X' i` of `E'`, and arrows
`v i : X' i → F(Y i)` with `Y i` in `P`, the functor `F` is locally coherent if and only if all
`f_{v i}` are coherent. -/
theorem keepsQuasiCompactArrows_iff_over (hP'' : ∀ X, P X → IsCoherent X ∧ IsAlgebraicObject X)
    (hE' : IsLocallyAlgebraic E') {ι : Type*} (X' : ι → E')
    (hX' : (ObjectProperty.ofObj X').IsSeparating) (hX'' : ∀ i, IsCoherent (X' i)) (Y : ι → E)
    (hY : ∀ i, P (Y i)) (v : ∀ i, X' i ⟶ F.obj (Y i)) :
    KeepsQuasiCompactArrows F ↔ ∀ i, KeepsCoherent (overInverseImage F (v i)) := by
  have hcoh : P ≤ coherentObjects E := fun X hX => (hP'' X hX).1
  obtain ⟨P', hP', hqc', -⟩ := id hE'
  refine ⟨fun h i => h.keepsCoherent_over hF (hP'' _ (hY i)).1.2 (hP'' _ (hY i)).2 (hX'' i) (v i),
    fun h => ?_⟩
  obtain ⟨κ, G, g, hG, hg⟩ := exists_epimorphicFamily hX' (⊤_ E')
  choose i hi using fun k => (ObjectProperty.ofObj_iff _ _).1 (hG k)
  obtain rfl : G = fun k => X' (i k) := funext fun k => (hi k).symm
  refine keepsQuasiCompactArrows_of_over hF hP hcoh hP' hqc' (fun k => v (i k)) ?_ fun k => h (i k)
  have he : g = fun k => terminal.from (X' (i k)) := funext fun k => Subsingleton.elim _ _
  exact he ▸ hg

omit hP in
/-- VI.3.7.1: between coherent topoi, "locally coherent" implies "coherent". -/
theorem KeepsQuasiCompactArrows.keepsCoherent (h : KeepsQuasiCompactArrows F)
    (hE : IsCoherentTopos E) (hE' : IsCoherentTopos E') : KeepsCoherent F := by
  have := hF.preservesFiniteLimits
  have e : F.obj (⊤_ E) ≅ ⊤_ E' := PreservesTerminal.iso F
  have hT : IsCoherent (F.obj (⊤_ E)) := hE'.2.of_iso e.symm
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · exact QuasiCompactArrow.source (Q := quasiCompact E')
      (h (terminal.from X) (hE.2.2 (terminal.from X) hX)) hT.1
  · exact QuasiSeparatedArrow.source (h.quasiSeparated (terminal.from X) (hE.1.2 X hX)) hT.2

omit hP in
/-- VI.3.7 (Corollary): let the `Y' i` cover the final object of `E'`, with arrows
`v i : Y' i → F(Y i)`. Then `F` is locally coherent if and only if all `f_{v i}` are. -/
theorem keepsQuasiCompactArrows_iff_overInverseImage {P' : ObjectProperty E'}
    (hP' : P'.IsSeparating) (hqc' : P' ≤ quasiCompact E') {ι : Type w} {Y' : ι → E'} {Y : ι → E}
    (v : ∀ i, Y' i ⟶ F.obj (Y i)) (hY' : EpimorphicFamily fun i => terminal.from (Y' i)) :
    KeepsQuasiCompactArrows F ↔ ∀ i, KeepsQuasiCompactArrows (overInverseImage F (v i)) := by
  have := hF.preservesFiniteLimits
  constructor
  · intro h i X Z u hu
    exact (quasiCompactArrow_over_iff _).2 (MorphismProperty.of_isPullback
      (isPullback_overInverseImage F (v i) u) (h _ ((quasiCompactArrow_over_iff u).1 hu)))
  · intro h X Z u hu
    -- test on the covering of `F(Z)` by the `F(Z × Y i) ×_{F(Y i)} Y' i`
    let Z' (i : ι) : Over (Y i) := Over.mk (prod.snd : Z ⨯ Y i ⟶ Y i)
    let X' (i : ι) : Over (Y i) := Over.mk (prod.snd : X ⨯ Y i ⟶ Y i)
    let u' (i : ι) : X' i ⟶ Z' i := Over.homMk (prod.map u (𝟙 (Y i))) (by simp [X', Z'])
    let c (i : ι) : pullback (F.map (Z' i).hom) (v i) ⟶ F.obj Z :=
      pullback.fst _ _ ≫ F.map (prod.fst : Z ⨯ Y i ⟶ Z)
    have hc : EpimorphicFamily c := by
      have h₂ := hY'.pullback_fst (terminal.from (F.obj Z))
      have sq (i : ι) := (IsPullback.of_hasBinaryProduct' Z (Y i)).map F
      let m (i : ι) : pullback (terminal.from (F.obj Z)) (terminal.from (Y' i)) ⟶
          F.obj (Z ⨯ Y i) :=
        (sq i).lift (pullback.fst _ _) (pullback.snd _ _ ≫ v i)
          ((terminalIsTerminal.isTerminalObj F _).hom_ext _ _)
      have hm₁ (i : ι) : m i ≫ F.map prod.fst = pullback.fst _ _ := (sq i).lift_fst _ _ _
      have hm₂ (i : ι) : m i ≫ F.map prod.snd = pullback.snd _ _ ≫ v i := (sq i).lift_snd _ _ _
      refine h₂.of_refine fun i => ⟨i, pullback.lift (m i) (pullback.snd _ _) (hm₂ i), ?_⟩
      rw [pullback.lift_fst_assoc, hm₁]
    refine quasiCompactArrow_of_cover hP' hqc' (F.map u) hc fun i => ?_
    have hu' : quasiCompactArrow E (u' i).left :=
      MorphismProperty.of_isPullback (isPullback_prod_map u (Y i)) hu
    have h₁ : quasiCompactArrow E' (overInverseImageMap F (v i) (u' i)) :=
      (quasiCompactArrow_over_iff _).1 (h i (u' i) ((quasiCompactArrow_over_iff _).2 hu'))
    have sq := (isPullback_overInverseImage F (v i) (u' i)).paste_horiz
      ((isPullback_prod_map u (Y i)).map F)
    have e : sq.isoPullback.hom ≫ pullback.snd (F.map u) (c i) =
      overInverseImageMap F (v i) (u' i) := sq.isoPullback_hom_snd
    rw [← e] at h₁
    exact (MorphismProperty.cancel_left_of_respectsIso (quasiCompactArrow E') _ _).1 h₁

omit hF hP in
/-- VI.3.8: for an arrow `f : X → Y`, the morphism `E/X → E/Y` is locally coherent. -/
theorem keepsQuasiCompactArrows_overPullback {X Y : E} (f : X ⟶ Y) :
    KeepsQuasiCompactArrows (Over.pullback f) := fun A B u hu => by
  refine (quasiCompactArrow_over_iff _).2 ?_
  have h := isPullback_overInverseImage (𝟭 E) (Y := Y) (Y' := X) f u
  exact MorphismProperty.of_isPullback h ((quasiCompactArrow_over_iff u).1 hu)

end LocallyCoherent

section Sites

/-- VI.3.3: let `C` and `C'` be small sites with fibre products and finite coverings. An inverse
image functor between their topoi that sends `ε(X)` to some `ε(g(X))` is coherent. SGA has the
morphism of topoi that comes from a morphism of sites; it has this property by III 1.4. -/
theorem keepsCoherent_of_sites {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [HasPullbacks C] (hJ : ∀ ⦃X : C⦄ (S : Sieve X), S ∈ J X → ∃ (ι : Type) (_ : Finite ι)
      (Y : ι → C) (g : ∀ k, Y k ⟶ X), Sieve.ofArrows Y g ≤ S ∧ Sieve.ofArrows Y g ∈ J X)
    {C' : Type w} [SmallCategory C'] {J' : GrothendieckTopology C'}
    [HasPullbacks C'] (hJ' : ∀ ⦃X : C'⦄ (S : Sieve X), S ∈ J' X → ∃ (ι : Type) (_ : Finite ι)
      (Y : ι → C') (g : ∀ k, Y k ⟶ X), Sieve.ofArrows Y g ≤ S ∧ Sieve.ofArrows Y g ∈ J' X)
    {F : Sheaf J (Type w) ⥤ Sheaf J' (Type w)} (hF : IsInverseImage F) (g : C → C')
    (e : ∀ X, Nonempty (F.obj ((epsilon J).obj X) ≅ (epsilon J').obj (g X))) :
    KeepsCoherent F := by
  refine (keepsCoherent_iff hF (isSeparating_epsilon J) ?_ (isSeparating_epsilon J')
    (ofObj_epsilon_le hJ')).2 ?_
  · rintro _ ⟨X⟩
    exact isCoherent_epsilon hJ X
  · rintro _ ⟨X⟩
    obtain ⟨i⟩ := e X
    exact (isCoherent_epsilon hJ' (g X)).of_iso i.symm

end Sites

end SGA.SGA4.ExposeVI.Topos
