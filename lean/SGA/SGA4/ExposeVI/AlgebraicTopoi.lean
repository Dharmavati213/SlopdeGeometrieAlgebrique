/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import SGA.SGA4.ExposeVI.CoherentInTopos

/-!
# SGA 4, Exposé VI, 2.1–2.8: algebraic, locally algebraic and coherent topoi

* 2.3: `IsLocallyAlgebraic E`, `IsAlgebraic E`, `IsAlgebraicObject X`, `IsQuasiSeparatedTopos E`,
  `IsCoherentTopos E`.
* 2.1 (last part), 2.1.2, 2.1.3, 2.2, 2.2.1: the equivalent conditions.
* 2.4.1–2.4.6: the rules between these notions.
* 2.5–2.8.1: how arrows and objects compare.

`E` is a topos, as a category. 2.1.1 and (ii) of 2.1, which are about sites, are in
`SitesOfCoherentTopoi.lean`.
-/

universe w u u'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeVI.Topos

open ExposeIV

variable {E : Type u} [Category.{w} E] [IsTopos E]

section Definitions

variable (E) in
/-- The class of coherent objects. -/
def coherentObjects : ObjectProperty E := fun X => IsCoherent X

variable (E) in
/-- VI.2.3, with 2.1 (i): a topos is locally algebraic (or locally coherent) if it has a generating
full subcategory of quasi-compact objects that is stable under fibre products. -/
def IsLocallyAlgebraic : Prop :=
  ∃ P : ObjectProperty E, P.IsSeparating ∧ P ≤ quasiCompact E ∧
    ∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g)

variable (E) in
/-- VI.2.3, with 2.2 (i): a topos is algebraic if it has a generating class of coherent objects, and
every quasi-separated object is quasi-separated over the final object. -/
def IsAlgebraic : Prop :=
  (coherentObjects E).IsSeparating ∧
    ∀ X : E, IsQuasiSeparated X → quasiSeparatedArrow E (terminal.from X)

/-- VI.2.3: an object `X` of `E` is algebraic if the topos `E/X` is algebraic. -/
def IsAlgebraicObject (X : E) : Prop := IsAlgebraic (Over X)

variable (E) in
/-- VI.2.3: a topos is quasi-separated if it is algebraic and its final object is
quasi-separated. -/
def IsQuasiSeparatedTopos : Prop := IsAlgebraic E ∧ IsQuasiSeparated (⊤_ E)

variable (E) in
/-- VI.2.3: a topos is coherent if it is algebraic and its final object is coherent. -/
def IsCoherentTopos : Prop := IsAlgebraic E ∧ IsCoherent (⊤_ E)

/-- The definition agrees with the one for sheaves on a small site. -/
theorem isLocallyAlgebraic_iff_sheaf {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) :
    IsLocallyAlgebraic (Sheaf J (Type w)) ↔ IsLocallyAlgebraicTopos J := by
  constructor
  · rintro ⟨P, h₁, h₂, h₃⟩
    exact ⟨P, h₁, fun X hX => (isQuasiCompact_iff_sheaf X).1 (h₂ X hX), h₃⟩
  · rintro ⟨P, h₁, h₂, h₃⟩
    exact ⟨P, h₁, fun X hX => (isQuasiCompact_iff_sheaf X).2 (h₂ X hX), h₃⟩

end Definitions

theorem coherentObjects_le : coherentObjects E ≤ quasiCompact E := fun _ h => h.1

section Lemmas

variable {P : ObjectProperty E} (hP : P.IsSeparating) (hqc : P ≤ quasiCompact E)

include hP hqc

/-- VI.2.1.3: let `g i : X' i → X` be a covering by quasi-compact objects, and `f : X → Y`. Suppose
that all `X' i ×_Y X' j` are quasi-separated. If `X` is quasi-separated, so is `f`. -/
theorem quasiSeparatedArrow_of_source_cover {X Y : E} (f : X ⟶ Y) {ι : Type w} {X' : ι → E}
    {g : ∀ i, X' i ⟶ X} (hg : EpimorphicFamily g) (hX' : ∀ i, IsQuasiCompact (X' i))
    (h : ∀ i j, IsQuasiSeparated (pullback (g i ≫ f) (g j ≫ f))) (hX : IsQuasiSeparated X) :
    quasiSeparatedArrow E f := by
  refine quasiCompactArrow_of_cover hP hqc (pullback.diagonal f) (hg.pullback_map hg f f)
    fun s => ?_
  refine (h s.1 s.2).quasiCompactArrow _ ?_
  exact IsQuasiCompact.of_iso (pullbackDiagonalMapIdIso (g s.1) (g s.2) f).symm
    ((isQuasiSeparated_iff X).1 hX _ _ (hX' _) (hX' _))

variable (hpb : ∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g))

include hpb

/-- VI.2.1, last part: in 2.1 (i), all objects of the generating class are coherent. -/
theorem isCoherent_of_generators {X : E} (hX : P X) : IsCoherent X := by
  refine ⟨hqc X hX, (isQuasiSeparated_iff_of_generators hP hqc X).2 fun Y f hY => ?_⟩
  exact (quasiCompactArrow_iff_of_generators hP hqc f).2 fun S g hS => hqc _ (hpb f g hY hS hX)

/-- VI.2.1.2, first part, in the situation of 2.1 (i): every arrow from a quasi-separated object to
an object of the generating class is quasi-separated. -/
theorem quasiSeparatedArrow_of_generators {G X : E} (hX : P X) (hG : IsQuasiSeparated G)
    (f : G ⟶ X) : quasiSeparatedArrow E f := by
  obtain ⟨ι, X', g, hX', hg⟩ := exists_epimorphicFamily hP G
  exact quasiSeparatedArrow_of_source_cover hP hqc f hg (fun i => hqc _ (hX' i))
    (fun i j => (isCoherent_of_generators hP hqc hpb (hpb _ _ (hX' i) (hX' j) hX)).2) hG

/-- VI.2.1.2, second part, in the situation of 2.1 (i): the fibre product over an object of the
generating class of two quasi-separated objects is quasi-separated. -/
theorem isQuasiSeparated_pullback_of_generators {G H X : E} (hX : P X) (hG : IsQuasiSeparated G)
    (hH : IsQuasiSeparated H) (f : G ⟶ X) (g : H ⟶ X) : IsQuasiSeparated (pullback f g) :=
  QuasiSeparatedArrow.source (MorphismProperty.pullback_snd _ _
    (quasiSeparatedArrow_of_generators hP hqc hpb hX hG f)) hH

end Lemmas

section Conditions

/-- VI.2.2: let `P` be a generating class of coherent objects. The conditions are equivalent: (i)
every quasi-separated object is quasi-separated over the final object; (i bis) every arrow from a
quasi-separated object is quasi-separated; (i ter) every object of `P` is quasi-separated over the
final object; (ii) the product of two quasi-separated objects is quasi-separated; (ii bis) the
product of two objects of `P` is quasi-separated. -/
theorem isAlgebraic_tfae {P : ObjectProperty E} (hP : P.IsSeparating)
    (hcoh : P ≤ coherentObjects E) :
    List.TFAE [∀ X : E, IsQuasiSeparated X → quasiSeparatedArrow E (terminal.from X),
      ∀ ⦃X Y : E⦄ (f : X ⟶ Y), IsQuasiSeparated X → quasiSeparatedArrow E f,
      ∀ X : E, P X → quasiSeparatedArrow E (terminal.from X),
      ∀ X Y : E, IsQuasiSeparated X → IsQuasiSeparated Y → IsQuasiSeparated (X ⨯ Y),
      ∀ X Y : E, P X → P Y → IsQuasiSeparated (X ⨯ Y)] := by
  have hqc : P ≤ quasiCompact E := fun X hX => (hcoh X hX).1
  have key : ∀ X Y : E, quasiSeparatedArrow E (terminal.from X) → IsQuasiSeparated Y →
      IsQuasiSeparated (X ⨯ Y) := by
    intro X Y hX hY
    have sq : IsPullback prod.fst prod.snd (terminal.from X) (terminal.from Y) :=
      IsPullback.of_hasBinaryProduct' X Y
    exact QuasiSeparatedArrow.source (MorphismProperty.of_isPullback sq hX) hY
  tfae_have 2 → 1 := fun h X hX => h _ hX
  tfae_have 1 → 2 := fun h X Y f hX => QuasiSeparatedArrow.of_comp _ f (terminal.from Y) (by
    rw [Subsingleton.elim (f ≫ terminal.from Y) (terminal.from X)]
    exact h X hX)
  tfae_have 1 → 4 := fun h X Y hX hY => key X Y (h X hX) hY
  tfae_have 1 → 3 := fun h X hX => h X (hcoh X hX).2
  tfae_have 3 → 5 := fun h X Y hX hY => key X Y (h X hX) (hcoh Y hY).2
  tfae_have 4 → 5 := fun h X Y hX hY => h X Y (hcoh X hX).2 (hcoh Y hY).2
  tfae_have 5 → 1 := fun h X hX => by
    obtain ⟨ι, X', g, hX', hg⟩ := exists_epimorphicFamily hP X
    refine quasiSeparatedArrow_of_source_cover hP hqc (terminal.from X) hg
      (fun i => hqc _ (hX' i)) (fun i j => ?_) hX
    exact (h _ _ (hX' i) (hX' j)).of_iso ((IsPullback.of_hasBinaryProduct' _ _).isoPullback ≪≫
      pullback.congrHom (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  tfae_finish

/-- If some generating class of coherent objects has the property 2.2 (i ter), then the topos is
algebraic. -/
theorem isAlgebraic_of_generators {P : ObjectProperty E} (hP : P.IsSeparating)
    (hcoh : P ≤ coherentObjects E)
    (h : ∀ X : E, P X → quasiSeparatedArrow E (terminal.from X)) : IsAlgebraic E :=
  ⟨hP.of_le hcoh, ((isAlgebraic_tfae hP hcoh).out 3 1).1 h⟩

/-- VI.2.2 (i bis), in an algebraic topos. -/
theorem IsAlgebraic.quasiSeparated_arrow (hE : IsAlgebraic E) {X Y : E} (f : X ⟶ Y)
    (hX : IsQuasiSeparated X) : quasiSeparatedArrow E f := by
  have h := ((isAlgebraic_tfae hE.1 le_rfl).out 1 2).1 hE.2
  exact h f hX

/-- VI.2.2, last part: in an algebraic topos, the fibre product of two quasi-separated objects is
quasi-separated. -/
theorem IsAlgebraic.isQuasiSeparated_pullback (hE : IsAlgebraic E) {X Y Z : E} (f : X ⟶ Z)
    (g : Y ⟶ Z) (hX : IsQuasiSeparated X) (hY : IsQuasiSeparated Y) :
    IsQuasiSeparated (pullback f g) :=
  QuasiSeparatedArrow.source (MorphismProperty.pullback_snd _ _ (hE.quasiSeparated_arrow f hX)) hY

/-- VI.2.2, last part: in an algebraic topos, coherent objects are stable under fibre products. -/
theorem IsAlgebraic.isCoherent_pullback (hE : IsAlgebraic E) {X Y Z : E} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : IsCoherent X) (hY : IsCoherent Y) (hZ : IsQuasiSeparated Z) :
    IsCoherent (pullback f g) :=
  ⟨(isQuasiSeparated_iff Z).1 hZ f g hX.1 hY.1, hE.isQuasiSeparated_pullback f g hX.2 hY.2⟩

/-- VI.2.2, last part, and 2.4.2: an algebraic topos is locally algebraic. -/
theorem IsAlgebraic.isLocallyAlgebraic (hE : IsAlgebraic E) : IsLocallyAlgebraic E :=
  ⟨coherentObjects E, hE.1, coherentObjects_le,
    fun _ _ _ f g hX hY hZ => hE.isCoherent_pullback f g hX hY hZ.2⟩

/-- VI.2.2.1: for a generating class `P` of coherent objects, 2.2 (i ter) holds if and only if the
equalizers of two arrows between objects of `P` are quasi-compact. -/
theorem forall_quasiSeparatedArrow_iff_equalizer {P : ObjectProperty E} (hP : P.IsSeparating)
    (hcoh : P ≤ coherentObjects E) :
    (∀ X : E, P X → quasiSeparatedArrow E (terminal.from X)) ↔
      ∀ ⦃Y X : E⦄ (a b : Y ⟶ X), P Y → P X → IsQuasiCompact (equalizer a b) := by
  constructor
  · intro h Y X a b hY hX
    exact (quasiSeparatedArrow_iff _).1 (h X hX) a b (hcoh Y hY).1 (Subsingleton.elim _ _)
  · intro h X hX
    refine (quasiCompactArrow_iff_of_generators hP (fun X hX => (hcoh X hX).1) _).2 fun S t hS => ?_
    -- the fibre product of the diagonal with `t` is an equalizer
    have h₁ := h (t ≫ pullback.fst _ _) (t ≫ pullback.snd _ _) hS hX
    have hm : Mono (pullback.snd (pullback.diagonal (terminal.from X)) t) := inferInstance
    have hd : pullback.snd (pullback.diagonal (terminal.from X)) t ≫ t ≫ pullback.fst _ _ =
        pullback.snd (pullback.diagonal (terminal.from X)) t ≫ t ≫ pullback.snd _ _ := by
      rw [← pullback.condition_assoc, ← pullback.condition_assoc, pullback.diagonal_fst,
        pullback.diagonal_snd]
    let i : pullback (pullback.diagonal (terminal.from X)) t ⟶ equalizer (t ≫ pullback.fst _ _)
      (t ≫ pullback.snd _ _) := equalizer.lift (pullback.snd _ _) hd
    let j : equalizer (t ≫ pullback.fst (terminal.from X) (terminal.from X))
        (t ≫ pullback.snd _ _) ⟶ pullback (pullback.diagonal (terminal.from X)) t :=
      pullback.lift (equalizer.ι _ _ ≫ t ≫ pullback.fst _ _) (equalizer.ι _ _) (by
        refine pullback.hom_ext ?_ ?_
        · simp
        · simpa using equalizer.condition (t ≫ pullback.fst (terminal.from X) (terminal.from X))
            (t ≫ pullback.snd _ _))
    refine h₁.of_iso ⟨j, i, equalizer.hom_ext ?_, ?_⟩
    · rw [Category.assoc, equalizer.lift_ι, pullback.lift_snd, Category.id_comp]
    · rw [← cancel_mono (pullback.snd (pullback.diagonal (terminal.from X)) t), Category.assoc,
        pullback.lift_snd, equalizer.lift_ι, Category.id_comp]

end Conditions

section Objects

/-- `X` is algebraic if and only if every object over `X` is covered by coherent objects, and every
arrow from a quasi-separated object to `X` is quasi-separated. -/
theorem isAlgebraicObject_iff (X : E) : IsAlgebraicObject X ↔
    (∀ ⦃Y : E⦄ (_ : Y ⟶ X), ∃ (ι : Type w) (G : ι → E) (g : ∀ i, G i ⟶ Y),
      (∀ i, IsCoherent (G i)) ∧ EpimorphicFamily g) ∧
    ∀ ⦃Y : E⦄ (f : Y ⟶ X), IsQuasiSeparated Y → quasiSeparatedArrow E f := by
  have hterm (Y : Over X) : quasiSeparatedArrow (Over X) (terminal.from Y) ↔
      quasiSeparatedArrow E Y.hom := by
    have e : terminal.from Y ≫ ((Over.mkIdTerminal (X := X)).uniqueUpToIso terminalIsTerminal).inv =
      Over.homMk Y.hom := Over.mkIdTerminal.hom_ext _ _
    have h := MorphismProperty.cancel_right_of_respectsIso (quasiSeparatedArrow (Over X))
      (terminal.from Y) ((Over.mkIdTerminal (X := X)).uniqueUpToIso terminalIsTerminal).inv
    rw [← h, e, quasiSeparatedArrow_over_iff]
    rfl
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun Y f => ?_, fun Y f hY => ?_⟩
    · obtain ⟨ι, G, g, hG, hg⟩ := exists_epimorphicFamily h₁ (Over.mk f)
      exact ⟨ι, fun i => (G i).left, fun i => (g i).left,
        fun i => (isCoherent_over_iff _).1 (hG i), hg.over_left⟩
    · exact (hterm (Over.mk f)).1 (h₂ _ ((isQuasiSeparated_over_iff (Over.mk f)).2 hY))
  · rintro ⟨h₁, h₂⟩
    refine ⟨isSeparating_of_exists fun Y => ?_, fun Y hY =>
      (hterm Y).2 (h₂ Y.hom ((isQuasiSeparated_over_iff _).1 hY))⟩
    obtain ⟨ι, G, g, hG, hg⟩ := h₁ Y.hom
    exact ⟨ι, fun i => Over.mk (g i ≫ Y.hom), fun i => Over.homMk (g i),
      fun i => (isCoherent_over_iff _).2 (hG i), EpimorphicFamily.over_iff.2 hg⟩

/-- VI.2.4.3: an object over an algebraic object is algebraic. -/
theorem IsAlgebraicObject.of_hom {X X' : E} (hX : IsAlgebraicObject X) (f : X' ⟶ X) :
    IsAlgebraicObject X' := by
  rw [isAlgebraicObject_iff] at hX ⊢
  refine ⟨fun Y g => hX.1 (g ≫ f), fun Y g hY => ?_⟩
  exact QuasiSeparatedArrow.of_comp _ g f (hX.2 (g ≫ f) hY)

/-- VI.2.4.2, first part, and 2.4.3: if `E` is algebraic, then `E/X` is algebraic, that is, every
object of `E` is algebraic. -/
theorem IsAlgebraic.isAlgebraicObject (hE : IsAlgebraic E) (X : E) : IsAlgebraicObject X := by
  rw [isAlgebraicObject_iff]
  exact ⟨fun Y _ => exists_epimorphicFamily hE.1 Y, fun Y f hY => hE.quasiSeparated_arrow f hY⟩

/-- VI.2.4.3: `E` is algebraic if and only if all its objects are. -/
theorem isAlgebraic_iff_forall : IsAlgebraic E ↔ ∀ X : E, IsAlgebraicObject X := by
  refine ⟨fun h X => h.isAlgebraicObject X, fun h => ?_⟩
  obtain ⟨h₁, h₂⟩ := (isAlgebraicObject_iff _).1 (h (⊤_ E))
  exact ⟨isSeparating_of_exists fun Y => h₁ (terminal.from Y), fun X hX => h₂ _ hX⟩

/-- `E` is algebraic if and only if its final object is. -/
theorem isAlgebraic_iff_top : IsAlgebraic E ↔ IsAlgebraicObject (⊤_ E) :=
  isAlgebraic_iff_forall.trans ⟨fun h => h _, fun h X => h.of_hom (terminal.from X)⟩

/-- In an algebraic object, coherent objects are stable under fibre products. -/
theorem IsAlgebraicObject.isCoherent_pullback {X Y Z T : E} (hT : IsAlgebraicObject T) (t : Z ⟶ T)
    (f : X ⟶ Z) (g : Y ⟶ Z) (hX : IsCoherent X) (hY : IsCoherent Y) (hZ : IsQuasiSeparated Z) :
    IsCoherent (pullback f g) := by
  refine ⟨(isQuasiSeparated_iff Z).1 hZ f g hX.1 hY.1, ?_⟩
  exact QuasiSeparatedArrow.source (MorphismProperty.pullback_snd _ _
    (((isAlgebraicObject_iff Z).1 (hT.of_hom t)).2 f hX.2)) hY.2

/-- VI.2.4.1, in the situation of 2.1 (i): the objects of the generating class are algebraic. -/
theorem isAlgebraicObject_of_generators {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E)
    (hpb : ∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g))
    {X : E} (hX : P X) : IsAlgebraicObject X := by
  rw [isAlgebraicObject_iff]
  refine ⟨fun Y _ => ?_, fun Y f hY => quasiSeparatedArrow_of_generators hP hqc hpb hX hY f⟩
  obtain ⟨ι, G, g, hG, hg⟩ := exists_epimorphicFamily hP Y
  exact ⟨ι, G, g, fun i => isCoherent_of_generators hP hqc hpb (hG i), hg⟩

/-- VI.2.4.1: `E/X` is a coherent topos if and only if `X` is coherent and algebraic. (VI.2.4.6,
coherent case.) -/
theorem isCoherentTopos_over_iff (X : E) :
    IsCoherentTopos (Over X) ↔ IsCoherent X ∧ IsAlgebraicObject X := by
  have e : ⊤_ (Over X) ≅ Over.mk (𝟙 X) := terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal
  rw [IsCoherentTopos, and_comm, isCoherent_iff_over X]
  exact and_congr ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩ Iff.rfl

/-- VI.2.4.6: `E/X` is a quasi-separated topos if and only if `X` is quasi-separated and
algebraic. -/
theorem isQuasiSeparatedTopos_over_iff (X : E) :
    IsQuasiSeparatedTopos (Over X) ↔ IsQuasiSeparated X ∧ IsAlgebraicObject X := by
  have e : ⊤_ (Over X) ≅ Over.mk (𝟙 X) := terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal
  rw [IsQuasiSeparatedTopos, and_comm, isQuasiSeparated_iff_over X]
  exact and_congr ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩ Iff.rfl

/-- VI.2.4.6, in an algebraic topos. -/
theorem IsAlgebraic.isCoherentTopos_over_iff (hE : IsAlgebraic E) (X : E) :
    IsCoherentTopos (Over X) ↔ IsCoherent X :=
  (Topos.isCoherentTopos_over_iff X).trans (and_iff_left (hE.isAlgebraicObject X))

/-- VI.2.4.6, in an algebraic topos. -/
theorem IsAlgebraic.isQuasiSeparatedTopos_over_iff (hE : IsAlgebraic E) (X : E) :
    IsQuasiSeparatedTopos (Over X) ↔ IsQuasiSeparated X :=
  (Topos.isQuasiSeparatedTopos_over_iff X).trans (and_iff_left (hE.isAlgebraicObject X))

/-- VI.2.4.1, last part, and 2.4.5 (coherent case, "if"): if a generating class of quasi-compact
objects is stable under fibre products and contains the final object, then `E` is coherent. -/
theorem isCoherentTopos_of_generators {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E)
    (hpb : ∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g))
    (htop : P (⊤_ E)) : IsCoherentTopos E :=
  ⟨isAlgebraic_iff_top.2 (isAlgebraicObject_of_generators hP hqc hpb htop),
    isCoherent_of_generators hP hqc hpb htop⟩

/-- VI.2.4.2: a locally algebraic topos has its final object covered by coherent algebraic
objects. -/
theorem IsLocallyAlgebraic.exists_cover (hE : IsLocallyAlgebraic E) (X : E) :
    ∃ (ι : Type w) (G : ι → E) (g : ∀ i, G i ⟶ X),
      (∀ i, IsCoherent (G i) ∧ IsAlgebraicObject (G i)) ∧ EpimorphicFamily g := by
  obtain ⟨P, hP, hqc, hpb⟩ := hE
  obtain ⟨ι, G, g, hG, hg⟩ := exists_epimorphicFamily hP X
  exact ⟨ι, G, g, fun i => ⟨isCoherent_of_generators hP hqc hpb (hG i),
    isAlgebraicObject_of_generators hP hqc hpb (hG i)⟩, hg⟩

/-- VI.2.4.4: the coherent algebraic objects are stable under fibre products. -/
theorem isCoherent_isAlgebraicObject_pullback {X Y Z : E} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : IsCoherent X) (hY : IsCoherent Y ∧ IsAlgebraicObject Y)
    (hZ : IsCoherent Z ∧ IsAlgebraicObject Z) :
    IsCoherent (pullback f g) ∧ IsAlgebraicObject (pullback f g) :=
  ⟨hZ.2.isCoherent_pullback (𝟙 Z) f g hX hY.1 hZ.1.2, hY.2.of_hom (pullback.snd f g)⟩

/-- VI.2.4.4: the quasi-separated algebraic objects are stable under fibre products. -/
theorem isQuasiSeparated_isAlgebraicObject_pullback {X Y Z : E} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : IsQuasiSeparated X) (hY : IsQuasiSeparated Y ∧ IsAlgebraicObject Y)
    (hZ : IsAlgebraicObject Z) :
    IsQuasiSeparated (pullback f g) ∧ IsAlgebraicObject (pullback f g) :=
  ⟨QuasiSeparatedArrow.source (MorphismProperty.pullback_snd _ _
    (((isAlgebraicObject_iff Z).1 hZ).2 f hX)) hY.1, hY.2.of_hom (pullback.snd f g)⟩

/-- VI.2.4.4: the quasi-separated algebraic objects are stable under subobjects. -/
theorem isQuasiSeparated_isAlgebraicObject_of_mono {X Y : E} (f : X ⟶ Y) [Mono f]
    (hY : IsQuasiSeparated Y ∧ IsAlgebraicObject Y) : IsQuasiSeparated X ∧ IsAlgebraicObject X :=
  ⟨hY.1.of_mono f, hY.2.of_hom f⟩

/-- VI.2.4.2: a topos is locally algebraic if and only if algebraic objects cover its final object.
-/
theorem isLocallyAlgebraic_iff_exists_isAlgebraicObject : IsLocallyAlgebraic E ↔
    ∃ (ι : Type w) (G : ι → E), (∀ i, IsAlgebraicObject (G i)) ∧
      EpimorphicFamily fun i => terminal.from (G i) := by
  constructor
  · intro hE
    obtain ⟨ι, G, g, hG, hg⟩ := hE.exists_cover (⊤_ E)
    refine ⟨ι, G, fun i => (hG i).2, ?_⟩
    have : g = fun i => terminal.from (G i) := funext fun i => Subsingleton.elim _ _
    exact this ▸ hg
  · rintro ⟨ι, G, hG, hg⟩
    refine ⟨fun X => IsCoherent X ∧ IsAlgebraicObject X, isSeparating_of_exists fun X => ?_,
      fun X hX => hX.1.1, fun X Y Z f g hX hY hZ =>
        isCoherent_isAlgebraicObject_pullback f g hX.1 hY hZ⟩
    have hc := hg.pullback_fst (terminal.from X)
    choose κ H h hH hh using fun i => ((isAlgebraicObject_iff _).1 (hG i)).1
      (pullback.snd (terminal.from X) (terminal.from (G i)))
    exact ⟨Σ i, κ i, fun s => H s.1 s.2, _, fun s => ⟨hH s.1 s.2, (hG s.1).of_hom
      (h s.1 s.2 ≫ pullback.snd _ _)⟩, hc.trans hh⟩

/-- VI.2.4.2: a topos is locally algebraic if and only if coherent algebraic objects cover its final
object. -/
theorem isLocallyAlgebraic_iff_exists_isCoherent : IsLocallyAlgebraic E ↔
    ∃ (ι : Type w) (G : ι → E), (∀ i, IsCoherent (G i) ∧ IsAlgebraicObject (G i)) ∧
      EpimorphicFamily fun i => terminal.from (G i) := by
  refine ⟨fun hE => ?_, fun ⟨ι, G, hG, hg⟩ =>
    isLocallyAlgebraic_iff_exists_isAlgebraicObject.2 ⟨ι, G, fun i => (hG i).2, hg⟩⟩
  obtain ⟨ι, G, g, hG, hg⟩ := hE.exists_cover (⊤_ E)
  refine ⟨ι, G, hG, ?_⟩
  have : g = fun i => terminal.from (G i) := funext fun i => Subsingleton.elim _ _
  exact this ▸ hg

/-- VI.2.4.2, last part: if `E` is locally algebraic, so is `E/X`. -/
theorem IsLocallyAlgebraic.over (hE : IsLocallyAlgebraic E) (X : E) :
    IsLocallyAlgebraic (Over X) := by
  obtain ⟨P, hP, hqc, hpb⟩ := hE
  refine ⟨P.isoClosure.inverseImage (Over.forget X),
    isSeparating_over (hP.of_le P.le_isoClosure) X,
    fun Y hY => (isQuasiCompact_over_iff Y).2 ?_, ?_⟩
  · obtain ⟨Z, hZ, ⟨e⟩⟩ := hY
    exact (hqc Z hZ).of_iso e.symm
  · rintro A B Z f g ⟨A', hA, ⟨eA⟩⟩ ⟨B', hB, ⟨eB⟩⟩ ⟨Z', hZ, ⟨eZ⟩⟩
    have e₁ := (isPullback_left (IsPullback.of_hasPullback f g)).isoPullback
    refine ⟨pullback (eA.inv ≫ f.left ≫ eZ.hom) (eB.inv ≫ g.left ≫ eZ.hom), hpb _ _ hA hB hZ,
      ⟨e₁ ≪≫ asIso (pullback.map _ _ _ _ eA.hom eB.hom eZ.hom ?_ ?_)⟩⟩
    · exact (eA.hom_inv_id_assoc _).symm
    · exact (eB.hom_inv_id_assoc _).symm

end Objects

section Products

/-- VI.2.4.4: a topos is algebraic if it is locally algebraic and its coherent algebraic objects are
stable under equalizers. -/
theorem isAlgebraic_iff_equalizer : IsAlgebraic E ↔ IsLocallyAlgebraic E ∧
    ∀ ⦃X Y : E⦄ (a b : X ⟶ Y), IsCoherent X ∧ IsAlgebraicObject X →
      IsCoherent Y ∧ IsAlgebraicObject Y →
      IsCoherent (equalizer a b) ∧ IsAlgebraicObject (equalizer a b) := by
  constructor
  · intro hE
    refine ⟨hE.isLocallyAlgebraic, fun X Y a b hX hY => ⟨⟨?_, hX.1.2.of_mono (equalizer.ι a b)⟩,
      hX.2.of_hom (equalizer.ι a b)⟩⟩
    exact (quasiSeparatedArrow_iff _).1 (hE.2 Y hY.1.2) a b hX.1.1 (Subsingleton.elim _ _)
  · rintro ⟨hE, h⟩
    have hP : ObjectProperty.IsSeparating (fun X : E => IsCoherent X ∧ IsAlgebraicObject X) :=
      isSeparating_of_exists hE.exists_cover
    refine isAlgebraic_of_generators hP (fun X hX => hX.1) ?_
    exact (forall_quasiSeparatedArrow_iff_equalizer hP fun X hX => hX.1).2
      fun Y X a b hY hX => (h a b hY hX).1.1

/-- VI.2.4.4: a topos is quasi-separated if and only if it is locally algebraic and its coherent
algebraic objects are stable under products of two objects. (SGA also asks here that they be stable
under equalizers; this is not needed, see 2.4.5.) -/
theorem isQuasiSeparatedTopos_iff_prod : IsQuasiSeparatedTopos E ↔ IsLocallyAlgebraic E ∧
    ∀ X Y : E, IsCoherent X ∧ IsAlgebraicObject X → IsCoherent Y ∧ IsAlgebraicObject Y →
      IsCoherent (X ⨯ Y) ∧ IsAlgebraicObject (X ⨯ Y) := by
  constructor
  · rintro ⟨hE, hT⟩
    refine ⟨hE.isLocallyAlgebraic, fun X Y hX hY => ?_⟩
    have e := (IsPullback.of_hasBinaryProduct' X Y).isoPullback
    exact ⟨(hE.isCoherent_pullback _ _ hX.1 hY.1 hT).of_iso e.symm, hE.isAlgebraicObject _⟩
  · rintro ⟨hE, h⟩
    have hP : ObjectProperty.IsSeparating (fun X : E => IsCoherent X ∧ IsAlgebraicObject X) :=
      isSeparating_of_exists hE.exists_cover
    have hcoh : (fun X : E => IsCoherent X ∧ IsAlgebraicObject X) ≤ coherentObjects E :=
      fun X hX => hX.1
    have hqc : (fun X : E => IsCoherent X ∧ IsAlgebraicObject X) ≤ quasiCompact E :=
      fun X hX => hX.1.1
    have hA : IsAlgebraic E := ⟨hP.of_le hcoh, ((isAlgebraic_tfae hP hcoh).out 5 1).1
      fun X Y hX hY => (h X Y hX hY).1.2⟩
    refine ⟨hA, (isQuasiSeparated_iff_of_generators hP hqc _).2 fun X f hX => ?_⟩
    refine (quasiCompactArrow_iff_of_generators hP hqc f).2 fun S g hS => ?_
    obtain rfl := Subsingleton.elim f (terminal.from X)
    obtain rfl := Subsingleton.elim g (terminal.from S)
    exact (h X S hX hS).1.1.of_iso (IsPullback.of_hasBinaryProduct' X S).isoPullback

/-- VI.2.4.4: a topos is coherent if and only if it is locally algebraic and its final object is
coherent and algebraic. -/
theorem isCoherentTopos_iff_top : IsCoherentTopos E ↔ IsLocallyAlgebraic E ∧
    IsCoherent (⊤_ E) ∧ IsAlgebraicObject (⊤_ E) :=
  ⟨fun h => ⟨h.1.isLocallyAlgebraic, h.2, h.1.isAlgebraicObject _⟩,
    fun h => ⟨isAlgebraic_iff_top.2 h.2.2, h.2.1⟩⟩

/-- VI.2.4.5, coherent case: a topos is coherent if and only if it has a generating class of
quasi-compact objects that is stable under fibre products and contains the final object. -/
theorem isCoherentTopos_iff_exists : IsCoherentTopos E ↔ ∃ P : ObjectProperty E, P.IsSeparating ∧
    P ≤ quasiCompact E ∧
    (∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g)) ∧ P (⊤_ E) := by
  refine ⟨fun hE => ⟨coherentObjects E, hE.1.1, coherentObjects_le,
    fun _ _ _ f g hX hY hZ => hE.1.isCoherent_pullback f g hX hY hZ.2, hE.2⟩, ?_⟩
  rintro ⟨P, hP, hqc, hpb, htop⟩
  exact isCoherentTopos_of_generators hP hqc hpb htop

/-- VI.2.4.5, algebraic case: a topos is algebraic if and only if it has a generating class of
quasi-compact objects that is stable under fibre products and under equalizers. -/
theorem isAlgebraic_iff_exists : IsAlgebraic E ↔ ∃ P : ObjectProperty E, P.IsSeparating ∧
    P ≤ quasiCompact E ∧
    (∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g)) ∧
    ∀ ⦃X Y : E⦄ (a b : X ⟶ Y), P X → P Y → P (equalizer a b) := by
  constructor
  · intro hE
    refine ⟨coherentObjects E, hE.1, coherentObjects_le,
      fun _ _ _ f g hX hY hZ => hE.isCoherent_pullback f g hX hY hZ.2, fun X Y a b hX hY =>
        ((isAlgebraic_iff_equalizer.1 hE).2 a b ⟨hX, hE.isAlgebraicObject _⟩
          ⟨hY, hE.isAlgebraicObject _⟩).1⟩
  · rintro ⟨P, hP, hqc, hpb, heq⟩
    have hcoh : P ≤ coherentObjects E := fun X hX => isCoherent_of_generators hP hqc hpb hX
    exact isAlgebraic_of_generators hP hcoh ((forall_quasiSeparatedArrow_iff_equalizer hP hcoh).2
      fun Y X a b hY hX => hqc _ (heq a b hY hX))

/-- VI.2.4.5, quasi-separated case: a topos is quasi-separated if and only if it has a generating
class of quasi-compact objects that is stable under fibre products and under products of two
objects. -/
theorem isQuasiSeparatedTopos_iff_exists : IsQuasiSeparatedTopos E ↔ ∃ P : ObjectProperty E,
    P.IsSeparating ∧ P ≤ quasiCompact E ∧
    (∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g)) ∧
    ∀ X Y : E, P X → P Y → P (X ⨯ Y) := by
  constructor
  · intro hE
    refine ⟨coherentObjects E, hE.1.1, coherentObjects_le,
      fun _ _ _ f g hX hY hZ => hE.1.isCoherent_pullback f g hX hY hZ.2, fun X Y hX hY =>
        ((isQuasiSeparatedTopos_iff_prod.1 hE).2 X Y ⟨hX, hE.1.isAlgebraicObject _⟩
          ⟨hY, hE.1.isAlgebraicObject _⟩).1⟩
  · rintro ⟨P, hP, hqc, hpb, hprod⟩
    have hcoh : P ≤ coherentObjects E := fun X hX => isCoherent_of_generators hP hqc hpb hX
    have hA : IsAlgebraic E := ⟨hP.of_le hcoh, ((isAlgebraic_tfae hP hcoh).out 5 1).1
      fun X Y hX hY => (hcoh _ (hprod X Y hX hY)).2⟩
    refine ⟨hA, (isQuasiSeparated_iff_of_generators hP hqc _).2 fun X f hX => ?_⟩
    refine (quasiCompactArrow_iff_of_generators hP hqc f).2 fun S g hS => ?_
    obtain rfl := Subsingleton.elim f (terminal.from X)
    obtain rfl := Subsingleton.elim g (terminal.from S)
    exact (hqc _ (hprod X S hX hS)).of_iso (IsPullback.of_hasBinaryProduct' X S).isoPullback

/-- VI.2.4.5, locally coherent case: this is the definition. -/
theorem isLocallyAlgebraic_iff_exists : IsLocallyAlgebraic E ↔ ∃ P : ObjectProperty E,
    P.IsSeparating ∧ P ≤ quasiCompact E ∧
    ∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g) :=
  Iff.rfl

end Products

section Arrows

/-- VI.2.5 and 2.8.1, quasi-separated case: let `Y` be quasi-separated and algebraic. Then `X` is
quasi-separated if and only if `f : X → Y` is. -/
theorem isQuasiSeparated_iff_quasiSeparatedArrow {X Y : E} (hY : IsQuasiSeparated Y)
    (hY' : IsAlgebraicObject Y) (f : X ⟶ Y) : IsQuasiSeparated X ↔ quasiSeparatedArrow E f :=
  ⟨fun h => ((isAlgebraicObject_iff Y).1 hY').2 f h, fun h => QuasiSeparatedArrow.source h hY⟩

/-- VI.2.5 and 2.8.1, coherent case: let `Y` be coherent and algebraic. Then `X` is coherent if and
only if `f : X → Y` is. -/
theorem isCoherent_iff_coherentArrow {X Y : E} (hY : IsCoherent Y) (hY' : IsAlgebraicObject Y)
    (f : X ⟶ Y) : IsCoherent X ↔ coherentArrow E f :=
  and_congr (quasiCompactArrow_iff (Q := quasiCompact E) hY.1 hY.2 f).symm
    (isQuasiSeparated_iff_quasiSeparatedArrow hY.2 hY' f)

/-- VI.2.5, in an algebraic topos. -/
theorem IsAlgebraic.isQuasiSeparated_iff_arrow (hE : IsAlgebraic E) {X Y : E}
    (hY : IsQuasiSeparated Y) (f : X ⟶ Y) : IsQuasiSeparated X ↔ quasiSeparatedArrow E f :=
  isQuasiSeparated_iff_quasiSeparatedArrow hY (hE.isAlgebraicObject Y) f

/-- VI.2.5, in an algebraic topos. -/
theorem IsAlgebraic.isCoherent_iff_arrow (hE : IsAlgebraic E) {X Y : E} (hY : IsCoherent Y)
    (f : X ⟶ Y) : IsCoherent X ↔ coherentArrow E f :=
  isCoherent_iff_coherentArrow hY (hE.isAlgebraicObject Y) f

/-- VI.2.6 and 2.8.1, quasi-separated case: let `Y' i` be a covering of `Y` by quasi-separated
algebraic objects, in a topos with a generating class of quasi-compact objects. Then `f : X → Y` is
quasi-separated if and only if all `X ×_Y Y' i` are. -/
theorem quasiSeparatedArrow_iff_of_algebraic_cover {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E) {X Y : E} (f : X ⟶ Y) {ι : Type w} {Y' : ι → E} {g : ∀ i, Y' i ⟶ Y}
    (hg : EpimorphicFamily g) (hY : ∀ i, IsQuasiSeparated (Y' i))
    (hY' : ∀ i, IsAlgebraicObject (Y' i)) :
    quasiSeparatedArrow E f ↔ ∀ i, IsQuasiSeparated (pullback f (g i)) :=
  (quasiSeparatedArrow_iff_of_cover hP hqc f hg).trans
    (forall_congr' fun i => (isQuasiSeparated_iff_quasiSeparatedArrow (hY i) (hY' i) _).symm)

/-- VI.2.6 and 2.8.1, coherent case. (The quasi-compact case is 1.16,
`quasiCompactArrow_iff_of_coherent_cover`.) -/
theorem coherentArrow_iff_of_algebraic_cover {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E) {X Y : E} (f : X ⟶ Y) {ι : Type w} {Y' : ι → E} {g : ∀ i, Y' i ⟶ Y}
    (hg : EpimorphicFamily g) (hY : ∀ i, IsCoherent (Y' i))
    (hY' : ∀ i, IsAlgebraicObject (Y' i)) :
    coherentArrow E f ↔ ∀ i, IsCoherent (pullback f (g i)) :=
  (coherentArrow_iff_of_cover hP hqc f hg).trans
    (forall_congr' fun i => (isCoherent_iff_coherentArrow (hY i) (hY' i) _).symm)

/-- VI.2.7: in a coherent topos, an object is quasi-compact, quasi-separated or coherent if and only
if it is so over the final object. So constructible (1.9.3) means coherent. -/
theorem IsCoherentTopos.iff_terminal (hE : IsCoherentTopos E) (X : E) :
    (IsQuasiCompact X ↔ quasiCompactArrow E (terminal.from X)) ∧
      (IsQuasiSeparated X ↔ quasiSeparatedArrow E (terminal.from X)) ∧
      (IsCoherent X ↔ IsConstructible X) :=
  ⟨(quasiCompactArrow_iff (Q := quasiCompact E) hE.2.1 hE.2.2 _).symm,
    hE.1.isQuasiSeparated_iff_arrow hE.2.2 _, hE.1.isCoherent_iff_arrow hE.2 _⟩

/-- VI.2.8: in a locally coherent topos, `f : X → Y` is quasi-separated if and only if, for every
quasi-separated object `Y'` over `Y`, the object `X ×_Y Y'` is quasi-separated. -/
theorem IsLocallyAlgebraic.quasiSeparatedArrow_iff (hE : IsLocallyAlgebraic E) {X Y : E}
    (f : X ⟶ Y) : quasiSeparatedArrow E f ↔
      ∀ ⦃Y' : E⦄ (g : Y' ⟶ Y), IsQuasiSeparated Y' → IsQuasiSeparated (pullback f g) := by
  refine ⟨fun h Y' g hY' => QuasiSeparatedArrow.source (MorphismProperty.pullback_snd _ _ h) hY',
    fun h => ?_⟩
  obtain ⟨ι, G, g, hG, hg⟩ := hE.exists_cover Y
  obtain ⟨P, hP, hqc, -⟩ := hE
  exact (quasiSeparatedArrow_iff_of_algebraic_cover hP hqc f hg (fun i => (hG i).1.2)
    fun i => (hG i).2).2 fun i => h (g i) (hG i).1.2

end Arrows

end SGA.SGA4.ExposeVI.Topos
