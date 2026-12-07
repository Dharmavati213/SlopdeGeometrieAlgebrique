/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.PullbackRightAdjoint
import SGA.SGA4.ExposeVI.CoherentIndObjects
import SGA.SGA4.ExposeVI.SitesOfCoherentTopoi

/-!
# SGA 4, Exposé VI, 2.9.2–2.9.4: locally perfect topoi

* The finiteness conditions of VI 1 and 2 pass through an equivalence of topoi
  (`isCoherent_map_iff`, `IsAlgebraic.of_equivalence`, `IsCoherentTopos.map_equivalence`,
  `IsPerfect.of_equivalence`).
* 2.9.2: a locally perfect topos is locally coherent.
* 2.9.3: in a locally perfect topos, finite colimits of constructible objects are constructible.
* 2.9.4: a locally perfect topos is perfect if and only if it is coherent; the induced topoi of a
  locally perfect topos are locally perfect.
-/

universe w u u'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeVI.Topos

open ExposeIV

section Equivalence

variable {E : Type u} [Category.{w} E] [IsTopos E] {E' : Type u'} [Category.{w} E'] [IsTopos E']

theorem IsQuasiSeparated.map_equivalence (e : E ≌ E') {X : E} (hX : IsQuasiSeparated X) :
    IsQuasiSeparated (e.functor.obj X) := by
  rw [isQuasiSeparated_iff]
  intro S T f g hS hT
  have hX' : IsQuasiSeparated (e.inverse.obj (e.functor.obj X)) := hX.of_iso (e.unitIso.app X)
  have h := (isQuasiSeparated_iff _).1 hX' (e.inverse.map f) (e.inverse.map g)
    ((isQuasiCompact_map_iff e.symm S).2 hS) ((isQuasiCompact_map_iff e.symm T).2 hT)
  have sq := (IsPullback.of_hasPullback f g).map e.inverse
  exact (isQuasiCompact_map_iff e.symm _).1 (h.of_iso sq.isoPullback.symm)

/-- "Quasi-separated object" passes through an equivalence of topoi. -/
theorem isQuasiSeparated_map_iff (e : E ≌ E') (X : E) :
    IsQuasiSeparated (e.functor.obj X) ↔ IsQuasiSeparated X :=
  ⟨fun h => (h.map_equivalence e.symm).of_iso (e.unitIso.app X).symm, fun h => h.map_equivalence e⟩

/-- "Coherent object" passes through an equivalence of topoi. -/
theorem isCoherent_map_iff (e : E ≌ E') (X : E) : IsCoherent (e.functor.obj X) ↔ IsCoherent X :=
  and_congr (isQuasiCompact_map_iff e X) (isQuasiSeparated_map_iff e X)

/-- "The coherent objects generate" passes through an equivalence of topoi. -/
theorem isSeparating_coherentObjects_of_equivalence (e : E ≌ E')
    (hE : (coherentObjects E).IsSeparating) : (coherentObjects E').IsSeparating := by
  intro X Y a b hab
  refine e.inverse.map_injective (hE _ _ fun G hG t => ?_)
  have h := hab (e.functor.obj G) ((isCoherent_map_iff e G).2 hG) (e.functor.map t ≫ e.counit.app X)
  have h' := congrArg (fun s => e.unit.app G ≫ e.inverse.map s) h
  simpa using h'

/-- A topos is algebraic if and only if its coherent objects generate it, and the equalizer of a
double arrow of coherent objects is quasi-compact (VI.2.2.1). -/
theorem isAlgebraic_iff_isQuasiCompact_equalizer : IsAlgebraic E ↔
    (coherentObjects E).IsSeparating ∧
      ∀ ⦃Y X : E⦄ (a b : Y ⟶ X), IsCoherent Y → IsCoherent X → IsQuasiCompact (equalizer a b) :=
  ⟨fun h => ⟨h.1, (forall_quasiSeparatedArrow_iff_equalizer h.1 le_rfl).1 fun X hX => h.2 X hX.2⟩,
    fun h => isAlgebraic_of_generators h.1 le_rfl
      ((forall_quasiSeparatedArrow_iff_equalizer h.1 le_rfl).2 h.2)⟩

/-- "Algebraic" passes through an equivalence of topoi. -/
theorem IsAlgebraic.of_equivalence (e : E ≌ E') (hE : IsAlgebraic E) : IsAlgebraic E' := by
  rw [isAlgebraic_iff_isQuasiCompact_equalizer] at hE ⊢
  refine ⟨isSeparating_coherentObjects_of_equivalence e hE.1, fun Y X a b hY hX => ?_⟩
  have h := hE.2 (e.inverse.map a) (e.inverse.map b) ((isCoherent_map_iff e.symm Y).2 hY)
    ((isCoherent_map_iff e.symm X).2 hX)
  exact (isQuasiCompact_map_iff e.symm _).1 (h.of_iso (PreservesEqualizer.iso e.inverse a b).symm)

/-- "Coherent topos" passes through an equivalence of topoi. -/
theorem IsCoherentTopos.map_equivalence (e : E ≌ E') (hE : IsCoherentTopos E) :
    IsCoherentTopos E' :=
  ⟨hE.1.of_equivalence e, ((isCoherent_map_iff e _).2 hE.2).of_iso (PreservesTerminal.iso e.functor)⟩

/-- "Quasi-separated topos" passes through an equivalence of topoi. -/
theorem IsQuasiSeparatedTopos.of_equivalence (e : E ≌ E') (hE : IsQuasiSeparatedTopos E) :
    IsQuasiSeparatedTopos E' :=
  ⟨hE.1.of_equivalence e,
    ((isQuasiSeparated_map_iff e _).2 hE.2).of_iso (PreservesTerminal.iso e.functor)⟩

/-- The conditions of VI.1.25 pass through an equivalence of topoi. -/
theorem HasCoherentCokernels.of_equivalence (e : E ≌ E') (hE : HasCoherentCokernels E) :
    HasCoherentCokernels E' := by
  refine ⟨isSeparating_coherentObjects_of_equivalence e hE.1, fun X Y f g hX hY => ?_⟩
  have h := hE.2 (e.inverse.map f) (e.inverse.map g) ((isCoherent_map_iff e.symm X).2 hX)
    ((isCoherent_map_iff e.symm Y).2 hY)
  exact (isCoherent_map_iff e.symm _).1 (h.of_iso (PreservesCoequalizer.iso e.inverse f g))

/-- "Perfect" passes through an equivalence of topoi. -/
theorem IsPerfect.of_equivalence (e : E ≌ E') (hE : IsPerfect E) : IsPerfect E' :=
  ⟨hE.1.map_equivalence e, hE.2.of_equivalence e⟩

end Equivalence

variable {E : Type u} [Category.{w} E] [IsTopos E]

/-- VI.2.9.2: a locally perfect topos is locally coherent. (A perfect one is coherent by
definition.) -/
theorem IsLocallyPerfect.isLocallyAlgebraic (hE : IsLocallyPerfect E) : IsLocallyAlgebraic E := by
  obtain ⟨ι, G, hG, h⟩ := hE
  exact isLocallyAlgebraic_iff_exists_isAlgebraicObject.2 ⟨ι, G, fun i => (h i).1.1, hG⟩

/-- A perfect topos is locally perfect. -/
theorem IsPerfect.isLocallyPerfect (hE : IsPerfect E) : IsLocallyPerfect E := by
  refine ⟨PUnit.{w + 1}, fun _ => ⊤_ E, ?_, fun _ => ?_⟩
  · intro T a b hab
    have h : terminal.from (⊤_ E) ≫ a = terminal.from (⊤_ E) ≫ b := hab PUnit.unit
    rwa [Subsingleton.elim (terminal.from (⊤_ E)) (𝟙 _), Category.id_comp, Category.id_comp] at h
  · exact hE.of_equivalence (Over.equivalenceOfIsTerminal terminalIsTerminal).symm

/-- Let `X i` be a covering of the final object, in a topos with a generating class of quasi-compact
objects. An object is constructible if and only if its restrictions to the topoi `E/X i` are
(VI.1.10 (ii)). -/
theorem isConstructible_iff_of_cover {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E) {ι : Type w} {G : ι → E}
    (hG : EpimorphicFamily fun i => terminal.from (G i)) (X : E) :
    IsConstructible X ↔ ∀ i, IsConstructible
      ((Over.pullback (terminal.from (G i))).obj (Over.mk (terminal.from X))) := by
  rw [IsConstructible, coherentArrow_iff_of_cover hP hqc (terminal.from X) hG]
  refine forall_congr' fun i => ?_
  rw [IsConstructible, coherentArrow_over_iff]
  let Y := (Over.pullback (terminal.from (G i))).obj (Over.mk (terminal.from X))
  have h : (terminal.from Y).left ≫ (⊤_ (Over (G i))).hom =
      pullback.snd (terminal.from X) (terminal.from (G i)) := Over.w (terminal.from Y)
  have hiso : IsIso (⊤_ (Over (G i))).hom := by
    have e : ⊤_ (Over (G i)) ≅ Over.mk (𝟙 (G i)) :=
      terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal
    have he : e.hom.left ≫ 𝟙 (G i) = (⊤_ (Over (G i))).hom := Over.w e.hom
    have he' : e.hom.left = (⊤_ (Over (G i))).hom := (Category.comp_id _).symm.trans he
    rw [← he']
    exact inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  rw [← h]
  exact (coherentArrow E).cancel_right_of_respectsIso _ _

variable (E) in
/-- The class of constructible objects. -/
def constructibleObjects : ObjectProperty E := fun X => IsConstructible X

instance : (constructibleObjects E).IsClosedUnderIsomorphisms where
  of_iso e h := by
    have : terminal.from _ = e.inv ≫ terminal.from _ := Subsingleton.elim _ _
    rw [constructibleObjects, IsConstructible, this]
    exact ((coherentArrow E).cancel_left_of_respectsIso _ _).2 h

/-- VI.2.9.3: in a locally perfect topos, finite colimits of constructible objects are
constructible. (Finite limits: `IsConstructible.pullback`, `isConstructible_top`, in every topos.) -/
theorem IsLocallyPerfect.isClosedUnderColimitsOfShape (hE : IsLocallyPerfect E) (J : Type)
    [SmallCategory J] [FinCategory J] : (constructibleObjects E).IsClosedUnderColimitsOfShape J := by
  obtain ⟨P, hP, hqc, -⟩ := hE.isLocallyAlgebraic
  obtain ⟨ι, G, hG, h⟩ := hE
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  refine (isConstructible_iff_of_cover hP hqc hG _).2 fun i => ?_
  -- restriction to `E/G i`, as a functor that keeps colimits
  let R : E ⥤ Over (G i) := (Over.equivalenceOfIsTerminal (terminalIsTerminal (C := E))).inverse ⋙
    Over.pullback (terminal.from (G i))
  have hR : R.IsLeftAdjoint := by
    have h₁ : (Over.pullback (terminal.from (G i))).IsLeftAdjoint := isLeftAdjoint_pullback _
    have h₂ : (Over.equivalenceOfIsTerminal (terminalIsTerminal (C := E))).inverse.IsLeftAdjoint :=
      inferInstance
    exact Functor.isLeftAdjoint_comp _ _
  have eR : ∀ X : E, Nonempty (R.obj X ≅
      (Over.pullback (terminal.from (G i))).obj (Over.mk (terminal.from X))) := fun X =>
    ⟨Iso.refl _⟩
  have hcons : ∀ X : E, IsConstructible X ↔
      ∀ j, IsConstructible ((Over.pullback (terminal.from (G j))).obj (Over.mk (terminal.from X))) :=
    isConstructible_iff_of_cover hP hqc hG
  have hcl' : ∀ (J : Type) [SmallCategory J] [FinCategory J],
      (coherentObjects (Over (G i))).IsClosedUnderColimitsOfShape J :=
    ((indExtend_coherentObjects_tfae (h i).2.1).out 4 3).1 (h i).2.2
  have hcl := hcl' J
  have hcol : coherentObjects (Over (G i)) (R.obj (colimit F)) := by
    refine (coherentObjects (Over (G i))).prop_of_isColimit
      (isColimitOfPreserves R (colimit.isColimit F)) fun j => ?_
    refine ((h i).1.iff_terminal _).2.2.2 ?_
    obtain ⟨e⟩ := eR (F.obj j)
    exact (constructibleObjects (Over (G i))).prop_of_iso e.symm ((hcons _).1 (hF j) i)
  obtain ⟨e⟩ := eR (colimit F)
  exact (constructibleObjects (Over (G i))).prop_of_iso e (((h i).1.iff_terminal _).2.2.1 hcol)

/-- VI.2.9.4, first sentence: a locally perfect topos is perfect if and only if it is coherent. -/
theorem IsLocallyPerfect.isPerfect_iff (hE : IsLocallyPerfect E) :
    IsPerfect E ↔ IsCoherentTopos E := by
  refine ⟨fun h => h.1, fun h => ⟨h, h.1.1, fun X Y f g hX hY => ?_⟩⟩
  have := hE.isClosedUnderColimitsOfShape WalkingParallelPair
  refine (h.iff_terminal _).2.2.2 ?_
  refine (constructibleObjects E).prop_of_isColimit (colimit.isColimit (parallelPair f g)) ?_
  rintro (_ | _)
  exacts [(h.iff_terminal _).2.2.1 hX, (h.iff_terminal _).2.2.1 hY]

/-- If `E` is perfect and `X` is a coherent object, then `E/X` is perfect. -/
theorem IsPerfect.over (hE : IsPerfect E) {X : E} (hX : IsCoherent X) : IsPerfect (Over X) :=
  ⟨(hE.1.1.isCoherentTopos_over_iff X).2 hX, hE.2.over X⟩

/-- VI.2.9.4, second sentence: if `E` is locally perfect, so is every induced topos `E/X`. -/
theorem IsLocallyPerfect.over (hE : IsLocallyPerfect E) (X : E) : IsLocallyPerfect (Over X) := by
  obtain ⟨ι, G, hG, h⟩ := hE
  -- cover each `X × G i` by coherent objects of `E/G i`
  choose κ Y g hY hg using fun i => exists_epimorphicFamily (h i).1.1.1
    (Over.mk (pullback.snd (terminal.from X) (terminal.from (G i))))
  let Z : (Σ i, κ i) → Over X := fun k =>
    Over.mk ((g k.1 k.2).left ≫ pullback.fst (terminal.from X) (terminal.from (G k.1)))
  refine ⟨Σ i, κ i, Z, ?_, fun k => ?_⟩
  · have hc : EpimorphicFamily fun k : Σ i, κ i => (Z k).hom :=
      (hG.pullback_fst (terminal.from X)).trans fun i => (hg i).over_left
    have hm : EpimorphicFamily fun k : Σ i, κ i => Over.homMk (U := Z k) (V := Over.mk (𝟙 X))
        (Z k).hom (Category.comp_id _) := EpimorphicFamily.over_iff.2 hc
    have e : Over.mk (𝟙 X) ≅ ⊤_ (Over X) := Over.mkIdTerminal.uniqueUpToIso terminalIsTerminal
    convert hm.comp_epi e.hom using 2
    exact Subsingleton.elim _ _
  · -- `(E/X)/Z`, `E/Z` and `(E/G)/Z` are the same topos
    have hp : IsPerfect (Over (Y k.1 k.2)) := (h k.1).over (hY k.1 k.2)
    exact (hp.of_equivalence (Over.iteratedSliceEquiv (Y k.1 k.2))).of_equivalence
      (Over.iteratedSliceEquiv (Z k)).symm

end SGA.SGA4.ExposeVI.Topos
