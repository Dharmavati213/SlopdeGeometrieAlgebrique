/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.MorphismProperty.Limits
import SGA.SGA4.ExposeVI.LocallyCoherent

/-!
# SGA 4, Exposé VI, 1.7–1.18 and 2.1.1: quasi-compact, quasi-separated and coherent arrows

As SGA remarks in 1.9.1, the definitions 1.7 and the rules 1.8 make sense in any category `E` with
fibre products, for any class `Q` of objects that plays the role of the quasi-compact objects.

* 1.7: `QuasiCompactArrow`, `QuasiSeparatedArrow`, `CoherentArrow`.
* 1.8, 1.8.1, 1.8.2: composition, base change, and the other rules.
* 1.13–1.15: quasi-separated objects.
* 1.10 (i), 1.18: in a topos it is enough to test on generators.
* 2.1.1: in a locally coherent topos, the chosen generators are coherent.
-/

universe w v u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeVI

section General

variable {E : Type u} [Category.{v} E] [HasPullbacks E] (Q : ObjectProperty E)

/-- VI.1.7: an arrow `X → Y` is quasi-compact if, for every `Y' → Y` with `Y'` quasi-compact, the
fibre product `X ×_Y Y'` is quasi-compact. -/
def QuasiCompactArrow : MorphismProperty E := fun _ Y f =>
  ∀ ⦃Y' : E⦄ (g : Y' ⟶ Y), Q Y' → Q (pullback f g)

/-- VI.1.7: an arrow `X → Y` is quasi-separated if its diagonal `X → X ×_Y X` is quasi-compact. -/
def QuasiSeparatedArrow : MorphismProperty E := (QuasiCompactArrow Q).diagonal

/-- VI.1.7: an arrow is coherent if it is quasi-compact and quasi-separated. -/
def CoherentArrow : MorphismProperty E := QuasiCompactArrow Q ⊓ QuasiSeparatedArrow Q

variable [Q.IsClosedUnderIsomorphisms]

variable {Q} in
theorem QuasiCompactArrow.of_isPullback {P X Y Y' : E} {p : P ⟶ X} {q : P ⟶ Y'} {f : X ⟶ Y}
    {g : Y' ⟶ Y} (hf : QuasiCompactArrow Q f) (h : IsPullback p q f g) (hY : Q Y') : Q P :=
  Q.prop_of_iso h.isoPullback.symm (hf g hY)

/-- VI.1.8 (ii), quasi-compact arrows: stable under base change. -/
instance : (QuasiCompactArrow Q).IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ _ _ _ g'} sq hg _ t hZ :=
    hg.of_isPullback ((IsPullback.of_hasPullback g' t).paste_horiz sq) hZ

/-- VI.1.8 (i), quasi-compact arrows: the identities are quasi-compact. -/
instance : (QuasiCompactArrow Q).ContainsIdentities where
  id_mem _ _ g hg := Q.prop_of_iso (asIso (pullback.snd _ g)).symm hg

/-- VI.1.8 (i), quasi-compact arrows: stable under composition. -/
instance : (QuasiCompactArrow Q).IsStableUnderComposition where
  comp_mem f g hf hg _ t hZ :=
    Q.prop_of_iso (pullbackRightPullbackFstIso g t f) (hf _ (hg t hZ))

instance : (QuasiCompactArrow Q).IsMultiplicative where

instance : (QuasiSeparatedArrow Q).IsStableUnderBaseChange :=
  inferInstanceAs (QuasiCompactArrow Q).diagonal.IsStableUnderBaseChange

instance : (QuasiSeparatedArrow Q).IsMultiplicative :=
  inferInstanceAs (QuasiCompactArrow Q).diagonal.IsMultiplicative

instance : (CoherentArrow Q).IsStableUnderBaseChange where
  of_isPullback sq h :=
    ⟨MorphismProperty.of_isPullback sq h.1, MorphismProperty.of_isPullback sq h.2⟩

instance : (CoherentArrow Q).IsMultiplicative where
  id_mem X := ⟨MorphismProperty.id_mem _ X, MorphismProperty.id_mem _ X⟩
  comp_mem f g hf hg := ⟨MorphismProperty.comp_mem _ f g hf.1 hg.1,
    MorphismProperty.comp_mem _ f g hf.2 hg.2⟩

/-- VI.1.8 (i): isomorphisms are coherent; the three kinds of arrows are stable under
composition. -/
theorem isMultiplicative_arrows : (∀ ⦃X Y : E⦄ (f : X ⟶ Y), IsIso f → CoherentArrow Q f) ∧
    (QuasiCompactArrow Q).IsStableUnderComposition ∧
    (QuasiSeparatedArrow Q).IsStableUnderComposition ∧
    (CoherentArrow Q).IsStableUnderComposition :=
  ⟨fun _ _ f _ => MorphismProperty.of_isIso _ f, inferInstance, inferInstance, inferInstance⟩

/-- VI.1.8 (ii): the three kinds of arrows are stable under base change. -/
theorem isStableUnderBaseChange_arrows : (QuasiCompactArrow Q).IsStableUnderBaseChange ∧
    (QuasiSeparatedArrow Q).IsStableUnderBaseChange ∧
    (CoherentArrow Q).IsStableUnderBaseChange :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- VI.1.8.1: every monomorphism is quasi-separated. -/
theorem quasiSeparatedArrow_of_mono {X Y : E} (f : X ⟶ Y) [Mono f] : QuasiSeparatedArrow Q f :=
  MorphismProperty.of_isIso (QuasiCompactArrow Q) (pullback.diagonal f)

/-- VI.1.8 (iv): let `g` be quasi-separated. If `g f` is quasi-compact, so is `f`. -/
theorem QuasiCompactArrow.of_comp {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : QuasiSeparatedArrow Q g) (h : QuasiCompactArrow Q (f ≫ g)) : QuasiCompactArrow Q f := by
  have : (QuasiCompactArrow Q).HasOfPostcompProperty (QuasiSeparatedArrow Q) :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.2 le_rfl
  exact MorphismProperty.of_postcomp _ f g hg h

/-- VI.1.8 (iii): if `g f` is quasi-separated, so is `f`. -/
theorem QuasiSeparatedArrow.of_comp {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : QuasiSeparatedArrow Q (f ≫ g)) : QuasiSeparatedArrow Q f := by
  let u : pullback f f ⟶ pullback (f ≫ g) (f ≫ g) :=
    pullback.lift (pullback.fst f f) (pullback.snd f f) (by
      rw [← Category.assoc, pullback.condition, Category.assoc])
  have hu₁ : u ≫ pullback.fst _ _ = pullback.fst f f := pullback.lift_fst _ _ _
  have hu₂ : u ≫ pullback.snd _ _ = pullback.snd f f := pullback.lift_snd _ _ _
  have hu : Mono u := ⟨fun a b hab => by
    refine pullback.hom_ext ?_ ?_
    · rw [← hu₁, reassoc_of% hab]
    · rw [← hu₂, reassoc_of% hab]⟩
  have hd : pullback.diagonal f ≫ u = pullback.diagonal (f ≫ g) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hu₁, pullback.diagonal_fst, pullback.diagonal_fst]
    · rw [Category.assoc, hu₂, pullback.diagonal_snd, pullback.diagonal_snd]
  refine QuasiCompactArrow.of_comp Q (pullback.diagonal f) u (quasiSeparatedArrow_of_mono Q u) ?_
  rw [hd]
  exact h

/-- VI.1.8 (iv), coherent arrows: let `g` be quasi-separated. If `g f` is coherent, so is `f`. -/
theorem CoherentArrow.of_comp {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : QuasiSeparatedArrow Q g) (h : CoherentArrow Q (f ≫ g)) : CoherentArrow Q f :=
  ⟨QuasiCompactArrow.of_comp Q f g hg h.1, QuasiSeparatedArrow.of_comp Q f g h.2⟩

/-- VI.1.8.2: the fibre product over `S` of two arrows over `S` has the same property. -/
theorem pullbackMap_mem (W : MorphismProperty E) (hW : W = QuasiCompactArrow Q ∨
    W = QuasiSeparatedArrow Q ∨ W = CoherentArrow Q) {S X X' Y Y' : E} {a : X ⟶ S} {a' : X' ⟶ S}
    {b : Y ⟶ S} {b' : Y' ⟶ S} (f : X ⟶ Y) (f' : X' ⟶ Y') (hf : f ≫ b = a) (hf' : f' ≫ b' = a')
    (h : W f) (h' : W f') :
    W (pullback.map a a' b b' f f' (𝟙 S) (by simp [hf]) (by simp [hf'])) := by
  obtain rfl | rfl | rfl := hW
  · exact MorphismProperty.pullbackMap h h' (by simp [hf]) (by simp [hf'])
  · exact MorphismProperty.pullbackMap h h' (by simp [hf]) (by simp [hf'])
  · exact MorphismProperty.pullbackMap h h' (by simp [hf]) (by simp [hf'])

/-- VI.1.13: an object `X` is quasi-separated if all arrows `S → X` with `S` quasi-compact are
quasi-compact. -/
def QuasiSeparatedObject (X : E) : Prop := ∀ ⦃S : E⦄ (f : S ⟶ X), Q S → QuasiCompactArrow Q f

variable {Q}

/-- VI.1.14 (i): if `Y` is quasi-compact and `f : X → Y` is quasi-compact, then `X` is
quasi-compact. -/
theorem QuasiCompactArrow.source {X Y : E} {f : X ⟶ Y} (hf : QuasiCompactArrow Q f) (hY : Q Y) :
    Q X :=
  hf.of_isPullback (IsPullback.id_horiz f) hY

omit [Q.IsClosedUnderIsomorphisms] in
/-- VI.1.14 (i): if `Y` is quasi-separated and `X` is quasi-compact, then `f : X → Y` is
quasi-compact. -/
theorem QuasiSeparatedObject.quasiCompactArrow {X Y : E} (hY : QuasiSeparatedObject Q Y)
    (f : X ⟶ Y) (hX : Q X) : QuasiCompactArrow Q f :=
  hY f hX

/-- VI.1.14 (i): if `Y` is coherent, then `f : X → Y` is quasi-compact if and only if `X` is. -/
theorem quasiCompactArrow_iff {X Y : E} (hY : Q Y) (hY' : QuasiSeparatedObject Q Y) (f : X ⟶ Y) :
    QuasiCompactArrow Q f ↔ Q X :=
  ⟨fun hf => hf.source hY, fun hX => hY' f hX⟩

/-- VI.1.14 (ii), quasi-separated case: if `Y` and `f : X → Y` are quasi-separated, so is `X`. -/
theorem QuasiSeparatedArrow.source {X Y : E} {f : X ⟶ Y} (hf : QuasiSeparatedArrow Q f)
    (hY : QuasiSeparatedObject Q Y) : QuasiSeparatedObject Q X := fun _ g hS =>
  QuasiCompactArrow.of_comp Q g f hf (hY (g ≫ f) hS)

/-- VI.1.14 (ii), coherent case. -/
theorem CoherentArrow.source {X Y : E} {f : X ⟶ Y} (hf : CoherentArrow Q f) (hY : Q Y)
    (hY' : QuasiSeparatedObject Q Y) : Q X ∧ QuasiSeparatedObject Q X :=
  ⟨hf.1.source hY, QuasiSeparatedArrow.source hf.2 hY'⟩

/-- VI.1.15, first part: a subobject of a quasi-separated object is quasi-separated. -/
theorem QuasiSeparatedObject.of_mono {X Y : E} (f : X ⟶ Y) [Mono f]
    (hY : QuasiSeparatedObject Q Y) : QuasiSeparatedObject Q X :=
  QuasiSeparatedArrow.source (quasiSeparatedArrow_of_mono Q f) hY

end General

section Topos

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- Quasi-compact objects of the topos of sheaves, as a property of objects. -/
def quasiCompactObjects (J : GrothendieckTopology C) : ObjectProperty (Sheaf J (Type w)) :=
  fun X => Sheaf.IsQuasiCompact X

instance : (quasiCompactObjects J).IsClosedUnderIsomorphisms :=
  ⟨fun e hX => isQuasiCompact_of_epi e.hom hX⟩

/-- The two definitions of a quasi-separated object agree. -/
theorem quasiSeparatedObject_iff (X : Sheaf J (Type w)) :
    QuasiSeparatedObject (quasiCompactObjects J) X ↔ IsQuasiSeparatedObject X :=
  ⟨fun h _ _ f g hU hV => h f hU g hV, fun h U f hU V g hV => h U V f g hU hV⟩

/-- Let `P` be a generating class of objects and `S` a quasi-compact object, with arrows `S → X` and
`T → X`. If `G ×_X T` is quasi-compact for all arrows `G → S` with `G` in `P`, then so is
`S ×_X T`. -/
theorem isQuasiCompact_pullback {P : ObjectProperty (Sheaf J (Type w))} (hP : P.IsSeparating)
    {S T X : Sheaf J (Type w)} (f : S ⟶ X) (g : T ⟶ X) (hS : Sheaf.IsQuasiCompact S)
    (h : ∀ ⦃G⦄, P G → ∀ t : G ⟶ S, Sheaf.IsQuasiCompact (pullback (t ≫ f) g)) :
    Sheaf.IsQuasiCompact (pullback f g) := by
  have : Balanced (Sheaf J (Type w)) := ExposeII.sheaf_balanced J
  have hE := ExposeIV.exactness_sheaf J
  have hcop := hE.hasCoproducts
  -- finitely many generators cover `S`
  obtain ⟨ι, G, hG⟩ := ExposeIV.sheaf_exists_isSeparating J
  obtain ⟨Q₀, hQ₀P, hQ₀, hdet⟩ := exists_small_isDetecting (ObjectProperty.ofObj G)
    hG.isDetecting P hP.isDetecting
  let I := Σ k : Shrink.{w} (Subtype Q₀), ((equivShrink _).symm k).1 ⟶ S
  let A : I → Sheaf J (Type w) := fun i => ((equivShrink _).symm i.1).1
  have hepi : Epi (Sigma.desc fun i : I => i.2) := (Giraud.epi_desc_iff A _).2 fun Y a b hab =>
    hdet.isSeparating _ _ fun Z hZ t => by
      have e : ((equivShrink (Subtype Q₀)).symm (equivShrink _ ⟨Z, hZ⟩)) = ⟨Z, hZ⟩ :=
        Equiv.symm_apply_apply _ _
      have h := hab ⟨equivShrink _ ⟨Z, hZ⟩, eqToHom (congrArg Subtype.val e) ≫ t⟩
      rw [Category.assoc, Category.assoc, cancel_epi] at h
      exact h
  obtain ⟨F, hF, hFs⟩ := hS I A (fun i => i.2) ((Sheaf.isLocallySurjective_iff_epi _).2 hepi)
  have hFe : Epi (Sigma.desc fun i : F => i.1.2) := (Sheaf.isLocallySurjective_iff_epi _).1 hFs
  have : Finite F := hF
  let p : (∐ fun i : F => A i.1) ⟶ S := Sigma.desc fun i : F => i.1.2
  -- so finitely many fibre products cover `S ×_X T`
  let B : F → Sheaf J (Type w) := fun i => pullback (i.1.2 ≫ f) g
  let β : ∀ i : F, B i ⟶ pullback f g := fun i =>
    pullback.lift (pullback.fst _ _ ≫ i.1.2) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition])
  have hβ : Epi (Sigma.desc β) := (Giraud.epi_desc_iff B β).2 fun Y a b hab => by
    have : Epi (pullback.snd p (pullback.fst f g)) :=
      hE.epi_of_isPullback (IsPullback.of_hasPullback _ _)
    rw [← cancel_epi (pullback.snd p (pullback.fst f g))]
    refine hE.hom_ext_of_sigma (fun i : F => A i.1) (pullback.fst p (pullback.fst f g))
      fun i W t s hts => ?_
    have hw : (s ≫ i.1.2) = t ≫ pullback.snd p (pullback.fst f g) ≫ pullback.fst f g := by
      rw [← pullback.condition, reassoc_of% hts, Sigma.ι_desc]
    have hw' : s ≫ i.1.2 ≫ f = (t ≫ pullback.snd p (pullback.fst f g) ≫ pullback.snd f g) ≫ g := by
      rw [reassoc_of% hw, pullback.condition, Category.assoc, Category.assoc]
    let l : W ⟶ B i := pullback.lift s _ ((Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).trans hw'))
    have hl : t ≫ pullback.snd p (pullback.fst f g) = l ≫ β i := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hw]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [reassoc_of% hl, reassoc_of% hl, hab i]
  exact isQuasiCompact_of_finite_cover B β fun i => h (hQ₀P _ ((equivShrink _).symm i.1.1).2) i.1.2

/-- VI.1.10 (i): in a topos with a generating class `P` of quasi-compact objects, an arrow `X → Y`
is quasi-compact if and only if `X ×_Y S` is quasi-compact for all arrows `S → Y` with `S` in
`P`. -/
theorem quasiCompactArrow_iff_of_isSeparating {P : ObjectProperty (Sheaf J (Type w))}
    (hP : P.IsSeparating) (hqc : ∀ X, P X → Sheaf.IsQuasiCompact X) {X Y : Sheaf J (Type w)}
    (f : X ⟶ Y) : QuasiCompactArrow (quasiCompactObjects J) f ↔
      ∀ ⦃S⦄ (g : S ⟶ Y), P S → Sheaf.IsQuasiCompact (pullback f g) := by
  refine ⟨fun h S g hS => h g (hqc S hS), fun h Y' g hY' => ?_⟩
  exact isQuasiCompact_of_epi (pullbackSymmetry g f).hom
    (isQuasiCompact_pullback hP g f hY' fun G hG t =>
      isQuasiCompact_of_epi (pullbackSymmetry f (t ≫ g)).hom (h (t ≫ g) hG))

/-- VI.1.18: in a topos with a generating class `P` of quasi-compact objects, an object `Y` is
quasi-separated if and only if all arrows `X → Y` with `X` in `P` are quasi-compact. -/
theorem quasiSeparatedObject_iff_of_isSeparating {P : ObjectProperty (Sheaf J (Type w))}
    (hP : P.IsSeparating) (hqc : ∀ X, P X → Sheaf.IsQuasiCompact X) (Y : Sheaf J (Type w)) :
    IsQuasiSeparatedObject Y ↔
      ∀ ⦃X⦄ (f : X ⟶ Y), P X → QuasiCompactArrow (quasiCompactObjects J) f := by
  rw [← quasiSeparatedObject_iff]
  refine ⟨fun h X f hX => h f (hqc X hX), fun h Z f hZ => ?_⟩
  rw [quasiCompactArrow_iff_of_isSeparating hP hqc]
  intro X g hX
  exact isQuasiCompact_of_epi (pullbackSymmetry g f).hom (h g hX f hZ)

/-- VI.2.1, last part: in 2.1 (i), all objects of the generating class are coherent. -/
theorem isCoherentObject_of_mem {P : ObjectProperty (Sheaf J (Type w))} (hP : P.IsSeparating)
    (hqc : ∀ X, P X → Sheaf.IsQuasiCompact X)
    (hpb : ∀ ⦃X Y Z : Sheaf J (Type w)⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z →
      P (pullback f g)) {X : Sheaf J (Type w)} (hX : P X) : IsCoherentObject X := by
  refine ⟨hqc X hX, (quasiSeparatedObject_iff_of_isSeparating hP hqc X).2 fun Y f hY => ?_⟩
  rw [quasiCompactArrow_iff_of_isSeparating hP hqc]
  exact fun S g hS => hqc _ (hpb f g hY hS hX)

/-- A locally coherent topos (2.3) has a generating class of coherent objects. So it satisfies the
older and weaker definition `IsLocallyCoherentTopos`. -/
theorem IsLocallyAlgebraicTopos.isLocallyCoherentTopos (hJ : IsLocallyAlgebraicTopos J) :
    IsLocallyCoherentTopos J := by
  obtain ⟨P, hsep, hqc, hpb⟩ := hJ
  exact hsep.of_le fun X hX => isCoherentObject_of_mem hsep hqc hpb hX

end Topos

end SGA.SGA4.ExposeVI
