/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Ind.Generators
import SGA.SGA4.ExposeI.GeneratingFamilies
import SGA.SGA4.ExposeI.IndFunctors
import SGA.SGA4.ExposeIV.CanonicalTopology
import SGA.SGA4.ExposeVI.FilteredColimits
import SGA.SGA4.ExposeVI.NoetherianTopoi
import SGA.Foundations.Topos.LocallyPresentable

/-!
# SGA 4 VI 1.24–1.26, 2.9, 2.14: a topos as a category of ind-objects

`E` is a topos (any category with `[IsTopos E]`). `E_PF` is mathlib's `isFinitelyPresentable E`.
A full subcategory is given by a property `P` of objects; `Ind(P) → E` is `Ind.extend P.ι`.

* 1.24.2 c): the objects of `E_PF` form an essentially small category.
* 1.24, 1.24.2, 1.25, 1.26: when `Ind` of the coherent objects is `E`. `essSurj_indExtend_iff`:
  `Ind(P) → E` is essentially surjective iff every object is a filtered colimit of objects in `P`.
* 2.9.1: perfect topoi, locally perfect topoi.
* 2.14: a locally noetherian topos that is quasi-separated satisfies 1.25; a noetherian topos is
  perfect.
-/

universe w u u'

open CategoryTheory Limits Opposite
open SGA.SGA4.ExposeIV SGA.SGA4.ExposeI

namespace SGA.SGA4.ExposeVI.Topos

variable {E : Type u} [Category.{w} E] [hE : IsTopos E]

/-! ### Generating classes are dense; smallness -/

/-- In a topos, a generating class of objects generates by strict epimorphisms: it is dense. -/
theorem isDense_of_isSeparating {P : ObjectProperty E} (hP : P.IsSeparating) : P.ι.IsDense := by
  rw [← generatesByStrictEpi_iff_isDense]
  intro X
  rw [Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Z
  rw [Presieve.isSheafFor_iff_generate]
  refine EpimorphicSieve.isSheafFor_yoneda (fun Y a b hab ↦ hP _ _ fun G hG f ↦ ?_) Z
  exact hab f ⟨G, 𝟙 G, f, hG, Category.id_comp f⟩

omit hE in
/-- A dense class is generating. -/
theorem isSeparating_of_isDense {P : ObjectProperty E} [P.ι.IsDense] : P.IsSeparating := by
  intro X Y a b hab
  refine (P.ι.denseAt X).hom_ext fun g ↦ ?_
  have := hab g.left.1 g.left.2 g.hom
  simpa using this

theorem isDense_iff_isSeparating (P : ObjectProperty E) : P.ι.IsDense ↔ P.IsSeparating :=
  ⟨fun _ ↦ isSeparating_of_isDense, isDense_of_isSeparating⟩

variable (E) in
/-- The objects of `E_PF` form an essentially small category (VI.1.24.2 c), second part). -/
instance essentiallySmall_isFinitelyPresentable :
    EssentiallySmall.{w} (ObjectProperty.isFinitelyPresentable.{w} E).FullSubcategory := by
  obtain ⟨κ₀, h⟩ := hE.isGrothendieckTopos.exists_isCardinalLocallyPresentable
  have := Cardinal.fact_isRegular_aleph0.{w}
  obtain ⟨κ, hκ, hκ₀, hκ'⟩ : ∃ κ : Cardinal.{w}, ∃ _ : Fact κ.IsRegular, κ₀ ≤ κ ∧
      Cardinal.aleph0 ≤ κ :=
    ⟨Order.succ (max κ₀ Cardinal.aleph0),
      ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩,
      (le_max_left _ _).trans (Order.le_succ _), (le_max_right _ _).trans (Order.le_succ _)⟩
  have := h κ hκ₀
  have hle : ObjectProperty.isFinitelyPresentable.{w} E ≤ isCardinalPresentable.{w} E κ :=
    isCardinalPresentable_monotone E hκ'
  have : ObjectProperty.EssentiallySmall.{w} (isCardinalPresentable.{w} E κ) := inferInstance
  have : EssentiallySmall.{w} (isCardinalPresentable.{w} E κ).FullSubcategory := inferInstance
  exact essentiallySmall_of_fully_faithful (ObjectProperty.ιOfLE hle)

/-- VI.1.23 (ii), restated: in a topos with a generating class of quasi-compact objects, a coherent
object is finitely presentable: `E_coh ⊂ E_PF`. -/
theorem coherentObjects_le_isFinitelyPresentable {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E) :
    coherentObjects E ≤ ObjectProperty.isFinitelyPresentable.{w} E := by
  intro X hX
  rw [ObjectProperty.isFinitelyPresentable,
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun I _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  refine Types.FilteredColimit.isColimitOf' _ _ (fun t ↦ ?_) (fun i a b h ↦ ?_)
  · obtain ⟨i, s, hs⟩ := IsCoherent.exists_fac hP hqc hX hc t
    exact ⟨i, s, hs.symm⟩
  · exact IsQuasiCompact.exists_eq hX.1 hc a b h

/-! ### Finite colimits of coherent objects -/

theorem isCoherent_of_isInitial {X : E} (hX : IsInitial X) : IsCoherent X := by
  have h : IsCoherent (∐ (PEmpty.elim : PEmpty.{w + 1} → E)) :=
    (isCoherent_sigma_iff _).2 ⟨fun i ↦ i.elim, Set.toFinite _⟩
  have hI : IsInitial (∐ (PEmpty.elim : PEmpty.{w + 1} → E)) :=
    IsInitial.ofUniqueHom (fun Y ↦ Sigma.desc fun i ↦ i.elim)
      (fun Y m ↦ Sigma.hom_ext _ _ fun i ↦ i.elim)
  exact h.of_iso (hI.uniqueUpToIso hX)

/-- VI.1.4, for coherent objects: a finite sum of coherent objects is coherent. -/
theorem isCoherent_sigma {ι : Type w} [Finite ι] (X : ι → E) (hX : ∀ i, IsCoherent (X i)) :
    IsCoherent (∐ X) :=
  (isCoherent_sigma_iff X).2 ⟨hX, Set.toFinite _⟩

instance : (coherentObjects E).IsClosedUnderIsomorphisms where
  of_iso e h := IsCoherent.of_iso e h

instance : (coherentObjects E).IsStableUnderRetracts where
  of_retract r h := IsCoherent.of_retract r h

/-- If cokernels of double arrows of objects of `P` are in `P`, and finite sums too, then finite
colimits are in `P`. -/
theorem isClosedUnderColimitsOfShape_of_coequalizer {P : ObjectProperty E}
    [P.IsClosedUnderIsomorphisms]
    (hsum : ∀ {ι : Type w} [Finite ι] (X : ι → E), (∀ i, P (X i)) → P (∐ X))
    (hcoeq : ∀ {X Y : E} (f g : X ⟶ Y), P X → P Y → P (coequalizer f g))
    (J : Type) [SmallCategory J] [FinCategory J] : P.IsClosedUnderColimitsOfShape J := by
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  -- the sums of the terms, and of the sources of the arrows
  let A := Σ p : J × J, p.1 ⟶ p.2
  let X₁ : ULift.{w} A → E := fun f ↦ F.obj f.down.1.1
  let X₂ : ULift.{w} J → E := fun j ↦ F.obj j.down
  let c₁ : Cofan fun f : A ↦ F.obj f.1.1 := Cofan.mk (∐ X₁) fun f ↦ Sigma.ι X₁ ⟨f⟩
  let c₂ : Cofan F.obj := Cofan.mk (∐ X₂) fun j ↦ Sigma.ι X₂ ⟨j⟩
  have h₁ : IsColimit c₁ := Cofan.IsColimit.mk _
    (fun t ↦ Sigma.desc (f := X₁) fun f ↦ t.inj f.down)
    (fun t f ↦ Sigma.ι_desc (f := X₁) _ ⟨f⟩) (fun t m hm ↦ Sigma.hom_ext (f := X₁) _ _ fun f ↦
      (hm f.down).trans (Sigma.ι_desc (f := X₁) (fun f ↦ t.inj f.down) f).symm)
  have h₂ : IsColimit c₂ := Cofan.IsColimit.mk _
    (fun t ↦ Sigma.desc (f := X₂) fun f ↦ t.inj f.down)
    (fun t f ↦ Sigma.ι_desc (f := X₂) _ ⟨f⟩) (fun t m hm ↦ Sigma.hom_ext (f := X₂) _ _ fun f ↦
      (hm f.down).trans (Sigma.ι_desc (f := X₂) (fun f ↦ t.inj f.down) f).symm)
  let s : c₁.pt ⟶ c₂.pt := Cofan.IsColimit.desc h₁ fun f ↦ F.map f.2 ≫ Sigma.ι X₂ ⟨f.1.2⟩
  let t : c₁.pt ⟶ c₂.pt := Cofan.IsColimit.desc h₁ fun f ↦ Sigma.ι X₂ ⟨f.1.1⟩
  have hs : ∀ f : A, c₁.ι.app ⟨f⟩ ≫ s = F.map f.2 ≫ c₂.ι.app ⟨f.1.2⟩ := fun f ↦
    Cofan.IsColimit.fac h₁ _ f
  have ht : ∀ f : A, c₁.ι.app ⟨f⟩ ≫ t = c₂.ι.app ⟨f.1.1⟩ := fun f ↦
    Cofan.IsColimit.fac h₁ _ f
  have hc := HasColimitOfHasCoproductsOfHasCoequalizers.buildIsColimit s t hs ht h₁ h₂
    (coequalizerIsCoequalizer s t)
  have hP : P (coequalizer s t) := hcoeq s t (hsum X₁ fun f ↦ hF _) (hsum X₂ fun j ↦ hF _)
  exact P.prop_of_iso (hc.coconePointUniqueUpToIso (colimit.isColimit F)) hP

/-! ### 1.24, 1.25 -/

/-- VI.1.24, first part: if `P` consists of coherent objects, the functor `Ind(P) → E` is fully
faithful. Here `E` has a generating class of quasi-compact objects, as in 1.23 (ii) which SGA uses
for this. -/
theorem indExtend_coherent_fullyFaithful {Q : ObjectProperty E} (hQ : Q.IsSeparating)
    (hqc : Q ≤ quasiCompact E) (P : ObjectProperty E) (hP : P ≤ coherentObjects E) :
    (Ind.extend P.ι).Full ∧ (Ind.extend P.ι).Faithful :=
  Ind.extend_ι_full_and_faithful P
    (hP.trans (coherentObjects_le_isFinitelyPresentable hQ hqc))

theorem essentiallySmall_of_le_isFinitelyPresentable (P : ObjectProperty E)
    (hP : P ≤ ObjectProperty.isFinitelyPresentable.{w} E) :
    EssentiallySmall.{w} P.FullSubcategory :=
  essentiallySmall_of_fully_faithful (ObjectProperty.ιOfLE hP)

/-- VI.1.24, (i) ⇔ (ii) ⇔ (iii): let `E` be a topos with a generating class of coherent objects, and
let `P` be a class of coherent objects that is stable under direct factors. Then `Ind(P) → E` is an
equivalence if and only if `P` is generating and stable under finite colimits, if and only if `P` is
the class of all coherent objects and every object of `E_PF` is coherent. -/
theorem indExtend_coherent_tfae (hcoh : (coherentObjects E).IsSeparating) (P : ObjectProperty E)
    [P.IsStableUnderRetracts] (hP : P ≤ coherentObjects E) :
    List.TFAE [(Ind.extend P.ι).EssSurj, (Ind.extend P.ι).IsEquivalence,
      P.IsSeparating ∧ ∀ (J : Type) [SmallCategory J] [FinCategory J],
        P.IsClosedUnderColimitsOfShape J,
      P = coherentObjects E ∧ ObjectProperty.isFinitelyPresentable.{w} E ≤ coherentObjects E] := by
  have hle := coherentObjects_le_isFinitelyPresentable hcoh (coherentObjects_le (E := E))
  have := essentiallySmall_of_le_isFinitelyPresentable P (hP.trans hle)
  obtain ⟨_, _⟩ := indExtend_coherent_fullyFaithful hcoh coherentObjects_le P hP
  tfae_have 1 → 2 := fun _ ↦ { }
  tfae_have 2 → 1 := fun _ ↦ inferInstance
  tfae_have 2 ↔ 3 := by
    rw [Ind.extend_isEquivalence_iff_closedUnderFiniteColimits P, isDense_iff_isSeparating]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hP.trans hle, h.2⟩⟩
  tfae_have 2 ↔ 4 := by
    rw [Ind.extend_isEquivalence_iff_eq P, isDense_iff_isSeparating]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨le_antisymm hP (h ▸ hle), h ▸ hP⟩
    · rintro ⟨rfl, h⟩
      exact ⟨hcoh, le_antisymm hle h⟩
  tfae_finish

/-- VI.1.25: let `E` be a topos with a generating class of coherent objects. The following are
equivalent: (i) every object is a filtered colimit of coherent objects; (i bis) `Ind(E_coh) → E` is
an equivalence; (ii) finite colimits of coherent objects are coherent; (ii bis) cokernels of double
arrows of coherent objects are coherent; (iii) every object of `E_PF` is coherent. -/
theorem indExtend_coherentObjects_tfae (hcoh : (coherentObjects E).IsSeparating) :
    List.TFAE [(Ind.extend (coherentObjects E).ι).EssSurj,
      (Ind.extend (coherentObjects E).ι).IsEquivalence,
      ∀ (J : Type) [SmallCategory J] [FinCategory J],
        (coherentObjects E).IsClosedUnderColimitsOfShape J,
      ∀ ⦃X Y : E⦄ (f g : X ⟶ Y), IsCoherent X → IsCoherent Y → IsCoherent (coequalizer f g),
      ObjectProperty.isFinitelyPresentable.{w} E ≤ coherentObjects E] := by
  have h := indExtend_coherent_tfae hcoh (coherentObjects E) le_rfl
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := (h.out 2 3).trans (and_iff_right hcoh)
  tfae_have 2 ↔ 5 := (h.out 2 4).trans (and_iff_right rfl)
  tfae_have 3 → 4 := by
    intro h X Y f g hX hY
    have := h WalkingParallelPair
    refine (coherentObjects E).prop_of_isColimit (colimit.isColimit (parallelPair f g)) ?_
    rintro (_ | _)
    exacts [hX, hY]
  tfae_have 4 → 3 := fun h J _ _ ↦
    isClosedUnderColimitsOfShape_of_coequalizer (P := coherentObjects E)
      (fun X hX ↦ isCoherent_sigma X hX)
      (fun f g hX hY ↦ h f g hX hY) J
  tfae_finish

/-- `Ind(P) → E` is essentially surjective iff every object of `E` is a filtered colimit of objects
in `P` (the form of VI.1.25 (i) in SGA). -/
theorem essSurj_indExtend_iff (P : ObjectProperty E) :
    (Ind.extend P.ι).EssSurj ↔ ∀ X : E, ∃ (I : Type w) (_ : SmallCategory I) (_ : IsFiltered I)
      (F : I ⥤ E) (c : Cocone F), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X) ∧
        ∀ i, P (F.obj i) := by
  constructor
  · intro h X
    obtain ⟨Y, ⟨e⟩⟩ := h.mem_essImage X
    obtain ⟨J, _, _, K, ι, ⟨hc⟩⟩ := Ind.exists_isColimit Y
    let c := (Ind.extend P.ι).mapCocone (Cocone.mk Y ι)
    have hc' : IsColimit c := isColimitOfPreserves (Ind.extend P.ι) hc
    let iso : K ⋙ Ind.yoneda ⋙ Ind.extend P.ι ≅ K ⋙ P.ι :=
      Functor.isoWhiskerLeft K (Ind.extendIso P.ι)
    exact ⟨J, inferInstance, inferInstance, K ⋙ P.ι, (Cocone.precompose iso.inv).obj c,
      ⟨(IsColimit.precomposeInvEquiv iso c).symm hc'⟩, ⟨e⟩, fun j ↦ (K.obj j).property⟩
  · intro h
    refine ⟨fun X ↦ ?_⟩
    obtain ⟨I, _, _, F, c, ⟨hc⟩, ⟨e⟩, hP⟩ := h X
    let F' : I ⥤ P.FullSubcategory := P.lift F hP
    let Y : Ind P.FullSubcategory := colimit (F' ⋙ Ind.yoneda)
    refine ⟨Y, ⟨?_⟩⟩
    exact preservesColimitIso (Ind.extend P.ι) (F' ⋙ Ind.yoneda) ≪≫
      HasColimit.isoOfNatIso (Functor.isoWhiskerLeft F' (Ind.extendIso P.ι)) ≪≫
      (colimit.isColimit (F' ⋙ P.ι)).coconePointUniqueUpToIso hc ≪≫ e

variable (E) in
/-- The equivalent conditions of VI.1.25, in the form (ii bis): the coherent objects generate `E`,
and the cokernel of a double arrow of coherent objects is coherent. -/
def HasCoherentCokernels : Prop :=
  (coherentObjects E).IsSeparating ∧
    ∀ ⦃X Y : E⦄ (f g : X ⟶ Y), IsCoherent X → IsCoherent Y → IsCoherent (coequalizer f g)

/-- VI.1.26: if `E` satisfies the conditions of 1.25, so does `E/S`. -/
theorem HasCoherentCokernels.over (h : HasCoherentCokernels E) (S : E) :
    HasCoherentCokernels (Over S) := by
  constructor
  · have := isSeparating_over h.1 S
    convert! this using 1
    ext X
    exact isCoherent_over_iff X
  · intro X Y f g hX hY
    rw [isCoherent_over_iff] at hX hY ⊢
    have h₁ := h.2 f.left g.left hX hY
    have hc : IsColimit ((Over.forget S).mapCocone (colimit.cocone (parallelPair f g))) :=
      isColimitOfPreserves (Over.forget S) (colimit.isColimit (parallelPair f g))
    exact h₁.of_iso ((colimit.isColimit (parallelPair f.left g.left)).coconePointsIsoOfNatIso hc
      (parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)))

/-- `E` satisfies the conditions of VI.1.25 if and only if `Ind(E_coh) → E` is an equivalence. -/
theorem HasCoherentCokernels.isEquivalence (h : HasCoherentCokernels E) :
    (Ind.extend (coherentObjects E).ι).IsEquivalence :=
  ((indExtend_coherentObjects_tfae h.1).out 2 4).2 h.2

/-! ### 1.24.2: the category `E_PF` -/

/-- VI.1.24.2 a): if `E` has a generating class of coherent objects, `Ind(E_PF) → E` is an
equivalence. -/
theorem indExtend_isFinitelyPresentable_isEquivalence (hcoh : (coherentObjects E).IsSeparating) :
    (Ind.extend (ObjectProperty.isFinitelyPresentable.{w} E).ι).IsEquivalence := by
  have hle := coherentObjects_le_isFinitelyPresentable hcoh (coherentObjects_le (E := E))
  have := isDense_of_isSeparating hcoh
  have := essentiallySmall_of_le_isFinitelyPresentable (coherentObjects E) hle
  exact Ind.extend_isEquivalence_of_le (coherentObjects E) _ (fun _ _ _ ↦ inferInstance) le_rfl hle

/-- VI.1.23 (i): an object of `E_PF` is quasi-compact. -/
theorem isQuasiCompact_of_isFinitelyPresentable (X : E) [IsFinitelyPresentable.{w} X] :
    IsQuasiCompact X :=
  isQuasiCompact_of_exists_eq fun I _ _ Y c hc i a b h ↦ by
    obtain ⟨k, s, t, hst⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc (i := i) (j := i) a b h
    refine ⟨IsFiltered.coeq s t, s ≫ IsFiltered.coeqHom s t, ?_⟩
    have h₁ : b ≫ Y.map (s ≫ IsFiltered.coeqHom s t) = b ≫ Y.map (t ≫ IsFiltered.coeqHom s t) := by
      rw [IsFiltered.coeq_condition]
    rw [h₁, Y.map_comp, Y.map_comp, reassoc_of% hst]

/-- In a topos with a generating class of coherent objects, every quasi-compact object is a quotient
of a coherent object. -/
theorem IsQuasiCompact.exists_epi_coherent (hcoh : (coherentObjects E).IsSeparating) {X : E}
    (hX : IsQuasiCompact X) : ∃ (X₀ : E) (p : X₀ ⟶ X), IsCoherent X₀ ∧ Epi p := by
  obtain ⟨κ, _, G, p, hG, hp⟩ := hX.exists_finite_cover hcoh
  exact ⟨∐ G, Sigma.desc p, isCoherent_sigma G hG, EpimorphicFamily.desc_iff.2 hp⟩

/-- VI.1.24.2 b): if `E` has a generating class of coherent objects, the objects of `E_PF` are the
direct factors of the cokernels of double arrows of coherent objects. -/
theorem isFinitelyPresentable_iff_retract (hcoh : (coherentObjects E).IsSeparating) (X : E) :
    IsFinitelyPresentable.{w} X ↔ ∃ (X₁ X₀ : E) (a b : X₁ ⟶ X₀),
      IsCoherent X₁ ∧ IsCoherent X₀ ∧ Nonempty (Retract X (coequalizer a b)) := by
  have hle := coherentObjects_le_isFinitelyPresentable hcoh (coherentObjects_le (E := E))
  constructor
  · intro hX
    obtain ⟨X₀, p, hX₀, hp⟩ := (isQuasiCompact_of_isFinitelyPresentable X).exists_epi_coherent hcoh
    -- the kernel pair of `p` is a filtered colimit of objects of `E_PF`
    have := indExtend_isFinitelyPresentable_isEquivalence hcoh
    let G := Ind.extend (ObjectProperty.isFinitelyPresentable.{w} E).ι
    obtain ⟨I, _, _, K, ι, ⟨hι⟩⟩ := Ind.exists_isColimit (G.objPreimage (pullback p p))
    have hG := isColimitOfPreserves G hι
    let e := Ind.extendIso (ObjectProperty.isFinitelyPresentable.{w} E).ι
    obtain ⟨q, hq, hqe⟩ : ∃ q : ∀ i : I, (K.obj i).obj ⟶ pullback p p,
        (∀ {i j : I} (t : i ⟶ j), (K.map t).hom ≫ q j = q i) ∧ EpimorphicFamily q := by
      refine ⟨fun i ↦ e.inv.app (K.obj i) ≫ G.map (ι.app i) ≫
        (G.objObjPreimageIso (pullback p p)).hom, fun {i j} t ↦ ?_, fun Z a b hab ↦ ?_⟩
      · have h₁ : (K.map t).hom ≫ e.inv.app (K.obj j) =
          e.inv.app (K.obj i) ≫ G.map (Ind.yoneda.map (K.map t)) := e.inv.naturality (K.map t)
        have h₂ : Ind.yoneda.map (K.map t) ≫ ι.app j = ι.app i := by simpa using ι.naturality t
        rw [reassoc_of% h₁, ← Functor.map_comp_assoc G, h₂]
      · rw [← cancel_epi (G.objObjPreimageIso (pullback p p)).hom]
        refine hG.hom_ext fun i ↦ ?_
        change G.map (ι.app i) ≫ _ ≫ a = G.map (ι.app i) ≫ _ ≫ b
        have h := hab i
        rw [← cancel_epi (e.inv.app (K.obj i))]
        simpa only [Category.assoc] using h
    -- the cokernels of the parts
    let X' (i : I) : E := coequalizer (q i ≫ pullback.fst p p) (q i ≫ pullback.snd p p)
    let π (i : I) : X₀ ⟶ X' i := coequalizer.π _ _
    have hπ {i j : I} (t : i ⟶ j) : (q i ≫ pullback.fst p p) ≫ π j =
        (q i ≫ pullback.snd p p) ≫ π j := by
      have h := coequalizer.condition (q j ≫ pullback.fst p p) (q j ≫ pullback.snd p p)
      rw [← hq t, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      rw [Category.assoc, Category.assoc] at h
      exact congrArg ((K.map t).hom ≫ ·) h
    let l {i j : I} (t : i ⟶ j) : X' i ⟶ X' j := coequalizer.desc (π j) (hπ t)
    have hl {i j : I} (t : i ⟶ j) : π i ≫ l t = π j := coequalizer.π_desc _ _
    have hext {i : I} {Z : E} {a b : X' i ⟶ Z} (h : π i ≫ a = π i ≫ b) : a = b :=
      coequalizer.hom_ext h
    let L : I ⥤ E :=
      { obj := X'
        map := fun t ↦ l t
        map_id := fun i ↦ hext (by rw [hl (𝟙 i), Category.comp_id])
        map_comp := fun s t ↦ hext (by
          rw [hl (s ≫ t), ← Category.assoc, hl s, hl t]) }
    let u (i : I) : X' i ⟶ X := coequalizer.desc p (by
      rw [Category.assoc, Category.assoc, pullback.condition])
    have hu (i : I) : π i ≫ u i = p := coequalizer.π_desc _ _
    let c : Cocone L :=
      { pt := X
        ι :=
          { app := u
            naturality := fun i j t ↦ hext (by
              change π i ≫ l t ≫ u j = π i ≫ u i ≫ 𝟙 X
              rw [← Category.assoc, hl t, hu, Category.comp_id, hu]) } }
    have hne : Nonempty I := IsFiltered.nonempty
    have hc : IsColimit c := by
      have hL (s : Cocone L) (i j : I) : π i ≫ s.ι.app i = π j ≫ s.ι.app j := by
        have key {i j : I} (t : i ⟶ j) : π i ≫ s.ι.app i = π j ≫ s.ι.app j := by
          rw [← s.w t]
          change π i ≫ l t ≫ _ = _
          rw [← Category.assoc, hl t]
        exact (key (IsFiltered.leftToMax i j)).trans (key (IsFiltered.rightToMax i j)).symm
      let i₀ := hne.some
      have hdesc (s : Cocone L) : pullback.fst p p ≫ π i₀ ≫ s.ι.app i₀ =
          pullback.snd p p ≫ π i₀ ≫ s.ι.app i₀ := by
        refine hqe _ _ fun i ↦ ?_
        rw [hL s i₀ i]
        have := coequalizer.condition (q i ≫ pullback.fst p p) (q i ≫ pullback.snd p p)
        change (q i ≫ pullback.fst p p) ≫ π i = (q i ≫ pullback.snd p p) ≫ π i at this
        simp only [Category.assoc] at this
        rw [reassoc_of% this]
      have hcoeq := ((IsTopos.exactness E).effectiveEpi p)
      have hex (s : Cocone L) : ∃ d : X ⟶ s.pt, p ≫ d = π i₀ ≫ s.ι.app i₀ :=
        ⟨EffectiveEpi.desc p (π i₀ ≫ s.ι.app i₀) (fun {Z} g₁ g₂ h ↦ by
          have h' := congrArg (fun t ↦ pullback.lift g₁ g₂ h ≫ t) (hdesc s)
          simp only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] at h'
          simpa only [Category.assoc] using h'), EffectiveEpi.fac p _ _⟩
      choose d hd using hex
      exact
        { desc := d
          fac := fun s i ↦ hext (by
            change π i ≫ u i ≫ d s = π i ≫ s.ι.app i
            rw [← Category.assoc, hu, hd, hL s i₀ i])
          uniq := fun s m hm ↦ by
            rw [← cancel_epi p, hd, ← hm i₀]
            change p ≫ m = π i₀ ≫ u i₀ ≫ m
            rw [← Category.assoc, hu] }
    obtain ⟨i, v, hv⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (𝟙 X)
    have hKi : IsFinitelyPresentable.{w} (K.obj i).obj := (K.obj i).property
    obtain ⟨X₁, r, hX₁, hr⟩ :=
      (isQuasiCompact_of_isFinitelyPresentable (K.obj i).obj).exists_epi_coherent hcoh
    have e' : X' i ≅ coequalizer (r ≫ q i ≫ pullback.fst p p) (r ≫ q i ≫ pullback.snd p p) :=
      (isCoequalizerEpiComp (coequalizerIsCoequalizer (q i ≫ pullback.fst p p)
        (q i ≫ pullback.snd p p)) r).coconePointUniqueUpToIso
          (colimit.isColimit
            (parallelPair (r ≫ q i ≫ pullback.fst p p) (r ≫ q i ≫ pullback.snd p p)))
    exact ⟨X₁, X₀, r ≫ q i ≫ pullback.fst p p, r ≫ q i ≫ pullback.snd p p, hX₁, hX₀,
      ⟨(Retract.mk (X := X) (Y := X' i) v (c.ι.app i) hv).trans (Retract.ofIso e')⟩⟩
  · rintro ⟨X₁, X₀, a, b, h₁, h₀, ⟨r⟩⟩
    have : IsFinitelyPresentable.{w} (coequalizer a b) := by
      refine isFinitelyPresentable_of_finite_colimit (colimit.isColimit (parallelPair a b)) ?_
      rintro (_ | _)
      exacts [hle _ h₁, hle _ h₀]
    exact Ind.isFinitelyPresentable_of_retract.{w} r

/-! ### 2.9, 2.14: perfect topoi -/

variable (E) in
/-- VI.2.9.1: a topos is perfect if it is coherent and satisfies the conditions of 1.25. -/
def IsPerfect : Prop := IsCoherentTopos E ∧ HasCoherentCokernels E

variable (E) in
/-- VI.2.9.1: a topos is locally perfect if its final object is covered by objects `X i` such that
the topoi `E/X i` are perfect. -/
def IsLocallyPerfect : Prop :=
  ∃ (ι : Type w) (X : ι → E), EpimorphicFamily (fun i ↦ terminal.from (X i)) ∧
    ∀ i, IsPerfect (Over (X i))

/-- VI.2.9, (ii) ⇒ (i), locally coherent case: if a class `P` of quasi-compact objects is
generating, stable under finite colimits and under fibre products, then `E` is locally coherent,
satisfies 1.25, and `P` is the class of coherent objects. -/
theorem hasCoherentCokernels_of_generators {P : ObjectProperty E} [P.IsClosedUnderIsomorphisms]
    (hP : P.IsSeparating) (hqc : P ≤ quasiCompact E)
    (hpb : ∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g))
    (hcol : ∀ (J : Type) [SmallCategory J] [FinCategory J], P.IsClosedUnderColimitsOfShape J) :
    IsLocallyAlgebraic E ∧ HasCoherentCokernels E ∧ P = coherentObjects E := by
  have hloc : IsLocallyAlgebraic E := ⟨P, hP, hqc, hpb⟩
  have hle : P ≤ coherentObjects E := fun X hX ↦ isCoherent_of_generators hP hqc hpb hX
  have hcoh : (coherentObjects E).IsSeparating := fun X Y a b hab ↦
    hP a b fun G hG t ↦ hab G (hle G hG) t
  have hretract : P.IsStableUnderRetracts :=
    { of_retract := fun {X Y} r hY ↦ by
        have := hcol WalkingParallelPair
        have hc : IsColimit (Cofork.ofπ (f := r.r ≫ r.i) (g := 𝟙 Y) r.r (by simp)) :=
          Cofork.IsColimit.mk _ (fun s ↦ r.i ≫ s.π)
            (fun s ↦ by
              have := s.condition
              simpa using this)
            (fun s m hm ↦ by
              have hm' : r.r ≫ m = s.π := hm
              exact ((r.retract_assoc m).symm.trans (congrArg (r.i ≫ ·) hm')))
        refine P.prop_of_isColimit hc ?_
        rintro (_ | _)
        exacts [hY, hY] }
  have h := (indExtend_coherent_tfae hcoh P hle).out 3 4
  obtain ⟨rfl, hfp⟩ := h.1 ⟨hP, hcol⟩
  have h₁ := ((indExtend_coherentObjects_tfae (E := E) hcoh).out 5 4).1 hfp
  exact ⟨hloc, ⟨hcoh, h₁⟩, rfl⟩

/-- VI.2.9, coherent case: `E` is coherent, satisfies 1.25 and `P` is the class of coherent objects,
if and only if `P` is a generating class of quasi-compact objects, stable under finite colimits and
finite limits. Stability under finite limits is said as: `P` contains the final object and is stable
under fibre products. -/
theorem isPerfect_iff {P : ObjectProperty E} [P.IsClosedUnderIsomorphisms] :
    (IsPerfect E ∧ P = coherentObjects E) ↔
      (P.IsSeparating ∧ P ≤ quasiCompact E ∧ P (⊤_ E) ∧
        (∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g)) ∧
        ∀ (J : Type) [SmallCategory J] [FinCategory J], P.IsClosedUnderColimitsOfShape J) := by
  constructor
  · rintro ⟨⟨⟨halg, htop⟩, hcoh, hcok⟩, rfl⟩
    exact ⟨hcoh, coherentObjects_le, htop, fun X Y Z f g hX hY hZ ↦
      halg.isCoherent_pullback f g hX hY hZ.2,
      ((indExtend_coherentObjects_tfae hcoh).out 4 3).1 hcok⟩
  · rintro ⟨hP, hqc, htop, hpb, hcol⟩
    obtain ⟨h₁, h₂, rfl⟩ := hasCoherentCokernels_of_generators hP hqc hpb hcol
    exact ⟨⟨isCoherentTopos_of_generators hP hqc hpb htop, h₂⟩, rfl⟩

/-- VI.2.14: a locally noetherian topos whose final object is quasi-separated satisfies the
conditions of 1.25. -/
theorem IsLocallyNoetherian.hasCoherentCokernels (hE : IsLocallyNoetherian E)
    (hT : IsQuasiSeparated (⊤_ E)) : HasCoherentCokernels E :=
  ⟨hE.isAlgebraic.1, fun _ _ f g _ hY ↦ hE.isCoherent_of_epi hT (coequalizer.π f g) hY⟩

/-- VI.2.14: if `E` is locally noetherian and its final object is quasi-separated, then
`Ind(E_coh) → E` is an equivalence. -/
theorem IsLocallyNoetherian.isEquivalence (hE : IsLocallyNoetherian E)
    (hT : IsQuasiSeparated (⊤_ E)) : (Ind.extend (coherentObjects E).ι).IsEquivalence :=
  (hE.hasCoherentCokernels hT).isEquivalence

/-- VI.2.14: a noetherian topos is perfect. -/
theorem IsNoetherianTopos.isPerfect (hE : IsNoetherianTopos E) : IsPerfect E :=
  ⟨⟨hE.1.isAlgebraic, hE.2⟩, hE.1.hasCoherentCokernels hE.2.2⟩

/-- VI.2.14: a locally noetherian topos is locally perfect. -/
theorem IsLocallyNoetherian.isLocallyPerfect (hE : IsLocallyNoetherian E) : IsLocallyPerfect E := by
  obtain ⟨ι, G, hG, hg⟩ := isLocallyNoetherian_iff_exists.1 hE
  exact ⟨ι, G, hg, fun i ↦ (hG i).isPerfect⟩

end SGA.SGA4.ExposeVI.Topos
