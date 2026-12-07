/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
import Mathlib.CategoryTheory.Generator.StrongGenerator
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import SGA.SGA4.ExposeI.ConservativeFamilies

/-!
# SGA 4, Exposé I, 7.1–7.10: generating families

A full subcategory of `E` is given by a property `P` of objects of `E`. SGA 7.1 has five ways to say
that it generates `E`:

1. "by strict epimorphisms": every object `X` is, in a strict sense, covered by the arrows from
   objects of `P` (`GeneratesByStrictEpi`);
2. "by epimorphisms": two arrows that agree on all objects of `P` are equal (mathlib:
   `IsSeparating`);
3. "generating": an arrow is an isomorphism if it is one as seen from `P` (mathlib: `IsDetecting`);
4. and 5. the same for monomorphisms, for strict monomorphisms (`DetectsMono`,
   `DetectsStrictMono`).

We prove 7.2 (the relations between them), 7.3 (i) (when they are all the same), and some results
that use them: 7.4, 7.7, 7.8, 7.10.
-/

universe w v u v' u'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeI

variable {E : Type u} [Category.{v} E] (P : ObjectProperty E)

/-- All arrows to `X` from an object of `P`. -/
def arrowsFrom (X : E) : Presieve X := fun Y _ => P Y

/-- I.7.1: `P` generates by strict epimorphisms if for every `X` the family of all arrows to `X`
from objects of `P` is strictly epimorphic. -/
def GeneratesByStrictEpi : Prop := ∀ X : E, (arrowsFrom P X).EffectiveEpimorphic

/-- I.7.1: `P` is generating for monomorphisms. -/
def DetectsMono : Prop :=
  ∀ ⦃X Y : E⦄ (f : X ⟶ Y) [Mono f], (∀ G, P G → ∀ h : G ⟶ Y, ∃ h' : G ⟶ X, h' ≫ f = h) → IsIso f

/-- A strict monomorphism (I 10.5): the dual of a strict (in mathlib: effective) epimorphism. An
arrow `X → Y` is a strict monomorphism if it is the kernel of all the pairs of arrows out of `Y`
that agree on `X`. -/
def IsStrictMono {X Y : E} (f : X ⟶ Y) : Prop :=
  ∀ ⦃T : E⦄ (t : T ⟶ Y), (∀ ⦃Z : E⦄ (a b : Y ⟶ Z), f ≫ a = f ≫ b → t ≫ a = t ≫ b) →
    ∃! s : T ⟶ X, s ≫ f = t

/-- I.7.1: `P` is generating for strict monomorphisms. -/
def DetectsStrictMono : Prop :=
  ∀ ⦃X Y : E⦄ (f : X ⟶ Y), IsStrictMono f →
    (∀ G, P G → ∀ h : G ⟶ Y, ∃ h' : G ⟶ X, h' ≫ f = h) → IsIso f

variable {P}

theorem IsStrictMono.mono {X Y : E} {f : X ⟶ Y} (hf : IsStrictMono f) : Mono f :=
  ⟨fun a b hab => (hf (a ≫ f) fun _ c d hcd => by
    rw [Category.assoc, Category.assoc, hcd]).unique rfl hab.symm⟩

/-- A kernel of a pair of arrows is a strict monomorphism. -/
theorem isStrictMono_equalizer {X Y : E} (a b : X ⟶ Y) [HasEqualizer a b] :
    IsStrictMono (equalizer.ι a b) := fun T t ht =>
  ⟨equalizer.lift t (ht a b (equalizer.condition a b)), equalizer.lift_ι _ _, fun s hs => by
    rw [← cancel_mono (equalizer.ι a b), hs, equalizer.lift_ι]⟩

/-- A strict monomorphism that is an epimorphism is an isomorphism. -/
theorem IsStrictMono.isIso_of_epi {X Y : E} {f : X ⟶ Y} (hf : IsStrictMono f) [Epi f] :
    IsIso f := by
  obtain ⟨s, hs, -⟩ := hf (𝟙 Y) fun _ a b hab => by rw [(cancel_epi f).1 hab]
  have := hf.mono
  exact ⟨s, by rw [← cancel_mono f, Category.assoc, hs, Category.comp_id, Category.id_comp], hs⟩

/-- I.7.2 (i), a) ⇒ b), and 1) ⇒ 2): what "strictly epimorphic" says for the family of all arrows
from `P` to `X`. A family of arrows `u f : X' → Y`, one for each `f : X' → X`, compatible with the
arrows between the `X'`, comes from a unique arrow `X → Y`. -/
theorem GeneratesByStrictEpi.existsUnique_desc (hP : GeneratesByStrictEpi P) {X Y : E}
    (d : ∀ ⦃G : E⦄, P G → (G ⟶ X) → (G ⟶ Y))
    (hd : ∀ ⦃G G' : E⦄ (hG : P G) (hG' : P G') (g : G ⟶ G') (f : G' ⟶ X),
      d hG (g ≫ f) = g ≫ d hG' f) :
    ∃! t : X ⟶ Y, ∀ ⦃G : E⦄ (hG : P G) (f : G ⟶ X), f ≫ t = d hG f := by
  have hsep : ∀ ⦃Z W : E⦄ (a b : Z ⟶ W), (∀ ⦃G : E⦄ (_ : P G) (f : G ⟶ Z), f ≫ a = f ≫ b) →
      a = b := fun Z W a b h =>
    ((Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).1 (hP Z) W).isSeparatedFor.ext
      fun G f hG => h hG f
  have hs := (Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).1 (hP X) Y
  obtain ⟨t, ht, huniq⟩ := hs (fun G f hG => d hG f) (by
    intro G₁ G₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hg
    refine hsep _ _ fun G hG f => ?_
    change f ≫ g₁ ≫ d h₁ f₁ = f ≫ g₂ ≫ d h₂ f₂
    rw [← Category.assoc, ← Category.assoc, ← hd hG h₁, ← hd hG h₂, Category.assoc,
      Category.assoc, hg])
  exact ⟨t, fun G hG f => ht f hG, fun t' ht' => huniq t' fun G f hG => ht' hG f⟩

/-- An arrow to `X` from an object of `P`, as an object of the category of these arrows. -/
abbrev arrowFrom {X G : E} (hG : P G) (f : G ⟶ X) : CostructuredArrow P.ι X :=
  CostructuredArrow.mk (S := P.ι) (Y := (⟨G, hG⟩ : P.FullSubcategory)) f

/-- The cocone of all arrows to `X` from an object of `P`. -/
@[simps]
def arrowsFromCocone (X : E) : Cocone (CostructuredArrow.proj P.ι X ⋙ P.ι) where
  pt := X
  ι := { app := fun f => f.hom
         naturality := fun f g t => by
           have h : P.ι.map t.left ≫ g.hom = f.hom := CostructuredArrow.w t
           change P.ι.map t.left ≫ g.hom = f.hom ≫ 𝟙 X
           rw [h, Category.comp_id] }

/-- I.7.2 (i), a) ⇔ b): `P` generates by strict epimorphisms if and only if every object `X` is the
colimit of the objects of `P` over `X`. -/
theorem generatesByStrictEpi_iff_isColimit :
    GeneratesByStrictEpi P ↔ ∀ X : E, Nonempty (IsColimit (arrowsFromCocone (P := P) X)) := by
  constructor
  · intro hP X
    have key (s : Cocone (CostructuredArrow.proj P.ι X ⋙ P.ι)) :
        ∃! t : X ⟶ s.pt, ∀ ⦃G : E⦄ (hG : P G) (f : G ⟶ X),
          f ≫ t = s.ι.app (arrowFrom hG f) :=
      hP.existsUnique_desc
        (fun G hG f => s.ι.app (arrowFrom hG f))
        fun G G' hG hG' g f => (s.w (CostructuredArrow.homMk
          (f := arrowFrom hG (g ≫ f)) (f' := arrowFrom hG' f)
          (ObjectProperty.homMk (P := P) (X := ⟨G, hG⟩) (Y := ⟨G', hG'⟩) g) rfl)).symm
    exact ⟨{ desc := fun s => (key s).choose
             fac := fun s f => (key s).choose_spec.1 f.left.property f.hom
             uniq := fun s m hm => (key s).choose_spec.2 m fun G hG f =>
               hm (arrowFrom hG f) }⟩
  · intro hP X
    rw [Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
    intro Y x hx
    let s : Cocone (CostructuredArrow.proj P.ι X ⋙ P.ι) :=
      { pt := Y
        ι := { app := fun f => x f.hom f.left.property
               naturality := fun f g t => by
                 have h : P.ι.map t.left ≫ g.hom = f.hom := CostructuredArrow.w t
                 have := hx (P.ι.map t.left) (𝟙 _) (f₁ := g.hom) (f₂ := f.hom) g.left.property
                   f.left.property (by rw [h, Category.id_comp])
                 change P.ι.map t.left ≫ x g.hom g.left.property =
                   x f.hom f.left.property ≫ 𝟙 Y
                 rw [Category.comp_id]
                 exact this.trans (Category.id_comp _) } }
    refine ⟨(hP X).some.desc s, fun G f hG => ?_, fun t ht => ?_⟩
    · exact (hP X).some.fac s (arrowFrom hG f)
    · exact (hP X).some.uniq s t fun f => ht f.hom f.left.property

/-- I.7.2 (i), a) ⇔ b), with mathlib's word: the inclusion of `P` is dense. -/
theorem generatesByStrictEpi_iff_isDense : GeneratesByStrictEpi P ↔ P.ι.IsDense := by
  have e (X : E) : arrowsFromCocone (P := P) X ≅
      (Functor.LeftExtension.mk (𝟭 E) P.ι.rightUnitor.inv).coconeAt X :=
    Cocone.ext (Iso.refl _) fun f => by
      change f.hom ≫ 𝟙 X = 𝟙 _ ≫ f.hom
      rw [Category.comp_id, Category.id_comp]
  rw [generatesByStrictEpi_iff_isColimit]
  exact ⟨fun h => ⟨fun X => ⟨(IsColimit.equivIsoColimit (e X)) (h X).some⟩⟩,
    fun h X => ⟨(IsColimit.equivIsoColimit (e X)).symm (h.isDenseAt X).some⟩⟩

/-- I.7.2 (i), a) ⇔ c): `P` generates by strict epimorphisms if and only if the functor `φ` from `E`
to the presheaves on `P` is fully faithful. -/
theorem generatesByStrictEpi_iff_fullyFaithful : GeneratesByStrictEpi P ↔
    Nonempty (Presheaf.restrictedULiftYoneda.{w} P.ι).FullyFaithful := by
  rw [generatesByStrictEpi_iff_isDense]
  exact Functor.isDense_iff_fullyFaithful_restrictedULiftYoneda P.ι

/-- I.7.2 (ii), 1) ⇒ 2). -/
theorem GeneratesByStrictEpi.isSeparating (hP : GeneratesByStrictEpi P) : P.IsSeparating :=
  fun _ W _ _ h =>
    ((Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).1 (hP _) W).isSeparatedFor.ext
      fun G f hG => h G hG f

/-- I.7.2 (ii), 1) ⇒ 3). -/
theorem GeneratesByStrictEpi.isDetecting (hP : GeneratesByStrictEpi P) : P.IsDetecting := by
  intro X Y f hf
  choose l hl huniq using hf
  obtain ⟨t, ht, -⟩ := hP.existsUnique_desc (X := Y) (Y := X) (fun G hG h => l G hG h)
    fun G G' hG hG' g h => (huniq G hG (g ≫ h) (g ≫ l G' hG' h) (by
      dsimp only
      rw [Category.assoc, hl])).symm
  refine ⟨t, hP.isSeparating _ _ fun G hG h => ?_, hP.isSeparating _ _ fun G hG h => ?_⟩
  · rw [← Category.assoc, ht hG, Category.comp_id]
    exact (huniq G hG (h ≫ f) h rfl).symm
  · rw [reassoc_of% (ht hG h), hl, Category.comp_id]

/-- I.7.2 (ii), 3) ⇒ 4). -/
theorem DetectsMono.of_isDetecting (hP : P.IsDetecting) : DetectsMono P := fun X Y f _ h =>
  hP f fun G hG t => by
    obtain ⟨s, hs⟩ := h G hG t
    exact ⟨s, hs, fun s' hs' => by rw [← cancel_mono f, hs, hs']⟩

/-- I.7.2 (ii), 4) ⇒ 5). -/
theorem DetectsMono.detectsStrictMono (hP : DetectsMono P) : DetectsStrictMono P :=
  fun _ _ f hf h =>
    have := hf.mono
    hP f h

/-- I.7.2 (iii) a), first part: if epimorphic families are strictly epimorphic, then 2) ⇒ 1). -/
theorem generatesByStrictEpi_of_isSeparating
    (hE : ∀ ⦃X : E⦄ (R : Presieve X), (∀ ⦃W : E⦄ (a b : X ⟶ W),
      (∀ ⦃G : E⦄ (f : G ⟶ X), R f → f ≫ a = f ≫ b) → a = b) → R.EffectiveEpimorphic)
    (hP : P.IsSeparating) : GeneratesByStrictEpi P :=
  fun _ => hE _ fun _ a b h => hP a b fun _ hG f => h f hG

/-- I.7.2 (iii) a), second part: if all monomorphisms are strict, then 5) ⇒ 4). -/
theorem detectsMono_of_detectsStrictMono
    (hE : ∀ ⦃X Y : E⦄ (f : X ⟶ Y), Mono f → IsStrictMono f)
    (hP : DetectsStrictMono P) : DetectsMono P :=
  fun _ _ f hf h => hP f (hE f hf) h

/-- I.7.2 (iii) b), first part: if `E` has kernels of pairs of arrows, then 3) ⇒ 2). In fact 5) ⇒ 2)
is enough. -/
theorem isSeparating_of_detectsStrictMono [HasEqualizers E] (hP : DetectsStrictMono P) :
    P.IsSeparating := by
  intro X Y a b h
  have : IsIso (equalizer.ι a b) := hP _ (isStrictMono_equalizer a b) fun G hG t =>
    ⟨equalizer.lift t (h G hG t), equalizer.lift_ι _ _⟩
  exact eq_of_epi_equalizer

/-- I.7.2 (iii) b), second part: if `E` has fibre products, then 4) ⇒ 3). -/
theorem isDetecting_of_detectsMono [HasPullbacks E] (hP : DetectsMono P) : P.IsDetecting := by
  intro X Y f hf
  have : IsIso (pullback.diagonal f) := hP _ fun G hG t => by
    obtain ⟨s, -, hs⟩ := hf G hG (t ≫ pullback.fst f f ≫ f)
    have h₁ : t ≫ pullback.fst f f = s := hs _ (Category.assoc _ _ _)
    have h₂ : t ≫ pullback.snd f f = s := hs _ (by
      dsimp only
      rw [Category.assoc, pullback.condition])
    refine ⟨s, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, h₁]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, h₂]
  have : Mono f := (pullback.isIso_diagonal_iff f).1 inferInstance
  exact hP f fun G hG t => (hf G hG t).exists

/-- I.7.2 (iii) c), first part: suppose that every family of arrows to `X` is a strictly epimorphic
family to some `Y` followed by a monomorphism `Y → X`. Then 4) ⇒ 1). The family is given by a
presieve `R`. -/
theorem generatesByStrictEpi_of_detectsMono
    (hE : ∀ ⦃X : E⦄ (R : Presieve X), ∃ (Y : E) (i : Y ⟶ X) (R' : Presieve Y), Mono i ∧
      R'.EffectiveEpimorphic ∧ (∀ ⦃G : E⦄ (f : G ⟶ Y), R' f ↔ R (f ≫ i)) ∧
      ∀ ⦃G : E⦄ (g : G ⟶ X), R g → ∃ f : G ⟶ Y, f ≫ i = g)
    (hP : DetectsMono P) : GeneratesByStrictEpi P := by
  intro X
  obtain ⟨Y, i, R', _, hR', hiff, hfac⟩ := hE (arrowsFrom P X)
  have : IsIso i := hP i fun G hG t => hfac t hG
  rw [Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda] at hR' ⊢
  intro Z x hx
  obtain ⟨t, ht, huniq⟩ := hR' Z (fun G f hf => x (f ≫ i) ((hiff f).1 hf)) (by
    intro G₁ G₂ W g₁ g₂ f₁ f₂ h₁ h₂ hg
    exact hx g₁ g₂ _ _ (by rw [reassoc_of% hg]))
  refine ⟨inv i ≫ t, fun G f hG => ?_, fun t' ht' => ?_⟩
  · obtain ⟨g, rfl⟩ := hfac f hG
    have := ht g ((hiff g).2 hG)
    change (g ≫ i) ≫ inv i ≫ t = _
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact this
  · rw [IsIso.eq_inv_comp]
    refine huniq _ fun G f hf => ?_
    exact (Category.assoc _ _ _).symm.trans (ht' (f ≫ i) ((hiff f).1 hf))

/-- I.7.3 (i): suppose that `E` has kernels of pairs of arrows and fibre products, and that
epimorphic families are strictly epimorphic. Then the five notions agree. (SGA also asks that all
monomorphisms be strict; this is not needed.) -/
theorem generating_tfae [HasEqualizers E]
    (hepi : ∀ ⦃X : E⦄ (R : Presieve X), (∀ ⦃W : E⦄ (a b : X ⟶ W),
      (∀ ⦃G : E⦄ (f : G ⟶ X), R f → f ≫ a = f ≫ b) → a = b) → R.EffectiveEpimorphic) :
    List.TFAE [GeneratesByStrictEpi P, P.IsSeparating, P.IsDetecting, DetectsMono P,
      DetectsStrictMono P] := by
  tfae_have 1 → 2 := GeneratesByStrictEpi.isSeparating
  tfae_have 1 → 3 := GeneratesByStrictEpi.isDetecting
  tfae_have 3 → 4 := DetectsMono.of_isDetecting
  tfae_have 4 → 5 := DetectsMono.detectsStrictMono
  tfae_have 5 → 2 := isSeparating_of_detectsStrictMono
  tfae_have 2 → 1 := generatesByStrictEpi_of_isSeparating hepi
  tfae_finish

/-- I.7.4, subobjects: suppose that `P` is generating for monomorphisms. Let `i : A → X` and
`j : B → X` be monomorphisms with a fibre product. If every arrow from `P` to `X` that factors
through `A` factors through `B`, then `A` is contained in `B`. -/
theorem exists_fac_of_detectsMono (hP : DetectsMono P) {X A B : E} (i : A ⟶ X) (j : B ⟶ X)
    [Mono i] [Mono j] [HasPullback i j]
    (h : ∀ ⦃G : E⦄, P G → ∀ f : G ⟶ A, ∃ g : G ⟶ B, g ≫ j = f ≫ i) : ∃ k : A ⟶ B, k ≫ j = i := by
  have : IsIso (pullback.fst i j) := hP _ fun G hG t => by
    obtain ⟨s, hs⟩ := h hG t
    exact ⟨pullback.lift t s hs.symm, pullback.lift_fst _ _ _⟩
  exact ⟨inv (pullback.fst i j) ≫ pullback.snd i j, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

/-- I.7.4, subobjects: suppose that `P` is generating for monomorphisms and that `E` has fibre
products. Then a subobject of `X` is known from the arrows from `P` to `X` that factor through
it. -/
theorem subobject_mk_eq_of_detectsMono [HasPullbacks E] (hP : DetectsMono P) {X A B : E}
    (i : A ⟶ X) (j : B ⟶ X) [Mono i] [Mono j]
    (h : ∀ ⦃G : E⦄, P G → ∀ f : G ⟶ X, (∃ g : G ⟶ A, g ≫ i = f) ↔ ∃ g : G ⟶ B, g ≫ j = f) :
    Subobject.mk i = Subobject.mk j := by
  obtain ⟨k, hk⟩ := exists_fac_of_detectsMono hP i j fun G hG f => (h hG _).1 ⟨f, rfl⟩
  obtain ⟨l, hl⟩ := exists_fac_of_detectsMono hP j i fun G hG f => (h hG _).2 ⟨f, rfl⟩
  exact le_antisymm (Subobject.mk_le_mk_of_comm k hk) (Subobject.mk_le_mk_of_comm l hl)

/-- I.7.4, strict subobjects: suppose that `P` is generating by epimorphisms. Then a strict
subobject of `X` is known from the arrows from `P` to `X` that factor through it. (SGA says
"generating", but its proof uses the property "by epimorphisms".) -/
theorem subobject_mk_eq_of_isSeparating (hP : P.IsSeparating) {X A B : E}
    (i : A ⟶ X) (j : B ⟶ X) (hi : IsStrictMono i) (hj : IsStrictMono j) [Mono i] [Mono j]
    (h : ∀ ⦃G : E⦄, P G → ∀ f : G ⟶ X, (∃ g : G ⟶ A, g ≫ i = f) ↔ ∃ g : G ⟶ B, g ≫ j = f) :
    Subobject.mk i = Subobject.mk j := by
  obtain ⟨k, hk, -⟩ := hj i fun Z a b hab => hP _ _ fun G hG f => by
    obtain ⟨g, hg⟩ := (h hG _).1 ⟨f, rfl⟩
    rw [← reassoc_of% hg, hab, reassoc_of% hg]
  obtain ⟨l, hl, -⟩ := hi j fun Z a b hab => hP _ _ fun G hG f => by
    obtain ⟨g, hg⟩ := (h hG _).2 ⟨f, rfl⟩
    rw [← reassoc_of% hg, hab, reassoc_of% hg]
  exact le_antisymm (Subobject.mk_le_mk_of_comm k hk) (Subobject.mk_le_mk_of_comm l hl)

/-- I.7.5: suppose that `P` is generating by epimorphisms. Let `q : X → Q` and `q' : X → Q'` be
strict epimorphisms. If they identify the same pairs of arrows from `P` to `X`, then they are the
same quotient of `X`. (SGA says "generating", see `subobject_mk_eq_of_isSeparating`.) -/
theorem exists_iso_of_isSeparating (hP : P.IsSeparating) {X Q Q' : E} (q : X ⟶ Q) (q' : X ⟶ Q')
    [EffectiveEpi q] [EffectiveEpi q']
    (h : ∀ ⦃G : E⦄, P G → ∀ a b : G ⟶ X, a ≫ q = b ≫ q ↔ a ≫ q' = b ≫ q') :
    ∃ e : Q ≅ Q', q ≫ e.hom = q' := by
  have h₁ : ∀ ⦃Z : E⦄ (a b : Z ⟶ X), a ≫ q = b ≫ q → a ≫ q' = b ≫ q' := fun Z a b hab =>
    hP _ _ fun G hG f => by
      rw [← Category.assoc, ← Category.assoc]
      exact (h hG _ _).1 (by rw [Category.assoc, Category.assoc, hab])
  have h₂ : ∀ ⦃Z : E⦄ (a b : Z ⟶ X), a ≫ q' = b ≫ q' → a ≫ q = b ≫ q := fun Z a b hab =>
    hP _ _ fun G hG f => by
      rw [← Category.assoc, ← Category.assoc]
      exact (h hG _ _).2 (by rw [Category.assoc, Category.assoc, hab])
  have e₁ := EffectiveEpi.fac q q' fun a b => h₁ a b
  have e₂ := EffectiveEpi.fac q' q fun a b => h₂ a b
  refine ⟨⟨EffectiveEpi.desc q q' fun a b => h₁ a b, EffectiveEpi.desc q' q fun a b => h₂ a b,
    ?_, ?_⟩, e₁⟩
  · rw [← cancel_epi q, reassoc_of% e₁, e₂, Category.comp_id]
  · rw [← cancel_epi q', reassoc_of% e₂, e₁, Category.comp_id]

section Conservative

variable [HasPullbacks E] {I : Type*} {F : I → Type*} [∀ i, Category* (F i)] (φ : ∀ i, E ⥤ F i)
  [∀ i, PreservesLimitsOfShape WalkingCospan (φ i)]

/-- I.7.7, first part: suppose that `E` has fibre products and that `P` is generating. A family of
functors that keep fibre products is conservative if and only if, for every `G` in `P` and every
monomorphism `X' → G` that is not an isomorphism, some functor of the family does not send
`X' → G` to an isomorphism. -/
theorem conservative_iff_of_detectsMono (hP : DetectsMono P) : JointlyReflectIsomorphisms φ ↔
    ∀ ⦃X' G : E⦄ (i : X' ⟶ G) [Mono i], P G → ¬ IsIso i → ∃ k, ¬ IsIso ((φ k).map i) := by
  refine ⟨fun h X' G i _ _ hi => by_contra fun hk => hi ?_, fun h => ?_⟩
  · have : ∀ k, IsIso ((φ k).map i) := fun k => by_contra fun hk' => hk ⟨k, hk'⟩
    exact h.isIso i
  · refine conservative_of_conservativeForMono fun Y' Y u _ hu => hP u fun G hG t => ?_
    by_contra ht
    obtain ⟨k, hk⟩ := h (pullback.fst t u) hG fun hi => ht ⟨inv (pullback.fst t u) ≫
      pullback.snd t u, by rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩
    have := hu k
    exact hk ((IsPullback.of_hasPullback t u).map (φ k)).isIso_fst_of_isIso

/-- I.7.7, second part: suppose moreover that `P` is small. Then a conservative family has a small
conservative subfamily. (`E` is locally small, that is, a `𝒰`-category.) -/
theorem exists_small_conservative [ObjectProperty.Small.{w} P] [LocallySmall.{w} E]
    (hP : DetectsMono P) (hφ : JointlyReflectIsomorphisms φ) :
    ∃ J : Set I, Small.{w} J ∧ JointlyReflectIsomorphisms fun j : J => φ j.1 := by
  classical
  -- for each subobject of an object of `P`, choose a functor that sees that it is not everything
  let S := Σ G : Subtype P, {A : Subobject G.1 // ¬ IsIso A.arrow}
  have hex (s : S) : ∃ k, ¬ IsIso ((φ k).map s.2.1.arrow) :=
    (conservative_iff_of_detectsMono φ hP).1 hφ s.2.1.arrow s.1.2 s.2.2
  choose k hk using hex
  have hsmall (G : E) : Small.{w} (Subobject G) := by
    let a : Subobject G → ∀ T : Subtype P, Set (T.1 ⟶ G) := fun A T => {f | A.Factors f}
    refine small_of_injective (β := ∀ T : Subtype P, Set (T.1 ⟶ G)) (f := a) fun A B hAB => ?_
    induction A using Subobject.ind with
    | _ i =>
      induction B using Subobject.ind with
      | _ j =>
        refine subobject_mk_eq_of_detectsMono hP i j fun T hT f => ?_
        have : f ∈ a (Subobject.mk i) ⟨T, hT⟩ ↔ f ∈ a (Subobject.mk j) ⟨T, hT⟩ := by rw [hAB]
        exact this
  have hS : Small.{w} S := inferInstance
  have hk' : Small.{w} (Set.range k) :=
    small_of_surjective (Set.rangeFactorization_surjective (f := k))
  refine ⟨Set.range k, hk',
    (conservative_iff_of_detectsMono (fun j : Set.range k => φ j.1) hP).2 ?_⟩
  intro X' G i _ hG hi
  have e : (Subobject.underlyingIso i).hom ≫ i = (Subobject.mk i).arrow :=
    Subobject.underlyingIso_hom_comp_eq_mk i
  have hi' : ¬ IsIso (Subobject.mk i).arrow := fun h => hi (by
    rw [← e] at h
    exact IsIso.of_isIso_comp_left (Subobject.underlyingIso i).hom i)
  refine ⟨⟨k ⟨⟨G, hG⟩, ⟨Subobject.mk i, hi'⟩⟩, ⟨_, rfl⟩⟩, fun h =>
    hk ⟨⟨G, hG⟩, ⟨Subobject.mk i, hi'⟩⟩ ?_⟩
  dsimp only at h ⊢
  rw [← e, Functor.map_comp]
  infer_instance

end Conservative

/-- I.7.8: suppose that `P` generates by strict epimorphisms. Let `F` be a functor that keeps the
colimits of 7.2 (i) b), which write each `X` as the colimit of the objects of `P` over it. Then the
morphisms from `F` to any functor `F'` are the morphisms between their restrictions to `P`. (SGA
asks the same of `F'`.) -/
theorem restrict_bijective {D : Type u'} [Category.{v'} D] (F F' : E ⥤ D)
    (hF : ∀ X, Nonempty (IsColimit (F.mapCocone (arrowsFromCocone (P := P) X)))) :
    Function.Bijective fun α : F ⟶ F' => Functor.whiskerLeft P.ι α := by
  have h : (Functor.LeftExtension.mk F (𝟙 (P.ι ⋙ F))).IsPointwiseLeftKanExtension := fun X =>
    IsColimit.ofIsoColimit (hF X).some (Cocone.ext (Iso.refl _) fun f => by
      change F.map f.hom ≫ 𝟙 _ = 𝟙 _ ≫ F.map f.hom
      rw [Category.comp_id, Category.id_comp])
  have : F.IsLeftKanExtension (𝟙 (P.ι ⋙ F)) := h.isLeftKanExtension
  have e : (fun α : F ⟶ F' => Functor.whiskerLeft P.ι α) =
      F.homEquivOfIsLeftKanExtension (𝟙 (P.ι ⋙ F)) F' := by
    ext α : 1
    exact (Category.id_comp _).symm
  rw [e]
  exact Equiv.bijective _

/-- I.7.10: suppose that `P` is generating by epimorphisms. Then `Q` is cogenerating by
monomorphisms if and only if, for two different arrows `T → X` with `T` in `P`, there is an arrow
from `X` to an object of `Q` that makes them different. (SGA says "generating" and "cogenerating",
but uses this property.) -/
theorem isCoseparating_iff {Q : ObjectProperty E} (hP : P.IsSeparating) : Q.IsCoseparating ↔
    ∀ ⦃T X : E⦄ (a b : T ⟶ X), P T → a ≠ b → ∃ (I : E) (_ : Q I) (t : X ⟶ I), a ≫ t ≠ b ≫ t := by
  constructor
  · intro hQ T X a b _ hab
    by_contra h
    push Not at h
    exact hab (hQ _ _ fun I hI t => h I hI t)
  · intro h X Y a b hab
    refine hP _ _ fun T hT f => by_contra fun hne => ?_
    obtain ⟨I, hI, t, ht⟩ := h _ _ hT hne
    exact ht (by rw [Category.assoc, Category.assoc, hab I hI t])

end SGA.SGA4.ExposeI
