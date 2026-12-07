/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Tactic.Group
import Mathlib.Topology.Category.TopCat.EffectiveEpi
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.Topology.Order
import SGA.SGA3.ExposeIV.DescentMorphisms

/-!
# SGA 3, Exposé IV, 3.1, 3.3–3.5: effective equivalence relations

Let `X` be an object of an arbitrary category `C`. A `PointRelation` on `X` is an equivalence relation on the
set of `T`-points of `X`, for every `T`, compatible with base change. This is SGA's equivalence relation in `X`
(for the category of presheaves, 3.1.1).

* 3.1.1–3.1.7: quotients, compatible morphisms, stable subobjects, inverse images.
* 3.3.1–3.3.4: the relation of a morphism, effective and universal effective relations.
* 3.4.1–3.4.7.1: the same for a class `M` of morphisms; base change, products, kernels of homomorphisms.
* 3.5.2, 3.5.3: quotients by descent.
* `exists_isEffective_not_isUniversalEffective`: the first description of universal effective relations in 3.3.3 is
  weaker than the second one.
-/

universe v u

open CategoryTheory Limits

namespace SGA.SGA3.ExposeIV

variable {C : Type u} [Category.{v} C]

/-- IV.3.1.1: an equivalence relation in `X`, given on points. SGA's relations in `X`, seen as a presheaf. -/
structure PointRelation (X : C) where
  /-- the relation on `T`-points -/
  rel : ∀ T : C, Setoid (T ⟶ X)
  map : ∀ ⦃T' T : C⦄ (f : T' ⟶ T) ⦃x y : T ⟶ X⦄, rel T x y → rel T' (f ≫ x) (f ≫ y)

namespace PointRelation

variable {X Y Z : C} (R : PointRelation X)

@[ext] lemma ext {R R' : PointRelation X} (h : ∀ (T : C) (x y : T ⟶ X), R.rel T x y ↔ R'.rel T x y) : R = R' := by
  cases R with
  | mk r _ => cases R' with
    | mk r' _ =>
      have : r = r' := by
        funext T
        exact Setoid.ext (h T)
      subst this
      rfl

/-- IV.3.1.1: the relation is represented by the pair `p₁, p₂ : P ⟶ X`. -/
def IsRepresentedBy {P : C} (p₁ p₂ : P ⟶ X) : Prop :=
  ∀ (T : C) (x y : T ⟶ X), (R.rel T x y → ∃! f : T ⟶ P, f ≫ p₁ = x ∧ f ≫ p₂ = y) ∧
    ((∃ f : T ⟶ P, f ≫ p₁ = x ∧ f ≫ p₂ = y) → R.rel T x y)

/-- IV.3.1.2: morphisms that are compatible with the relation. -/
def IsCompatible (u : X ⟶ Z) : Prop := ∀ ⦃T : C⦄ ⦃x y : T ⟶ X⦄, R.rel T x y → x ≫ u = y ≫ u

/-- IV.3.1.2, as printed: if the relation is represented by `p₁, p₂`, then `u` is compatible iff
`p₁ ≫ u = p₂ ≫ u`. -/
theorem isCompatible_iff {P : C} {p₁ p₂ : P ⟶ X} (h : R.IsRepresentedBy p₁ p₂) (u : X ⟶ Z) :
    R.IsCompatible u ↔ p₁ ≫ u = p₂ ≫ u := by
  constructor
  · exact fun hu ↦ hu ((h P p₁ p₂).2 ⟨𝟙 P, Category.id_comp _, Category.id_comp _⟩)
  · intro hu T x y hxy
    obtain ⟨f, ⟨rfl, rfl⟩, -⟩ := (h T x y).1 hxy
    rw [Category.assoc, Category.assoc, hu]

/-- IV.3.1.2: `p : X ⟶ Y` is a quotient of `X` by the relation. -/
structure IsQuotient (p : X ⟶ Y) : Prop where
  compatible : R.IsCompatible p
  existsUnique : ∀ ⦃Z : C⦄ (u : X ⟶ Z), R.IsCompatible u → ∃! v : Y ⟶ Z, p ≫ v = u

lemma IsQuotient.epi {R : PointRelation X} {p : X ⟶ Y} (h : R.IsQuotient p) : Epi p := by
  refine ⟨fun {Z} a b hab ↦ ?_⟩
  refine (h.existsUnique (p ≫ a) fun T x y hxy ↦ ?_).unique rfl hab.symm
  rw [reassoc_of% h.compatible hxy]

/-- IV.3.1.2: for a represented relation, the quotient is the cokernel of `p₁, p₂`. -/
theorem isQuotient_iff {P : C} {p₁ p₂ : P ⟶ X} (h : R.IsRepresentedBy p₁ p₂) (p : X ⟶ Y) :
    R.IsQuotient p ↔ ∃ w : p₁ ≫ p = p₂ ≫ p, Nonempty (IsColimit (Cofork.ofπ p w)) := by
  constructor
  · intro hp
    refine ⟨(R.isCompatible_iff h p).mp hp.compatible, ⟨Cofork.IsColimit.mk' _ fun s ↦ ?_⟩⟩
    have := hp.existsUnique s.π ((R.isCompatible_iff h s.π).mpr s.condition)
    exact ⟨this.choose, this.choose_spec.1, fun hm ↦ this.choose_spec.2 _ hm⟩
  · rintro ⟨w, ⟨hc⟩⟩
    refine ⟨(R.isCompatible_iff h p).mpr w, fun Z u hu ↦ ?_⟩
    exact Cofork.IsColimit.existsUnique hc u ((R.isCompatible_iff h u).mp hu)

/-- IV.3.1.2: quotients are unique up to a unique isomorphism. -/
theorem IsQuotient.existsUnique_iso {R : PointRelation X} {p : X ⟶ Y} {p' : X ⟶ Z} (h : R.IsQuotient p)
    (h' : R.IsQuotient p') : ∃! e : Y ≅ Z, p ≫ e.hom = p' := by
  obtain ⟨a, ha, -⟩ := h.existsUnique p' h'.compatible
  obtain ⟨b, hb, -⟩ := h'.existsUnique p h.compatible
  have := h.epi
  have := h'.epi
  refine ⟨⟨a, b, ?_, ?_⟩, ha, fun e he ↦ ?_⟩
  · rw [← cancel_epi p, reassoc_of% ha, hb, Category.comp_id]
  · rw [← cancel_epi p', reassoc_of% hb, ha, Category.comp_id]
  · ext
    rw [← cancel_epi p, he, ha]

/-- IV.3.1.4 (i): morphisms compatible with two relations. -/
def IsCompatibleWith {X' : C} (R' : PointRelation X') (u : X ⟶ X') : Prop :=
  ∀ ⦃T : C⦄ ⦃x y : T ⟶ X⦄, R.rel T x y → R'.rel T (x ≫ u) (y ≫ u)

/-- IV.3.1.4, (i) ⇔ (ii), for represented relations. -/
theorem isCompatibleWith_iff {X' P P' : C} {R' : PointRelation X'} {p₁ p₂ : P ⟶ X} {p₁' p₂' : P' ⟶ X'}
    (h : R.IsRepresentedBy p₁ p₂) (h' : R'.IsRepresentedBy p₁' p₂') (u : X ⟶ X') :
    R.IsCompatibleWith R' u ↔ ∃! f : P ⟶ P', f ≫ p₁' = p₁ ≫ u ∧ f ≫ p₂' = p₂ ≫ u := by
  constructor
  · exact fun hu ↦ (h' _ _ _).1 (hu ((h P p₁ p₂).2 ⟨𝟙 P, Category.id_comp _, Category.id_comp _⟩))
  · rintro ⟨f, ⟨h₁, h₂⟩, -⟩ T x y hxy
    obtain ⟨g, ⟨rfl, rfl⟩, -⟩ := (h T x y).1 hxy
    exact (h' _ _ _).2 ⟨g ≫ f, by rw [Category.assoc, h₁, Category.assoc],
      by rw [Category.assoc, h₂, Category.assoc]⟩

/-- IV.3.1.4, the text after it: a compatible morphism induces a unique morphism of the quotients. -/
theorem IsQuotient.existsUnique_map {X' Y' : C} {R : PointRelation X} {R' : PointRelation X'} {p : X ⟶ Y}
    {p' : X' ⟶ Y'} (h : R.IsQuotient p) (h' : R'.IsQuotient p') {u : X ⟶ X'} (hu : R.IsCompatibleWith R' u) :
    ∃! v : Y ⟶ Y', p ≫ v = u ≫ p' :=
  h.existsUnique _ fun T x y hxy ↦ by
    rw [← Category.assoc, ← Category.assoc, h'.compatible (hu hxy)]

/-- IV.3.1.5: a subobject is stable if its points are stable. -/
def IsStable (i : Y ⟶ X) : Prop :=
  ∀ ⦃T : C⦄ ⦃x y : T ⟶ X⦄, R.rel T x y → (∃ a : T ⟶ Y, a ≫ i = x) → ∃ b : T ⟶ Y, b ≫ i = y

/-- IV.3.1.5, the important case: the inverse image of a subobject of the quotient is stable. -/
theorem isStable_of_isPullback {Y' Z' : C} {p : X ⟶ Z} (hp : R.IsCompatible p) {i : Y' ⟶ X} {j : Z' ⟶ Z}
    {q : Y' ⟶ Z'} (h : IsPullback i q p j) : R.IsStable i := by
  rintro T x y hxy ⟨a, rfl⟩
  exact ⟨h.lift y (a ≫ q) (by rw [← hp hxy, Category.assoc, h.w, Category.assoc]), h.lift_fst _ _ _⟩

/-- IV.3.1.6: the inverse image of a relation. -/
def comap (f : Y ⟶ X) : PointRelation Y where
  rel T := (R.rel T).comap (· ≫ f)
  map T' T g x y hxy := by
    have := R.map g hxy
    simpa only [Setoid.comap_rel, Category.assoc] using this

lemma comap_rel (f : Y ⟶ X) {T : C} (x y : T ⟶ Y) : (R.comap f).rel T x y ↔ R.rel T (x ≫ f) (y ≫ f) := Iff.rfl

/-- IV.3.1.6: the morphism is compatible with the inverse image of the relation. -/
theorem isCompatibleWith_comap (f : Y ⟶ X) : (R.comap f).IsCompatibleWith R f := fun _ _ _ h ↦ h

/-- IV.3.1.7: if the subobject `Y` of `X` is stable, and the induced relation is represented by `Q`, then the squares
of `Q ⟶ P` and `Y ⟶ X` are cartesian. (The first one; the second one is the same for the swapped relation.) -/
theorem isPullback_of_isStable {P Q : C} {p₁ p₂ : P ⟶ X} (h : R.IsRepresentedBy p₁ p₂) (i : Y ⟶ X) [Mono i]
    (hi : R.IsStable i) {q₁ q₂ : Q ⟶ Y} (hq : (R.comap i).IsRepresentedBy q₁ q₂) :
    ∃ f : Q ⟶ P, f ≫ p₁ = q₁ ≫ i ∧ f ≫ p₂ = q₂ ≫ i ∧ IsPullback f q₁ p₁ i ∧ IsPullback f q₂ p₂ i := by
  have hQ : R.rel Q (q₁ ≫ i) (q₂ ≫ i) := (hq Q q₁ q₂).2 ⟨𝟙 Q, Category.id_comp _, Category.id_comp _⟩
  have hPrel {T : C} (g : T ⟶ P) : R.rel T (g ≫ p₁) (g ≫ p₂) := (h _ _ _).2 ⟨g, rfl, rfl⟩
  obtain ⟨f, ⟨h₁, h₂⟩, -⟩ := (h Q _ _).1 hQ
  have hPext {T : C} {a b : T ⟶ P} (e₁ : a ≫ p₁ = b ≫ p₁) (e₂ : a ≫ p₂ = b ≫ p₂) : a = b :=
    ((h T _ _).1 (hPrel b)).unique ⟨e₁, e₂⟩ ⟨rfl, rfl⟩
  have hQext {T : C} {a b : T ⟶ Q} (e₁ : a ≫ q₁ = b ≫ q₁) (e₂ : a ≫ q₂ = b ≫ q₂) : a = b :=
    ((hq T _ _).1 ((hq T _ _).2 ⟨b, rfl, rfl⟩)).unique ⟨e₁, e₂⟩ ⟨rfl, rfl⟩
  refine ⟨f, h₁, h₂, ⟨⟨h₁⟩, ⟨?_⟩⟩, ⟨⟨h₂⟩, ⟨?_⟩⟩⟩
  · have hl (s : PullbackCone p₁ i) : ∃ g : s.pt ⟶ Q, g ≫ f = s.fst ∧ g ≫ q₁ = s.snd := by
      obtain ⟨b, hb⟩ := hi (hPrel s.fst) ⟨s.snd, s.condition.symm⟩
      obtain ⟨g, ⟨e₁, e₂⟩, -⟩ := (hq _ s.snd b).1 (by
        rw [comap_rel, hb, ← s.condition]
        exact hPrel s.fst)
      exact ⟨g, hPext (by rw [Category.assoc, h₁, reassoc_of% e₁, s.condition])
        (by rw [Category.assoc, h₂, reassoc_of% e₂, hb]), e₁⟩
    refine PullbackCone.IsLimit.mk _ (fun s ↦ (hl s).choose) (fun s ↦ (hl s).choose_spec.1)
      (fun s ↦ (hl s).choose_spec.2) fun s m hm₁ hm₂ ↦ hQext (hm₂.trans (hl s).choose_spec.2.symm) ?_
    rw [← cancel_mono i, Category.assoc, ← h₂, reassoc_of% hm₁, Category.assoc, ← h₂,
      reassoc_of% (hl s).choose_spec.1]
  · have hl (s : PullbackCone p₂ i) : ∃ g : s.pt ⟶ Q, g ≫ f = s.fst ∧ g ≫ q₂ = s.snd := by
      obtain ⟨b, hb⟩ := hi ((R.rel _).symm (hPrel s.fst)) ⟨s.snd, s.condition.symm⟩
      obtain ⟨g, ⟨e₁, e₂⟩, -⟩ := (hq _ b s.snd).1 (by
        rw [comap_rel, hb, ← s.condition]
        exact hPrel s.fst)
      exact ⟨g, hPext (by rw [Category.assoc, h₁, reassoc_of% e₁, hb])
        (by rw [Category.assoc, h₂, reassoc_of% e₂, s.condition]), e₂⟩
    refine PullbackCone.IsLimit.mk _ (fun s ↦ (hl s).choose) (fun s ↦ (hl s).choose_spec.1)
      (fun s ↦ (hl s).choose_spec.2) fun s m hm₁ hm₂ ↦ hQext ?_ (hm₂.trans (hl s).choose_spec.2.symm)
    rw [← cancel_mono i, Category.assoc, ← h₁, reassoc_of% hm₁, Category.assoc, ← h₁,
      reassoc_of% (hl s).choose_spec.1]

/-- IV.3.3.1: the relation defined by a morphism. -/
def ofHom (f : X ⟶ Y) : PointRelation X where
  rel T := Setoid.comap (· ≫ f) ⊥
  map T' T g x y hxy := by
    change (g ≫ x) ≫ f = (g ≫ y) ≫ f
    have : x ≫ f = y ≫ f := hxy
    rw [Category.assoc, this, Category.assoc]

lemma ofHom_rel (f : X ⟶ Y) {T : C} (x y : T ⟶ X) : (ofHom f).rel T x y ↔ x ≫ f = y ≫ f := Iff.rfl

lemma ofHom_isRepresentedBy (f : X ⟶ Y) {P : C} {p₁ p₂ : P ⟶ X} (h : IsPullback p₁ p₂ f f) :
    (ofHom f).IsRepresentedBy p₁ p₂ := by
  refine fun T x y ↦ ⟨fun hxy ↦ ⟨h.lift x y hxy, ⟨h.lift_fst _ _ _, h.lift_snd _ _ _⟩, fun g hg ↦ ?_⟩, ?_⟩
  · exact h.hom_ext (hg.1.trans (h.lift_fst _ _ hxy).symm) (hg.2.trans (h.lift_snd _ _ hxy).symm)
  · rintro ⟨g, rfl, rfl⟩
    rw [ofHom_rel, Category.assoc, h.w, Category.assoc]

lemma isPullback_of_isRepresentedBy (f : X ⟶ Y) {P : C} {p₁ p₂ : P ⟶ X} (h : (ofHom f).IsRepresentedBy p₁ p₂) :
    IsPullback p₁ p₂ f f := by
  refine ⟨⟨(h P p₁ p₂).2 ⟨𝟙 P, Category.id_comp _, Category.id_comp _⟩⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ((h _ s.fst s.snd).1 s.condition).choose)
      (fun s ↦ ((h _ s.fst s.snd).1 s.condition).choose_spec.1.1)
      (fun s ↦ ((h _ s.fst s.snd).1 s.condition).choose_spec.1.2)
      fun s m h₁ h₂ ↦ ((h _ s.fst s.snd).1 s.condition).choose_spec.2 m ⟨h₁, h₂⟩⟩⟩

/-- IV.3.3.2: `R` is effective, with quotient `p`: it is representable, `p` is a quotient, and `R` is the relation
defined by `p`. -/
structure IsEffective (p : X ⟶ Y) : Prop where
  isRepresentable : ∃ (P : C) (p₁ p₂ : P ⟶ X), R.IsRepresentedBy p₁ p₂
  isQuotient : R.IsQuotient p
  eq_ofHom : R = ofHom p

/-- IV.3.3.2.1: if `R` is effective, `p` is an effective epimorphism. -/
theorem IsEffective.isEffectiveEpi {R : PointRelation X} {p : X ⟶ Y} (h : R.IsEffective p) : IsEffectiveEpi p := by
  obtain ⟨P, p₁, p₂, hP⟩ := h.isRepresentable
  have hq := h.isQuotient
  obtain rfl := h.eq_ofHom
  exact ⟨(isPullback_of_isRepresentedBy p hP).hasPullback,
    effectiveEpi_of_existsUnique p fun W e he ↦ hq.existsUnique e fun T x y hxy ↦ he x y hxy⟩

/-- IV.3.3.2.1: the relation defined by an effective epimorphism `f` is effective, with quotient `f`. -/
theorem isEffective_ofHom {f : X ⟶ Y} (hf : IsEffectiveEpi f) : (ofHom f).IsEffective f := by
  have := hf.hasPullback
  have := hf.effectiveEpi
  refine ⟨⟨_, _, _, ofHom_isRepresentedBy f (IsPullback.of_hasPullback f f)⟩, ⟨fun T x y hxy ↦ hxy, fun Z u hu ↦ ?_⟩,
    rfl⟩
  exact ⟨EffectiveEpi.desc f u fun a b hab ↦ hu hab, EffectiveEpi.fac _ _ _, fun m hm ↦ EffectiveEpi.uniq f u _ m hm⟩

/-- IV.3.3.2.1, the correspondence: effective relations are the relations of effective epimorphisms. -/
theorem isEffective_iff {p : X ⟶ Y} : R.IsEffective p ↔ IsEffectiveEpi p ∧ R = ofHom p :=
  ⟨fun h ↦ ⟨h.isEffectiveEpi, h.eq_ofHom⟩, fun h ↦ by rw [h.2]; exact isEffective_ofHom h.1⟩

/-- IV.3.3.2.1, the correspondence: effective epimorphisms with the same relation are isomorphic. -/
theorem existsUnique_iso_of_ofHom_eq {f : X ⟶ Y} {g : X ⟶ Z} (hf : IsEffectiveEpi f) (hg : IsEffectiveEpi g)
    (h : ofHom f = ofHom g) : ∃! e : Y ≅ Z, f ≫ e.hom = g :=
  (isEffective_ofHom hf).isQuotient.existsUnique_iso (h ▸ (isEffective_ofHom hg).isQuotient)

/-- IV.3.3.3: `R` is universal effective, with quotient `p`: it is effective and `p` is a universal effective
epimorphism. This is the second description in SGA; see `exists_isEffective_not_isUniversalEffective`. -/
structure IsUniversalEffective (p : X ⟶ Y) : Prop where
  isEffective : R.IsEffective p
  isUniversalEffectiveEpi : IsUniversalEffectiveEpi p

/-- IV.3.3.3.1: universal effective relations are the relations of universal effective epimorphisms. -/
theorem isUniversalEffective_iff {p : X ⟶ Y} : R.IsUniversalEffective p ↔ IsUniversalEffectiveEpi p ∧ R = ofHom p :=
  ⟨fun h ↦ ⟨h.isUniversalEffectiveEpi, h.isEffective.eq_ofHom⟩,
    fun h ↦ ⟨R.isEffective_iff.mpr ⟨h.1.isEffectiveEpi, h.2⟩, h.1⟩⟩

/-- IV.3.3.3, corrected form of the first description: `R` is universal effective iff it is effective, all fibre
products of `p` exist, and for every `Y' ⟶ Y` the object `Y'` is the quotient of `X' = X ×_Y Y'` by the relation
`R ×_Y Y'`, which is the relation defined by `X' ⟶ Y'`. -/
theorem isUniversalEffective_iff_forall {p : X ⟶ Y} : R.IsUniversalEffective p ↔ R.IsEffective p ∧ Quarrable p ∧
    ∀ ⦃X' Y' : C⦄ ⦃x : X' ⟶ X⦄ ⦃y : Y' ⟶ Y⦄ ⦃p' : X' ⟶ Y'⦄, IsPullback x p' p y → (ofHom p').IsQuotient p' := by
  constructor
  · refine fun h ↦ ⟨h.isEffective, h.isUniversalEffectiveEpi.quarrable, fun X' Y' x y p' hp ↦ ?_⟩
    exact (isEffective_ofHom (h.isUniversalEffectiveEpi.of_isPullback hp).isEffectiveEpi).isQuotient
  · refine fun h ↦ ⟨h.1, h.2.1, fun X' Y' x y p' hp ↦ ?_⟩
    exact effectiveEpi_of_existsUnique _ fun W e he ↦ (h.2.2 hp).existsUnique e fun T a b hab ↦ he a b hab

/-- IV.3.3.4: let `R` be universal effective with quotient `p : X ⟶ Y`, and `g : Y ⟶ Z`. Then `g` is a monomorphism
iff `R` is the relation defined by `p ≫ g`. -/
theorem IsUniversalEffective.mono_iff {R : PointRelation X} {p : X ⟶ Y} (h : R.IsUniversalEffective p) (g : Y ⟶ Z) :
    Mono g ↔ R = ofHom (p ≫ g) := by
  rw [h.isEffective.eq_ofHom]
  constructor
  · intro hg
    ext T x y
    rw [ofHom_rel, ofHom_rel, ← Category.assoc x, ← Category.assoc y, cancel_mono g]
  · intro hR
    refine mono_of_isKernelPair h.isUniversalEffectiveEpi.isUniversalEpi g fun T a b hab ↦ ?_
    rw [← ofHom_rel, hR, ofHom_rel]
    exact hab

/-- IV.3.1.3: a relation in `X` over `S` is a relation in the object `X` of `C_{/S}`. -/
def over {S : C} {X : Over S} (R : PointRelation X.left) : PointRelation X where
  rel T := (R.rel T.left).comap fun f ↦ f.left
  map _ _ f _ _ hxy := R.map f.left hxy

lemma over_rel {S : C} {X : Over S} (R : PointRelation X.left) {T : Over S} (x y : T ⟶ X) :
    R.over.rel T x y ↔ R.rel T.left x.left y.left := Iff.rfl

/-- IV.3.1.3: a quotient in `C` of a relation over `S` is a quotient in `C_{/S}`. -/
theorem isQuotient_over {S : C} {X Y : Over S} (R : PointRelation X.left) (hR : R.IsCompatible X.hom) (p : X ⟶ Y)
    (h : R.IsQuotient p.left) : R.over.IsQuotient p := by
  have := h.epi
  refine ⟨fun T x y hxy ↦ by ext; exact h.compatible hxy, fun Z u hu ↦ ?_⟩
  have hu' : R.IsCompatible u.left := fun T x y hxy ↦ by
    have hw : y ≫ X.hom = x ≫ X.hom := (hR hxy).symm
    exact congrArg Over.Hom.left (hu (T := Over.mk (x ≫ X.hom)) (x := Over.homMk x rfl) (y := Over.homMk y hw) hxy)
  obtain ⟨v, hv, huniq⟩ := h.existsUnique u.left hu'
  refine ⟨Over.homMk v ?_, by ext; exact hv, fun m hm ↦ ?_⟩
  · rw [← cancel_epi p.left, reassoc_of% hv, Over.w, Over.w]
  · ext
    exact huniq _ (congrArg Over.Hom.left hm)

/-- IV.3.1.3: conversely, if `S` has products with all objects, a quotient in `C_{/S}` is a quotient in `C`. -/
theorem isQuotient_of_over {S : C} (hS : ∀ Z : C, HasBinaryProduct S Z) {X Y : Over S} (R : PointRelation X.left)
    (hR : R.IsCompatible X.hom) (p : X ⟶ Y) (h : R.over.IsQuotient p) : R.IsQuotient p.left := by
  refine ⟨fun T x y hxy ↦ ?_, fun Z u hu ↦ ?_⟩
  · have hw : y ≫ X.hom = x ≫ X.hom := (hR hxy).symm
    exact congrArg Over.Hom.left
      (h.compatible (T := Over.mk (x ≫ X.hom)) (x := Over.homMk x rfl) (y := Over.homMk y hw) hxy)
  · have := hS Z
    obtain ⟨u', rfl⟩ := exists_toProd (prodIsProd S Z) u
    obtain ⟨v, hv, huniq⟩ := h.existsUnique u' fun T x y hxy ↦ toProd_ext (prodIsProd S Z) (by
      change (x.left ≫ u'.left) ≫ _ = (y.left ≫ u'.left) ≫ _
      rw [Category.assoc, Category.assoc]
      exact hu hxy)
    refine ⟨v.left ≫ prod.snd, ?_, fun m hm ↦ ?_⟩
    · change p.left ≫ v.left ≫ prod.snd = _
      rw [← Category.assoc, ← Over.comp_left, hv]
      rfl
    · obtain ⟨m', rfl⟩ := exists_toProd (prodIsProd S Z) m
      have : m' = v := huniq m' (toProd_ext (prodIsProd S Z) (by
        change (p.left ≫ m'.left) ≫ _ = u'.left ≫ _
        rw [Category.assoc]
        exact hm))
      rw [this]
      rfl

end PointRelation

open PointRelation

/-- IV.3.4.1: the conditions (a)–(d) on a class `M` of morphisms. -/
structure IsQuotientClass (M : MorphismProperty C) : Prop where
  quarrable : ∀ ⦃T S : C⦄ (u : T ⟶ S), M u → Quarrable u
  baseChange : ∀ ⦃T S T' S' : C⦄ ⦃t : T' ⟶ T⦄ ⦃u' : T' ⟶ S'⦄ ⦃u : T ⟶ S⦄ ⦃s : S' ⟶ S⦄, IsPullback t u' u s → M u → M u'
  comp : ∀ ⦃U T S : C⦄ (v : U ⟶ T) (u : T ⟶ S), M v → M u → M (v ≫ u)
  isIso : ∀ ⦃T S : C⦄ (u : T ⟶ S), IsIso u → M u
  isEffectiveEpi : ∀ ⦃T S : C⦄ (u : T ⟶ S), M u → IsEffectiveEpi u

namespace IsQuotientClass

variable {M : MorphismProperty C} (hM : IsQuotientClass M) {X Y Z : C}

include hM

/-- IV.3.4.1 (d'). -/
theorem isUniversalEffectiveEpi {T S : C} {u : T ⟶ S} (hu : M u) : IsUniversalEffectiveEpi u :=
  ⟨hM.quarrable u hu, fun _ _ _ _ _ hp ↦ (hM.isEffectiveEpi _ (hM.baseChange hp hu)).effectiveEpi⟩

/-- IV.3.4.1 (a'), in the category `C` (for `C_{/S}`, see `exists_isPullback_map`). -/
theorem exists_prod_map {X' Y' : C} {u : X ⟶ Y} {u' : X' ⟶ Y'} (hu : M u) (hu' : M u') {c : BinaryFan Y Y'}
    (hc : IsLimit c) : ∃ (d : BinaryFan X X') (_ : IsLimit d) (w : d.pt ⟶ c.pt),
      w ≫ c.fst = d.fst ≫ u ∧ w ≫ c.snd = d.snd ≫ u' ∧ M w :=
  have : M.IsStableUnderBaseChange := ⟨fun hp h ↦ hM.baseChange hp h⟩
  have : M.IsStableUnderComposition := ⟨fun v u hv hu ↦ hM.comp v u hv hu⟩
  exists_prod_map_of_property M hu hu' (hM.quarrable u hu) (hM.quarrable u' hu') hc

/-- IV.3.4.1 (a'), over `S`: if `Y ×_S Y'` exists, then `X ×_S X'` exists and `u × u'` is in `M`. -/
theorem exists_isPullback_map {X' Y' S P : C} {u : X ⟶ Y} {u' : X' ⟶ Y'} (hu : M u) (hu' : M u') {y : Y ⟶ S}
    {y' : Y' ⟶ S} {a : P ⟶ Y} {b : P ⟶ Y'} (h : IsPullback a b y y') :
    ∃ (Q : C) (c : Q ⟶ X) (d : Q ⟶ X') (w : Q ⟶ P), IsPullback c d (u ≫ y) (u' ≫ y') ∧ w ≫ a = c ≫ u ∧
      w ≫ b = d ≫ u' ∧ M w := by
  have := hM.quarrable u hu a
  have h₁ : IsPullback (pullback.snd a u) (pullback.fst a u) u a := (IsPullback.of_hasPullback a u).flip
  have := hM.quarrable u' hu' (pullback.fst a u ≫ b)
  have h₂ : IsPullback (pullback.snd (pullback.fst a u ≫ b) u') (pullback.fst (pullback.fst a u ≫ b) u') u'
    (pullback.fst a u ≫ b) := (IsPullback.of_hasPullback _ u').flip
  have h₃ : IsPullback (pullback.snd a u) (pullback.fst a u ≫ b) (u ≫ y) y' := h₁.paste_vert h
  refine ⟨_, pullback.fst (pullback.fst a u ≫ b) u' ≫ pullback.snd a u, pullback.snd (pullback.fst a u ≫ b) u',
    pullback.fst (pullback.fst a u ≫ b) u' ≫ pullback.fst a u, ?_, ?_, ?_, ?_⟩
  · exact (h₂.paste_vert h₃.flip).flip
  · rw [Category.assoc, Category.assoc, h₁.w]
  · rw [Category.assoc, h₂.w]
  · exact hM.comp _ _ (hM.baseChange h₂ hu') (hM.baseChange h₁ hu)

end IsQuotientClass

/-- IV.3.4.2: the universal effective epimorphisms satisfy the conditions. -/
theorem isQuotientClass_universalEffectiveEpis : IsQuotientClass (universalEffectiveEpis C) where
  quarrable _ _ _ h := h.quarrable
  baseChange _ _ _ _ _ _ _ _ hp h := h.of_isPullback hp
  comp _ _ _ _ _ hv hu := hv.comp hu
  isIso _ _ u _ := isUniversalEffectiveEpi_of_isSplitEpi u
    ⟨fun W w ↦ (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 W) (w ≫ inv u) w u).hasPullback⟩
  isEffectiveEpi _ _ _ h := h.isEffectiveEpi

namespace PointRelation

variable {X Y Z : C} (R : PointRelation X) {M : MorphismProperty C} (hM : IsQuotientClass M)

/-- IV.3.4.3: relations of type `M`. -/
def IsOfType (M : MorphismProperty C) : Prop := ∃ (P : C) (p₁ p₂ : P ⟶ X), R.IsRepresentedBy p₁ p₂ ∧ M p₁

/-- IV.3.4.3: `M`-effective relations. -/
structure IsEffectiveOf (M : MorphismProperty C) (p : X ⟶ Y) : Prop where
  isEffective : R.IsEffective p
  mem : M p

include hM in
/-- IV.3.4.3, the remark "which implies that `p₂ ∈ M`". -/
theorem mem_of_isRepresentedBy {P : C} {p₁ p₂ : P ⟶ X} (h : R.IsRepresentedBy p₁ p₂) (h₁ : M p₁) : M p₂ := by
  have hrel {T : C} (g : T ⟶ P) : R.rel T (g ≫ p₁) (g ≫ p₂) := (h _ _ _).2 ⟨g, rfl, rfl⟩
  have hext {T : C} {a b : T ⟶ P} (e₁ : a ≫ p₁ = b ≫ p₁) (e₂ : a ≫ p₂ = b ≫ p₂) : a = b :=
    ((h T _ _).1 (hrel b)).unique ⟨e₁, e₂⟩ ⟨rfl, rfl⟩
  obtain ⟨s, ⟨e₁, e₂⟩, -⟩ := (h P p₂ p₁).1 ((R.rel P).symm ((h _ _ _).2 ⟨𝟙 P, Category.id_comp _, Category.id_comp _⟩))
  have hs : s ≫ s = 𝟙 P := hext (by rw [Category.assoc, e₁, e₂, Category.id_comp])
    (by rw [Category.assoc, e₂, e₁, Category.id_comp])
  have : IsIso s := ⟨s, hs, hs⟩
  rw [← e₁]
  exact hM.comp _ _ (hM.isIso s this) h₁

include hM in
/-- IV.3.4.3.1 (i): `M`-effective relations are of type `M` and universal effective. -/
theorem IsEffectiveOf.isOfType {R : PointRelation X} {p : X ⟶ Y} (h : R.IsEffectiveOf M p) :
    R.IsOfType M ∧ R.IsUniversalEffective p := by
  refine ⟨?_, h.isEffective, hM.isUniversalEffectiveEpi h.mem⟩
  obtain ⟨P, p₁, p₂, hP⟩ := h.isEffective.isRepresentable
  have hP' := hP
  rw [h.isEffective.eq_ofHom] at hP'
  exact ⟨P, p₁, p₂, hP, hM.baseChange (isPullback_of_isRepresentedBy p hP').flip h.mem⟩

include hM in
/-- IV.3.4.3.1 (iii): `M`-effective relations are the relations of the morphisms in `M`. -/
theorem isEffectiveOf_iff {p : X ⟶ Y} : R.IsEffectiveOf M p ↔ M p ∧ R = ofHom p :=
  ⟨fun h ↦ ⟨h.mem, h.isEffective.eq_ofHom⟩, fun h ↦ ⟨R.isEffective_iff.mpr ⟨hM.isEffectiveEpi p h.1, h.2⟩, h.1⟩⟩

/-- IV.3.4.3.1 (iv): `M₀`-effective means universal effective. -/
theorem isEffectiveOf_universalEffectiveEpis_iff {p : X ⟶ Y} :
    R.IsEffectiveOf (universalEffectiveEpis C) p ↔ R.IsUniversalEffective p :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The relation `R ×_S S'` in `X ×_S S'`, for a relation `R` in `X` over `S`. Two points are equivalent if their
components in `X` are equivalent and their components in `S'` are equal. -/
def baseChange {X' S' : C} (x : X' ⟶ X) (x' : X' ⟶ S') : PointRelation X' where
  rel T := (R.rel T).comap (· ≫ x) ⊓ Setoid.comap (· ≫ x') ⊥
  map T' T f a b hab := by
    have h₁ : R.rel T (a ≫ x) (b ≫ x) := hab.1
    have h₂ : a ≫ x' = b ≫ x' := hab.2
    refine ⟨?_, ?_⟩
    · change R.rel T' ((f ≫ a) ≫ x) ((f ≫ b) ≫ x)
      rw [Category.assoc, Category.assoc]
      exact R.map f h₁
    · change (f ≫ a) ≫ x' = (f ≫ b) ≫ x'
      rw [Category.assoc, h₂, Category.assoc]

lemma baseChange_rel {X' S' : C} (x : X' ⟶ X) (x' : X' ⟶ S') {T : C} (a b : T ⟶ X') :
    (R.baseChange x x').rel T a b ↔ R.rel T (a ≫ x) (b ≫ x) ∧ a ≫ x' = b ≫ x' := Iff.rfl

include hM in
/-- IV.3.4.5: let `R` be an `M`-effective relation in `X` over `S` with quotient `p : X ⟶ Y`. If `Y' = Y ×_S S'`
exists, then `X' = X ×_S S'` exists, and `R ×_S S'` is `M`-effective with quotient `X' ⟶ Y'`. -/
theorem IsEffectiveOf.baseChange {S S' Y' : C} {R : PointRelation X} {p : X ⟶ Y} (h : R.IsEffectiveOf M p)
    {q : Y ⟶ S} {s : S' ⟶ S} {y : Y' ⟶ Y} {y' : Y' ⟶ S'} (hY : IsPullback y y' q s) :
    ∃ (X' : C) (x : X' ⟶ X) (p' : X' ⟶ Y'), IsPullback x (p' ≫ y') (p ≫ q) s ∧ IsPullback x p' p y ∧
      (R.baseChange x (p' ≫ y')).IsEffectiveOf M p' := by
  have := hM.quarrable p h.mem y
  have hp : IsPullback (pullback.snd y p) (pullback.fst y p) p y := (IsPullback.of_hasPullback y p).flip
  refine ⟨_, pullback.snd y p, pullback.fst y p, hp.paste_vert hY, hp, ?_⟩
  rw [isEffectiveOf_iff _ hM]
  refine ⟨hM.baseChange hp h.mem, ?_⟩
  ext T a b
  rw [baseChange_rel, ofHom_rel, h.isEffective.eq_ofHom, ofHom_rel]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine hY.hom_ext ?_ (by simpa only [Category.assoc] using h₂)
    rw [Category.assoc, ← hp.w, ← Category.assoc, h₁, Category.assoc, hp.w, Category.assoc]
  · intro hab
    refine ⟨?_, by rw [reassoc_of% hab]⟩
    rw [Category.assoc, hp.w, reassoc_of% hab, Category.assoc, hp.w]

/-- The product of two relations. -/
def prod {X' : C} (R' : PointRelation X') {Q : C} (c : Q ⟶ X) (d : Q ⟶ X') : PointRelation Q where
  rel T := (R.rel T).comap (· ≫ c) ⊓ (R'.rel T).comap (· ≫ d)
  map T' T f a b hab := by
    have h₁ : R.rel T (a ≫ c) (b ≫ c) := hab.1
    have h₂ : R'.rel T (a ≫ d) (b ≫ d) := hab.2
    refine ⟨?_, ?_⟩
    · change R.rel T' ((f ≫ a) ≫ c) ((f ≫ b) ≫ c)
      rw [Category.assoc, Category.assoc]
      exact R.map f h₁
    · change R'.rel T' ((f ≫ a) ≫ d) ((f ≫ b) ≫ d)
      rw [Category.assoc, Category.assoc]
      exact R'.map f h₂

lemma prod_rel {X' : C} (R' : PointRelation X') {Q : C} (c : Q ⟶ X) (d : Q ⟶ X') {T : C} (a b : T ⟶ Q) :
    (R.prod R' c d).rel T a b ↔ R.rel T (a ≫ c) (b ≫ c) ∧ R'.rel T (a ≫ d) (b ≫ d) := Iff.rfl

include hM in
/-- IV.3.4.6: let `R`, `R'` be `M`-effective relations in `X`, `X'` over `S`, with quotients `Y`, `Y'`. If
`Y ×_S Y'` exists, then `X ×_S X'` exists, and `R ×_S R'` is `M`-effective with quotient `Y ×_S Y'`. -/
theorem IsEffectiveOf.prod {X' Y' S P : C} {R : PointRelation X} {R' : PointRelation X'} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (h : R.IsEffectiveOf M p) (h' : R'.IsEffectiveOf M p') {y : Y ⟶ S} {y' : Y' ⟶ S} {a : P ⟶ Y} {b : P ⟶ Y'}
    (hP : IsPullback a b y y') :
    ∃ (Q : C) (c : Q ⟶ X) (d : Q ⟶ X') (w : Q ⟶ P), IsPullback c d (p ≫ y) (p' ≫ y') ∧ w ≫ a = c ≫ p ∧
      w ≫ b = d ≫ p' ∧ (R.prod R' c d).IsEffectiveOf M w := by
  obtain ⟨Q, c, d, w, hQ, hwa, hwb, hw⟩ := hM.exists_isPullback_map h.mem h'.mem hP
  refine ⟨Q, c, d, w, hQ, hwa, hwb, ?_⟩
  rw [isEffectiveOf_iff _ hM]
  refine ⟨hw, ?_⟩
  ext T e f
  rw [prod_rel, ofHom_rel, h.isEffective.eq_ofHom, h'.isEffective.eq_ofHom, ofHom_rel, ofHom_rel]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine hP.hom_ext ?_ ?_
    · rw [Category.assoc, hwa, ← Category.assoc, h₁, Category.assoc, Category.assoc, hwa]
    · rw [Category.assoc, hwb, ← Category.assoc, h₂, Category.assoc, Category.assoc, hwb]
  · intro hef
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, ← hwa, reassoc_of% hef, Category.assoc, hwa]
    · rw [Category.assoc, ← hwb, reassoc_of% hef, Category.assoc, hwb]

include hM in
/-- IV.3.5.2: let `R` be a relation in `X` over `S`, and `s : S' ⟶ S` a universal effective epimorphism such that a
morphism over `S` is in `M` if its base change is. Let `Y` be an object over `S` with `Y' = Y ×_S S'`, and
`p' : X' ⟶ Y'` a morphism over `S'` that is compatible with the gluing data. If `R'` is `M`-effective with
quotient `p'`, then `p'` is the base change of a morphism `p`, and `R` is `M`-effective with quotient `p`. (That
`Y'` with its gluing data comes from `Y` is SGA's condition "the descent datum is effective". The converse is
`IsEffectiveOf.baseChange`.) SGA does not ask that `R` is representable, but this is needed. Otherwise call two
points of `X` equivalent if they are equal, or if `T ⟶ S` factors through `S'`: then `R'` can be effective, but `R`
is not effective in general. -/
theorem IsEffectiveOf.of_baseChange {S S' : C} {s : S' ⟶ S} (hs : IsUniversalEffectiveEpi s) {X Y : Over S}
    (R : PointRelation X.left) (hR : R.IsCompatible X.hom)
    (hrep : ∃ (P : C) (p₁ p₂ : P ⟶ X.left), R.IsRepresentedBy p₁ p₂) {X' Y' : C} {x : X' ⟶ X.left} {x' : X' ⟶ S'}
    {y : Y' ⟶ Y.left} {y' : Y' ⟶ S'} (hX : IsPullback x x' X.hom s) (hY : IsPullback y y' Y.hom s) (p' : X' ⟶ Y')
    (hp' : p' ≫ y' = x') (hc : IsCompatibleWithGluing x (p' ≫ y)) (h : (R.baseChange x x').IsEffectiveOf M p')
    (hMs : ∀ ⦃Z W : Over S⦄ (u : Z ⟶ W) ⦃Z' W' : C⦄ ⦃z : Z' ⟶ Z.left⦄ ⦃w : W' ⟶ W.left⦄ ⦃z' : Z' ⟶ S'⦄
      ⦃w' : W' ⟶ S'⦄ (u' : Z' ⟶ W'), IsPullback z z' Z.hom s → IsPullback w w' W.hom s → u' ≫ w = z ≫ u.left →
      u' ≫ w' = z' → M u' → M u.left) :
    ∃ p : X ⟶ Y, x ≫ p.left = p' ≫ y ∧ R.IsEffectiveOf M p.left := by
  obtain ⟨p, hp, -⟩ := hs.isDescentMorphism.existsUnique hX hY p' hp' hc
  have hMp : M p.left := hMs p p' hX hY hp.symm hp' h.mem
  refine ⟨p, hp, (isEffectiveOf_iff _ hM).mpr ⟨hMp, ?_⟩⟩
  -- two points are equivalent iff their base changes are
  ext T a b
  rw [ofHom_rel]
  have hlift {T : C} (a : T ⟶ X.left) [HasPullback (a ≫ X.hom) s] :
      (pullback.fst (a ≫ X.hom) s ≫ a) ≫ X.hom = pullback.snd (a ≫ X.hom) s ≫ s := by
    rw [Category.assoc, pullback.condition]
  have key {T : C} (a b : T ⟶ X.left) (hab : a ≫ X.hom = b ≫ X.hom) :
      ∃ (T' : C) (t : T' ⟶ T) (a' b' : T' ⟶ X'), Epi t ∧ a' ≫ x = t ≫ a ∧ b' ≫ x = t ≫ b ∧ a' ≫ x' = b' ≫ x' ∧
        IsUniversalEffectiveEpi t := by
    have := hs.quarrable (a ≫ X.hom)
    have ht := hs.of_isPullback (IsPullback.of_hasPullback (a ≫ X.hom) s).flip
    have hb : (pullback.fst (a ≫ X.hom) s ≫ b) ≫ X.hom = pullback.snd (a ≫ X.hom) s ≫ s := by
      rw [Category.assoc, ← hab, pullback.condition]
    exact ⟨_, pullback.fst (a ≫ X.hom) s, hX.lift _ _ (hlift a), hX.lift _ _ hb, ht.isEffectiveEpi.epi,
      hX.lift_fst _ _ _, hX.lift_fst _ _ _, by rw [hX.lift_snd, hX.lift_snd], ht⟩
  constructor
  · intro hab
    obtain ⟨T', t, a', b', ht, ha, hb, hab', -⟩ := key a b (hR hab)
    have hrel : (R.baseChange x x').rel T' a' b' := by
      rw [baseChange_rel, ha, hb]
      exact ⟨R.map t hab, hab'⟩
    have := h.isEffective.isQuotient.compatible hrel
    rw [← cancel_epi t, ← Category.assoc, ← ha, ← Category.assoc, ← hb, Category.assoc, hp, Category.assoc, hp,
      reassoc_of% this]
  · intro hab
    obtain ⟨P, p₁, p₂, hP⟩ := hrep
    have hab' : a ≫ X.hom = b ≫ X.hom := by rw [← Over.w p, ← Category.assoc, hab, Category.assoc]
    obtain ⟨T', t, a', b', -, ha, hb, hx', ht⟩ := key a b hab'
    have := ht.isEffectiveEpi.effectiveEpi
    have hrel : (ofHom p').rel T' a' b' := by
      rw [ofHom_rel]
      refine hY.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, ← hp, reassoc_of% ha, reassoc_of% hb, hab]
      · rw [Category.assoc, Category.assoc, hp', hx']
    rw [← h.isEffective.eq_ofHom, baseChange_rel, ha, hb] at hrel
    obtain ⟨f, ⟨h₁, h₂⟩, -⟩ := (hP T' _ _).1 hrel.1
    have hPext {T : C} {a b : T ⟶ P} (e₁ : a ≫ p₁ = b ≫ p₁) (e₂ : a ≫ p₂ = b ≫ p₂) : a = b :=
      ((hP T _ _).1 ((hP _ _ _).2 ⟨b, rfl, rfl⟩)).unique ⟨e₁, e₂⟩ ⟨rfl, rfl⟩
    have hc' {Z : C} (c d : Z ⟶ T') (hcd : c ≫ t = d ≫ t) : c ≫ f = d ≫ f :=
      hPext (by rw [Category.assoc, Category.assoc, h₁, reassoc_of% hcd])
        (by rw [Category.assoc, Category.assoc, h₂, reassoc_of% hcd])
    have hg : t ≫ EffectiveEpi.desc t f hc' = f := EffectiveEpi.fac _ _ _
    refine (hP T a b).2 ⟨EffectiveEpi.desc t f hc', ?_, ?_⟩
    · rw [← cancel_epi t, reassoc_of% hg, h₁]
    · rw [← cancel_epi t, reassoc_of% hg, h₂]

end PointRelation

section Groups

open MonoidalCategory CartesianMonoidalCategory MonObj

variable [CartesianMonoidalCategory C] {G G' : C} [GrpObj G] [GrpObj G'] (f : G ⟶ G') [IsMonHom f]

/-- IV.3.4.7: the relation defined by the right action of the kernel of `f` on `G`: the points `x` and `x h`, for
`f h = 1`, are equivalent. -/
def kernelRelation : PointRelation G where
  rel T :=
    { r := fun x y ↦ ∃ h : T ⟶ G, h ≫ f = 1 ∧ y = x * h
      iseqv :=
        { refl := fun x ↦ ⟨1, MonObj.one_comp f, (_root_.mul_one x).symm⟩
          symm := by
            rintro x _ ⟨h, hh, rfl⟩
            exact ⟨h⁻¹, by rw [GrpObj.inv_comp, hh, inv_one], by group⟩
          trans := by
            rintro x _ _ ⟨h, hh, rfl⟩ ⟨h', hh', rfl⟩
            exact ⟨h * h', by rw [MonObj.mul_comp, hh, hh', _root_.mul_one], by group⟩ } }
  map T' T g x y := by
    rintro ⟨h, hh, rfl⟩
    exact ⟨g ≫ h, by rw [Category.assoc, hh, MonObj.comp_one], MonObj.comp_mul g x h⟩

/-- IV.3.4.7: the relation defined by the kernel of a homomorphism `f` is the relation defined by `f`. -/
theorem kernelRelation_eq_ofHom : kernelRelation f = ofHom f := by
  ext T x y
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [ofHom_rel, MonObj.mul_comp, hh, _root_.mul_one]
  · intro hxy
    rw [ofHom_rel] at hxy
    exact ⟨x⁻¹ * y, by rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, inv_mul_cancel], by group⟩

/-- IV.3.4.7.1: if the homomorphism `f : G ⟶ G'` is in `M`, the action of its kernel on `G` is `M`-effective, and
`G'` is the quotient. -/
theorem isEffectiveOf_kernelRelation {M : MorphismProperty C} (hM : IsQuotientClass M) (hf : M f) :
    (kernelRelation f).IsEffectiveOf M f :=
  (isEffectiveOf_iff _ hM).mpr ⟨hf, kernelRelation_eq_ofHom f⟩

end Groups

section Counterexample

open Topology

/-- Two copies of the space `Prop` with two points are glued: `True` in the first copy is `False` in the second. -/
def chainMap : Prop ⊕ Prop → Prop × Prop :=
  Sum.elim (fun p ↦ (p, False)) fun p ↦ (True, p)

/-- IV.3.3.3: SGA has two descriptions of universal effective relations and says that they are equivalent. The first
one asks that the quotient `Y` exists, and that for all `Y' ⟶ Y` the fibre products `X' = X ×_Y Y'` and
`R' = R ×_Y Y'` exist and `R'` is the fibre square of `X'` over `Y'`. It does not ask that `Y'` is the quotient of
`X'` by `R'`. Every effective relation in the category of topological spaces satisfies the first description, because
all fibre products exist. But here is an effective relation that is not universal effective: quotient maps do not
stay quotient maps after base change. (`isUniversalEffective_iff_forall` is the corrected form.) -/
theorem exists_isEffective_not_isUniversalEffective :
    ∃ (X Y : TopCat.{0}) (p : X ⟶ Y), (ofHom p).IsEffective p ∧ ¬ (ofHom p).IsUniversalEffective p := by
  let s : Setoid (Prop ⊕ Prop) := Setoid.ker chainMap
  let p : TopCat.of (Prop ⊕ Prop) ⟶ TopCat.of (Quotient s) := TopCat.ofHom ⟨Quotient.mk s, continuous_quotient_mk'⟩
  have hp : IsQuotientMap p := isQuotientMap_quotient_mk'
  have heff : IsEffectiveEpi p := ⟨inferInstance, (TopCat.effectiveEpi_iff_isQuotientMap p).mpr hp⟩
  refine ⟨_, _, p, isEffective_ofHom heff, fun h ↦ ?_⟩
  -- the subspace without the middle point
  let Y' : Type := {y : Quotient s // y ≠ Quotient.mk s (.inl True)}
  let i : TopCat.of Y' ⟶ TopCat.of (Quotient s) := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have h₁ := h.isUniversalEffectiveEpi.effectiveEpi (IsPullback.of_hasPullback p i)
  have h₂ : IsQuotientMap (pullback.snd p i) := (TopCat.effectiveEpi_iff_isQuotientMap _).mp h₁
  have hw (z : (pullback p i : TopCat.{0})) : Quotient.mk s (pullback.fst p i z) = (pullback.snd p i z : Y').1 :=
    congrArg (fun f : pullback p i ⟶ TopCat.of (Quotient s) ↦ f z) (pullback.condition (f := p) (g := i))
  have hne : Quotient.mk s (.inl False) ≠ Quotient.mk s (.inl True) := fun e ↦ by
    simpa [chainMap] using (congrArg Prod.fst (Quotient.exact e : chainMap (.inl False) = chainMap (.inl True)))
  have hne' : Quotient.mk s (.inr True) ≠ Quotient.mk s (.inl True) := fun e ↦ by
    simpa [chainMap] using (congrArg Prod.snd (Quotient.exact e : chainMap (.inr True) = chainMap (.inl True)))
  have hne'' : Quotient.mk s (.inr True) ≠ Quotient.mk s (.inl False) := fun e ↦ by
    simpa [chainMap] using (congrArg Prod.snd (Quotient.exact e : chainMap (.inr True) = chainMap (.inl False)))
  let y₀ : Y' := ⟨Quotient.mk s (.inl False), hne⟩
  have hopen : IsOpen ({y₀} : Set Y') := by
    have hpre : (pullback.snd p i) ⁻¹' ({y₀} : Set Y') = (pullback.fst p i) ⁻¹' (Set.range Sum.inl) := by
      ext z
      constructor
      · intro hz
        have hz' : (pullback.snd p i z : Y') = y₀ := hz
        have e := hw z
        rw [hz'] at e
        have e' : chainMap (pullback.fst p i z) = chainMap (.inl False) := Quotient.exact e
        rcases ha : (pullback.fst p i z : Prop ⊕ Prop) with a | a
        · exact ⟨a, ha.symm⟩
        · rw [ha] at e'
          exact absurd (congrArg Prod.fst e') (by simp [chainMap])
      · rintro ⟨a, ha⟩
        have e := hw z
        have ha' : pullback.fst p i z = Sum.inl a := ha.symm
        rw [ha'] at e
        have : ¬ a := fun h ↦ (pullback.snd p i z : Y').2 (by
          rw [← e, show a = True from eq_true h])
        rw [show a = False from eq_false this] at e
        exact Subtype.ext e.symm
    refine h₂.isOpen_preimage.mp ?_
    rw [hpre]
    exact isOpen_range_inl.preimage (pullback.fst p i).hom.continuous
  obtain ⟨V, hV, hV'⟩ := isOpen_induced_iff.mp hopen
  have hV₀ : Quotient.mk s (.inl False) ∈ V := by
    have : y₀ ∈ (Subtype.val ⁻¹' V : Set Y') := by rw [hV']; rfl
    exact this
  have hall (U : Set Prop) (hU : IsOpen U) (hF : False ∈ U) : True ∈ U := by
    have := hU.mem_nhds hF
    rw [nhds_false] at this
    rw [Filter.mem_top.mp this]
    trivial
  have hV₁ : Quotient.mk s (.inl True) ∈ V :=
    hall (Sum.inl ⁻¹' (Quotient.mk s ⁻¹' V))
      ((hV.preimage continuous_quotient_mk').preimage continuous_inl) hV₀
  have hV₂ : Quotient.mk s (.inr False) ∈ V := by
    have : Quotient.mk s (.inr False) = Quotient.mk s (.inl True) := Quotient.sound rfl
    rwa [this]
  have hV₃ : Quotient.mk s (.inr True) ∈ V :=
    hall (Sum.inr ⁻¹' (Quotient.mk s ⁻¹' V))
      ((hV.preimage continuous_quotient_mk').preimage continuous_inr) hV₂
  have : (⟨Quotient.mk s (.inr True), hne'⟩ : Y') ∈ (Subtype.val ⁻¹' V : Set Y') := hV₃
  rw [hV'] at this
  exact hne'' (congrArg Subtype.val this)

end Counterexample

end SGA.SGA3.ExposeIV
