/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.EffectiveEpi.Basic
import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.SetTheory.Cardinal.Arithmetic
import SGA.SGA4.ExposeI.GeneratingFamilies
import SGA.SGA4.ExposeI.LimitTests

/-!
# SGA 4, Exposé I, 7.1.1, 7.6, 7.8 and the glossary (§10)

* 7.1.1: "generating" in terms of the functors `Hom(G, -)`.
* 7.6: a bound on the number of arrows from `T` to `X` (`mk_hom_le`, with Lemma 7.6.2).
* 7.8, last sentence: `Hom'(E, D)` has small sets of arrows.
* 10.3: strictly epimorphic families, when the fibre products exist.
* 10.6: a projector has a kernel with the identity if and only if it has a cokernel.
* 10.9, 10.10: equivalence relations in a category.
-/

universe w v u v' u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

section Generating

variable {E : Type u} [Category.{v} E] (P : ObjectProperty E)

/-- The functors `Hom(G, -)`, for `G` in `P`. -/
abbrev homFunctors (G : Subtype P) : E ⥤ Type v := coyoneda.obj (op G.1)

/-- I.7.1.1: `P` is generating by epimorphisms if and only if the functors `Hom(G, -)`, `G` in `P`,
form a faithful family. -/
theorem isSeparating_iff_jointlyFaithful : P.IsSeparating ↔ JointlyFaithful (homFunctors P) := by
  constructor
  · intro h
    exact ⟨fun {X Y f g} hfg => h f g fun G hG t =>
      ConcreteCategory.congr_hom (hfg ⟨G, hG⟩) t⟩
  · intro h X Y f g hfg
    exact h.map_injective fun G => by
      ext t
      exact hfg G.1 G.2 t

/-- For one `G`, the map `Hom(G, X) → Hom(G, Y)` is bijective if and only if every arrow `G → Y`
comes from exactly one arrow `G → X`. -/
theorem isIso_homFunctors_iff {X Y : E} (f : X ⟶ Y) (G : Subtype P) :
    IsIso ((homFunctors P G).map f) ↔ ∀ t : G.1 ⟶ Y, ∃! s : G.1 ⟶ X, s ≫ f = t := by
  rw [isIso_iff_bijective, Function.bijective_iff_existsUnique]
  exact Iff.rfl

/-- I.7.1.1: `P` is generating if and only if the functors `Hom(G, -)` form a conservative
family. -/
theorem isDetecting_iff_jointlyReflectIsomorphisms :
    P.IsDetecting ↔ JointlyReflectIsomorphisms (homFunctors P) := by
  constructor
  · intro h
    exact ⟨fun {X Y} f hf => h f fun G hG => (isIso_homFunctors_iff P f ⟨G, hG⟩).1 (hf ⟨G, hG⟩)⟩
  · intro h X Y f hf
    have (G : Subtype P) : IsIso ((homFunctors P G).map f) :=
      (isIso_homFunctors_iff P f G).2 (hf G.1 G.2)
    exact h.isIso f

/-- I.7.1.1: `P` is generating for monomorphisms if and only if the functors `Hom(G, -)` form a
family which is conservative for monomorphisms. -/
theorem detectsMono_iff : DetectsMono P ↔ ∀ ⦃X Y : E⦄ (f : X ⟶ Y) [Mono f],
    (∀ G, IsIso ((homFunctors P G).map f)) → IsIso f := by
  constructor
  · intro h X Y f _ hf
    exact h f fun G hG t => ((isIso_homFunctors_iff P f ⟨G, hG⟩).1 (hf ⟨G, hG⟩) t).exists
  · intro h X Y f _ hf
    refine h f fun G => (isIso_homFunctors_iff P f G).2 fun t => ?_
    obtain ⟨s, hs⟩ := hf G.1 G.2 t
    exact ⟨s, hs, fun s' hs' => (cancel_mono f).1 (hs'.trans hs.symm)⟩

variable {P}

/-- I.7.8, last sentence: suppose that `P` is small and generates by strict epimorphisms, and that
`D` has small sets of arrows. Then the arrows between two functors `E → D` that keep the colimits of
7.2 (i) b) form a small set. -/
theorem small_hom_of_restrict [ObjectProperty.Small.{w} P] {D : Type u'} [Category.{v'} D]
    [LocallySmall.{w} D] (F F' : E ⥤ D)
    (hF : ∀ X, Nonempty (IsColimit (F.mapCocone (arrowsFromCocone (P := P) X)))) :
    Small.{w} (F ⟶ F') := by
  have : Small.{w} P.FullSubcategory := by
    have : Small.{w} {X // P X} := inferInstanceAs (Small.{w} (Subtype P))
    exact small_of_injective (f := fun X : P.FullSubcategory => (⟨X.1, X.2⟩ : {X // P X}))
      fun X Y h => by
        cases X
        cases Y
        simpa using h
  have := locallySmall_functor.{w} P.FullSubcategory D
  exact small_of_injective (restrict_bijective F F' hF).1

end Generating

section Counting

variable {E : Type u} [Category.{v} E] {P : ObjectProperty E}

/-- A family of arrows `p_i : A_i → B` is epimorphic: two arrows out of `B` are equal if they are
equal after composing with all `p_i`. -/
def EpimorphicFamily {ι : Type*} {A : ι → E} {B : E} (p : ∀ i, A i ⟶ B) : Prop :=
  ∀ ⦃Z : E⦄ (a b : B ⟶ Z), (∀ i, p i ≫ a = p i ≫ b) → a = b

/-- I.7.6.2: suppose that `P` is generating by epimorphisms. Let `u_i : X_i → X` be a family of
arrows such that, for every `T → X`, the fibre products `X_i ×_X T` exist and form an epimorphic
family over `T`. Then, for every `f : T → X`, the arrows `v : S → T` with `S` in `P` for which
`f v` factors through some `u_i` form an epimorphic family. -/
theorem epimorphic_of_factors (hP : P.IsSeparating) {ι : Type*} {X : ι → E} {Y : E}
    (p : ∀ i, X i ⟶ Y) {T : E} (f : T ⟶ Y) [∀ i, HasPullback f (p i)]
    (h : EpimorphicFamily fun i => pullback.fst f (p i)) ⦃Z : E⦄ (a b : T ⟶ Z)
    (hab : ∀ ⦃S : E⦄, P S → ∀ v : S ⟶ T, (∃ (i : ι) (g : S ⟶ X i), g ≫ p i = v ≫ f) →
      v ≫ a = v ≫ b) : a = b := by
  refine h a b fun i => hP _ _ fun S hS t => ?_
  have := hab hS (t ≫ pullback.fst f (p i)) ⟨i, t ≫ pullback.snd f (p i), by
    rw [Category.assoc, Category.assoc, pullback.condition]⟩
  simpa only [Category.assoc] using this

/-- All arrows between objects of `P`. -/
abbrev ArrowsBetween (P : ObjectProperty E) : Type (max u v) :=
  Σ S : Subtype P, Σ T : Subtype P, (S.1 ⟶ T.1)

open Classical in
/-- I.7.6, the map of the proof: an arrow `T → Y` is known from the arrows `S → X_i` that it
gives. -/
theorem exists_injective_hom (hP : P.IsSeparating) {ι : Type (max u v)} {X : ι → E} {Y : E}
    (p : ∀ i, X i ⟶ Y) {T : E} [∀ (f : T ⟶ Y) (i : ι), HasPullback f (p i)]
    (h : ∀ f : T ⟶ Y, EpimorphicFamily fun i => pullback.fst f (p i)) :
    ∃ φ : (T ⟶ Y) → (Σ S : Subtype P, (S.1 ⟶ T)) → Option (Σ i : ι, Σ S : Subtype P, (S.1 ⟶ X i)),
      Function.Injective φ := by
  let Good (f : T ⟶ Y) (v : Σ S : Subtype P, (S.1 ⟶ T)) : Prop :=
    ∃ x : Σ i : ι, (v.1.1 ⟶ X i), x.2 ≫ p x.1 = v.2 ≫ f
  let φ (f : T ⟶ Y) (v : Σ S : Subtype P, (S.1 ⟶ T)) :
      Option (Σ i : ι, Σ S : Subtype P, (S.1 ⟶ X i)) :=
    if hv : Good f v then some ⟨hv.choose.1, v.1, hv.choose.2⟩ else none
  refine ⟨φ, fun f f' hff => ?_⟩
  refine epimorphic_of_factors hP p f (h f) f f' fun S hS v ⟨i, g, hg⟩ => ?_
  have hv : Good f ⟨⟨S, hS⟩, v⟩ := ⟨⟨i, g⟩, hg⟩
  have e := congrFun hff ⟨⟨S, hS⟩, v⟩
  by_cases hv' : Good f' ⟨⟨S, hS⟩, v⟩
  · have e' : (⟨hv.choose.1, ⟨S, hS⟩, hv.choose.2⟩ : Σ i : ι, Σ S : Subtype P, (S.1 ⟶ X i)) =
        ⟨hv'.choose.1, ⟨S, hS⟩, hv'.choose.2⟩ := by
      have e₁ : φ f ⟨⟨S, hS⟩, v⟩ = some ⟨hv.choose.1, ⟨S, hS⟩, hv.choose.2⟩ := dite_eq_left hv
      have e₂ : φ f' ⟨⟨S, hS⟩, v⟩ = some ⟨hv'.choose.1, ⟨S, hS⟩, hv'.choose.2⟩ := dite_eq_left hv'
      exact Option.some_injective _ (e₁.symm.trans (e.trans e₂))
    have key : ∀ x y : Σ i : ι, (S ⟶ X i), (⟨x.1, ⟨S, hS⟩, x.2⟩ : Σ i : ι, Σ S : Subtype P,
        (S.1 ⟶ X i)) = ⟨y.1, ⟨S, hS⟩, y.2⟩ → x = y := by
      rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      obtain ⟨rfl, hxy⟩ := Sigma.mk.inj hxy
      have := eq_of_heq hxy
      obtain ⟨-, hxy⟩ := Sigma.mk.inj this
      have hxy' : x = y := eq_of_heq hxy
      subst hxy'
      rfl
    have e'' := key hv.choose hv'.choose e'
    have h₁ := hv.choose_spec
    have h₂ := hv'.choose_spec
    rw [← e''] at h₂
    exact h₁.symm.trans h₂
  · have e₁ : φ f ⟨⟨S, hS⟩, v⟩ = some ⟨hv.choose.1, ⟨S, hS⟩, hv.choose.2⟩ := dite_eq_left hv
    have e₂ : φ f' ⟨⟨S, hS⟩, v⟩ = none := dite_eq_right hv'
    exact absurd (e₁.symm.trans (e.trans e₂)) (Option.some_ne_none _)

/-- I.7.6.1: suppose that `P` is generating by epimorphisms. Let `κ₀` be an infinite cardinal which
bounds the number of arrows between objects of `P`, and let `κ₀ ≤ κ`. Let `p_i : X_i → Y` be at most
`κ` arrows with sources in `P`, such that for every `T → Y` the fibre products exist and form an
epimorphic family over `T`. Then there are at most `κ ^ κ₀` arrows from `T` to `Y`, for `T` in
`P`. -/
theorem mk_hom_le (hP : P.IsSeparating) {ι : Type (max u v)} {X : ι → E} (hX : ∀ i, P (X i)) {Y : E}
    (p : ∀ i, X i ⟶ Y) {κ₀ κ : Cardinal.{max u v}} (hκ₀ : Cardinal.aleph0 ≤ κ₀) (hκ : κ₀ ≤ κ)
    (hF : Cardinal.mk (ArrowsBetween P) ≤ κ₀) (hι : Cardinal.mk ι ≤ κ) {T : E} (hT : P T)
    [∀ (f : T ⟶ Y) (i : ι), HasPullback f (p i)]
    (h : ∀ f : T ⟶ Y, EpimorphicFamily fun i => pullback.fst f (p i)) :
    Cardinal.lift.{u} (Cardinal.mk (T ⟶ Y)) ≤ κ ^ κ₀ := by
  obtain ⟨φ, hφ⟩ := exists_injective_hom hP p h
  have h₁ : Cardinal.lift.{u} (Cardinal.mk (T ⟶ Y)) ≤ Cardinal.mk ((Σ S : Subtype P, (S.1 ⟶ T)) →
      Option (Σ i : ι, Σ S : Subtype P, (S.1 ⟶ X i))) := by
    have := Cardinal.lift_mk_le'.2 ⟨⟨φ, hφ⟩⟩
    rwa [Cardinal.lift_id'.{v, max u v}, Cardinal.lift_umax.{v, u}] at this
  have h₂ : Cardinal.mk (Σ S : Subtype P, (S.1 ⟶ T)) ≤ κ₀ :=
    (Cardinal.mk_le_of_injective (f := fun a : Σ S : Subtype P, (S.1 ⟶ T) =>
      (⟨a.1, ⟨T, hT⟩, a.2⟩ : ArrowsBetween P)) (by
        rintro ⟨S, a⟩ ⟨S', b⟩ hab
        obtain ⟨rfl, hab⟩ := Sigma.mk.inj hab
        obtain ⟨-, hab⟩ := Sigma.mk.inj (eq_of_heq hab)
        have hab' : a = b := eq_of_heq hab
        subst hab'
        rfl)).trans hF
  have hκ' : Cardinal.aleph0 ≤ κ := hκ₀.trans hκ
  have h₃ : Cardinal.mk (Option (Σ i : ι, Σ S : Subtype P, (S.1 ⟶ X i))) ≤ κ := by
    have h₄ : Cardinal.mk (Σ i : ι, Σ S : Subtype P, (S.1 ⟶ X i)) ≤ κ := by
      refine (Cardinal.mk_le_of_injective (f := fun a : Σ i : ι, Σ S : Subtype P, (S.1 ⟶ X i) =>
        ((a.1, ⟨a.2.1, ⟨X a.1, hX a.1⟩, a.2.2⟩) : ι × ArrowsBetween P)) ?_).trans ?_
      · rintro ⟨i, S, a⟩ ⟨j, S', b⟩ hab
        obtain ⟨rfl, hab⟩ := Prod.mk.inj hab
        obtain ⟨rfl, hab⟩ := Sigma.mk.inj hab
        obtain ⟨-, hab⟩ := Sigma.mk.inj (eq_of_heq hab)
        have hab' : a = b := eq_of_heq hab
        subst hab'
        rfl
      · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        exact (mul_le_mul' hι (hF.trans hκ)).trans (Cardinal.mul_eq_self hκ').le
    rw [Cardinal.mk_option]
    exact Cardinal.add_le_of_le hκ' h₄ (Cardinal.one_le_aleph0.trans hκ')
  refine h₁.trans ?_
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
  have hne : κ ≠ 0 := (Cardinal.aleph0_pos.trans_le hκ').ne'
  exact (Cardinal.power_le_power_right h₃).trans (Cardinal.power_le_power_left hne h₂)

/-- I.7.6: in the same situation, for all `T` in `P`, there are at most `κ ^ κ₀` arrows in the
category of the objects of `P` over `Y`. -/
theorem mk_arrows_over_le (hP : P.IsSeparating) {ι : Type (max u v)} {X : ι → E}
    (hX : ∀ i, P (X i)) {Y : E} (p : ∀ i, X i ⟶ Y) {κ₀ κ : Cardinal.{max u v}}
    (hκ₀ : Cardinal.aleph0 ≤ κ₀) (hκ : κ₀ ≤ κ) (hF : Cardinal.mk (ArrowsBetween P) ≤ κ₀)
    (hι : Cardinal.mk ι ≤ κ) [∀ (T : E) (f : T ⟶ Y) (i : ι), HasPullback f (p i)]
    (h : ∀ (T : E) (f : T ⟶ Y), EpimorphicFamily fun i => pullback.fst f (p i)) :
    Cardinal.mk (Σ a : Σ T : Subtype P, (T.1 ⟶ Y), Σ b : Σ T : Subtype P, (T.1 ⟶ Y),
      {g : a.1.1 ⟶ b.1.1 // g ≫ b.2 = a.2}) ≤ κ ^ κ₀ := by
  have hκ' : Cardinal.aleph0 ≤ κ := hκ₀.trans hκ
  have h₁ : κ₀ ≤ κ ^ κ₀ := (hκ.trans (Cardinal.self_le_power κ
    (Cardinal.one_le_aleph0.trans hκ₀)))
  have h₂ : Cardinal.aleph0 ≤ κ ^ κ₀ := hκ₀.trans h₁
  have h₃ : Cardinal.lift.{v} (Cardinal.mk (Subtype P)) ≤ κ₀ := by
    have := Cardinal.lift_mk_le'.2 ⟨⟨fun T : Subtype P => (⟨T, T, 𝟙 T.1⟩ : ArrowsBetween P),
      fun T T' h => congrArg Sigma.fst h⟩⟩
    rw [Cardinal.lift_id'.{u, max u v}, Cardinal.lift_umax.{u, v}] at this
    exact this.trans hF
  have h₄ : Cardinal.mk (Σ T : Subtype P, (T.1 ⟶ Y)) ≤ κ ^ κ₀ := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_lift_mk_mul_iSup_lift _).trans ?_
    refine (mul_le_mul' (h₃.trans h₁) (ciSup_le' fun T => ?_)).trans (Cardinal.mul_eq_self h₂).le
    exact mk_hom_le hP hX p hκ₀ hκ hF hι T.2 (h T.1)
  refine (Cardinal.mk_le_of_injective (f := fun x => ((⟨x.1.1, x.2.1.1, x.2.2.1⟩, x.2.1) :
    ArrowsBetween P × Σ T : Subtype P, (T.1 ⟶ Y))) ?_).trans ?_
  · rintro ⟨⟨T, a⟩, ⟨T', b⟩, g, hg⟩ ⟨⟨U, a'⟩, ⟨U', b'⟩, g', hg'⟩ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    obtain ⟨rfl, h₁⟩ := Sigma.mk.inj h₁
    obtain ⟨rfl, h₁⟩ := Sigma.mk.inj (eq_of_heq h₁)
    obtain rfl := eq_of_heq h₁
    obtain ⟨-, h₂⟩ := Sigma.mk.inj h₂
    obtain rfl := eq_of_heq h₂
    obtain rfl : a = a' := hg.symm.trans hg'
    rfl
  · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' (hF.trans h₁) h₄).trans (Cardinal.mul_eq_self h₂).le

end Counting

section Glossary

variable {C : Type u} [Category.{v} C]

/-- I.10.3: for a family `p_i : A_i → B` such that the fibre products `A_i ×_B A_j` exist, a family
of arrows `g_i : A_i → Z` is compatible with the `p_i` if and only if it agrees on the fibre
products. -/
theorem compatible_iff_pullback {ι : Type*} {A : ι → C} {B Z : C} (p : ∀ i, A i ⟶ B)
    [∀ i j, HasPullback (p i) (p j)] (g : ∀ i, A i ⟶ Z) :
    (∀ ⦃R : C⦄ (i j : ι) (a : R ⟶ A i) (b : R ⟶ A j), a ≫ p i = b ≫ p j → a ≫ g i = b ≫ g j) ↔
      ∀ i j, pullback.fst (p i) (p j) ≫ g i = pullback.snd (p i) (p j) ≫ g j := by
  refine ⟨fun h i j => h i j _ _ pullback.condition, fun h R i j a b hab => ?_⟩
  have h' := congrArg (pullback.lift a b hab ≫ ·) (h i j)
  simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using h'

/-- I.10.6: for a projector `f`, these are equivalent: `f` and the identity have a kernel; they have
a cokernel; `f` is the composite of arrows `e : X → Y` and `i : Y → X` such that `e i` is the
identity of `Y`. -/
theorem projector_tfae {X : C} (f : X ⟶ X) (hf : f ≫ f = f) : List.TFAE
    [HasEqualizer f (𝟙 X), HasCoequalizer f (𝟙 X),
      ∃ (Y : C) (i : Y ⟶ X) (e : X ⟶ Y), i ≫ e = 𝟙 Y ∧ e ≫ i = f] := by
  tfae_have 1 → 3 := fun _ => by
    refine ⟨equalizer f (𝟙 X), equalizer.ι f (𝟙 X),
      equalizer.lift f (by rw [hf, Category.comp_id]), ?_, equalizer.lift_ι _ _⟩
    rw [← cancel_mono (equalizer.ι f (𝟙 X)), Category.assoc, equalizer.lift_ι,
      equalizer.condition, Category.comp_id, Category.id_comp]
  tfae_have 2 → 3 := fun _ => by
    refine ⟨coequalizer f (𝟙 X), coequalizer.desc f (by rw [hf, Category.id_comp]),
      coequalizer.π f (𝟙 X), ?_, coequalizer.π_desc _ _⟩
    rw [← cancel_epi (coequalizer.π f (𝟙 X)), ← Category.assoc, coequalizer.π_desc,
      coequalizer.condition, Category.comp_id, Category.id_comp]
  tfae_have 3 → 1 := fun ⟨Y, i, e, hie, hei⟩ => by
    have w : i ≫ f = i ≫ 𝟙 X := by
      rw [← hei, ← Category.assoc, hie, Category.id_comp, Category.comp_id]
    refine ⟨⟨⟨Fork.ofι i w, Fork.IsLimit.mk _ (fun s => s.ι ≫ e) (fun s => ?_) fun s m hm => ?_⟩⟩⟩
    · change (s.ι ≫ e) ≫ i = s.ι
      rw [Category.assoc, hei, s.condition, Category.comp_id]
    · have hm' : m ≫ i = s.ι := hm
      rw [← hm', Category.assoc, hie]
      exact (Category.comp_id m).symm
  tfae_have 3 → 2 := fun ⟨Y, i, e, hie, hei⟩ => by
    have w : f ≫ e = 𝟙 X ≫ e := by
      rw [← hei, Category.assoc, hie, Category.comp_id, Category.id_comp]
    refine ⟨⟨⟨Cofork.ofπ e w, Cofork.IsColimit.mk _ (fun s => i ≫ s.π) (fun s => ?_)
      fun s m hm => ?_⟩⟩⟩
    · change e ≫ i ≫ s.π = s.π
      rw [← Category.assoc, hei, s.condition, Category.id_comp]
    · have hm' : e ≫ m = s.π := hm
      rw [← hm', ← Category.assoc, hie]
      exact (Category.id_comp m).symm
  tfae_finish

/-- I.10.9: mathlib's equivalence relations in a category are the same as SGA's: the arrows from `T`
to `R` are the graph of an equivalence relation on the arrows from `T` to `A`, for every `T`. -/
theorem isEquivalenceRelation_iff {R A : C} (p₁ p₂ : R ⟶ A) [HasPullback p₂ p₁] :
    IsEquivalenceRelation p₁ p₂ ↔
      (∀ ⦃T : C⦄ (a b : T ⟶ R), a ≫ p₁ = b ≫ p₁ → a ≫ p₂ = b ≫ p₂ → a = b) ∧
      ∀ T : C, _root_.Equivalence fun x y : T ⟶ A => ∃ r : T ⟶ R, r ≫ p₁ = x ∧ r ≫ p₂ = y := by
  constructor
  · rintro ⟨⟨h⟩⟩
    refine ⟨h.right_cancellation, fun T => ⟨fun x => ?_, ?_, ?_⟩⟩
    · exact ⟨x ≫ h.r, by rw [Category.assoc, h.reflexivity₁, Category.comp_id],
        by rw [Category.assoc, h.reflexivity₂, Category.comp_id]⟩
    · rintro x y ⟨a, rfl, rfl⟩
      exact ⟨a ≫ h.s, by rw [Category.assoc, h.symmetry₁], by rw [Category.assoc, h.symmetry₂]⟩
    · rintro x y z ⟨a, rfl, ha⟩ ⟨b, hb, rfl⟩
      obtain ⟨l, hl₁, hl₂⟩ := PullbackCone.IsLimit.lift' h.isLimit a b (ha.trans hb.symm)
      refine ⟨l ≫ h.t, ?_, ?_⟩
      · rw [Category.assoc, h.transitivity₁, ← Category.assoc, hl₁]
      · rw [Category.assoc, h.transitivity₂, ← Category.assoc, hl₂]
  · rintro ⟨h, h'⟩
    obtain ⟨r, hr₁, hr₂⟩ := (h' A).refl (𝟙 A)
    obtain ⟨s, hs₁, hs₂⟩ := (h' R).symm ⟨𝟙 R, Category.id_comp p₁, Category.id_comp p₂⟩
    obtain ⟨t, ht₁, ht₂⟩ := (h' _).trans ⟨pullback.fst p₂ p₁, rfl, rfl⟩
      ⟨pullback.snd p₂ p₁, pullback.condition.symm, rfl⟩
    exact ⟨⟨{ right_cancellation := h, r := r, reflexivity₁ := hr₁, reflexivity₂ := hr₂
              s := s, symmetry₁ := hs₁, symmetry₂ := hs₂
              c := _, isLimit := pullbackIsPullback p₂ p₁
              t := t, transitivity₁ := ht₁, transitivity₂ := ht₂ }⟩⟩

/-- I.10.9: the two projections of `A ×_B A` form an equivalence relation on `A`. -/
theorem isEquivalenceRelation_of_isPullback {R A B : C} {p₁ p₂ : R ⟶ A} {π : A ⟶ B}
    [HasPullback p₂ p₁] (h : IsPullback p₁ p₂ π π) : IsEquivalenceRelation p₁ p₂ :=
  (IsKernelPair.equivalenceRelation π p₁ p₂ (pullbackIsPullback p₂ p₁) h).isEquivalenceRelation

/-- I.10.9: a functor that keeps fibre products and products of pairs keeps equivalence
relations. -/
theorem isEquivalenceRelation_map {R A : C} {p₁ p₂ : R ⟶ A} (h : IsEquivalenceRelation p₁ p₂)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) [HasBinaryProducts C]
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape (Discrete WalkingPair) F] :
    IsEquivalenceRelation (F.map p₁) (F.map p₂) := by
  obtain ⟨⟨h⟩⟩ := h
  have hm : Mono (prod.lift p₁ p₂) := ⟨fun a b hab => h.right_cancellation a b
    (by simpa using congrArg (· ≫ prod.fst) hab) (by simpa using congrArg (· ≫ prod.snd) hab)⟩
  have hl := mapIsLimitOfPreservesOfIsLimit F _ _ (prodIsProd A A)
  have : JointlyMono₂ (F.map p₁) (F.map p₂) := ⟨fun T a b ha hb => by
    rw [← cancel_mono (F.map (prod.lift p₁ p₂))]
    refine BinaryFan.IsLimit.hom_ext hl ?_ ?_
    · change (a ≫ _) ≫ F.map prod.fst = (b ≫ _) ≫ F.map prod.fst
      rw [Category.assoc, Category.assoc, ← F.map_comp, prod.lift_fst, ha]
    · change (a ≫ _) ≫ F.map prod.snd = (b ≫ _) ≫ F.map prod.snd
      rw [Category.assoc, Category.assoc, ← F.map_comp, prod.lift_snd, hb]⟩
  exact ⟨⟨{ toReflexiveRelation := h.toReflexiveRelation.map F
            s := (h.toSymmetricRelation.map F).s
            symmetry₁ := (h.toSymmetricRelation.map F).symmetry₁
            symmetry₂ := (h.toSymmetricRelation.map F).symmetry₂
            c := (h.toTransitiveRelation.map F).c
            isLimit := (h.toTransitiveRelation.map F).isLimit
            t := (h.toTransitiveRelation.map F).t
            transitivity₁ := (h.toTransitiveRelation.map F).transitivity₁
            transitivity₂ := (h.toTransitiveRelation.map F).transitivity₂ }⟩⟩

/-- I.10.10: let `p₁, p₂ : R → A` and `π : A → B` be such that the square is cartesian and
cocartesian. Then `π` is an effective epimorphism, and a cokernel of `p₁` and `p₂`. -/
theorem effectiveEpi_of_isPullback_of_isPushout {R A B : C} {p₁ p₂ : R ⟶ A} {π : A ⟶ B}
    (h : IsPullback p₁ p₂ π π) (h' : IsPushout p₁ p₂ π π) :
    EffectiveEpi π ∧ Nonempty (IsColimit (Cofork.ofπ π h.w)) := by
  constructor
  · exact ⟨⟨EffectiveEpiStruct.mk (fun e he => h'.desc e e (he _ _ h.w))
      (fun e he => h'.inl_desc _ _ _) fun e he m hm => h'.hom_ext
        (hm.trans (h'.inl_desc _ _ _).symm) (hm.trans (h'.inr_desc _ _ _).symm)⟩⟩
  · refine ⟨Cofork.IsColimit.mk _ (fun s => h'.desc s.π s.π s.condition)
      (fun s => h'.inl_desc _ _ _) fun s m hm => ?_⟩
    have hm' : π ≫ m = s.π := hm
    exact h'.hom_ext (hm'.trans (h'.inl_desc _ _ _).symm) (hm'.trans (h'.inr_desc _ _ _).symm)

end Glossary

end SGA.SGA4.ExposeI
