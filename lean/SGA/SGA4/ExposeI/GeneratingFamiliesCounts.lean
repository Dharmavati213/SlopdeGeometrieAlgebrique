/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.SetTheory.Cardinal.Basic
import SGA.SGA4.ExposeI.GeneratingFamilies

/-!
# SGA 4, Exposé I, 7.2–7.5, 7.11, 7.12: factorizations and counts

This file continues `GeneratingFamilies`. `P` is a set of objects of a category `E`.

* 7.2 (iii) c), second part, and 7.3 (ii): categories in which families of arrows factor.
* 7.4, 7.5, 7.5.2: a subobject or a quotient is known from the arrows out of `P`. Here are the
  bounds on the number of subobjects and of quotients.
* 7.11: a test for cogenerating families of injective objects.
* 7.12: a small cogenerating family.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

variable {E : Type u} [Category.{v} E] {P : ObjectProperty E}

section Factorizations

/-- A family of arrows to `X` (given by a presieve) is epimorphic: two arrows out of `X` are equal
if they are equal after composing with the arrows of the family. -/
def EpimorphicPresieve {X : E} (R : Presieve X) : Prop :=
  ∀ ⦃W : E⦄ (a b : X ⟶ W), (∀ ⦃G : E⦄ (f : G ⟶ X), R f → f ≫ a = f ≫ b) → a = b

/-- I.7.2 (iii) c), second part: suppose that every family of arrows to `X` is an epimorphic family
to some `Y`, followed by a strict monomorphism `Y → X`. Then 5) ⇒ 2). -/
theorem isSeparating_of_detectsStrictMono_of_factorization
    (hE : ∀ ⦃X : E⦄ (R : Presieve X), ∃ (Y : E) (i : Y ⟶ X) (R' : Presieve Y), IsStrictMono i ∧
      EpimorphicPresieve R' ∧ (∀ ⦃G : E⦄ (f : G ⟶ Y), R' f ↔ R (f ≫ i)) ∧
      ∀ ⦃G : E⦄ (g : G ⟶ X), R g → ∃ f : G ⟶ Y, f ≫ i = g)
    (hP : DetectsStrictMono P) : P.IsSeparating := by
  intro X W a b hab
  obtain ⟨Y, i, R', hi, hR', hiff, hfac⟩ := hE (arrowsFrom P X)
  have : IsIso i := hP i hi fun G hG t => hfac t hG
  rw [← cancel_epi i]
  refine hR' _ _ fun G f hf => ?_
  have hG : P G := (hiff f).1 hf
  simpa only [Category.assoc] using hab G hG (f ≫ i)

/-- I.7.3 (ii): suppose that every family of arrows to `X` is an epimorphic family to some `Y`,
followed by a monomorphism `Y → X`, that all monomorphisms are strict, and that all epimorphic
families are strictly epimorphic. Then the five notions of 7.1 agree. -/
theorem generating_tfae_of_factorization
    (hE : ∀ ⦃X : E⦄ (R : Presieve X), ∃ (Y : E) (i : Y ⟶ X) (R' : Presieve Y), Mono i ∧
      EpimorphicPresieve R' ∧ (∀ ⦃G : E⦄ (f : G ⟶ Y), R' f ↔ R (f ≫ i)) ∧
      ∀ ⦃G : E⦄ (g : G ⟶ X), R g → ∃ f : G ⟶ Y, f ≫ i = g)
    (hmono : ∀ ⦃X Y : E⦄ (f : X ⟶ Y) [Mono f], IsStrictMono f)
    (hepi : ∀ ⦃X : E⦄ (R : Presieve X), EpimorphicPresieve R → R.EffectiveEpimorphic) :
    List.TFAE [GeneratesByStrictEpi P, P.IsSeparating, P.IsDetecting, DetectsMono P,
      DetectsStrictMono P] := by
  tfae_have 1 → 2 := GeneratesByStrictEpi.isSeparating
  tfae_have 1 → 3 := GeneratesByStrictEpi.isDetecting
  tfae_have 3 → 4 := DetectsMono.of_isDetecting
  tfae_have 4 → 5 := DetectsMono.detectsStrictMono
  tfae_have 5 → 2 := isSeparating_of_detectsStrictMono_of_factorization fun X R => by
    obtain ⟨Y, i, R', hi, h⟩ := hE R
    exact ⟨Y, i, R', hmono i, h⟩
  tfae_have 2 → 1 := generatesByStrictEpi_of_isSeparating hepi
  tfae_finish

end Factorizations

section Counts

/-- The arrows from `P` to `X` that factor through a subobject of `X`. -/
def pointsOfSubobject (P : ObjectProperty E) (X : E) (S : Subobject X) :
    ∀ T : {T // P T}, Set (T.1 ⟶ X) :=
  fun _ => {f | ∃ g, g ≫ S.arrow = f}

/-- I.7.4: suppose that `P` is generating for monomorphisms, and that `E` has fibre products. Then a
subobject of `X` is known from the arrows from `P` to `X` that factor through it. -/
theorem pointsOfSubobject_injective [HasPullbacks E] (hP : DetectsMono P) (X : E) :
    Function.Injective (pointsOfSubobject P X) := by
  intro S T h
  have := subobject_mk_eq_of_detectsMono hP S.arrow T.arrow fun G hG f =>
    Set.ext_iff.1 (congrFun h ⟨G, hG⟩) f
  simpa using this

/-- I.7.4: suppose that `P` is generating by epimorphisms. Then a strict subobject of `X` is known
from the arrows from `P` to `X` that factor through it. (SGA says "generating", but its proof uses
"by epimorphisms".) -/
theorem pointsOfSubobject_injOn (hP : P.IsSeparating) (X : E) :
    Set.InjOn (pointsOfSubobject P X) {S | IsStrictMono S.arrow} := by
  intro S hS T hT h
  have := subobject_mk_eq_of_isSeparating hP S.arrow T.arrow hS hT fun G hG f =>
    Set.ext_iff.1 (congrFun h ⟨G, hG⟩) f
  simpa using this

theorem mk_pi_set_hom (P : ObjectProperty E) (X : E) :
    Cardinal.mk (∀ T : {T // P T}, Set (T.1 ⟶ X)) =
      Cardinal.prod fun T : {T // P T} => 2 ^ Cardinal.mk (T.1 ⟶ X) := by
  rw [Cardinal.mk_pi]
  congr 1
  funext T
  exact Cardinal.mk_set

/-- I.7.4, the bound: if `P` is generating for monomorphisms, and `E` has fibre products, then the
set of subobjects of `X` has at most `∏_T 2 ^ card Hom(T, X)` elements, `T` in `P`. -/
theorem mk_subobject_le [HasPullbacks E] (hP : DetectsMono P) (X : E) :
    Cardinal.mk (Subobject X) ≤
      Cardinal.prod fun T : {T // P T} => 2 ^ Cardinal.mk (T.1 ⟶ X) := by
  rw [← mk_pi_set_hom]
  exact Cardinal.mk_le_of_injective (pointsOfSubobject_injective hP X)

/-- I.7.4, the bound for strict subobjects: if `P` is generating by epimorphisms, then the set of
strict subobjects of `X` has at most `∏_T 2 ^ card Hom(T, X)` elements, `T` in `P`. -/
theorem mk_strictSubobject_le (hP : P.IsSeparating) (X : E) :
    Cardinal.mk {S : Subobject X // IsStrictMono S.arrow} ≤
      Cardinal.prod fun T : {T // P T} => 2 ^ Cardinal.mk (T.1 ⟶ X) := by
  rw [← mk_pi_set_hom]
  exact Cardinal.mk_le_of_injective (f := fun S : {S : Subobject X // IsStrictMono S.arrow} =>
      pointsOfSubobject P X S.1)
    fun S T h => Subtype.ext (pointsOfSubobject_injOn hP X S.2 T.2 h)

/-- I.7.4, last bound: if `X` is in `P`, then `∏_T 2 ^ card Hom(T, X)` is at most `2 ^ c`, where `c`
is the number of arrows between objects of `P`. -/
theorem prod_two_power_le (P : ObjectProperty E) {X : E} (hX : P X) :
    (Cardinal.prod fun T : {T // P T} => 2 ^ Cardinal.mk (T.1 ⟶ X)) ≤
      2 ^ Cardinal.mk (Σ T : {T // P T}, Σ T' : {T // P T}, (T.1 ⟶ T'.1)) := by
  rw [← mk_pi_set_hom, ← Cardinal.mk_set]
  let f (s : ∀ T : {T // P T}, Set (T.1 ⟶ X)) :
      Set (Σ T : {T // P T}, Σ T' : {T // P T}, (T.1 ⟶ T'.1)) :=
    {a | ∃ h : X = a.2.1.1, ∃ g ∈ s a.1, g ≫ eqToHom h = a.2.2}
  refine Cardinal.mk_le_of_injective (f := f) fun s t hst => ?_
  have key (s : ∀ T : {T // P T}, Set (T.1 ⟶ X)) (T : {T // P T}) (g : T.1 ⟶ X) :
      (⟨T, ⟨X, hX⟩, g⟩ : Σ T : {T // P T}, Σ T' : {T // P T}, (T.1 ⟶ T'.1)) ∈ f s ↔ g ∈ s T := by
    constructor
    · rintro ⟨h, g', hg', hgg'⟩
      have hg : g' = g := by simpa using hgg'
      exact hg ▸ hg'
    · intro hg
      exact ⟨rfl, g, hg, by simp⟩
  funext T
  ext g
  rw [← key s, ← key t, hst]

/-- The pairs of arrows from `P` to `X` that a quotient of `X` identifies. The quotients of `X` are
the subobjects of `X` in the opposite category. -/
def pairsOfQuotient (P : ObjectProperty E) (X : E) (Q : Subobject (op X)) :
    ∀ T : {T // P T}, Set ((T.1 ⟶ X) × (T.1 ⟶ X)) :=
  fun _ => {p | p.1 ≫ Q.arrow.unop = p.2 ≫ Q.arrow.unop}

/-- I.7.5: suppose that `P` is generating by epimorphisms. Then a strict quotient of `X` is known
from the pairs of arrows from `P` to `X` that it identifies. (SGA says "generating".) -/
theorem pairsOfQuotient_injOn (hP : P.IsSeparating) (X : E) :
    Set.InjOn (pairsOfQuotient P X) {Q | EffectiveEpi Q.arrow.unop} := by
  intro Q hQ Q' hQ' h
  have : EffectiveEpi Q.arrow.unop := hQ
  have : EffectiveEpi Q'.arrow.unop := hQ'
  obtain ⟨e, he⟩ := exists_iso_of_isSeparating hP Q.arrow.unop Q'.arrow.unop fun G hG a b =>
    Set.ext_iff.1 (congrFun h ⟨G, hG⟩) (a, b)
  have he' : e.hom.op ≫ Q.arrow = Q'.arrow := Quiver.Hom.unop_inj he
  have he'' : e.inv.op ≫ Q'.arrow = Q.arrow := by
    rw [← he', ← Category.assoc, ← op_comp, e.hom_inv_id, op_id, Category.id_comp]
  exact le_antisymm (Subobject.le_of_comm e.inv.op he'') (Subobject.le_of_comm e.hom.op he')

/-- I.7.5, the bound: if `P` is generating by epimorphisms, then the set of strict quotients of `X`
has at most `∏_T 2 ^ (card Hom(T, X) ^ 2)` elements, `T` in `P`. -/
theorem mk_strictQuotient_le (hP : P.IsSeparating) (X : E) :
    Cardinal.mk {Q : Subobject (op X) // EffectiveEpi Q.arrow.unop} ≤
      Cardinal.prod fun T : {T // P T} => 2 ^ (Cardinal.mk (T.1 ⟶ X) ^ 2) := by
  have h : Cardinal.mk (∀ T : {T // P T}, Set ((T.1 ⟶ X) × (T.1 ⟶ X))) =
      Cardinal.prod fun T : {T // P T} => 2 ^ (Cardinal.mk (T.1 ⟶ X) ^ 2) := by
    rw [Cardinal.mk_pi]
    congr 1
    funext T
    simp only [Cardinal.mk_set, Cardinal.mk_prod, Cardinal.lift_id, sq]
  rw [← h]
  exact Cardinal.mk_le_of_injective
    (f := fun Q : {Q : Subobject (op X) // EffectiveEpi Q.arrow.unop} => pairsOfQuotient P X Q.1)
    fun Q Q' h => Subtype.ext (pairsOfQuotient_injOn hP X Q.2 Q'.2 h)

end Counts

section Families

variable {ι : Type w} (X : ι → E)

/-- I.7.5.1: a strict quotient of a family of objects `X_i`: an object with a strictly epimorphic
family of arrows from the `X_i`. -/
structure StrictFamilyQuotient where
  /-- The quotient. -/
  pt : E
  /-- The arrows to the quotient. -/
  p : ∀ i, X i ⟶ pt
  effectiveEpiFamily : EffectiveEpiFamily X p

variable {X}

/-- I.7.5.2: suppose that `P` is generating by epimorphisms. If two strict quotients of the family
`X_i` identify the same pairs of arrows `T → X_i`, `T → X_j`, with `T` in `P`, then they are the
same: there is exactly one isomorphism between them that agrees with the arrows from the `X_i`. -/
theorem existsUnique_iso_of_family (hP : P.IsSeparating) (Q Q' : StrictFamilyQuotient X)
    (h : ∀ ⦃G : E⦄, P G → ∀ (i j : ι) (a : G ⟶ X i) (b : G ⟶ X j),
      a ≫ Q.p i = b ≫ Q.p j ↔ a ≫ Q'.p i = b ≫ Q'.p j) :
    ∃! e : Q.pt ≅ Q'.pt, ∀ i, Q.p i ≫ e.hom = Q'.p i := by
  have hQ := Q.effectiveEpiFamily
  have hQ' := Q'.effectiveEpiFamily
  have h₁ : ∀ {Z : E} (i j : ι) (a : Z ⟶ X i) (b : Z ⟶ X j), a ≫ Q.p i = b ≫ Q.p j →
      a ≫ Q'.p i = b ≫ Q'.p j := fun i j a b hab => hP _ _ fun G hG f => by
    rw [← Category.assoc, ← Category.assoc]
    exact (h hG i j _ _).1 (by rw [Category.assoc, Category.assoc, hab])
  have h₂ : ∀ {Z : E} (i j : ι) (a : Z ⟶ X i) (b : Z ⟶ X j), a ≫ Q'.p i = b ≫ Q'.p j →
      a ≫ Q.p i = b ≫ Q.p j := fun i j a b hab => hP _ _ fun G hG f => by
    rw [← Category.assoc, ← Category.assoc]
    exact (h hG i j _ _).2 (by rw [Category.assoc, Category.assoc, hab])
  have e₁ := EffectiveEpiFamily.fac X Q.p Q'.p h₁
  have e₂ := EffectiveEpiFamily.fac X Q'.p Q.p h₂
  refine ⟨⟨EffectiveEpiFamily.desc X Q.p Q'.p h₁, EffectiveEpiFamily.desc X Q'.p Q.p h₂, ?_, ?_⟩,
    e₁, fun e he => Iso.ext ?_⟩
  · refine EffectiveEpiFamily.hom_ext X Q.p _ _ fun i => ?_
    rw [reassoc_of% e₁ i, e₂, Category.comp_id]
  · refine EffectiveEpiFamily.hom_ext X Q'.p _ _ fun i => ?_
    rw [reassoc_of% e₂ i, e₁, Category.comp_id]
  · exact EffectiveEpiFamily.hom_ext X Q.p _ _ fun i => (he i).trans (e₁ i).symm

variable (X)

/-- Two strict quotients of a family are the same if they are isomorphic. -/
def strictFamilyQuotientSetoid : Setoid (StrictFamilyQuotient X) where
  r Q Q' := ∃ e : Q.pt ≅ Q'.pt, ∀ i, Q.p i ≫ e.hom = Q'.p i
  iseqv :=
    { refl := fun Q => ⟨Iso.refl _, fun i => Category.comp_id _⟩
      symm := fun {Q Q'} ⟨e, he⟩ => ⟨e.symm, fun i => by
        rw [← he i, Category.assoc, Iso.symm_hom, e.hom_inv_id, Category.comp_id]⟩
      trans := fun ⟨e, he⟩ ⟨e', he'⟩ => ⟨e ≪≫ e', fun i => by
        rw [Iso.trans_hom, reassoc_of% he i, he' i]⟩ }

/-- I.7.5.2, the bound, if `E` has its objects in the universe `u` and its arrows in `v`: the set of
strict quotients of a family `X_i` has at most `∏_T ∏_{i, j} 2 ^ (card Hom(T, X_i) × card Hom(T,
X_j))` elements. -/
theorem mk_strictFamilyQuotient_le (hP : P.IsSeparating) :
    Cardinal.lift.{max u v w} (Cardinal.mk (Quotient (strictFamilyQuotientSetoid X))) ≤
      Cardinal.lift.{max u v w} (Cardinal.mk
        (∀ T : {T // P T}, ∀ p : ι × ι, Set ((T.1 ⟶ X p.1) × (T.1 ⟶ X p.2)))) := by
  let f (Q : StrictFamilyQuotient X) (T : {T // P T}) (p : ι × ι) :
      Set ((T.1 ⟶ X p.1) × (T.1 ⟶ X p.2)) := {a | a.1 ≫ Q.p p.1 = a.2 ≫ Q.p p.2}
  have hf (Q Q' : StrictFamilyQuotient X) (h : (strictFamilyQuotientSetoid X).r Q Q') :
      f Q = f Q' := by
    obtain ⟨e, he⟩ := h
    funext T p
    ext a
    change _ = _ ↔ _ = _
    rw [← he, ← he, ← Category.assoc, ← Category.assoc, cancel_mono]
  refine Cardinal.lift_mk_le'.2 ⟨⟨Quotient.lift f hf, ?_⟩⟩
  intro a b
  induction a using Quotient.inductionOn with | _ Q
  induction b using Quotient.inductionOn with | _ Q'
  intro h
  obtain ⟨e, he, -⟩ := existsUnique_iso_of_family hP Q Q' fun G hG i j a b =>
    Set.ext_iff.1 (congrFun (congrFun h ⟨G, hG⟩) (i, j)) (a, b)
  exact Quotient.sound ⟨e, he⟩

/-- The number which bounds the strict quotients in I.7.5.2, as a product. -/
theorem mk_pi_set_family (P : ObjectProperty E) :
    Cardinal.mk (∀ T : {T // P T}, ∀ p : ι × ι, Set ((T.1 ⟶ X p.1) × (T.1 ⟶ X p.2))) =
      Cardinal.prod fun T : {T // P T} => Cardinal.prod fun p : ι × ι =>
        2 ^ (Cardinal.mk (T.1 ⟶ X p.1) * Cardinal.mk (T.1 ⟶ X p.2)) := by
  rw [Cardinal.mk_pi]
  congr 1
  funext T
  rw [Cardinal.mk_pi]
  congr 1
  funext p
  rw [Cardinal.mk_set, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]

end Families

section Cogenerating

variable {Q : ObjectProperty E}

/-- I.7.11: suppose that `P` is generating by epimorphisms, and that the objects of `Q` are
injective. Suppose that every pair of arrows `T → X` with `T` in `P` is a pair of arrows `T → X'`,
which is an epimorphic family, followed by a monomorphism `X' → X`. Then `Q` is cogenerating by
monomorphisms as soon as, for every epimorphic pair of different arrows `T → X`, there is an arrow
from `X` to an object of `Q` that makes them different. -/
theorem isCoseparating_iff_of_injective (hP : P.IsSeparating) (hQ : ∀ I, Q I → Injective I)
    (hE : ∀ ⦃T X : E⦄ (a b : T ⟶ X), P T → ∃ (X' : E) (i : X' ⟶ X) (a' b' : T ⟶ X'), Mono i ∧
      a' ≫ i = a ∧ b' ≫ i = b ∧ EpimorphicPresieve (Presieve.ofArrows (fun _ : Bool => T)
        (fun t => cond t a' b'))) : Q.IsCoseparating ↔
    ∀ ⦃T X : E⦄ (a b : T ⟶ X), P T → EpimorphicPresieve (Presieve.ofArrows (fun _ : Bool => T)
      (fun t => cond t a b)) → a ≠ b → ∃ (I : E) (_ : Q I) (t : X ⟶ I), a ≫ t ≠ b ≫ t := by
  rw [isCoseparating_iff hP]
  refine ⟨fun h T X a b hT _ hab => h a b hT hab, fun h T X a b hT hab => ?_⟩
  obtain ⟨X', i, a', b', _, rfl, rfl, he⟩ := hE a b hT
  obtain ⟨I, hI, t, ht⟩ := h a' b' hT he fun hab' => hab (by rw [hab'])
  have := hQ I hI
  refine ⟨I, hI, Injective.factorThru t i, ?_⟩
  rwa [Category.assoc, Category.assoc, Injective.comp_factorThru]

/-- I.7.11, the other form: the same for arrows `T ⨿ T → X` which are strict epimorphisms, if every
arrow out of `T ⨿ T` is a strict epimorphism followed by a monomorphism. -/
theorem isCoseparating_iff_of_strictEpi (hP : P.IsSeparating) (hQ : ∀ I, Q I → Injective I)
    [∀ T : {T // P T}, HasBinaryCoproduct T.1 T.1]
    (hE : ∀ (T : {T // P T}) ⦃X : E⦄ (a : T.1 ⨿ T.1 ⟶ X), ∃ (X' : E) (e : T.1 ⨿ T.1 ⟶ X')
      (i : X' ⟶ X), EffectiveEpi e ∧ Mono i ∧ e ≫ i = a) : Q.IsCoseparating ↔
    ∀ (T : {T // P T}) ⦃X : E⦄ (e : T.1 ⨿ T.1 ⟶ X), EffectiveEpi e →
      coprod.inl ≫ e ≠ coprod.inr ≫ e → ∃ (I : E) (_ : Q I) (t : X ⟶ I),
        coprod.inl ≫ e ≫ t ≠ coprod.inr ≫ e ≫ t := by
  rw [isCoseparating_iff hP]
  constructor
  · intro h T X e _ hne
    obtain ⟨I, hI, t, ht⟩ := h _ _ T.2 hne
    exact ⟨I, hI, t, by simpa only [Category.assoc] using ht⟩
  · intro h T X a b hT hab
    obtain ⟨X', e, i, he, _, hei⟩ := hE ⟨T, hT⟩ (coprod.desc a b)
    have ha : coprod.inl ≫ e ≫ i = a := by rw [hei, coprod.inl_desc]
    have hb : coprod.inr ≫ e ≫ i = b := by rw [hei, coprod.inr_desc]
    obtain ⟨I, hI, t, ht⟩ := h ⟨T, hT⟩ e he fun h' => hab (by
      rw [← ha, ← hb, ← Category.assoc, ← Category.assoc, h'])
    have := hQ I hI
    refine ⟨I, hI, Injective.factorThru t i, ?_⟩
    rwa [← ha, ← hb, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Injective.comp_factorThru]

/-- I.7.12: let `E` be a category with small sets of arrows, and `P` a small set of objects which is
generating by epimorphisms. Suppose that every object has a monomorphism to an injective object,
that the sums `T ⨿ T` exist for `T` in `P`, and that every arrow out of `T ⨿ T` is a strict
epimorphism followed by a monomorphism. Then `E` has a small set of injective objects which is
cogenerating by monomorphisms. (SGA says "generating", see `pointsOfSubobject_injOn`.) -/
theorem exists_small_isCoseparating [ObjectProperty.Small.{w} P] [LocallySmall.{w} E]
    (hP : P.IsSeparating) (hI : ∀ X : E, ∃ (I : E) (i : X ⟶ I), Injective I ∧ Mono i)
    [∀ T : {T // P T}, HasBinaryCoproduct T.1 T.1]
    (hE : ∀ (T : {T // P T}) ⦃X : E⦄ (a : T.1 ⨿ T.1 ⟶ X), ∃ (X' : E) (e : T.1 ⨿ T.1 ⟶ X')
      (i : X' ⟶ X), EffectiveEpi e ∧ Mono i ∧ e ≫ i = a) :
    ∃ Q : ObjectProperty E, ObjectProperty.Small.{w} Q ∧ (∀ I, Q I → Injective I) ∧
      Q.IsCoseparating := by
  let A := Σ T : {T // P T}, {q : Subobject (op (T.1 ⨿ T.1)) // EffectiveEpi q.arrow.unop}
  have hA : Small.{w} A := by
    have : Small.{w} {T // P T} := inferInstanceAs (Small.{w} (Subtype P))
    have (T : {T // P T}) :
        Small.{w} {q : Subobject (op (T.1 ⨿ T.1)) // EffectiveEpi q.arrow.unop} :=
      small_of_injective (f := fun q : {q : Subobject (op (T.1 ⨿ T.1)) //
        EffectiveEpi q.arrow.unop} => pairsOfQuotient P (T.1 ⨿ T.1) q.1)
        fun q q' h => Subtype.ext (pairsOfQuotient_injOn hP _ q.2 q'.2 h)
    exact inferInstance
  choose J j hJ hj using hI
  let Q : ObjectProperty E := .ofObj fun a : A => J (unop (a.2.1 : Eᵒᵖ))
  have hQ : ∀ I, Q I → Injective I := by
    rintro _ ⟨a⟩
    exact hJ _
  refine ⟨Q, inferInstance, hQ, (isCoseparating_iff_of_strictEpi hP hQ hE).2 ?_⟩
  intro T X e he hne
  have : Epi e := inferInstance
  let q : Subobject (op (T.1 ⨿ T.1)) := Subobject.mk e.op
  let φ : (q : Eᵒᵖ) ≅ op X := Subobject.underlyingIso e.op
  have hφ : φ.hom ≫ e.op = q.arrow := Subobject.underlyingIso_hom_comp_eq_mk _
  have hφ' : e ≫ φ.hom.unop = q.arrow.unop := congrArg Quiver.Hom.unop hφ
  have hq : EffectiveEpi q.arrow.unop := by
    rw [← hφ', effectiveEpi_iff_effectiveEpiFamily]
    have : EffectiveEpiFamily (fun _ : Unit => T.1 ⨿ T.1) (fun _ => e) :=
      (effectiveEpi_iff_effectiveEpiFamily e).1 he
    have : IsIso φ.hom.unop := inferInstanceAs (IsIso φ.unop.hom)
    exact inferInstanceAs
      (EffectiveEpiFamily (fun _ : Unit => T.1 ⨿ T.1) (fun _ => e ≫ φ.hom.unop))
  let a : A := ⟨T, q, hq⟩
  refine ⟨J (unop (q : Eᵒᵖ)), ⟨a⟩, φ.hom.unop ≫ j _, fun h => hne ?_⟩
  have := hj (unop (q : Eᵒᵖ))
  rw [← cancel_mono (φ.hom.unop ≫ j _)]
  simpa only [Category.assoc] using h

end Cogenerating

end SGA.SGA4.ExposeI
