/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.EpimorphicFamilies
import SGA.SGA4.ExposeVI.QuasiCompactArrows

/-!
# SGA 4, Exposé VI, 1.1–1.5: quasi-compact objects of a topos

The earlier files work with sheaves on a small site. Here `E` is any category that is a topos
(`IsTopos E`), so the results also hold for the induced topos `E/S`.

* 1.1, 1.7, 1.13, 1.9.3: definitions, for a topos. They agree with the older ones.
* 1.3, 1.4, 1.5.1, 1.5.2, 1.5.3: quasi-compact objects.

The rules for arrows are in `CoherentInTopos.lean`.

Families are indexed by sets of the universe, as in SGA.
-/

universe w u u'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeVI

open ExposeIV

namespace Topos

section Definitions

variable {E : Type u} [Category.{w} E]

/-- VI.1.1: an object `X` is quasi-compact if every epimorphic family of arrows to `X` contains a
finite epimorphic family. -/
def IsQuasiCompact (X : E) : Prop :=
  ∀ (ι : Type w) (Y : ι → E) (f : ∀ i, Y i ⟶ X), EpimorphicFamily f →
    ∃ s : Set ι, s.Finite ∧ EpimorphicFamily fun i : s => f i.1

variable (E) in
/-- The class of quasi-compact objects. -/
def quasiCompact : ObjectProperty E := fun X => IsQuasiCompact X

theorem IsQuasiCompact.of_epi {X Y : E} [HasPullbacks E] [IsTopos E] (p : X ⟶ Y) [Epi p]
    (hX : IsQuasiCompact X) : IsQuasiCompact Y := fun ι Z f hf => by
  obtain ⟨s, hs, h⟩ := hX ι (fun i => pullback p (f i)) (fun i => pullback.fst p (f i))
    (hf.pullback_fst p)
  refine ⟨s, hs, fun T a b hab => ?_⟩
  rw [← cancel_epi p]
  refine h _ _ fun i => ?_
  rw [pullback.condition_assoc, pullback.condition_assoc, hab i]

instance : (quasiCompact E).IsClosedUnderIsomorphisms where
  of_iso e hX ι Z f hf := by
    obtain ⟨s, hs, h⟩ := hX ι Z (fun i => f i ≫ e.inv) (hf.comp_epi e.inv)
    refine ⟨s, hs, fun T a b hab => ?_⟩
    rw [← cancel_epi e.hom]
    refine h _ _ fun i => ?_
    simpa using hab i

theorem IsQuasiCompact.of_iso {X Y : E} (e : X ≅ Y) (hX : IsQuasiCompact X) : IsQuasiCompact Y :=
  (quasiCompact E).prop_of_iso e hX

/-- Quasi-compactness passes through an equivalence of categories. -/
theorem isQuasiCompact_map_iff {E' : Type u'} [Category.{w} E'] (e : E ≌ E') (X : E) :
    IsQuasiCompact (e.functor.obj X) ↔ IsQuasiCompact X := by
  have key : ∀ {A : Type u} {B : Type u'} [Category.{w} A] [Category.{w} B] (e : A ≌ B) (X : A),
      IsQuasiCompact (e.functor.obj X) → IsQuasiCompact X := by
    intro A B _ _ e X h ι Y f hf
    obtain ⟨s, hs, h⟩ := h ι _ (fun i => e.functor.map (f i)) (hf.map e.functor)
    exact ⟨s, hs, h.of_map e.functor⟩
  refine ⟨key e X, fun h ι Y f hf => ?_⟩
  obtain ⟨s, hs, h⟩ := h ι (fun i => e.inverse.obj (Y i))
    (fun i => e.inverse.map (f i) ≫ e.unitInv.app X) ((hf.map e.inverse).comp_epi _)
  refine ⟨s, hs, EpimorphicFamily.of_map e.inverse fun Z a b hab => ?_⟩
  rw [← cancel_epi (e.unit.app X)]
  refine h _ _ fun i => ?_
  have := hab i
  simpa using this

/-- The definition agrees with the one for sheaves on a small site. -/
theorem isQuasiCompact_iff_sheaf {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (X : Sheaf J (Type w)) : IsQuasiCompact X ↔ Sheaf.IsQuasiCompact X := by
  have hcop := (IsTopos.exactness (Sheaf J (Type w))).hasCoproducts
  constructor
  · intro h ι Y f hf
    obtain ⟨s, hs, h⟩ := h ι Y f (EpimorphicFamily.desc_iff.1
      ((Sheaf.isLocallySurjective_iff_epi _).1 hf))
    exact ⟨s, hs, (Sheaf.isLocallySurjective_iff_epi _).2 (EpimorphicFamily.desc_iff.2 h)⟩
  · intro h ι Y f hf
    obtain ⟨s, hs, h⟩ := h ι Y f ((Sheaf.isLocallySurjective_iff_epi _).2
      (EpimorphicFamily.desc_iff.2 hf))
    exact ⟨s, hs, EpimorphicFamily.desc_iff.1 ((Sheaf.isLocallySurjective_iff_epi _).1 h)⟩

variable [HasPullbacks E]

variable (E) in
/-- VI.1.7: the quasi-compact arrows. -/
abbrev quasiCompactArrow : MorphismProperty E := QuasiCompactArrow (quasiCompact E)

variable (E) in
/-- VI.1.7: the quasi-separated arrows. -/
abbrev quasiSeparatedArrow : MorphismProperty E := QuasiSeparatedArrow (quasiCompact E)

variable (E) in
/-- VI.1.7: the coherent arrows. -/
abbrev coherentArrow : MorphismProperty E := CoherentArrow (quasiCompact E)

/-- VI.1.13: an object `X` is quasi-separated if all fibre products over `X` of two quasi-compact
objects are quasi-compact. -/
def IsQuasiSeparated (X : E) : Prop := QuasiSeparatedObject (quasiCompact E) X

/-- VI.1.13: an object is coherent if it is quasi-compact and quasi-separated. -/
def IsCoherent (X : E) : Prop := IsQuasiCompact X ∧ IsQuasiSeparated X

/-- VI.1.9.3: an object is constructible if it is coherent over the final object. -/
def IsConstructible [HasTerminal E] (X : E) : Prop := coherentArrow E (terminal.from X)

theorem isQuasiSeparated_iff (X : E) : IsQuasiSeparated X ↔ ∀ ⦃S T : E⦄ (f : S ⟶ X) (g : T ⟶ X),
    IsQuasiCompact S → IsQuasiCompact T → IsQuasiCompact (pullback f g) :=
  ⟨fun h _ _ f g hS hT => h f hS g hT, fun h _ f hS _ g hT => h f g hS hT⟩

theorem IsQuasiSeparated.of_iso {X Y : E} (e : X ≅ Y) (hX : IsQuasiSeparated X) :
    IsQuasiSeparated Y :=
  QuasiSeparatedObject.of_mono e.inv hX

theorem IsCoherent.of_iso {X Y : E} (e : X ≅ Y) (hX : IsCoherent X) : IsCoherent Y :=
  ⟨hX.1.of_iso e, hX.2.of_iso e⟩

/-- The definition agrees with the one for sheaves on a small site. -/
theorem isQuasiSeparated_iff_sheaf {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (X : Sheaf J (Type w)) : IsQuasiSeparated X ↔ IsQuasiSeparatedObject X := by
  have h : quasiCompact (Sheaf J (Type w)) = quasiCompactObjects J :=
    funext fun Y => propext (isQuasiCompact_iff_sheaf Y)
  rw [IsQuasiSeparated, h, quasiSeparatedObject_iff]

/-- The definition agrees with the one for sheaves on a small site. -/
theorem isCoherent_iff_sheaf {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (X : Sheaf J (Type w)) : IsCoherent X ↔ IsCoherentObject X :=
  and_congr (isQuasiCompact_iff_sheaf X) (isQuasiSeparated_iff_sheaf X)

end Definitions

variable {E : Type u} [Category.{w} E] [IsTopos E]

section Objects

/-- VI.1.3, in a topos: an object with a finite epimorphic family of arrows from quasi-compact
objects is quasi-compact. (SGA has sites, and reduces to topoi by 1.2.) -/
theorem isQuasiCompact_of_epimorphicFamily {ι : Type*} [Finite ι] {X : ι → E} {Y : E}
    (f : ∀ i, X i ⟶ Y) (hf : EpimorphicFamily f) (hX : ∀ i, IsQuasiCompact (X i)) :
    IsQuasiCompact Y := by
  intro κ Z g hg
  choose s hs h using fun i => hX i κ (fun k => pullback (f i) (g k))
    (fun k => pullback.fst (f i) (g k)) (hg.pullback_fst (f i))
  refine ⟨⋃ i, s i, Set.finite_iUnion hs, fun T a b hab => hf _ _ fun i => h i _ _ fun k => ?_⟩
  rw [pullback.condition_assoc, pullback.condition_assoc,
    hab ⟨k.1, Set.mem_iUnion.2 ⟨i, k.2⟩⟩]

/-- VI.1.4: a sum `∐ X i` is quasi-compact if and only if all `X i` are quasi-compact and all but
finitely many are initial ("empty"). -/
theorem isQuasiCompact_sigma_iff {ι : Type w} (X : ι → E) : IsQuasiCompact (∐ X) ↔
    (∀ i, IsQuasiCompact (X i)) ∧ {i | ¬ Nonempty (IsInitial (X i))}.Finite := by
  have hE := IsTopos.exactness E
  constructor
  · intro h
    have hfin : {i | ¬ Nonempty (IsInitial (X i))}.Finite := by
      obtain ⟨s, hs, hs'⟩ := h ι X (Sigma.ι X) EpimorphicFamily.sigma_ι
      refine hs.subset fun i hi => ?_
      by_contra hi'
      refine hi ?_
      -- the summand `X i` is covered by its fibre products with the summands `X j`, `j ∈ s`
      have hc := EpimorphicFamily.pullback_fst (ι := s) (f := fun j : s => Sigma.ι X j.1) hs'
        (Sigma.ι X i)
      have hI : EpimorphicFamily (fun k : PEmpty.{w + 1} => (k.elim : ⊥_ E ⟶ X i)) := by
        intro T a b _
        refine hc _ _ fun j => ?_
        obtain ⟨hj⟩ := hE.nonempty_isInitial_of_ne X (i := i) (j := j.1)
          (fun hij => hi' (hij ▸ j.2)) _ _
          (pullback.condition (f := Sigma.ι X i) (g := Sigma.ι X j.1))
        exact hj.hom_ext _ _
      have hmono : Mono (initial.to (X i)) := ⟨fun a b _ => by
        obtain ⟨hZ⟩ := hE.nonempty_isInitial_of_hom initialIsInitial a
        exact hZ.hom_ext _ _⟩
      have hepi : Epi (initial.to (X i)) := ⟨fun a b _ => hI a b fun k => k.elim⟩
      have := hE.isIso (initial.to (X i))
      exact ⟨initialIsInitial.ofIso (asIso (initial.to (X i)))⟩
    refine ⟨fun i => ?_, hfin⟩
    intro κ Z g hg
    -- add the other summands to a covering family of `X i`
    obtain ⟨W, p, hl, hl', hr, hr'⟩ : ∃ (W : κ ⊕ {j // j ≠ i} → E) (p : ∀ k, W k ⟶ ∐ X),
        (∀ k, ∃ t : Z k ⟶ W (Sum.inl k), t ≫ p (Sum.inl k) = g k ≫ Sigma.ι X i) ∧
        (∀ k, ∃ t : W (Sum.inl k) ⟶ Z k, t ≫ g k ≫ Sigma.ι X i = p (Sum.inl k)) ∧
        (∀ j, ∃ t : X j.1 ⟶ W (Sum.inr j), t ≫ p (Sum.inr j) = Sigma.ι X j.1) ∧
        ∀ j, ∃ t : W (Sum.inr j) ⟶ X j.1, t ≫ Sigma.ι X j.1 = p (Sum.inr j) :=
      ⟨Sum.elim Z fun j => X j.1, fun k => match k with
        | Sum.inl k => g k ≫ Sigma.ι X i
        | Sum.inr j => Sigma.ι X j.1, fun k => ⟨𝟙 (Z k), Category.id_comp _⟩,
        fun k => ⟨𝟙 (Z k), Category.id_comp _⟩, fun j => ⟨𝟙 (X j.1), Category.id_comp _⟩,
        fun j => ⟨𝟙 (X j.1), Category.id_comp _⟩⟩
    have hc : EpimorphicFamily p := by
      intro T a b hab
      refine Sigma.hom_ext _ _ fun j => ?_
      by_cases hj : j = i
      · subst hj
        refine hg _ _ fun k => ?_
        obtain ⟨t, ht⟩ := hl k
        rw [← reassoc_of% ht, ← reassoc_of% ht, hab]
      · obtain ⟨t, ht⟩ := hr ⟨j, hj⟩
        rw [← ht, Category.assoc, Category.assoc, hab]
    obtain ⟨s, hs, hs'⟩ := h _ _ _ hc
    refine ⟨{k | Sum.inl k ∈ s}, ?_, ?_⟩
    · exact Set.Finite.of_finite_image (f := Sum.inl)
        (hs.subset (by rintro _ ⟨k, hk, rfl⟩; exact hk))
        Sum.inl_injective.injOn
    · have hcov := EpimorphicFamily.pullback_fst (ι := s) hs' (Sigma.ι X i)
      have hmono : Mono (Sigma.ι X i) := by
        have := hE.disjoint X
        exact Mono.ι_of_coproductDisjoint (X := X) i
      intro T a b hab
      refine hcov _ _ ?_
      rintro ⟨k | j, hk⟩
      · obtain ⟨t, ht⟩ := hl' k
        have ht' : pullback.fst (Sigma.ι X i) (p (Sum.inl k)) =
            (pullback.snd (Sigma.ι X i) (p (Sum.inl k)) ≫ t) ≫ g k := by
          rw [← cancel_mono (Sigma.ι X i), pullback.condition, Category.assoc, Category.assoc, ht]
        have h₁ : g k ≫ a = g k ≫ b := hab ⟨k, hk⟩
        change pullback.fst (Sigma.ι X i) (p (Sum.inl k)) ≫ a =
          pullback.fst (Sigma.ι X i) (p (Sum.inl k)) ≫ b
        simp only [ht', Category.assoc, h₁]
      · obtain ⟨t, ht⟩ := hr' j
        obtain ⟨hI⟩ := hE.nonempty_isInitial_of_ne X j.2.symm
          (pullback.fst (Sigma.ι X i) (p (Sum.inr j)))
          (pullback.snd (Sigma.ι X i) (p (Sum.inr j)) ≫ t)
          (pullback.condition.trans (by rw [Category.assoc, ht]))
        exact hI.hom_ext _ _
  · rintro ⟨hq, hfin⟩
    have : Finite {i | ¬ Nonempty (IsInitial (X i))} := hfin
    refine isQuasiCompact_of_epimorphicFamily
      (fun i : {i | ¬ Nonempty (IsInitial (X i))} => Sigma.ι X i.1) ?_ fun i => hq _
    intro T a b hab
    refine Sigma.hom_ext _ _ fun i => ?_
    by_cases hi : Nonempty (IsInitial (X i))
    · exact hi.some.hom_ext _ _
    · exact hab ⟨i, hi⟩

/-- A finite sum of quasi-compact objects is quasi-compact. -/
theorem isQuasiCompact_sigma {ι : Type w} [Finite ι] (X : ι → E)
    (h : ∀ i, IsQuasiCompact (X i)) : IsQuasiCompact (∐ X) :=
  (isQuasiCompact_sigma_iff X).2 ⟨h, Set.toFinite _⟩

omit [IsTopos E] in
/-- An initial object is quasi-compact. -/
theorem isQuasiCompact_of_isInitial {X : E} (hX : IsInitial X) : IsQuasiCompact X :=
  fun _ _ _ _ => ⟨∅, Set.finite_empty, fun _ _ _ _ => hX.hom_ext _ _⟩

/-- VI.1.5.1, with 1.20.2: an object `X` of `E/S` is quasi-compact in `E/S` if and only if it is
quasi-compact in `E`. For `S = X` this says that `X` is quasi-compact if and only if the final
object of `E/X` is. -/
theorem isQuasiCompact_over_iff {S : E} (X : Over S) :
    IsQuasiCompact X ↔ IsQuasiCompact X.left := by
  constructor
  · intro h ι Y f hf
    obtain ⟨s, hs, h⟩ := h ι (fun i => Over.mk (f i ≫ X.hom)) (fun i => Over.homMk (f i))
      (EpimorphicFamily.over_iff.2 hf)
    exact ⟨s, hs, EpimorphicFamily.over_iff.1 h⟩
  · intro h ι Y f hf
    obtain ⟨s, hs, h⟩ := h ι _ (fun i => (f i).left) hf.over_left
    exact ⟨s, hs, EpimorphicFamily.over_iff.2 h⟩

/-- VI.1.5.1: `X` is quasi-compact if and only if the final object of `E/X` is. -/
theorem isQuasiCompact_iff_over (X : E) :
    IsQuasiCompact X ↔ IsQuasiCompact (Over.mk (𝟙 X)) :=
  (isQuasiCompact_over_iff (Over.mk (𝟙 X))).symm

/-- The image of an arrow, as a subobject of the target. -/
theorem exists_epi_mono {X Y : E} (f : X ⟶ Y) : ∃ (Q : E) (π : X ⟶ Q) (m : Q ⟶ Y),
    Epi π ∧ Mono m ∧ π ≫ m = f := by
  obtain ⟨Q, π, m, hπ, hm, h⟩ := (IsTopos.exactness E).exists_factorization f
  have : EffectiveEpi π := hπ (𝟙 _) (𝟙 _) π (IsPullback.id_vert π)
  exact ⟨Q, π, m, inferInstance, hm, h⟩

/-- VI.1.5.2: `X` is quasi-compact if and only if every directed family of subobjects of `X` that is
epimorphic contains `X` itself. "`X i` is equal to `X`" is said as "`X i → X` is an isomorphism". -/
theorem isQuasiCompact_iff_directed (X : E) : IsQuasiCompact X ↔
    ∀ (ι : Type w) [Nonempty ι] (S : ι → Subobject X), Directed (· ≤ ·) S →
      EpimorphicFamily (fun i => (S i).arrow) → ∃ i, S i = ⊤ := by
  constructor
  · intro h ι _ S hS hc
    obtain ⟨s, hs, hs'⟩ := h ι _ _ hc
    obtain ⟨i, hi⟩ := hS.finite_le (Subtype.val : hs.toFinset → ι)
    refine ⟨i, ?_⟩
    have hepi : Epi (S i).arrow := ⟨fun a b hab => hs' _ _ fun j => by
      have hj : S j.1 ≤ S i := hi ⟨j.1, by simp⟩
      change (S j.1).arrow ≫ a = (S j.1).arrow ≫ b
      rw [← Subobject.ofLE_arrow hj, Category.assoc, Category.assoc, hab]⟩
    have := (IsTopos.exactness E).isIso (S i).arrow
    exact Subobject.eq_top_of_isIso_arrow _
  · intro h ι Y f hf
    classical
    -- the images of the finite partial sums
    choose Q π m hπ hm hfac using fun t : Finset ι =>
      exists_epi_mono (Sigma.desc fun i : t => f i.1)
    let S : Finset ι → Subobject X := fun t => Subobject.mk (m t)
    have hle : ∀ t t' : Finset ι, t ≤ t' → S t ≤ S t' := by
      intro t t' ht
      have hreg : IsRegularEpi (π t) := by
        have := (IsTopos.exactness E).effectiveEpi (π t)
        infer_instance
      have : StrongEpi (π t) := inferInstance
      have sq : CommSq
          (Sigma.desc (fun i : t => Sigma.ι (fun i : t' => Y i.1) ⟨i.1, ht i.2⟩) ≫ π t')
          (π t) (m t') (m t) := ⟨by
        rw [Category.assoc, hfac, hfac]
        refine Sigma.hom_ext _ _ fun i => ?_
        simp⟩
      exact Subobject.mk_le_mk_of_comm sq.lift sq.fac_right
    obtain ⟨t, ht⟩ := h (ULift.{w} (Finset ι)) (fun t => S t.down)
      (fun a b => ⟨⟨a.down ∪ b.down⟩, hle _ _ Finset.subset_union_left,
        hle _ _ Finset.subset_union_right⟩) (hf.of_refine fun i => ⟨⟨{i}⟩,
          Sigma.ι (fun j : ({i} : Finset ι) => Y j.1) ⟨i, by simp⟩ ≫ π {i} ≫
            (Subobject.underlyingIso (m {i})).inv, by
          simp only [S, Category.assoc, Subobject.underlyingIso_arrow]
          rw [hfac, Sigma.ι_desc]⟩)
    refine ⟨t.down, Finset.finite_toSet _, ?_⟩
    have hiso : IsIso (m t.down) := (Subobject.isIso_iff_mk_eq_top _).2 ht
    have : Epi (Sigma.desc fun i : t.down => f i.1) := by
      rw [← hfac]
      exact epi_comp _ _
    exact EpimorphicFamily.desc_iff.1 this

/-- VI.1.5.3: if `X` is quasi-compact, then a generating class covers `X` by a finite family. -/
theorem IsQuasiCompact.exists_finite_cover {P : ObjectProperty E} (hP : P.IsSeparating) {X : E}
    (hX : IsQuasiCompact X) : ∃ (ι : Type w) (_ : Finite ι) (G : ι → E) (f : ∀ i, G i ⟶ X),
      (∀ i, P (G i)) ∧ EpimorphicFamily f := by
  obtain ⟨ι, G, f, hG, hf⟩ := exists_epimorphicFamily hP X
  obtain ⟨s, hs, h⟩ := hX ι G f hf
  exact ⟨s, hs, fun i => G i.1, fun i => f i.1, fun i => hG _, h⟩

/-- A finite refinement: if `X` is quasi-compact and `g` is an epimorphic family of arrows to `X`,
then a finite family of objects of a generating class covers `X`, so that each member factors
through one of the `g k`. -/
theorem IsQuasiCompact.exists_finite_refinement {P : ObjectProperty E} (hP : P.IsSeparating) {X : E}
    (hX : IsQuasiCompact X) {κ : Type w} {Y : κ → E} {g : ∀ k, Y k ⟶ X} (hg : EpimorphicFamily g) :
    ∃ (ι : Type w) (_ : Finite ι) (G : ι → E) (f : ∀ i, G i ⟶ X),
      (∀ i, P (G i)) ∧ EpimorphicFamily f ∧ ∀ i, ∃ (k : κ) (t : G i ⟶ Y k), t ≫ g k = f i := by
  choose ι G f hG hf using fun k => exists_epimorphicFamily hP (Y k)
  obtain ⟨s, hs, h⟩ := hX _ _ _ (hg.trans hf)
  exact ⟨s, hs, fun i => G i.1.1 i.1.2, _, fun i => hG _ _, h, fun i => ⟨i.1.1, f i.1.1 i.1.2, rfl⟩⟩

/-- VI.1.5.3: if the generating class `P` consists of quasi-compact objects, then `X` is
quasi-compact if and only if `X` is a quotient of a finite sum of objects of `P`. -/
theorem isQuasiCompact_iff_exists_finite {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E) (X : E) : IsQuasiCompact X ↔
      ∃ (ι : Type w) (_ : Finite ι) (G : ι → E) (f : ∀ i, G i ⟶ X),
        (∀ i, P (G i)) ∧ EpimorphicFamily f := by
  refine ⟨fun h => h.exists_finite_cover hP, ?_⟩
  rintro ⟨ι, _, G, f, hG, hf⟩
  exact isQuasiCompact_of_epimorphicFamily f hf fun i => hqc _ (hG i)

end Objects

end Topos

end SGA.SGA4.ExposeVI
